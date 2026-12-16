import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ConnectedGe3

/-! # Literal-`QuantumContext B` Connected 4-Vertex Strict-B2 Closure (`HeadlineShadowGQuantumB2FourVertexClose`)

Imports `HeadlineShadowGQuantumB2ConnectedGe3` (zero modifications to all 7 prior verified lane
modules) and discharges the exact structural residuals isolated in `ConnectedGe3`:

1. **Section 1 (R1 — Unconditional Weighted Signed-`C_4` Same-Tilt Lock & Same-Site Tilt Lock):**
   - `exists_half_angle_real`, `tiltedQ`, `tiltedQ_mul_tiltedQ`, `weightedSignedC4_tilted_anticommutant_in_L_all`.
   - `weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP`: 3-line Schur-complement law classifying
     rank-`≤ 2` PSD matrices in `L_H` containing a tilted unit vector.
   - `weightedSignedC4_alpha_tilted_W_block_Y2`: forces `p0 = p1 = 1/2`, `W = Q_1 diag(μ_1 Y_2, μ_2 Y_2) Q_1ᵀ`,
     and `A W_1ᴴ Aᴴ = λ_1 Y_2` directly from `POP(g) + POP(gᴴ)`.
   - `weightedSignedC4_alpha_tilted_shifted_false`: 5-line `I_2` vs `Y_2` kill from `c0_01(g^2)` and
     `r0_01(g^2)` eliminating ALL shifted tilts `sin δ ≠ 0` AND `V_0 Gt_1 V_0ᴴ = ± Z_bip` in one pass.
   - `weightedSignedC4_alpha_tilted_adj_diag_false`: 1-line `c0_00(g^2)` kill eliminating all four
     adjacent balanced diagonal involutions `V_0 Gt_1 V_0ᴴ = diag(s)` (`s 0 ≠ s 1`).
   - `weightedSignedC4_alpha_tilted_same_tilt_forced` & `weightedSignedC4_same_site_tilt_lock`.
2. **Section 2 (R4 — Symmetric Site-`B` Literal Extraction & Two-Site Cross-Tilt Lock):**
   - `r2_typeI_diag_siteB_auto`: auto-derives site-`B` `r = 2` Type-I linear independence and
     positive `B`-marginal `(q0, q1)` directly from `hω_diag + hw + hIndep + hpSum`.
   - `localB_matter_weighted_gram_in_L`, `localB_r2_typeI_slice_grams_in_L`,
     `localB_r2_typeI_adj_slice_grams_in_L`, `localB_mixed_diagB_pop_in_L_real`.
   - `ctx_weightedSignedC4_activeA_tilted_monomial`, `ctx_weightedSignedC4_activeB_tilted_monomial`,
     `ctx_weightedSignedC4_cross_tilt_lock`.
3. **Section 3 (R3 & R2 — Passive Structure, Product-Local `B` / Classical-Mediator PPT,
   Two-Site `(β)` Incompatibility & Honest Formalized Countermodels):**
   - `passive_col_slice_normal_form`, `oneSite_productLocalB_ppt`, `oneSite_productLocalB_not_gie`,
     `classical_mediator_controlled_ppt`, `beta_twoSite_same_type_incompatible`,
     `countermodel_passive_not_preservesZ_hadA`, `countermodel_beta_single_site_exists`.
4. **Section 4 — Master Upgraded Zero-Wrapper Literal-`ctx` Export (`ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded` & `_not_gie`).**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
open FrozenCarrier Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FinalBridges
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2SignedC4
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ConnectedGe3
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1 (R1): Unconditional Weighted Signed-`C_4` Same-Tilt Lock & Same-Site Tilt Lock -/

section WeightedSignedC4SameTiltLock

/-- Elementary algebraic half-angle representation without trigonometry: for any `(ct, st)` on
the unit circle `ct^2 + st^2 = 1`, there exist real `(ca, sa)` with `ca^2 + sa^2 = 1`,
`ca^2 - sa^2 = ct`, and `2 * ca * sa = st`. -/
theorem exists_half_angle_real (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) :
    ∃ ca sa : ℝ, ca ^ 2 + sa ^ 2 = 1 ∧ ca ^ 2 - sa ^ 2 = ct ∧ 2 * ca * sa = st := by
  have h1p : 0 ≤ (1 + ct) / 2 := by nlinarith [sq_nonneg st]
  have h1m : 0 ≤ (1 - ct) / 2 := by nlinarith [sq_nonneg st]
  let ca : ℝ := Real.sqrt ((1 + ct) / 2)
  let sa0 : ℝ := Real.sqrt ((1 - ct) / 2)
  let sa : ℝ := if 0 ≤ st then sa0 else -sa0
  have hca2 : ca ^ 2 = (1 + ct) / 2 := Real.sq_sqrt h1p
  have hsa2 : sa ^ 2 = (1 - ct) / 2 := by
    by_cases h : 0 ≤ st
    · simp only [sa, if_pos h, sa0]; exact Real.sq_sqrt h1m
    · simp only [sa, if_neg h, neg_sq, sa0]; exact Real.sq_sqrt h1m
  have hprod : (2 * ca * sa) ^ 2 = st ^ 2 := by
    calc (2 * ca * sa) ^ 2 = 4 * ca ^ 2 * sa ^ 2 := by ring
      _ = 4 * ((1 + ct) / 2) * ((1 - ct) / 2) := by rw [hca2, hsa2]
      _ = 1 - ct ^ 2 := by ring
      _ = st ^ 2 := by linarith
  have hsign : 2 * ca * sa = st := by
    have hca_nn : 0 ≤ ca := Real.sqrt_nonneg _
    have hsa0_nn : 0 ≤ sa0 := Real.sqrt_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with hEq | hNeg
    · exact hEq
    · by_cases h : 0 ≤ st
      · have hL : 0 ≤ 2 * ca * sa := by simp only [sa, if_pos h]; positivity
        have hst0 : st = 0 := by linarith
        linarith
      · have hL : 2 * ca * sa ≤ 0 := by
          simp only [sa, if_neg h]
          nlinarith [mul_nonneg hca_nn hsa0_nn]
        have hst0 : st = 0 := by linarith
        linarith
  exact ⟨ca, sa, by linarith, by linarith, hsign⟩

/-- Real orthogonal `4 × 4` eigenbasis matrix `Q(cs, sn, ca, sa)` of
`tiltedGt cs sn (ca^2 - sa^2) (2 * ca * sa)`: columns `0, 1` span `Ran(tiltedP 0)` and
columns `2, 3` span `Ran(tiltedP 1)`. -/
def tiltedQ (cs sn ca sa : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (ca : ℂ)
    | 0, 1 => 0
    | 0, 2 => -(sa : ℂ)
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => (ca : ℂ)
    | 1, 2 => 0
    | 1, 3 => -(sa : ℂ)
    | 2, 0 => ((sa * cs : ℝ) : ℂ)
    | 2, 1 => ((-(sa * sn) : ℝ) : ℂ)
    | 2, 2 => ((ca * cs : ℝ) : ℂ)
    | 2, 3 => ((-(ca * sn) : ℝ) : ℂ)
    | 3, 0 => ((sa * sn : ℝ) : ℂ)
    | 3, 1 => ((sa * cs : ℝ) : ℂ)
    | 3, 2 => ((ca * sn : ℝ) : ℂ)
    | 3, 3 => ((ca * cs : ℝ) : ℂ)

theorem tiltedQ_conjTranspose (cs sn ca sa : ℝ) :
    (tiltedQ cs sn ca sa)ᴴ = (tiltedQ cs sn ca sa)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltedQ, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem tiltedQ_transpose_mul_self (cs sn ca sa : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hca : ca ^ 2 + sa ^ 2 = 1) :
    (tiltedQ cs sn ca sa)ᴴ * tiltedQ cs sn ca sa = 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hcaC : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast hca
  rw [tiltedQ_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (first
    | ring1
    | linear_combination hcaC + (sa : ℂ) ^ 2 * hcsC
    | linear_combination hcaC + (ca : ℂ) ^ 2 * hcsC
    | linear_combination (ca : ℂ) * (sa : ℂ) * hcsC)

theorem tiltedQ_mul_conjTranspose_self (cs sn ca sa : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hca : ca ^ 2 + sa ^ 2 = 1) :
    tiltedQ cs sn ca sa * (tiltedQ cs sn ca sa)ᴴ = 1 :=
  mul_eq_one_comm.mp (tiltedQ_transpose_mul_self cs sn ca sa hcs hca)

theorem tiltedQ_conj_tiltedGt (cs sn ca sa : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hca : ca ^ 2 + sa ^ 2 = 1) :
    (tiltedQ cs sn ca sa)ᴴ * tiltedGt cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa =
      weightedSignedC4Zbip := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hcaC : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast hca
  have hEig : tiltedGt cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa =
      tiltedQ cs sn ca sa * weightedSignedC4Zbip := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltedQ, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mul_apply,
        Fin.sum_univ_four] <;>
      (first
      | ring1
      | linear_combination (ca : ℂ) * hcaC + 2 * (ca : ℂ) * (sa : ℂ) ^ 2 * hcsC
      | linear_combination (sa : ℂ) * hcaC + 2 * (ca : ℂ) ^ 2 * (sa : ℂ) * hcsC
      | linear_combination (sa : ℂ) * (cs : ℂ) * hcaC
      | linear_combination -(sa : ℂ) * (sn : ℂ) * hcaC
      | linear_combination (sa : ℂ) * (sn : ℂ) * hcaC
      | linear_combination -(ca : ℂ) * (cs : ℂ) * hcaC
      | linear_combination (ca : ℂ) * (sn : ℂ) * hcaC
      | linear_combination -(ca : ℂ) * (sn : ℂ) * hcaC)
  calc (tiltedQ cs sn ca sa)ᴴ * tiltedGt cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa
      = (tiltedQ cs sn ca sa)ᴴ * (tiltedGt cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa) := by
        rw [Matrix.mul_assoc]
    _ = ((tiltedQ cs sn ca sa)ᴴ * tiltedQ cs sn ca sa) * weightedSignedC4Zbip := by
        rw [hEig, Matrix.mul_assoc]
    _ = weightedSignedC4Zbip := by
        rw [tiltedQ_transpose_mul_self cs sn ca sa hcs hca, Matrix.one_mul]

/-- Standard off-diagonal block swap `[[0, I_2], [I_2, 0]]` on `Fin 4`. -/
def blockSwap4 : CMatrix (Fin 4) (Fin 4) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | 2, 0 => 1
    | 3, 1 => 1
    | _, _ => 0

theorem tiltedQ_conj_tiltedGtPerp (cs sn ca sa : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hca : ca ^ 2 + sa ^ 2 = 1) :
    (tiltedQ cs sn ca sa)ᴴ * tiltedGtPerp cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) *
      tiltedQ cs sn ca sa = blockSwap4 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hcaC : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast hca
  have hAct : tiltedGtPerp cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa =
      tiltedQ cs sn ca sa * blockSwap4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltedQ, tiltedGtPerp, weightedSignedC4Zbip, weightedSignedC4H, blockSwap4,
        Matrix.mul_apply, Fin.sum_univ_four] <;>
      (first
      | ring1
      | linear_combination -(sa : ℂ) * hcaC + (sa : ℂ) * ((ca : ℂ) ^ 2 - (sa : ℂ) ^ 2) * hcsC
      | linear_combination (ca : ℂ) * hcaC + (ca : ℂ) * ((ca : ℂ) ^ 2 - (sa : ℂ) ^ 2) * hcsC
      | linear_combination (ca : ℂ) * (cs : ℂ) * hcaC
      | linear_combination -(ca : ℂ) * (sn : ℂ) * hcaC
      | linear_combination (ca : ℂ) * (sn : ℂ) * hcaC
      | linear_combination (sa : ℂ) * (cs : ℂ) * hcaC
      | linear_combination -(sa : ℂ) * (sn : ℂ) * hcaC
      | linear_combination (sa : ℂ) * (sn : ℂ) * hcaC)
  calc (tiltedQ cs sn ca sa)ᴴ * tiltedGtPerp cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa
      = (tiltedQ cs sn ca sa)ᴴ * (tiltedGtPerp cs sn (ca ^ 2 - sa ^ 2) (2 * ca * sa) * tiltedQ cs sn ca sa) := by
        rw [Matrix.mul_assoc]
    _ = ((tiltedQ cs sn ca sa)ᴴ * tiltedQ cs sn ca sa) * blockSwap4 := by
        rw [hAct, Matrix.mul_assoc]
    _ = blockSwap4 := by
        rw [tiltedQ_transpose_mul_self cs sn ca sa hcs hca, Matrix.one_mul]

theorem tiltedQ_mul_tiltedQ (cs sn ca1 sa1 ca2 sa2 : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    (tiltedQ cs sn ca1 sa1)ᴴ * tiltedQ cs sn ca2 sa2 =
      Matrix.of fun i j =>
        let ch : ℂ := ((ca1 * ca2 + sa1 * sa2 : ℝ) : ℂ)
        let sh : ℂ := ((ca1 * sa2 - sa1 * ca2 : ℝ) : ℂ)
        match i, j with
        | 0, 0 => ch | 1, 1 => ch | 2, 2 => ch | 3, 3 => ch
        | 0, 2 => -sh | 1, 3 => -sh
        | 2, 0 => sh | 3, 1 => sh
        | _, _ => 0 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  rw [tiltedQ_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (first
    | ring1
    | linear_combination (sa1 : ℂ) * (sa2 : ℂ) * hcsC
    | linear_combination (sa1 : ℂ) * (ca2 : ℂ) * hcsC
    | linear_combination (ca1 : ℂ) * (sa2 : ℂ) * hcsC
    | linear_combination (ca1 : ℂ) * (ca2 : ℂ) * hcsC)

/-- Anticommutant characterization in `L_{cs, sn}` valid for **ALL** `(ct, st)` on the unit circle,
including `st = 0` (`ct = ± 1`, i.e., `± Z_bip`)! -/
theorem weightedSignedC4_tilted_anticommutant_in_L_all
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1)
    (M : CMatrix (Fin 4) (Fin 4))
    (hM_L : InStrictB2L (weightedSignedC4H cs sn) M)
    (hAnti : M * tiltedGt cs sn ct st + tiltedGt cs sn ct st * M = 0) :
    ∃ lam : ℂ, M = lam • tiltedGtPerp cs sn ct st := by
  by_cases hst : st = 0
  · subst hst
    have hct_sq : ct ^ 2 = 1 := by linarith
    have hct_ne : (ct : ℂ) ≠ 0 := by
      intro h0
      have h1 : ct = 0 := by exact_mod_cast h0
      nlinarith
    rcases hM_L with ⟨d, γ, hM_eq⟩
    have hd0 : ∀ i : Fin 4, d i = 0 := by
      intro i
      have h := congrFun (congrFun hAnti i) i
      rw [hM_eq] at h
      simp only [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Complex.ofReal_zero, zero_smul,
        add_zero, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_four] at h
      fin_cases i
      · simp at h
        exact (mul_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * h : (ct : ℂ) * d 0 = 0)).resolve_left hct_ne
      · simp at h
        exact (mul_eq_zero.mp (by linear_combination (1 / 2 : ℂ) * h : (ct : ℂ) * d 1 = 0)).resolve_left hct_ne
      · simp at h
        exact (mul_eq_zero.mp (by linear_combination -(1 / 2 : ℂ) * h : (ct : ℂ) * d 2 = 0)).resolve_left hct_ne
      · simp at h
        exact (mul_eq_zero.mp (by linear_combination -(1 / 2 : ℂ) * h : (ct : ℂ) * d 3 = 0)).resolve_left hct_ne
    refine ⟨γ * (ct : ℂ), ?_⟩
    rw [hM_eq]
    have hctC2 : (ct : ℂ) * (ct : ℂ) = 1 := by exact_mod_cast (by linarith : ct * ct = 1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltedGtPerp, weightedSignedC4Zbip, weightedSignedC4H, hd0] <;>
      (first
      | linear_combination -γ * (cs : ℂ) * hctC2
      | linear_combination -γ * (sn : ℂ) * hctC2)
  · exact weightedSignedC4_tilted_anticommutant_in_L cs sn ct st hcs hcs_ne hsn_ne hct hst M hM_L hAnti

set_option maxHeartbeats 400000 in
/-- **3-Line Schur-Complement Classification of Rank-`≤ 2` PSD Matrices in `L_{cs, sn}` Containing
a Tilted Unit Vector (`weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP`):**
If `D = diag(d) + c • H = p0 |v⟩⟨v| + p1 |w⟩⟨w|` with `p0, p1 > 0, p0 + p1 = 1`, `‖v‖ = ‖w‖ = 1`,
and `v ∈ Ran(tiltedP cs sn ct1 st1 0)` (`st1 ≠ 0`), then `D = (1/2) • tiltedP cs sn ct1 st1 0`,
`p0 = p1 = 1/2`, `w ∈ Ran(tiltedP cs sn ct1 st1 0)`, and `⟨v, w⟩ = 0`! -/
theorem weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP
    (cs sn ct1 st1 : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (v w : Fin 4 → ℂ)
    (hv_norm : ∑ i : Fin 4, star (v i) * v i = 1)
    (hw_norm : ∑ i : Fin 4, star (w i) * w i = 1)
    (hv_ran : (tiltedP cs sn ct1 st1 0).mulVec v = v)
    (hD_L : InStrictB2L (weightedSignedC4H cs sn)
      ((p0 : ℂ) • ketBra v v + (p1 : ℂ) • ketBra w w)) :
    (p0 : ℂ) • ketBra v v + (p1 : ℂ) • ketBra w w =
      ((1 / 2 : ℝ) : ℂ) • tiltedP cs sn ct1 st1 0 ∧
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧
    (tiltedP cs sn ct1 st1 0).mulVec w = w ∧
    (∑ i : Fin 4, star (v i) * w i = 0) := by
  let H := weightedSignedC4H cs sn
  let D : CMatrix (Fin 4) (Fin 4) := (p0 : ℂ) • ketBra v v + (p1 : ℂ) • ketBra w w
  rcases hD_L with ⟨dC, γC, hD_eq⟩
  change D = Matrix.diagonal dC + γC • H at hD_eq
  -- Since `D` is Hermitian, `dC i` and `γC` are real!
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simp only [D, ketBra, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hd_real : ∀ i : Fin 4, star (dC i) = dC i := fun i => by
    have h := congrFun (congrFun hD_herm.eq i) i
    rw [hD_eq] at h
    simpa [H, weightedSignedC4H_diag_zero, Matrix.conjTranspose_apply] using h
  have hγ_real : star γC = γC := by
    have h := congrFun (congrFun hD_herm.eq 2) 0
    rw [hD_eq] at h
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      show (0 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, zero_add,
      smul_eq_mul, star_mul', H, weightedSignedC4H, Complex.star_def, Complex.conj_ofReal] at h
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    exact mul_right_cancel₀ hcsC h
  let d : Fin 4 → ℝ := fun i => (dC i).re
  let c : ℝ := γC.re
  have hdC : ∀ i, (d i : ℂ) = dC i := fun i =>
    Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hd_real i)
  have hγC : (c : ℂ) = γC :=
    Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hγ_real)
  -- Express `D i i` directly as `p0 * ‖v i‖^2 + p1 * ‖w i‖^2 ≥ 0`!
  have hd_eq : ∀ i : Fin 4, d i = p0 * ‖v i‖ ^ 2 + p1 * ‖w i‖ ^ 2 := fun i => by
    have h := congrFun (congrFun hD_eq i) i
    have hDii : D i i = ((p0 * ‖v i‖ ^ 2 + p1 * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [D, ketBra, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul]
      have hN : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hN, hN]; push_cast; ring
    rw [hDii] at h
    simp only [H, weightedSignedC4H_diag_zero, Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, mul_zero, add_zero, ← hdC i] at h
    exact_mod_cast h.symm
  have hd_nn : ∀ i, 0 ≤ d i := fun i => by rw [hd_eq i]; positivity
  have hd_sum : d 0 + d 1 + d 2 + d 3 = 1 := by
    have hN : ∀ x : Fin 4 → ℂ, (∑ i : Fin 4, star (x i) * x i = 1) →
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 + ‖x 3‖ ^ 2 = 1 := fun x hx => by
      have h := congrArg Complex.re hx
      simp only [Fin.sum_univ_four, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hr, hr, hr, hr] at h; exact h
    have hv1 := hN v hv_norm
    have hw1 := hN w hw_norm
    rw [hd_eq 0, hd_eq 1, hd_eq 2, hd_eq 3]
    nlinarith
  -- Step 1: Show `c ≠ 0` (since `v ∈ Ran(Pp_1)` with `st1 ≠ 0` has ≥ 3 nonzero entries, so `D` cannot be diagonal of rank ≤ 2!).
  obtain ⟨ca1, sa1, hca1, hca1_sub, hca1_mul⟩ := exists_half_angle_real ct1 st1 hct1
  have hca1_ne : ca1 ≠ 0 := fun h0 => hst1_ne (by rw [← hca1_mul, h0]; ring)
  have hsa1_ne : sa1 ≠ 0 := fun h0 => hst1_ne (by rw [← hca1_mul, h0]; ring)
  -- Express `v` in `Q_1` coordinates: `v = (ca1 x0, ca1 x1, sa1 (cs x0 - sn x1), sa1 (sn x0 + cs x1))`!
  have hv_coords :
      v 2 = ((sa1 / ca1 : ℝ) : ℂ) * ((cs : ℂ) * v 0 - (sn : ℂ) * v 1) ∧
      v 3 = ((sa1 / ca1 : ℝ) : ℂ) * ((sn : ℂ) * v 0 + (cs : ℂ) * v 1) := by
    have hGt_v : (tiltedGt cs sn ct1 st1).mulVec v = v := by
      have h0 : ((1 / 2 : ℝ) : ℂ) • (v + (tiltedGt cs sn ct1 st1).mulVec v) = v := by
        simpa [tiltedP_zero, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] using hv_ran
      ext i
      have hi := congrFun h0 i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
      push_cast at hi
      linear_combination 2 * hi
    have h0 := congrFun hGt_v 0
    have h1 := congrFun hGt_v 1
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h0 h1
    -- From `(ct1 - 1) v0 + st1 (cs v2 + sn v3) = 0` and `(ct1 - 1) v1 + st1 (-sn v2 + cs v3) = 0`:
    -- Note `1 - ct1 = 2 sa1^2` and `st1 = 2 ca1 sa1`, so `cs v2 + sn v3 = (sa1/ca1) v0` and `-sn v2 + cs v3 = (sa1/ca1) v1`!
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have h1m : (1 - (ct1 : ℂ)) = 2 * (sa1 : ℂ) ^ 2 := by
      have : 1 - ct1 = 2 * sa1 ^ 2 := by linarith
      exact_mod_cast this
    have hstC : (st1 : ℂ) = 2 * (ca1 : ℂ) * (sa1 : ℂ) := by exact_mod_cast hca1_mul.symm
    have hcaC : (ca1 : ℂ) ≠ 0 := by exact_mod_cast hca1_ne
    have hsaC : (sa1 : ℂ) ≠ 0 := by exact_mod_cast hsa1_ne
    have heq0 : (cs : ℂ) * v 2 + (sn : ℂ) * v 3 = ((sa1 / ca1 : ℝ) : ℂ) * v 0 := by
      have hA : 2 * (ca1 : ℂ) * (sa1 : ℂ) * ((cs : ℂ) * v 2 + (sn : ℂ) * v 3 - ((sa1 / ca1 : ℝ) : ℂ) * v 0) = 0 := by
        have hdiv : (ca1 : ℂ) * ((sa1 / ca1 : ℝ) : ℂ) = (sa1 : ℂ) := by
          push_cast; exact mul_div_cancel₀ _ hcaC
        linear_combination h0 + v 0 * h1m - ((cs : ℂ) * v 2 + (sn : ℂ) * v 3) * hstC - 2 * (sa1 : ℂ) * v 0 * hdiv
      have h2ne : (2 : ℂ) * (ca1 : ℂ) * (sa1 : ℂ) ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left h2ne)
    have heq1 : -(sn : ℂ) * v 2 + (cs : ℂ) * v 3 = ((sa1 / ca1 : ℝ) : ℂ) * v 1 := by
      have hA : 2 * (ca1 : ℂ) * (sa1 : ℂ) * (-(sn : ℂ) * v 2 + (cs : ℂ) * v 3 - ((sa1 / ca1 : ℝ) : ℂ) * v 1) = 0 := by
        have hdiv : (ca1 : ℂ) * ((sa1 / ca1 : ℝ) : ℂ) = (sa1 : ℂ) := by
          push_cast; exact mul_div_cancel₀ _ hcaC
        linear_combination h1 + v 1 * h1m - (-(sn : ℂ) * v 2 + (cs : ℂ) * v 3) * hstC - 2 * (sa1 : ℂ) * v 1 * hdiv
      have h2ne : (2 : ℂ) * (ca1 : ℂ) * (sa1 : ℂ) ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left h2ne)
    constructor
    · linear_combination (cs : ℂ) * heq0 - (sn : ℂ) * heq1 - v 2 * hcsC
    · linear_combination (sn : ℂ) * heq0 + (cs : ℂ) * heq1 - v 3 * hcsC
  -- Every nonzero `v ∈ Ran(Pp_1)` has at least 3 nonzero entries, so at least 3 of `d 0, d 1, d 2, d 3` are `> 0`!
  have hv_ge3_pos : (0 < d 0 ∧ 0 < d 1 ∧ 0 < d 2) ∨ (0 < d 0 ∧ 0 < d 1 ∧ 0 < d 3) ∨
      (0 < d 0 ∧ 0 < d 2 ∧ 0 < d 3) ∨ (0 < d 1 ∧ 0 < d 2 ∧ 0 < d 3) := by
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push_neg at h0
      have hv2 : v 2 = 0 := by rw [hv_coords.1, h0.1, h0.2]; ring
      have hv3 : v 3 = 0 := by rw [hv_coords.2, h0.1, h0.2]; ring
      simp [Fin.sum_univ_four, h0.1, h0.2, hv2, hv3] at hv_norm
    have hdi_pos : ∀ i, v i ≠ 0 → 0 < d i := fun i hvi => by
      rw [hd_eq i]
      have h1 : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvi)
      nlinarith [mul_pos hp0 h1, mul_nonneg hp1.le (sq_nonneg ‖w i‖)]
    have hr_ne : ((sa1 / ca1 : ℝ) : ℂ) ≠ 0 := by
      have : sa1 / ca1 ≠ 0 := div_ne_zero hsa1_ne hca1_ne
      exact_mod_cast this
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := hv_nz.resolve_left (not_not.mpr hv0)
      have hv2 : v 2 ≠ 0 := by
        rw [hv_coords.1, hv0, mul_zero, zero_sub, mul_neg]
        exact neg_ne_zero.mpr (mul_ne_zero hr_ne (mul_ne_zero hsnC hv1))
      have hv3 : v 3 ≠ 0 := by
        rw [hv_coords.2, hv0, mul_zero, zero_add]
        exact mul_ne_zero hr_ne (mul_ne_zero hcsC hv1)
      exact Or.inr (Or.inr (Or.inr ⟨hdi_pos 1 hv1, hdi_pos 2 hv2, hdi_pos 3 hv3⟩))
    · by_cases hv1 : v 1 = 0
      · have hv2 : v 2 ≠ 0 := by
          rw [hv_coords.1, hv1, mul_zero, sub_zero]
          exact mul_ne_zero hr_ne (mul_ne_zero hcsC hv0)
        have hv3 : v 3 ≠ 0 := by
          rw [hv_coords.2, hv1, mul_zero, add_zero]
          exact mul_ne_zero hr_ne (mul_ne_zero hsnC hv0)
        exact Or.inr (Or.inr (Or.inl ⟨hdi_pos 0 hv0, hdi_pos 2 hv2, hdi_pos 3 hv3⟩))
      · by_cases hv2 : v 2 = 0
        · have hv3 : v 3 ≠ 0 := by
            intro hv30
            have h02 : (cs : ℂ) * v 0 - (sn : ℂ) * v 1 = 0 :=
              (mul_eq_zero.mp (hv_coords.1.symm.trans hv2)).resolve_left hr_ne
            have h03 : (sn : ℂ) * v 0 + (cs : ℂ) * v 1 = 0 :=
              (mul_eq_zero.mp (hv_coords.2.symm.trans hv30)).resolve_left hr_ne
            have hcsC2 : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
            have : v 0 = 0 := by linear_combination (cs : ℂ) * h02 + (sn : ℂ) * h03 - v 0 * hcsC2
            exact hv0 this
          exact Or.inr (Or.inl ⟨hdi_pos 0 hv0, hdi_pos 1 hv1, hdi_pos 3 hv3⟩)
        · exact Or.inl ⟨hdi_pos 0 hv0, hdi_pos 1 hv1, hdi_pos 2 hv2⟩
  -- Key rank-≤ 2 annihilation lemma: `D` annihilates every vector orthogonal to BOTH `v` and `w`!
  -- In particular, for ANY 3-element subset `{i, j, k} ⊆ Fin 4`, the 3×3 principal minor of `D` vanishes!
  -- Even simpler: construct a nonzero `x ∈ ℂ⁴` with `x ⊥ v` and `x ⊥ w` supported on any 3 indices `{i, j, k}`!
  have hMinor3_zero : ∀ (i j k : Fin 4), i ≠ j → j ≠ k → i ≠ k →
      ∃ x : Fin 4 → ℂ, (x i ≠ 0 ∨ x j ≠ 0 ∨ x k ≠ 0) ∧
        (∀ l, l ≠ i → l ≠ j → l ≠ k → x l = 0) ∧ D.mulVec x = 0 := by
    intro i j k hij hjk hik
    -- Solve two homogeneous linear equations in 3 unknowns `(xi, xj, xk)`:
    --   `star(v i) xi + star(v j) xj + star(v k) xk = 0`
    --   `star(w i) xi + star(w j) xj + star(w k) xk = 0`
    -- Explicit cross product `(a2 b3 - a3 b2, a3 b1 - a1 b3, a1 b2 - a2 b1)` (or fallback if collinear)!
    let a1 := star (v i); let a2 := star (v j); let a3 := star (v k)
    let b1 := star (w i); let b2 := star (w j); let b3 := star (w k)
    have hExist3 : ∃ c1 c2 c3 : ℂ, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
        a1 * c1 + a2 * c2 + a3 * c3 = 0 ∧ b1 * c1 + b2 * c2 + b3 * c3 = 0 := by
      let u1 := a2 * b3 - a3 * b2
      let u2 := a3 * b1 - a1 * b3
      let u3 := a1 * b2 - a2 * b1
      by_cases hu : u1 ≠ 0 ∨ u2 ≠ 0 ∨ u3 ≠ 0
      · exact ⟨u1, u2, u3, hu, by simp only [u1, u2, u3]; ring, by simp only [u1, u2, u3]; ring⟩
      · push_neg at hu
        -- All 2×2 minors vanish: rows `(a1, a2, a3)` and `(b1, b2, b3)` are linearly dependent!
        by_cases ha1 : a1 ≠ 0
        · refine ⟨-a2, a1, 0, Or.inr (Or.inl ha1), by ring, ?_⟩
          have h12 : a1 * b2 = a2 * b1 := sub_eq_zero.mp hu.2.2
          have : a1 * (b1 * (-a2) + b2 * a1 + b3 * 0) = 0 := by linear_combination a1 * h12
          exact (mul_eq_zero.mp this).resolve_left ha1
        · by_cases hb1 : b1 ≠ 0
          · refine ⟨-b2, b1, 0, Or.inr (Or.inl hb1), ?_, by ring⟩
            have h12 : a1 * b2 = a2 * b1 := sub_eq_zero.mp hu.2.2
            have ha10 : a1 = 0 := not_not.mp ha1
            have ha20 : a2 = 0 := (mul_eq_zero.mp (by rw [ha10, zero_mul] at h12; exact h12.symm)).resolve_right hb1
            simp [ha10, ha20]
          · exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [not_not.mp ha1], by simp [not_not.mp hb1]⟩
    obtain ⟨c1, c2, c3, hc_nz, hcv, hcw⟩ := hExist3
    let x : Fin 4 → ℂ := fun l => if l = i then c1 else if l = j then c2 else if l = k then c3 else 0
    have hxi : x i = c1 := by simp [x]
    have hxj : x j = c2 := by simp [x, hij.symm]
    have hxk : x k = c3 := by simp [x, hik.symm, hjk.symm]
    have hxl : ∀ l, l ≠ i → l ≠ j → l ≠ k → x l = 0 := fun l h1 h2 h3 => by simp [x, h1, h2, h3]
    have hdot_v : ∑ l : Fin 4, star (v l) * x l = 0 := by
      have hS : (Finset.univ : Finset (Fin 4)).sum (fun l => star (v l) * x l) =
          star (v i) * x i + star (v j) * x j + star (v k) * x k := by
        have hsub : ∀ l ∈ (Finset.univ : Finset (Fin 4)), l ∉ ({i, j, k} : Finset (Fin 4)) →
            star (v l) * x l = 0 := fun l _ hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          rw [hxl l hl.1 hl.2.1 hl.2.2, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) hsub]
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton, add_assoc]
      rw [hS, hxi, hxj, hxk]; exact hcv
    have hdot_w : ∑ l : Fin 4, star (w l) * x l = 0 := by
      have hS : (Finset.univ : Finset (Fin 4)).sum (fun l => star (w l) * x l) =
          star (w i) * x i + star (w j) * x j + star (w k) * x k := by
        have hsub : ∀ l ∈ (Finset.univ : Finset (Fin 4)), l ∉ ({i, j, k} : Finset (Fin 4)) →
            star (w l) * x l = 0 := fun l _ hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          rw [hxl l hl.1 hl.2.1 hl.2.2, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) hsub]
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
          Finset.sum_singleton, add_assoc]
      rw [hS, hxi, hxj, hxk]; exact hcw
    refine ⟨x, by simpa [hxi, hxj, hxk] using hc_nz, hxl, ?_⟩
    ext m
    simp only [D, ketBra, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : ∑ l : Fin 4, ((p0 : ℂ) * (v m * star (v l)) + (p1 : ℂ) * (w m * star (w l))) * x l =
        (p0 : ℂ) * v m * (∑ l : Fin 4, star (v l) * x l) +
        (p1 : ℂ) * w m * (∑ l : Fin 4, star (w l) * x l) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hdot_v, hdot_w]; ring
  -- Step 2: `c ≠ 0` (if `c = 0`, `D = diag(d)` has ≥ 3 positive diagonal entries, contradicting `hMinor3_zero`!).
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hDiagD : D = Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [hD_eq, ← hγC, hc0, Complex.ofReal_zero, zero_smul, add_zero]
      congr 1; ext i; exact (hdC i).symm
    have hKill3 : ∀ (i j k : Fin 4), i ≠ j → j ≠ k → i ≠ k → 0 < d i → 0 < d j → 0 < d k → False := by
      intro i j k hij hjk hik hdi hdj hdk
      obtain ⟨x, hx_nz, _, hDx⟩ := hMinor3_zero i j k hij hjk hik
      rw [hDiagD] at hDx
      have h0 : ∀ l, (d l : ℂ) * x l = 0 := fun l => by
        simpa [Matrix.mulVec_diagonal] using congrFun hDx l
      rcases hx_nz with hxi | hxj | hxk
      · exact hxi ((mul_eq_zero.mp (h0 i)).resolve_left (by exact_mod_cast hdi.ne'))
      · exact hxj ((mul_eq_zero.mp (h0 j)).resolve_left (by exact_mod_cast hdj.ne'))
      · exact hxk ((mul_eq_zero.mp (h0 k)).resolve_left (by exact_mod_cast hdk.ne'))
    rcases hv_ge3_pos with ⟨h0, h1, h2⟩ | ⟨h0, h1, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hKill3 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2
    · exact hKill3 0 1 3 (by decide) (by decide) (by decide) h0 h1 h3
    · exact hKill3 0 2 3 (by decide) (by decide) (by decide) h0 h2 h3
    · exact hKill3 1 2 3 (by decide) (by decide) (by decide) h1 h2 h3
  -- Step 3: Since `c ≠ 0` and `D ≥ 0` (PSD), ALL four `d i > 0`!
  have hd_pos : ∀ i : Fin 4, 0 < d i := by
    intro i
    by_contra hle
    have hdi0 : d i = 0 := le_antisymm (not_lt.mp hle) (hd_nn i)
    -- `d i = p0 ‖v i‖^2 + p1 ‖w i‖^2 = 0` ⇒ `v i = 0` and `w i = 0` ⇒ row `i` of `D` is 0 ⇒ `c * H i j = 0`!
    rw [hd_eq i] at hdi0
    have hvi0 : v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v i‖, sq_nonneg ‖w i‖]))
    have hwi0 : w i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v i‖, sq_nonneg ‖w i‖]))
    have hRow0 : ∀ j : Fin 4, i ≠ j → (c : ℂ) * H i j = 0 := fun j hij => by
      have h := congrFun (congrFun hD_eq i) j
      simp only [D, ketBra, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, hvi0, hwi0, zero_mul, mul_zero, add_zero, zero_add,
        Matrix.diagonal_apply, if_neg hij, ← hγC] at h
      exact h.symm
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc_ne
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    fin_cases i
    · have h0 := hRow0 2 (by decide); simp only [H, weightedSignedC4H] at h0
      exact hcsC ((mul_eq_zero.mp h0).resolve_left hcC)
    · have h0 := hRow0 3 (by decide); simp only [H, weightedSignedC4H] at h0
      exact hcsC ((mul_eq_zero.mp h0).resolve_left hcC)
    · have h0 := hRow0 0 (by decide); simp only [H, weightedSignedC4H] at h0
      exact hcsC ((mul_eq_zero.mp h0).resolve_left hcC)
    · have h0 := hRow0 1 (by decide); simp only [H, weightedSignedC4H] at h0
      exact hcsC ((mul_eq_zero.mp h0).resolve_left hcC)
  -- Step 4: Schur-complement identities via `hMinor3_zero` on `{0, 1, 2}` and `{0, 1, 3}`!
  have hD_eval : ∀ (x : Fin 4 → ℂ), D.mulVec x = 0 →
      (d 0 : ℂ) * x 0 + (c : ℂ) * ((cs : ℂ) * x 2 + (sn : ℂ) * x 3) = 0 ∧
      (d 1 : ℂ) * x 1 + (c : ℂ) * (-(sn : ℂ) * x 2 + (cs : ℂ) * x 3) = 0 ∧
      (c : ℂ) * ((cs : ℂ) * x 0 - (sn : ℂ) * x 1) + (d 2 : ℂ) * x 2 = 0 ∧
      (c : ℂ) * ((sn : ℂ) * x 0 + (cs : ℂ) * x 1) + (d 3 : ℂ) * x 3 = 0 := by
    intro x hDx
    have hR : ∀ i, (D.mulVec x) i = 0 := fun i => congrFun hDx i
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hR 0; rw [hD_eq, ← hγC] at h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H, weightedSignedC4H, ← hdC] at h
      linear_combination h
    · have h := hR 1; rw [hD_eq, ← hγC] at h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H, weightedSignedC4H, ← hdC] at h
      linear_combination h
    · have h := hR 2; rw [hD_eq, ← hγC] at h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H, weightedSignedC4H, ← hdC] at h
      linear_combination h
    · have h := hR 3; rw [hD_eq, ← hγC] at h
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H, weightedSignedC4H, ← hdC] at h
      linear_combination h
  have hd01_and_d2 : d 0 = d 1 ∧ d 0 * d 2 = c ^ 2 := by
    obtain ⟨x, hx_nz, hx_supp, hDx⟩ := hMinor3_zero 0 1 2 (by decide) (by decide) (by decide)
    have hx3 : x 3 = 0 := hx_supp 3 (by decide) (by decide) (by decide)
    obtain ⟨r0, r1, r2, r3⟩ := hD_eval x hDx
    rw [hx3] at r0 r1 r3
    have hx2_ne : x 2 ≠ 0 := by
      intro hx20
      rw [hx20] at r0 r1
      have hd0C : (d 0 : ℂ) ≠ 0 := by exact_mod_cast (hd_pos 0).ne'
      have hd1C : (d 1 : ℂ) ≠ 0 := by exact_mod_cast (hd_pos 1).ne'
      have hx00 : x 0 = 0 := (mul_eq_zero.mp (by linear_combination r0 : (d 0 : ℂ) * x 0 = 0)).resolve_left hd0C
      have hx10 : x 1 = 0 := (mul_eq_zero.mp (by linear_combination r1 : (d 1 : ℂ) * x 1 = 0)).resolve_left hd1C
      rcases hx_nz with h | h | h
      · exact h hx00
      · exact h hx10
      · exact h hx20
    have hEq01 : ((c ^ 2 * cs * sn * (d 0 - d 1) : ℝ) : ℂ) * x 2 = 0 := by
      push_cast
      linear_combination (d 0 : ℂ) * (d 1 : ℂ) * r3 -
        (c : ℂ) * (sn : ℂ) * (d 1 : ℂ) * r0 - (c : ℂ) * (cs : ℂ) * (d 0 : ℂ) * r1
    have hR01 : c ^ 2 * cs * sn * (d 0 - d 1) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hEq01).resolve_right hx2_ne
    have hd01 : d 0 = d 1 := by
      have hfac : c ^ 2 * cs * sn ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc_ne) hcs_ne) hsn_ne
      linarith [(mul_eq_zero.mp hR01).resolve_left hfac]
    have hcsC2 : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hEq02 : ((d 0 * d 2 - c ^ 2 : ℝ) : ℂ) * x 2 = 0 := by
      push_cast
      rw [← hd01] at r1
      linear_combination (d 0 : ℂ) * r2 - (c : ℂ) * (cs : ℂ) * r0 + (c : ℂ) * (sn : ℂ) * r1 +
        (c : ℂ) ^ 2 * x 2 * hcsC2
    have hR02 : d 0 * d 2 - c ^ 2 = 0 := by
      exact_mod_cast (mul_eq_zero.mp hEq02).resolve_right hx2_ne
    exact ⟨hd01, by linarith⟩
  have hd3_eq : d 0 * d 3 = c ^ 2 := by
    obtain ⟨x, hx_nz, hx_supp, hDx⟩ := hMinor3_zero 0 1 3 (by decide) (by decide) (by decide)
    have hx2 : x 2 = 0 := hx_supp 2 (by decide) (by decide) (by decide)
    obtain ⟨r0, r1, r2, r3⟩ := hD_eval x hDx
    rw [hx2] at r0 r1 r2
    have hx3_ne : x 3 ≠ 0 := by
      intro hx30
      rw [hx30] at r0 r1
      have hd0C : (d 0 : ℂ) ≠ 0 := by exact_mod_cast (hd_pos 0).ne'
      have hd1C : (d 1 : ℂ) ≠ 0 := by exact_mod_cast (hd_pos 1).ne'
      have hx00 : x 0 = 0 := (mul_eq_zero.mp (by linear_combination r0 : (d 0 : ℂ) * x 0 = 0)).resolve_left hd0C
      have hx10 : x 1 = 0 := (mul_eq_zero.mp (by linear_combination r1 : (d 1 : ℂ) * x 1 = 0)).resolve_left hd1C
      rcases hx_nz with h | h | h
      · exact h hx00
      · exact h hx10
      · exact h hx30
    have hcsC2 : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hEq03 : ((d 0 * d 3 - c ^ 2 : ℝ) : ℂ) * x 3 = 0 := by
      push_cast
      rw [← hd01_and_d2.1] at r1
      linear_combination (d 0 : ℂ) * r3 - (c : ℂ) * (sn : ℂ) * r0 - (c : ℂ) * (cs : ℂ) * r1 +
        (c : ℂ) ^ 2 * x 3 * hcsC2
    have hR03 : d 0 * d 3 - c ^ 2 = 0 := by
      exact_mod_cast (mul_eq_zero.mp hEq03).resolve_right hx3_ne
    linarith
  have hd23 : d 2 = d 3 := mul_left_cancel₀ (hd_pos 0).ne' (hd01_and_d2.2.trans hd3_eq.symm)
  -- Step 5: Write `ct' := 2 * (d 0 - d 2)`, `st' := 4 * c`! Then `ct'^2 + st'^2 = 1` and `D = (1/2) tiltedP ct' st' 0`!
  let ct' : ℝ := 2 * (d 0 - d 2)
  let st' : ℝ := 4 * c
  have hd02_sum : d 0 + d 2 = 1 / 2 := by linarith only [hd_sum, hd01_and_d2.1, hd23]
  have hct'_sq : ct' ^ 2 + st' ^ 2 = 1 := by
    have h1 : ct' ^ 2 + st' ^ 2 = 4 * (d 0 + d 2) ^ 2 - 16 * (d 0 * d 2 - c ^ 2) := by
      simp only [ct', st']; ring
    rw [h1, hd02_sum, hd01_and_d2.2]; ring
  have hD_tilted : D = ((1 / 2 : ℝ) : ℂ) • tiltedP cs sn ct' st' 0 := by
    have hd0_val : dC 0 = (1 + (ct' : ℂ)) / 4 := by
      rw [← hdC 0]; exact_mod_cast (by linarith only [hd02_sum] : d 0 = (1 + ct') / 4)
    have hd1_val : dC 1 = (1 + (ct' : ℂ)) / 4 := by
      rw [← hdC 1, ← hd01_and_d2.1]; exact_mod_cast (by linarith only [hd02_sum] : d 0 = (1 + ct') / 4)
    have hd2_val : dC 2 = (1 - (ct' : ℂ)) / 4 := by
      rw [← hdC 2]; exact_mod_cast (by linarith only [hd02_sum] : d 2 = (1 - ct') / 4)
    have hd3_val : dC 3 = (1 - (ct' : ℂ)) / 4 := by
      rw [← hdC 3, ← hd23]; exact_mod_cast (by linarith only [hd02_sum] : d 2 = (1 - ct') / 4)
    have hdiag_eq : Matrix.diagonal dC =
        ((1 / 4 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) +
        (((ct' / 4 : ℝ) : ℂ)) • weightedSignedC4Zbip := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weightedSignedC4Zbip, hd0_val, hd1_val, hd2_val, hd3_val] <;> ring
    have hst'_eq : (c : ℂ) = ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * (st' : ℂ)) := by
      simp only [st']; push_cast; ring
    rw [hD_eq, ← hγC, hdiag_eq, tiltedP_zero, tiltedGt, hst'_eq]
    ext i j
    simp only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  -- Step 6: Since `D = (1/2) Pp' = p0 |v><v| + p1 |w><w|`, `(1 - Pp') D (1 - Pp') = 0` ⇒ `Pp' v = v`!
  -- And `v ∈ Ran(Pp_1) ∩ Ran(Pp')` with `‖v‖ = 1` FORCES `(ct', st') = (ct1, st1)`!
  have hPm'_v : (tiltedP cs sn ct' st' 1).mulVec v = 0 := by
    have hOrth := tiltedP_orth cs sn ct' st' hcs hct'_sq 1 0 (by decide)
    have hHerm1 := tiltedP_herm cs sn ct' st' 1
    have hZero : tiltedP cs sn ct' st' 1 * D * tiltedP cs sn ct' st' 1 = 0 := by
      rw [hD_tilted, Matrix.mul_smul, Matrix.smul_mul, hOrth, Matrix.zero_mul, smul_zero]
    -- Trace of `Pm' D Pm' = p0 ‖Pm' v‖^2 + p1 ‖Pm' w‖^2 = 0`!
    have hTr0 : Matrix.trace (tiltedP cs sn ct' st' 1 * D * tiltedP cs sn ct' st' 1) = 0 := by
      rw [hZero, Matrix.trace_zero]
    have hMulKB : ∀ (x : Fin 4 → ℂ),
        tiltedP cs sn ct' st' 1 * ketBra x x * tiltedP cs sn ct' st' 1 =
          ketBra ((tiltedP cs sn ct' st' 1).mulVec x) ((tiltedP cs sn ct' st' 1).mulVec x) := by
      intro x; ext a b
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      have hQ : star (tiltedP cs sn ct' st' 1 b l) = tiltedP cs sn ct' st' 1 l b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm1.eq l) b
      rw [hQ]; ring
    have hTrKB : ∀ (y : Fin 4 → ℂ),
        (Matrix.trace (ketBra y y)).re = ∑ i : Fin 4, ‖y i‖ ^ 2 := fun y => by
      simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hRe := congrArg Complex.re hTr0
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hTrKB, Complex.zero_re] at hRe
    have hVsum : ∑ i : Fin 4, ‖(tiltedP cs sn ct' st' 1).mulVec v i‖ ^ 2 = 0 := by
      have hnn1 : 0 ≤ ∑ i : Fin 4, ‖(tiltedP cs sn ct' st' 1).mulVec v i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin 4, ‖(tiltedP cs sn ct' st' 1).mulVec w i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    ext i
    have hi0 : ‖(tiltedP cs sn ct' st' 1).mulVec v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hVsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have hPp'_v : (tiltedP cs sn ct' st' 0).mulVec v = v := by
    have hS := tiltedP_sum cs sn ct' st'
    have h1 : (tiltedP cs sn ct' st' 0 + tiltedP cs sn ct' st' 1).mulVec v = v := by
      rw [hS, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, hPm'_v, add_zero] at h1
    exact h1
  -- Both `Gt_1 v = v` and `Gt' v = v` ⇒ `(Gt_1 + Gt') v = 2 v` AND `(Gt_1 - Gt') v = 0`!
  -- Note `(Gt_1 - Gt')^2 = (2 - 2 (ct1 ct' + st1 st')) • I`! Since `v ≠ 0`, `ct1 ct' + st1 st' = 1` ⇒ `(ct', st') = (ct1, st1)`!!
  have hSameTilt : ct' = ct1 ∧ st' = st1 := by
    have hGt1_v : (tiltedGt cs sn ct1 st1).mulVec v = v := by
      have h0 : ((1 / 2 : ℝ) : ℂ) • (v + (tiltedGt cs sn ct1 st1).mulVec v) = v := by
        simpa [tiltedP_zero, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] using hv_ran
      ext i; have hi := congrFun h0 i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
      push_cast at hi; linear_combination 2 * hi
    have hGt'_v : (tiltedGt cs sn ct' st').mulVec v = v := by
      have h0 : ((1 / 2 : ℝ) : ℂ) • (v + (tiltedGt cs sn ct' st').mulVec v) = v := by
        simpa [tiltedP_zero, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] using hPp'_v
      ext i; have hi := congrFun h0 i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
      push_cast at hi; linear_combination 2 * hi
    have hDiff_v : (tiltedGt cs sn (ct1 - ct') (st1 - st')).mulVec v = 0 := by
      have hEq : tiltedGt cs sn (ct1 - ct') (st1 - st') =
          tiltedGt cs sn ct1 st1 - tiltedGt cs sn ct' st' := by
        ext i j; simp [tiltedGt]; ring
      rw [hEq, Matrix.sub_mulVec, hGt1_v, hGt'_v, sub_self]
    have hDiff_sq : tiltedGt cs sn (ct1 - ct') (st1 - st') * tiltedGt cs sn (ct1 - ct') (st1 - st') =
        (((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
      have hAnti := weightedSignedC4Zbip_anticomm_H cs sn
      have hH2 := weightedSignedC4H_sq cs sn hcs
      have hZ2 := weightedSignedC4Zbip_sq
      calc tiltedGt cs sn (ct1 - ct') (st1 - st') * tiltedGt cs sn (ct1 - ct') (st1 - st')
          = (((ct1 - ct') ^ 2 : ℝ) : ℂ) • (weightedSignedC4Zbip * weightedSignedC4Zbip) +
            (((st1 - st') ^ 2 : ℝ) : ℂ) • (weightedSignedC4H cs sn * weightedSignedC4H cs sn) +
            (((ct1 - ct') * (st1 - st') : ℝ) : ℂ) •
              (weightedSignedC4Zbip * weightedSignedC4H cs sn +
               weightedSignedC4H cs sn * weightedSignedC4Zbip) := by
            simp only [tiltedGt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_add]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        _ = (((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
            rw [hZ2, hH2, hAnti, smul_zero, add_zero, ← add_smul]; push_cast; rfl
    have hScal_v : (((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) • v = 0 := by
      calc (((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) • v
          = ((((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4))).mulVec v := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (tiltedGt cs sn (ct1 - ct') (st1 - st') * tiltedGt cs sn (ct1 - ct') (st1 - st')).mulVec v := by
            rw [hDiff_sq]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hDiff_v, Matrix.mulVec_zero]
    have hv_ne : v ≠ 0 := by intro hv0; simp [hv0] at hv_norm
    have hDist0 : (ct1 - ct') ^ 2 + (st1 - st') ^ 2 = 0 := by
      have h0 : (((ct1 - ct') ^ 2 + (st1 - st') ^ 2 : ℝ) : ℂ) = 0 :=
        (smul_eq_zero.mp hScal_v).resolve_right hv_ne
      exact_mod_cast h0
    have hsq1 : (ct1 - ct') ^ 2 = 0 := by
      linarith only [hDist0, sq_nonneg (ct1 - ct'), sq_nonneg (st1 - st')]
    have hsq2 : (st1 - st') ^ 2 = 0 := by
      linarith only [hDist0, sq_nonneg (ct1 - ct'), sq_nonneg (st1 - st')]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1) |>.symm,
           sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2) |>.symm⟩
  have hD_final : D = ((1 / 2 : ℝ) : ℂ) • tiltedP cs sn ct1 st1 0 := by
    rw [hD_tilted, hSameTilt.1, hSameTilt.2]
  -- Step 7: From `p0 |v⟩⟨v| + p1 |w⟩⟨w| = (1/2) Pp_1`, apply `two_rank1_equal_norm_eq_scalar_P_forces_half_and_orth`!
  have hPm1_w : (tiltedP cs sn ct1 st1 1).mulVec w = 0 := by
    have hOrth := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
    have hHerm1 := tiltedP_herm cs sn ct1 st1 1
    have hZero : tiltedP cs sn ct1 st1 1 * D * tiltedP cs sn ct1 st1 1 = 0 := by
      rw [hD_final, Matrix.mul_smul, Matrix.smul_mul, hOrth, Matrix.zero_mul, smul_zero]
    have hTr0 : Matrix.trace (tiltedP cs sn ct1 st1 1 * D * tiltedP cs sn ct1 st1 1) = 0 := by
      rw [hZero, Matrix.trace_zero]
    have hMulKB : ∀ (x : Fin 4 → ℂ),
        tiltedP cs sn ct1 st1 1 * ketBra x x * tiltedP cs sn ct1 st1 1 =
          ketBra ((tiltedP cs sn ct1 st1 1).mulVec x) ((tiltedP cs sn ct1 st1 1).mulVec x) := by
      intro x; ext a b
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
      have hQ : star (tiltedP cs sn ct1 st1 1 b l) = tiltedP cs sn ct1 st1 1 l b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm1.eq l) b
      rw [hQ]; ring
    have hTrKB : ∀ (y : Fin 4 → ℂ),
        (Matrix.trace (ketBra y y)).re = ∑ i : Fin 4, ‖y i‖ ^ 2 := fun y => by
      simp only [Matrix.trace, Matrix.diag, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hRe := congrArg Complex.re hTr0
    simp only [D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hTrKB, Complex.zero_re] at hRe
    have hWsum : ∑ i : Fin 4, ‖(tiltedP cs sn ct1 st1 1).mulVec w i‖ ^ 2 = 0 := by
      have hnn1 : 0 ≤ ∑ i : Fin 4, ‖(tiltedP cs sn ct1 st1 1).mulVec v i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin 4, ‖(tiltedP cs sn ct1 st1 1).mulVec w i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith only [hRe, hp0, hp1, hnn1, hnn2]
    ext i
    have hi0 : ‖(tiltedP cs sn ct1 st1 1).mulVec w i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hWsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have hw_ran : (tiltedP cs sn ct1 st1 0).mulVec w = w := by
    have h1 : (tiltedP cs sn ct1 st1 0 + tiltedP cs sn ct1 st1 1).mulVec w = w := by
      rw [tiltedP_sum, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, hPm1_w, add_zero] at h1
    exact h1
  have hTrP : Matrix.trace (tiltedP cs sn ct1 st1 0) = 2 := by
    simp [tiltedP_zero, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace,
      Matrix.diag, Fin.sum_univ_four]
    ring
  have hHalf := two_rank1_equal_norm_eq_scalar_P_forces_half_and_orth
    (tiltedP cs sn ct1 st1 0) (tiltedP_idem cs sn ct1 st1 hcs hct1 0) hTrP
    p0 p1 1 hp0 hp1 hpSum one_pos v w
    (by simpa [vecIP] using hv_norm)
    (by simpa [vecIP] using hw_norm)
    ((1 / 2 : ℝ) : ℂ) hD_final
  exact ⟨hD_final, hHalf.1, hHalf.2.1, hw_ran, hHalf.2.2⟩

/-- Pauli `Y_2` matrix `[[0, -i], [i, 0]]` on `Fin 2`. -/
def matY2 : CMatrix (Fin 2) (Fin 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | _, _ => 0

theorem matY2_herm : matY2.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  fin_cases i <;> fin_cases j <;> simp [matY2, Matrix.conjTranspose_apply]

theorem matY2_sq : matY2 * matY2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matY2, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2_zero_diag_skew_unitary_eq_smul_Y2 (M : CMatrix (Fin 2) (Fin 2))
    (hUnit : Mᴴ * M = 1) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (hSkew : M 0 1 + M 1 0 = 0) :
    ∃ μ : ℂ, star μ * μ = 1 ∧ M = μ • matY2 := by
  have h10 : M 1 0 = -M 0 1 := eq_neg_of_add_eq_zero_right hSkew
  let μ : ℂ := Complex.I * M 0 1
  have hNorm : star (M 0 1) * M 0 1 = 1 := by
    have h := congrFun (congrFun hUnit 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h11] at h
    exact h
  refine ⟨μ, ?_, ?_⟩
  · simp only [μ, star_mul', Complex.star_def, Complex.conj_I]
    calc (-Complex.I) * (starRingEnd ℂ) (M 0 1) * (Complex.I * M 0 1)
        = (-(Complex.I * Complex.I)) * (star (M 0 1) * M 0 1) := by
          simp only [Complex.star_def]; ring
      _ = 1 := by rw [Complex.I_mul_I, hNorm]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matY2, μ, h00, h11, h10]
    · calc M 0 1 = -(Complex.I * Complex.I) * M 0 1 := by rw [Complex.I_mul_I]; ring
        _ = -(Complex.I * M 0 1 * Complex.I) := by ring
    · calc -M 0 1 = Complex.I * Complex.I * M 0 1 := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * M 0 1 * Complex.I := by ring

/-- Block-diagonal `4 × 4` matrix `diag(A, B)` from two `2 × 2` matrices `A, B`. -/
def blockDiag2 (A B : CMatrix (Fin 2) (Fin 2)) : CMatrix (Fin 4) (Fin 4) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => A 0 0 | 0, 1 => A 0 1
    | 1, 0 => A 1 0 | 1, 1 => A 1 1
    | 2, 2 => B 0 0 | 2, 3 => B 0 1
    | 3, 2 => B 1 0 | 3, 3 => B 1 1
    | _, _ => 0

/-- Extract the upper-left `2 × 2` (`+`) block of a `4 × 4` matrix. -/
def topBlock2 (M : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => M 0 0 | 0, 1 => M 0 1
    | 1, 0 => M 1 0 | 1, 1 => M 1 1

/-- Extract the lower-right `2 × 2` (`-`) block of a `4 × 4` matrix. -/
def botBlock2 (M : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => M 2 2 | 0, 1 => M 2 3
    | 1, 0 => M 3 2 | 1, 1 => M 3 3

/-- Extract the upper-right `2 × 2` (`+, -`) block of a `4 × 4` matrix. -/
def trBlock2 (M : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => M 0 2 | 0, 1 => M 0 3
    | 1, 0 => M 1 2 | 1, 1 => M 1 3

theorem blockDiag2_mul (A1 B1 A2 B2 : CMatrix (Fin 2) (Fin 2)) :
    blockDiag2 A1 B1 * blockDiag2 A2 B2 = blockDiag2 (A1 * A2) (B1 * B2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem blockDiag2_conjTranspose (A B : CMatrix (Fin 2) (Fin 2)) :
    (blockDiag2 A B)ᴴ = blockDiag2 Aᴴ Bᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockDiag2, Matrix.conjTranspose_apply]

theorem blockDiag2_one : blockDiag2 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

/-- Any `4 × 4` matrix commuting with `weightedSignedC4Zbip` equals `blockDiag2 (topBlock2 M) (botBlock2 M)`. -/
theorem comm_Zbip_eq_blockDiag2 (M : CMatrix (Fin 4) (Fin 4))
    (hComm : M * weightedSignedC4Zbip = weightedSignedC4Zbip * M) :
    M = blockDiag2 (topBlock2 M) (botBlock2 M) := by
  have hZero : ∀ i j : Fin 4,
      ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1)) → M i j = 0 := by
    intro i j h
    have he := congrFun (congrFun hComm i) j
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp [weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four] at he;
         linear_combination -(1 / 2 : ℂ) * he)
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp [weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four] at he;
         linear_combination (1 / 2 : ℂ) * he)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, topBlock2, botBlock2] <;>
    exact hZero _ _ (by simp)

/-- Unitary `V` with `V * Gt_1 * Vᴴ = Gt_2` factors as `Q_2 * blockDiag2 A B * Q_1ᴴ` with `A, B ∈ U(2)`. -/
theorem unitary_intertwining_tiltedGt_factor (cs sn ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca2 : ca2 ^ 2 + sa2 ^ 2 = 1)
    (V : CMatrix (Fin 4) (Fin 4)) (hVl : Vᴴ * V = 1) (_hVr : V * Vᴴ = 1)
    (hConj : V * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * Vᴴ =
             tiltedGt cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2)) :
    ∃ A B : CMatrix (Fin 2) (Fin 2),
      Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧ Bᴴ * B = 1 ∧ B * Bᴴ = 1 ∧
      V = tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ := by
  let Q1 := tiltedQ cs sn ca1 sa1
  let Q2 := tiltedQ cs sn ca2 sa2
  have hQ1l := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
  have hQ2l := tiltedQ_transpose_mul_self cs sn ca2 sa2 hcs hca2
  have hQ2r := tiltedQ_mul_conjTranspose_self cs sn ca2 sa2 hcs hca2
  let M : CMatrix (Fin 4) (Fin 4) := Q2ᴴ * V * Q1
  have hMl : Mᴴ * M = 1 := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ Q2, ← Matrix.mul_assoc (Vᴴ * Q2) Q2ᴴ, Matrix.mul_assoc Vᴴ Q2 Q2ᴴ,
      hQ2r, Matrix.mul_one, ← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul, hQ1l]
  have hMr : M * Mᴴ = 1 := mul_eq_one_comm.mp hMl
  have hComm : M * weightedSignedC4Zbip = weightedSignedC4Zbip * M := by
    have h1 := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h2 := tiltedQ_conj_tiltedGt cs sn ca2 sa2 hcs hca2
    calc M * weightedSignedC4Zbip
        = Q2ᴴ * V * Q1 * (Q1ᴴ * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * Q1) := by rw [← h1]
      _ = Q2ᴴ * (V * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * Vᴴ) * V * Q1 := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul]
      _ = Q2ᴴ * tiltedGt cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) * V * Q1 := by rw [hConj]
      _ = (Q2ᴴ * tiltedGt cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) * Q2) * (Q2ᴴ * V * Q1) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul]
      _ = weightedSignedC4Zbip * M := by rw [h2]
  have hMB : M = blockDiag2 (topBlock2 M) (botBlock2 M) := comm_Zbip_eq_blockDiag2 M hComm
  let A := topBlock2 M
  let B := botBlock2 M
  have hUnit : blockDiag2 (Aᴴ * A) (Bᴴ * B) = 1 := by
    rw [← blockDiag2_mul, ← blockDiag2_conjTranspose, ← hMB]; exact hMl
  have hAl : Aᴴ * A = 1 := by
    ext i j; have h := congrFun (congrFun hUnit (Fin.castAdd 2 i)) (Fin.castAdd 2 j)
    fin_cases i <;> fin_cases j <;> simpa [blockDiag2] using h
  have hBl : Bᴴ * B = 1 := by
    ext i j; have h := congrFun (congrFun hUnit (Fin.natAdd 2 i)) (Fin.natAdd 2 j)
    fin_cases i <;> fin_cases j <;> simpa [blockDiag2] using h
  refine ⟨A, B, hAl, mul_eq_one_comm.mp hAl, hBl, mul_eq_one_comm.mp hBl, ?_⟩
  calc V = Q2 * (Q2ᴴ * V * Q1) * Q1ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul, hQ1r, Matrix.mul_one]
    _ = Q2 * blockDiag2 A B * Q1ᴴ := by rw [← hMB]

/-- **Helper: Quadratic vanishing on `tiltedQ` columns forces skew-symmetric zero-diagonal `2 × 2` matrix.**
Given `Q = tiltedQ cs sn ca sa` (`cs * sn ≠ 0`) and a `2 × 2` matrix `M`:
- If `ca ≠ 0` and `(Q * blockDiag2 M 0 * Qᴴ)_{k k} = 0` for `k = 0, 1`, then `M 0 0 = 0 ∧ M 1 1 = 0`.
- If `sa ≠ 0` and `(Q * blockDiag2 M 0 * Qᴴ)_{k k} = 0` for `k = 2` (with `M 0 0 = M 1 1 = 0`),
  then `M 0 1 + M 1 0 = 0`.
- If `sa ≠ 0` and `(Q * blockDiag2 0 M * Qᴴ)_{k k} = 0` for `k = 0, 1`, then `M 0 0 = 0 ∧ M 1 1 = 0`.
- If `ca ≠ 0` and `(Q * blockDiag2 0 M * Qᴴ)_{k k} = 0` for `k = 2` (with `M 0 0 = M 1 1 = 0`),
  then `M 0 1 + M 1 0 = 0`. -/
theorem tiltedQ_diag_vanish_top_bot (cs sn ca sa : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (M : CMatrix (Fin 2) (Fin 2)) :
    (ca ≠ 0 →
      (tiltedQ cs sn ca sa * blockDiag2 M 0 * (tiltedQ cs sn ca sa)ᴴ) 0 0 = 0 →
      (tiltedQ cs sn ca sa * blockDiag2 M 0 * (tiltedQ cs sn ca sa)ᴴ) 1 1 = 0 →
      M 0 0 = 0 ∧ M 1 1 = 0) ∧
    (sa ≠ 0 → M 0 0 = 0 → M 1 1 = 0 →
      (tiltedQ cs sn ca sa * blockDiag2 M 0 * (tiltedQ cs sn ca sa)ᴴ) 2 2 = 0 →
      M 0 1 + M 1 0 = 0) ∧
    (sa ≠ 0 →
      (tiltedQ cs sn ca sa * blockDiag2 0 M * (tiltedQ cs sn ca sa)ᴴ) 0 0 = 0 →
      (tiltedQ cs sn ca sa * blockDiag2 0 M * (tiltedQ cs sn ca sa)ᴴ) 1 1 = 0 →
      M 0 0 = 0 ∧ M 1 1 = 0) ∧
    (ca ≠ 0 → M 0 0 = 0 → M 1 1 = 0 →
      (tiltedQ cs sn ca sa * blockDiag2 0 M * (tiltedQ cs sn ca sa)ᴴ) 2 2 = 0 →
      M 0 1 + M 1 0 = 0) := by
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hca h0 h1
    rw [tiltedQ_conjTranspose] at h0 h1
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, hca] at h0 h1
    exact ⟨h0, h1⟩
  · intro hsa h00 h11 h2
    have hsaC : (sa : ℂ) ≠ 0 := by exact_mod_cast hsa
    rw [tiltedQ_conjTranspose] at h2
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, h00, h11] at h2
    have hfac : (sa : ℂ) ^ 2 * (cs : ℂ) * (sn : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsaC) hcsC) hsnC
    exact (mul_eq_zero.mp (by linear_combination -h2 : (sa : ℂ) ^ 2 * (cs : ℂ) * (sn : ℂ) * (M 0 1 + M 1 0) = 0)).resolve_left hfac
  · intro hsa h0 h1
    rw [tiltedQ_conjTranspose] at h0 h1
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, hsa] at h0 h1
    exact ⟨h0, h1⟩
  · intro hca h00 h11 h2
    have hcaC : (ca : ℂ) ≠ 0 := by exact_mod_cast hca
    rw [tiltedQ_conjTranspose] at h2
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, h00, h11] at h2
    have hfac : (ca : ℂ) ^ 2 * (cs : ℂ) * (sn : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hcaC) hcsC) hsnC
    exact (mul_eq_zero.mp (by linear_combination -h2 : (ca : ℂ) ^ 2 * (cs : ℂ) * (sn : ℂ) * (M 0 1 + M 1 0) = 0)).resolve_left hfac

/-- **3-Line `2 × 2` Trace Identity:** For any zero-diagonal `2 × 2` unitary `M` (`Mᴴ M = 1`,
`M 0 0 = M 1 1 = 0`) and any `2 × 2` matrix `Y`:
`M 1 0 ≠ 0` and `M 1 0 * (Y + Mᴴ * Y * M) 0 1 = Matrix.trace (Y * M)`! -/
theorem mat2_zero_diag_unitary_tr_eq_offdiag (M Y : CMatrix (Fin 2) (Fin 2))
    (hUnit : Mᴴ * M = 1) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) :
    M 1 0 ≠ 0 ∧ M 1 0 * (Y + Mᴴ * Y * M) 0 1 = Matrix.trace (Y * M) := by
  have hNorm10 : star (M 1 0) * M 1 0 = 1 := by
    have h := congrFun (congrFun hUnit 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h00] at h
    exact h
  have h10_ne : M 1 0 ≠ 0 := fun h0 => by simp [h0] at hNorm10
  refine ⟨h10_ne, ?_⟩
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    h00, h11]
  have hmul : M 1 0 * (starRingEnd ℂ) (M 1 0) = 1 := by
    rw [mul_comm]; simpa [Complex.star_def] using hNorm10
  linear_combination Y 1 0 * M 0 1 * hmul

/-- **3-Line `st2 = 0` Skew-Symmetry Lemma:** If `M` is a `2 × 2` zero-diagonal matrix and
`(tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * M * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 = 0`
(`cs * sn ≠ 0`), then `M 0 1 + M 1 0 = 0`! -/
theorem mat2_zero_diag_rot_vanish_skew (cs sn : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (M : CMatrix (Fin 2) (Fin 2)) (h00 : M 0 0 = 0) (h11 : M 1 1 = 0)
    (hRot : (tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * M * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 = 0) :
    M 0 1 + M 1 0 = 0 := by
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  rw [tiltedQ_conjTranspose] at hRot
  simp [tiltedQ, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    h00, h11] at hRot
  have hfac : (cs : ℂ) * (sn : ℂ) ≠ 0 := mul_ne_zero hcsC hsnC
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hZero : (cs : ℂ) * (sn : ℂ) * (M 0 1 + M 1 0) = 0 := by
    linear_combination hRot + (cs : ℂ) * (sn : ℂ) * (M 0 1 + M 1 0) * hI2
  exact (mul_eq_zero.mp hZero).resolve_left hfac

/-- Block `2 × 2` orthogonal rotation `[[ch I_2, -sh I_2], [sh I_2, ch I_2]]`. -/
def rotQ4 (ch sh : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (ch : ℂ) | 1, 1 => (ch : ℂ) | 2, 2 => (ch : ℂ) | 3, 3 => (ch : ℂ)
    | 0, 2 => -(sh : ℂ) | 1, 3 => -(sh : ℂ) | 2, 0 => (sh : ℂ) | 3, 1 => (sh : ℂ)
    | _, _ => 0

theorem rotQ4_conjTranspose (ch sh : ℝ) : (rotQ4 ch sh)ᴴ = rotQ4 ch (-sh) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotQ4, Matrix.conjTranspose_apply]

theorem tiltedQ_mul_tiltedQ_eq_rotQ4 (cs sn ca1 sa1 ca2 sa2 : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    (tiltedQ cs sn ca1 sa1)ᴴ * tiltedQ cs sn ca2 sa2 =
      rotQ4 (ca1 * ca2 + sa1 * sa2) (ca1 * sa2 - sa1 * ca2) := by
  rw [tiltedQ_mul_tiltedQ cs sn ca1 sa1 ca2 sa2 hcs]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem blockDiag2_top_mul_rotQ4_mul_top (ch sh : ℝ) (X Y : CMatrix (Fin 2) (Fin 2)) :
    blockDiag2 X 0 * rotQ4 ch sh * blockDiag2 Y 0 = blockDiag2 ((ch : ℂ) • (X * Y)) 0 := by
  have hXR : blockDiag2 X 0 * rotQ4 ch sh = Matrix.of fun i j =>
      match i, j with
      | 0, 0 => (ch : ℂ) * X 0 0 | 0, 1 => (ch : ℂ) * X 0 1
      | 1, 0 => (ch : ℂ) * X 1 0 | 1, 1 => (ch : ℂ) * X 1 1
      | 0, 2 => -(sh : ℂ) * X 0 0 | 0, 3 => -(sh : ℂ) * X 0 1
      | 1, 2 => -(sh : ℂ) * X 1 0 | 1, 3 => -(sh : ℂ) * X 1 1
      | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotQ4, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hXR]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem rotQ4_adj_mul_blockDiag2_bot (ch sh : ℝ) (Z : CMatrix (Fin 2) (Fin 2)) :
    (rotQ4 ch sh)ᴴ * blockDiag2 0 Z = Matrix.of fun i j =>
      match i, j with
      | 0, 2 => (sh : ℂ) * Z 0 0 | 0, 3 => (sh : ℂ) * Z 0 1
      | 1, 2 => (sh : ℂ) * Z 1 0 | 1, 3 => (sh : ℂ) * Z 1 1
      | 2, 2 => (ch : ℂ) * Z 0 0 | 2, 3 => (ch : ℂ) * Z 0 1
      | 3, 2 => (ch : ℂ) * Z 1 0 | 3, 3 => (ch : ℂ) * Z 1 1
      | _, _ => 0 := by
  rw [rotQ4_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotQ4, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Fast block-rotation helper: evaluates `trBlock2` of
`blockDiag2 X 0 * rotQ4 ch sh * blockDiag2 Y 0 * (rotQ4 ch sh)ᴴ * blockDiag2 0 Z`
and its `rotQ4 ↔ rotQ4ᴴ` partner with ZERO `4^8` expansion! -/
theorem trBlock2_rotQ4_sandwich (ch sh : ℝ) (X Y Z : CMatrix (Fin 2) (Fin 2)) :
    trBlock2 (blockDiag2 X 0 * rotQ4 ch sh * blockDiag2 Y 0 * (rotQ4 ch sh)ᴴ * blockDiag2 0 Z) =
      ((ch : ℂ) * (sh : ℂ)) • (X * Y * Z) := by
  have hEq : blockDiag2 X 0 * rotQ4 ch sh * blockDiag2 Y 0 * (rotQ4 ch sh)ᴴ * blockDiag2 0 Z =
      blockDiag2 ((ch : ℂ) • (X * Y)) 0 * ((rotQ4 ch sh)ᴴ * blockDiag2 0 Z) := by
    rw [Matrix.mul_assoc (blockDiag2 X 0 * rotQ4 ch sh * blockDiag2 Y 0),
      blockDiag2_top_mul_rotQ4_mul_top]
  rw [hEq, rotQ4_adj_mul_blockDiag2_bot]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trBlock2, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem trBlock2_rotQ4_sandwich_adj (ch sh : ℝ) (X Y Z : CMatrix (Fin 2) (Fin 2)) :
    trBlock2 (blockDiag2 X 0 * (rotQ4 ch sh)ᴴ * blockDiag2 Y 0 * rotQ4 ch sh * blockDiag2 0 Z) =
      (-((ch : ℂ) * (sh : ℂ))) • (X * Y * Z) := by
  have h := trBlock2_rotQ4_sandwich ch (-sh) X Y Z
  rw [rotQ4_conjTranspose, neg_neg] at h
  rw [rotQ4_conjTranspose]
  simpa only [Complex.ofReal_neg, mul_neg] using h

/-- **Step 4 (`c0_01(g^2) ∈ L_H` ⇒ `B = κ • (matY2 * A)`):**
Given a tilted monomial `(α)` gate with `V0 = Q2 blockDiag2 A B Q1ᴴ` and
`W = Q1 blockDiag2 (μ1 • matY2) (μ2 • matY2) Q1ᴴ` (`ct1 st2 - st1 ct2 ≠ 0`), `c0_01(g^2) ∈ L_H`
forces `∃ κ : ℂ, κ ≠ 0 ∧ B = κ • (matY2 * A)`! -/
theorem weightedSignedC4_g2_c01_forces_B_eq_Y2A
    (cs sn ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca2 : ca2 ^ 2 + sa2 ^ 2 = 1)
    (hSinNe : (ca1 ^ 2 - sa1 ^ 2) * (2 * ca2 * sa2) - (2 * ca1 * sa1) * (ca2 ^ 2 - sa2 ^ 2) ≠ 0)
    (A B : CMatrix (Fin 2) (Fin 2))
    (hAl : Aᴴ * A = 1) (hAr : A * Aᴴ = 1) (hBl : Bᴴ * B = 1)
    (α β μ1 μ2 : ℂ)
    (hα_n : star α * α = 1) (hβ_n : star β * β = 1) (hμ1_n : star μ1 * μ1 = 1)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (hB00 : gBlk g 0 0 = α • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0))
    (hB10 : gBlk g 1 0 = β • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1))
    (hB01 : gBlk g 0 1 = (-star β) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hB11 : gBlk g 1 1 = (star α) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hC01_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ B = κ • (matY2 * A) := by
  let ct1 := ca1 ^ 2 - sa1 ^ 2; let st1 := 2 * ca1 * sa1
  let ct2 := ca2 ^ 2 - sa2 ^ 2; let st2 := 2 * ca2 * sa2
  have hct1 : ct1 ^ 2 + st1 ^ 2 = 1 := by
    have : ct1 ^ 2 + st1 ^ 2 = (ca1 ^ 2 + sa1 ^ 2) ^ 2 := by simp only [ct1, st1]; ring
    rw [this, hca1]; ring
  let Q1 := tiltedQ cs sn ca1 sa1; let Q2 := tiltedQ cs sn ca2 sa2
  have hQ1l := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
  have hQ2l := tiltedQ_transpose_mul_self cs sn ca2 sa2 hcs hca2
  let Pp1 := tiltedP cs sn ct1 st1 0; let Pm1 := tiltedP cs sn ct1 st1 1
  let V0 := Q2 * blockDiag2 A B * Q1ᴴ
  let W := Q1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * Q1ᴴ
  have hV0l : V0ᴴ * V0 = 1 := by
    calc V0ᴴ * V0 = Q1 * (blockDiag2 Aᴴ Bᴴ * (Q2ᴴ * Q2) * blockDiag2 A B) * Q1ᴴ := by
          simp only [V0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            blockDiag2_conjTranspose, Matrix.mul_assoc]
      _ = Q1 * (blockDiag2 Aᴴ Bᴴ * blockDiag2 A B) * Q1ᴴ := by rw [hQ2l, Matrix.mul_one]
      _ = Q1 * Q1ᴴ := by rw [blockDiag2_mul, hAl, hBl, blockDiag2_one, Matrix.mul_one]
      _ = 1 := hQ1r
  have hPp1_Q1 : Pp1 = Q1 * blockDiag2 1 0 * Q1ᴴ := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
      calc Q1ᴴ * Pp1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 + Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pp1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 1 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
    calc Pp1 = (Q1 * Q1ᴴ) * Pp1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pp1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 1 0 * Q1ᴴ := by rw [h1]
  have hPm1_Q1 : Pm1 = Q1 * blockDiag2 0 1 * Q1ᴴ := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
      calc Q1ᴴ * Pm1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 - Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pm1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
    calc Pm1 = (Q1 * Q1ᴴ) * Pm1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 0 1 * Q1ᴴ := by rw [h1]
  have hPp1_h : Pp1ᴴ = Pp1 := (tiltedP_herm cs sn ct1 st1 0).eq
  have hPm1_h : Pm1ᴴ = Pm1 := (tiltedP_herm cs sn ct1 st1 1).eq
  have hPp1_2 : Pp1 * Pp1 = Pp1 := tiltedP_idem cs sn ct1 st1 hcs hct1 0
  have hPm1_2 : Pm1 * Pm1 = Pm1 := tiltedP_idem cs sn ct1 st1 hcs hct1 1
  have hPp1Pm1 : Pp1 * Pm1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 0 1 (by decide)
  have hPm1Pp1 : Pm1 * Pp1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
  let ch : ℝ := ca1 * ca2 + sa1 * sa2
  let sh : ℝ := ca1 * sa2 - sa1 * ca2
  have hch_sh_ne : (ch : ℂ) * (sh : ℂ) ≠ 0 := by
    have h2 : 2 * ch * sh = ct1 * st2 - st1 * ct2 := by simp only [ch, sh, ct1, st1, ct2, st2]; ring
    have hne : ch * sh ≠ 0 := fun h0 => hSinNe (by linarith)
    exact_mod_cast hne
  have hBlkMul : ∀ r s : Qubit,
      gBlk (g * g) r s = gBlk g r 0 * gBlk g 0 s + gBlk g r 1 * gBlk g 1 s := fun r s => by
    ext i j; simp [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hG2_00 : gBlk (g * g) 0 0 = (α * α) • (V0 * Pp1 * V0 * Pp1) - V0 * Pm1 * W * V0 * Pm1 := by
    rw [hBlkMul 0 0, hB00, hB01, hB10]
    change α • (V0 * Pp1) * (α • (V0 * Pp1)) + (-star β) • (V0 * Pm1 * W) * (β • (V0 * Pm1)) =
      (α * α) • (V0 * Pp1 * V0 * Pp1) - V0 * Pm1 * W * V0 * Pm1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, hβ_n,
        neg_one_smul, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  have hG2_10 : gBlk (g * g) 1 0 =
      (β * α) • (V0 * Pm1 * V0 * Pp1) + (star α * β) • (V0 * Pp1 * W * V0 * Pm1) := by
    rw [hBlkMul 1 0, hB10, hB00, hB11]
    change β • (V0 * Pm1) * (α • (V0 * Pp1)) + star α • (V0 * Pp1 * W) * (β • (V0 * Pm1)) =
      (β * α) • (V0 * Pm1 * V0 * Pp1) + (star α * β) • (V0 * Pp1 * W * V0 * Pm1)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.mul_assoc]
  have hC01_eq : (gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0 =
      (star α * star α * star α * β) • (Pp1 * V0ᴴ * Pp1 * W * V0 * Pm1) -
      (β * α) • (Pm1 * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1) := by
    rw [hG2_00, hG2_10, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, hPp1_h, hPm1_h, Matrix.sub_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, star_mul', Matrix.mul_assoc]
    have hT1 : Pp1 * (V0ᴴ * (Pp1 * (V0ᴴ * (V0 * (Pm1 * (V0 * Pp1)))))) = 0 := by
      rw [← Matrix.mul_assoc V0ᴴ V0, hV0l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
    have hT2 : Pp1 * (V0ᴴ * (Pp1 * (V0ᴴ * (V0 * (Pp1 * (W * (V0 * Pm1))))))) =
        Pp1 * V0ᴴ * Pp1 * W * V0 * Pm1 := by
      rw [← Matrix.mul_assoc V0ᴴ V0, hV0l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pp1, hPp1_2]
      simp only [Matrix.mul_assoc]
    have hT3 : Pm1 * (V0ᴴ * (Wᴴ * (Pm1 * (V0ᴴ * (V0 * (Pm1 * (V0 * Pp1))))))) =
        Pm1 * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1 := by
      rw [← Matrix.mul_assoc V0ᴴ V0, hV0l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pm1, hPm1_2]
      simp only [Matrix.mul_assoc]
    have hT4 : Pm1 * (V0ᴴ * (Wᴴ * (Pm1 * (V0ᴴ * (V0 * (Pp1 * (W * (V0 * Pm1)))))))) = 0 := by
      rw [← Matrix.mul_assoc V0ᴴ V0, hV0l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    simp only [hT1, hT2, hT3, hT4, smul_zero, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hC01_anti : ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0) * tiltedGt cs sn ct1 st1 +
      tiltedGt cs sn ct1 st1 * ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0) = 0 := by
    have hGt1_sub : tiltedGt cs sn ct1 st1 = Pp1 - Pm1 := by
      ext i j; simp [Pp1, Pm1, tiltedP_zero, tiltedP_one]; ring
    have hGtP : tiltedGt cs sn ct1 st1 * Pp1 = Pp1 := by rw [hGt1_sub, Matrix.sub_mul, hPp1_2, hPm1Pp1, sub_zero]
    have hGtM : tiltedGt cs sn ct1 st1 * Pm1 = -Pm1 := by rw [hGt1_sub, Matrix.sub_mul, hPp1Pm1, hPm1_2, zero_sub]
    have hPGt : Pp1 * tiltedGt cs sn ct1 st1 = Pp1 := by rw [hGt1_sub, Matrix.mul_sub, hPp1_2, hPp1Pm1, sub_zero]
    have hMGt : Pm1 * tiltedGt cs sn ct1 st1 = -Pm1 := by rw [hGt1_sub, Matrix.mul_sub, hPm1Pp1, hPm1_2, zero_sub]
    rw [hC01_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc, hMGt, hPGt]
    rw [← Matrix.mul_assoc (tiltedGt cs sn ct1 st1) Pp1, hGtP,
      ← Matrix.mul_assoc (tiltedGt cs sn ct1 st1) Pm1, hGtM]
    simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg]
    ext i j; simp
  obtain ⟨lamC, hC01_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L_all cs sn ct1 st1
    hcs hcs_ne hsn_ne hct1 _ hC01_L hC01_anti
  have hQ12 : Q1ᴴ * Q2 = rotQ4 ch sh := tiltedQ_mul_tiltedQ_eq_rotQ4 cs sn ca1 sa1 ca2 sa2 hcs
  have hQ21 : Q2ᴴ * Q1 = (rotQ4 ch sh)ᴴ := by
    rw [← hQ12, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hC01_tr : trBlock2 (Q1ᴴ * ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0) * Q1) =
      (-(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1)) • (Aᴴ * matY2 * B) := by
    have hTermA : Q1ᴴ * (Pp1 * V0ᴴ * Pp1 * W * V0 * Pm1) * Q1 =
        blockDiag2 Aᴴ 0 * (Q2ᴴ * Q1) * blockDiag2 (μ1 • matY2) 0 * (Q1ᴴ * Q2) * blockDiag2 0 B := by
      have h1 : Q1ᴴ * Pp1 * V0ᴴ * Q2 = blockDiag2 Aᴴ 0 := by
        calc Q1ᴴ * Pp1 * V0ᴴ * Q2
            = (Q1ᴴ * Q1) * blockDiag2 1 0 * (Q1ᴴ * Q1) * blockDiag2 Aᴴ Bᴴ * (Q2ᴴ * Q2) := by
              simp only [hPp1_Q1, V0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                blockDiag2_conjTranspose, Matrix.mul_assoc]
          _ = blockDiag2 1 0 * blockDiag2 Aᴴ Bᴴ := by rw [hQ1l, hQ2l, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
          _ = blockDiag2 Aᴴ 0 := by rw [blockDiag2_mul, Matrix.one_mul, Matrix.zero_mul]
      have h2 : Q1ᴴ * Pp1 * W * Q1 = blockDiag2 (μ1 • matY2) 0 := by
        calc Q1ᴴ * Pp1 * W * Q1
            = (Q1ᴴ * Q1) * blockDiag2 1 0 * (Q1ᴴ * Q1) * blockDiag2 (μ1 • matY2) (μ2 • matY2) * (Q1ᴴ * Q1) := by
              simp only [hPp1_Q1, W, Matrix.mul_assoc]
          _ = blockDiag2 1 0 * blockDiag2 (μ1 • matY2) (μ2 • matY2) := by
              rw [hQ1l, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
          _ = blockDiag2 (μ1 • matY2) 0 := by rw [blockDiag2_mul, Matrix.one_mul, Matrix.zero_mul]
      have h3 : Q2ᴴ * V0 * Pm1 * Q1 = blockDiag2 0 B := by
        calc Q2ᴴ * V0 * Pm1 * Q1
            = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 0 1 * (Q1ᴴ * Q1) := by
              simp only [hPm1_Q1, V0, Matrix.mul_assoc]
          _ = blockDiag2 A B * blockDiag2 0 1 := by
              rw [hQ2l, hQ1l, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
          _ = blockDiag2 0 B := by rw [blockDiag2_mul, Matrix.mul_zero, Matrix.mul_one]
      calc Q1ᴴ * (Pp1 * V0ᴴ * Pp1 * W * V0 * Pm1) * Q1
          = (Q1ᴴ * Pp1 * V0ᴴ * Q2) * (Q2ᴴ * Q1) * (Q1ᴴ * Pp1 * W * Q1) * (Q1ᴴ * Q2) * (Q2ᴴ * V0 * Pm1 * Q1) := by
            have hQ2r := tiltedQ_mul_conjTranspose_self cs sn ca2 sa2 hcs hca2
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul,
              ← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
              ← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
              ← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul]
        _ = blockDiag2 Aᴴ 0 * (Q2ᴴ * Q1) * blockDiag2 (μ1 • matY2) 0 * (Q1ᴴ * Q2) * blockDiag2 0 B := by
            rw [h1, h2, h3]
    have hTermB_tr : trBlock2 (Q1ᴴ * (Pm1 * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1) * Q1) = 0 := by
      have hLeft : Q1ᴴ * Pm1 = blockDiag2 0 1 * Q1ᴴ := by
        calc Q1ᴴ * Pm1 = (Q1ᴴ * Q1) * blockDiag2 0 1 * Q1ᴴ := by simp only [hPm1_Q1, Matrix.mul_assoc]
          _ = blockDiag2 0 1 * Q1ᴴ := by rw [hQ1l, Matrix.one_mul]
      have hTopZero : ∀ (X : CMatrix (Fin 4) (Fin 4)) (r : Fin 2) (c : Fin 4),
          (blockDiag2 (0 : CMatrix (Fin 2) (Fin 2)) 1 * X) (Fin.castAdd 2 r) c = 0 := by
        intro X r c; fin_cases r <;> simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]
      have hRe : Q1ᴴ * (Pm1 * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1) * Q1 =
          blockDiag2 0 1 * (Q1ᴴ * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1 * Q1) := by
        calc Q1ᴴ * (Pm1 * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1) * Q1
            = (Q1ᴴ * Pm1) * (V0ᴴ * Wᴴ * Pm1 * V0 * Pp1 * Q1) := by simp only [Matrix.mul_assoc]
          _ = blockDiag2 0 1 * (Q1ᴴ * V0ᴴ * Wᴴ * Pm1 * V0 * Pp1 * Q1) := by rw [hLeft]; simp only [Matrix.mul_assoc]
      rw [hRe]; ext i j; fin_cases i <;> fin_cases j
      · simpa [trBlock2] using hTopZero _ 0 2
      · simpa [trBlock2] using hTopZero _ 0 3
      · simpa [trBlock2] using hTopZero _ 1 2
      · simpa [trBlock2] using hTopZero _ 1 3
    have hTrSub : ∀ X Y : CMatrix (Fin 4) (Fin 4), trBlock2 (X - Y) = trBlock2 X - trBlock2 Y := by
      intro X Y; ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2]
    have hTrSmul : ∀ (c : ℂ) (X : CMatrix (Fin 4) (Fin 4)), trBlock2 (c • X) = c • trBlock2 X := by
      intro c X; ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2]
    rw [hC01_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hTrSub, hTrSmul, hTrSmul, hTermB_tr, smul_zero, sub_zero,
      hTermA, hQ21, hQ12, trBlock2_rotQ4_sandwich_adj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1; ring
  have hC01_rhs : trBlock2 (Q1ᴴ * ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0) * Q1) = lamC • 1 := by
    rw [hC01_lam, Matrix.mul_smul, Matrix.smul_mul, tiltedQ_conj_tiltedGtPerp cs sn ca1 sa1 hcs hca1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2, blockSwap4]
  have hCoeffC_ne : -(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1) ≠ 0 := by
    have hαs : star α ≠ 0 := fun h0 => by simp [h0] at hα_n
    have hβ_ne : β ≠ 0 := fun h0 => by simp [h0] at hβ_n
    have hμ1_ne : μ1 ≠ 0 := fun h0 => by simp [h0] at hμ1_n
    have hch_ne : (ch : ℂ) ≠ 0 := left_ne_zero_of_mul hch_sh_ne
    have hsh_ne : (sh : ℂ) ≠ 0 := right_ne_zero_of_mul hch_sh_ne
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hαs hαs) hαs) hβ_ne) hch_ne) hsh_ne) hμ1_ne)
  let κ : ℂ := lamC * (-(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1))⁻¹
  have hAYB : Aᴴ * matY2 * B = κ • 1 := by
    have h1 := hC01_tr.symm.trans hC01_rhs
    calc Aᴴ * matY2 * B
        = (-(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1))⁻¹ •
            ((-(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1)) • (Aᴴ * matY2 * B)) := by
          rw [smul_smul, inv_mul_cancel₀ hCoeffC_ne, one_smul]
      _ = (-(star α * star α * star α * β * (ch : ℂ) * (sh : ℂ) * μ1))⁻¹ • (lamC • 1) := by rw [h1]
      _ = κ • 1 := by rw [smul_smul, mul_comm]
  have hB_eq : B = κ • (matY2 * A) := by
    calc B = matY2 * (A * (Aᴴ * matY2 * B)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc A Aᴴ, hAr, Matrix.one_mul, ← Matrix.mul_assoc matY2 matY2, matY2_sq, Matrix.one_mul]
      _ = matY2 * (A * (κ • 1)) := by rw [hAYB]
      _ = κ • (matY2 * A) := by simp only [Matrix.mul_smul, Matrix.mul_one]
  have hκ_ne : κ ≠ 0 := by
    intro hκ0
    have hB0 : B = 0 := by rw [hB_eq, hκ0, zero_smul]
    have h01 := congrFun (congrFun hBl 0) 0
    simp [hB0] at h01
  exact ⟨κ, hκ_ne, hB_eq⟩

set_option maxHeartbeats 400000 in
/-- **Step 5 (`r0_01(g^2) ∈ L_H` ⇒ `const • matY2 = lamR • I_2` ⇒ `False`):**
Given `B = κ • (matY2 * A)` (`κ ≠ 0`), `A * matY2 * Aᴴ = ε • matY2` (`ε ≠ 0`), and `ct1 st2 - st1 ct2 ≠ 0`,
`r0_01(g^2) ∈ L_H` yields the immediate `I_2` vs `Y_2` contradiction! -/
theorem weightedSignedC4_g2_r01_I2_vs_Y2_false
    (cs sn ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca2 : ca2 ^ 2 + sa2 ^ 2 = 1)
    (hSinNe : (ca1 ^ 2 - sa1 ^ 2) * (2 * ca2 * sa2) - (2 * ca1 * sa1) * (ca2 ^ 2 - sa2 ^ 2) ≠ 0)
    (A B : CMatrix (Fin 2) (Fin 2))
    (hAr : A * Aᴴ = 1)
    (α β μ1 μ2 κ ε : ℂ)
    (hα_n : star α * α = 1) (hβ_n : star β * β = 1)
    (hμ1_n : star μ1 * μ1 = 1) (hμ2_n : star μ2 * μ2 = 1)
    (hκ_ne : κ ≠ 0) (hε_ne : ε ≠ 0)
    (hB_eq : B = κ • (matY2 * A))
    (hA_Y2 : A * matY2 * Aᴴ = ε • matY2)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (hB00 : gBlk g 0 0 = α • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0))
    (hB10 : gBlk g 1 0 = β • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1))
    (hB01 : gBlk g 0 1 = (-star β) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hB11 : gBlk g 1 1 = (star α) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hR01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ)) :
    False := by
  let ct1 := ca1 ^ 2 - sa1 ^ 2; let st1 := 2 * ca1 * sa1
  let ct2 := ca2 ^ 2 - sa2 ^ 2; let st2 := 2 * ca2 * sa2
  have hct1 : ct1 ^ 2 + st1 ^ 2 = 1 := by
    have : ct1 ^ 2 + st1 ^ 2 = (ca1 ^ 2 + sa1 ^ 2) ^ 2 := by simp only [ct1, st1]; ring
    rw [this, hca1]; ring
  have hct2 : ct2 ^ 2 + st2 ^ 2 = 1 := by
    have : ct2 ^ 2 + st2 ^ 2 = (ca2 ^ 2 + sa2 ^ 2) ^ 2 := by simp only [ct2, st2]; ring
    rw [this, hca2]; ring
  let Q1 := tiltedQ cs sn ca1 sa1; let Q2 := tiltedQ cs sn ca2 sa2
  have hQ1l := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
  have hQ2l := tiltedQ_transpose_mul_self cs sn ca2 sa2 hcs hca2
  have hQ2r := tiltedQ_mul_conjTranspose_self cs sn ca2 sa2 hcs hca2
  let Pp1 := tiltedP cs sn ct1 st1 0; let Pm1 := tiltedP cs sn ct1 st1 1
  let V0 := Q2 * blockDiag2 A B * Q1ᴴ
  let W := Q1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * Q1ᴴ
  have hPp1_Q1 : Pp1 = Q1 * blockDiag2 1 0 * Q1ᴴ := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
      calc Q1ᴴ * Pp1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 + Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pp1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 1 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
    calc Pp1 = (Q1 * Q1ᴴ) * Pp1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pp1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 1 0 * Q1ᴴ := by rw [h1]
  have hPm1_Q1 : Pm1 = Q1 * blockDiag2 0 1 * Q1ᴴ := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
      calc Q1ᴴ * Pm1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 - Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pm1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
    calc Pm1 = (Q1 * Q1ᴴ) * Pm1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 0 1 * Q1ᴴ := by rw [h1]
  have hPp1_h : Pp1ᴴ = Pp1 := (tiltedP_herm cs sn ct1 st1 0).eq
  have hPm1_h : Pm1ᴴ = Pm1 := (tiltedP_herm cs sn ct1 st1 1).eq
  have hPp1_2 : Pp1 * Pp1 = Pp1 := tiltedP_idem cs sn ct1 st1 hcs hct1 0
  have hPm1_2 : Pm1 * Pm1 = Pm1 := tiltedP_idem cs sn ct1 st1 hcs hct1 1
  have hPp1Pm1 : Pp1 * Pm1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 0 1 (by decide)
  have hPm1Pp1 : Pm1 * Pp1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
  have hWh : Wᴴ = Q1 * blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * Q1ᴴ := by
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      blockDiag2_conjTranspose, Matrix.conjTranspose_smul, matY2_herm.eq, Matrix.mul_assoc]
  have hWh_Pp1 : Wᴴ * Pp1 = Pp1 * Wᴴ := by
    calc Wᴴ * Pp1 = Q1 * (blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * (Q1ᴴ * Q1) * blockDiag2 1 0) * Q1ᴴ := by
          simp only [hWh, hPp1_Q1, Matrix.mul_assoc]
      _ = Q1 * blockDiag2 (star μ1 • matY2) 0 * Q1ᴴ := by
          rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
      _ = Q1 * (blockDiag2 1 0 * (Q1ᴴ * Q1) * blockDiag2 (star μ1 • matY2) (star μ2 • matY2)) * Q1ᴴ := by
          rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.one_mul, Matrix.zero_mul]
      _ = Pp1 * Wᴴ := by simp only [hWh, hPp1_Q1, Matrix.mul_assoc]
  have hWh_Pm1 : Wᴴ * Pm1 = Pm1 * Wᴴ := by
    calc Wᴴ * Pm1 = Q1 * (blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * (Q1ᴴ * Q1) * blockDiag2 0 1) * Q1ᴴ := by
          simp only [hWh, hPm1_Q1, Matrix.mul_assoc]
      _ = Q1 * blockDiag2 0 (star μ2 • matY2) * Q1ᴴ := by
          rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.mul_zero, Matrix.mul_one]
      _ = Q1 * (blockDiag2 0 1 * (Q1ᴴ * Q1) * blockDiag2 (star μ1 • matY2) (star μ2 • matY2)) * Q1ᴴ := by
          rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.zero_mul, Matrix.one_mul]
      _ = Pm1 * Wᴴ := by simp only [hWh, hPm1_Q1, Matrix.mul_assoc]
  have hBlkMul : ∀ r s : Qubit,
      gBlk (g * g) r s = gBlk g r 0 * gBlk g 0 s + gBlk g r 1 * gBlk g 1 s := fun r s => by
    ext i j; simp [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hG2_00 : gBlk (g * g) 0 0 = (α * α) • (V0 * Pp1 * V0 * Pp1) - V0 * Pm1 * W * V0 * Pm1 := by
    rw [hBlkMul 0 0, hB00, hB01, hB10]
    change α • (V0 * Pp1) * (α • (V0 * Pp1)) + (-star β) • (V0 * Pm1 * W) * (β • (V0 * Pm1)) =
      (α * α) • (V0 * Pp1 * V0 * Pp1) - V0 * Pm1 * W * V0 * Pm1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, hβ_n,
        neg_one_smul, ← sub_eq_add_neg]
    simp only [Matrix.mul_assoc]
  have hG2_01 : gBlk (g * g) 0 1 =
      (-(α * star β)) • (V0 * Pp1 * V0 * Pm1 * W) + (-(star β * star α)) • (V0 * Pm1 * W * V0 * Pp1 * W) := by
    rw [hBlkMul 0 1, hB00, hB01, hB11]
    change α • (V0 * Pp1) * ((-star β) • (V0 * Pm1 * W)) + (-star β) • (V0 * Pm1 * W) * (star α • (V0 * Pp1 * W)) =
      (-(α * star β)) • (V0 * Pp1 * V0 * Pm1 * W) + (-(star β * star α)) • (V0 * Pm1 * W * V0 * Pp1 * W)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul]
    simp only [Matrix.mul_assoc]
  have hR01_eq : gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ =
      (-(α * α * α * β)) • (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) +
      (β * star α) • (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) := by
    rw [hG2_00, hG2_01, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp only [Matrix.conjTranspose_mul, hPp1_h, hPm1_h, Matrix.sub_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, star_neg, star_mul', star_star, Matrix.mul_assoc]
    have hT1 : V0 * (Pp1 * (V0 * (Pp1 * (Wᴴ * (Pm1 * (V0ᴴ * (Pp1 * V0ᴴ))))))) = 0 := by
      rw [← Matrix.mul_assoc Wᴴ Pm1, hWh_Pm1, Matrix.mul_assoc Pm1 Wᴴ,
        ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have hT2 : V0 * (Pp1 * (V0 * (Pp1 * (Wᴴ * (Pp1 * (V0ᴴ * (Wᴴ * (Pm1 * V0ᴴ)))))))) =
        V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ := by
      rw [← Matrix.mul_assoc Wᴴ Pp1, hWh_Pp1, Matrix.mul_assoc Pp1 Wᴴ,
        ← Matrix.mul_assoc Pp1 Pp1, hPp1_2]
      simp only [Matrix.mul_assoc]
    have hT3 : V0 * (Pm1 * (W * (V0 * (Pm1 * (Wᴴ * (Pm1 * (V0ᴴ * (Pp1 * V0ᴴ)))))))) =
        V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ := by
      rw [← Matrix.mul_assoc Wᴴ Pm1, hWh_Pm1, Matrix.mul_assoc Pm1 Wᴴ,
        ← Matrix.mul_assoc Pm1 Pm1, hPm1_2]
      simp only [Matrix.mul_assoc]
    have hT4 : V0 * (Pm1 * (W * (V0 * (Pm1 * (Wᴴ * (Pp1 * (V0ᴴ * (Wᴴ * (Pm1 * V0ᴴ))))))))) = 0 := by
      rw [← Matrix.mul_assoc Wᴴ Pp1, hWh_Pp1, Matrix.mul_assoc Pp1 Wᴴ,
        ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
        Matrix.mul_zero, Matrix.mul_zero]
    simp only [hT1, hT2, hT3, hT4, smul_zero, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  -- `r0_01(g^2)` anticommutes with `Gt2`!
  have hR01_anti : (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ) * tiltedGt cs sn ct2 st2 +
      tiltedGt cs sn ct2 st2 * (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ) = 0 := by
    have hZ1 := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have hZ2 := tiltedQ_conj_tiltedGt cs sn ca2 sa2 hcs hca2
    have hV0_Gt : V0 * tiltedGt cs sn ct1 st1 = tiltedGt cs sn ct2 st2 * V0 := by
      have hD : blockDiag2 A B * weightedSignedC4Zbip = weightedSignedC4Zbip * blockDiag2 A B := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four]
      have hG1 : tiltedGt cs sn ct1 st1 = Q1 * weightedSignedC4Zbip * Q1ᴴ := by
        calc tiltedGt cs sn ct1 st1 = (Q1 * Q1ᴴ) * tiltedGt cs sn ct1 st1 * (Q1 * Q1ᴴ) := by
              rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
          _ = Q1 * (Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q1 * weightedSignedC4Zbip * Q1ᴴ := by rw [hZ1]
      have hG2 : tiltedGt cs sn ct2 st2 = Q2 * weightedSignedC4Zbip * Q2ᴴ := by
        calc tiltedGt cs sn ct2 st2 = (Q2 * Q2ᴴ) * tiltedGt cs sn ct2 st2 * (Q2 * Q2ᴴ) := by
              rw [hQ2r, Matrix.one_mul, Matrix.mul_one]
          _ = Q2 * (Q2ᴴ * tiltedGt cs sn ct2 st2 * Q2) * Q2ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q2 * weightedSignedC4Zbip * Q2ᴴ := by rw [hZ2]
      calc V0 * tiltedGt cs sn ct1 st1
          = Q2 * blockDiag2 A B * (Q1ᴴ * Q1) * weightedSignedC4Zbip * Q1ᴴ := by rw [hG1]; simp only [V0, Matrix.mul_assoc]
        _ = Q2 * (weightedSignedC4Zbip * blockDiag2 A B) * Q1ᴴ := by rw [hQ1l, Matrix.mul_one, Matrix.mul_assoc Q2, hD]
        _ = (Q2 * weightedSignedC4Zbip * Q2ᴴ) * (Q2 * blockDiag2 A B * Q1ᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q2ᴴ Q2, hQ2l, Matrix.one_mul]
        _ = tiltedGt cs sn ct2 st2 * V0 := by rw [← hG2]
    have hGt1_sub : tiltedGt cs sn ct1 st1 = Pp1 - Pm1 := by
      ext i j; simp [Pp1, Pm1, tiltedP_zero, tiltedP_one]; ring
    have hGtP : tiltedGt cs sn ct1 st1 * Pp1 = Pp1 := by rw [hGt1_sub, Matrix.sub_mul, hPp1_2, hPm1Pp1, sub_zero]
    have hGtM : tiltedGt cs sn ct1 st1 * Pm1 = -Pm1 := by rw [hGt1_sub, Matrix.sub_mul, hPp1Pm1, hPm1_2, zero_sub]
    have hPGt : Pp1 * tiltedGt cs sn ct1 st1 = Pp1 := by rw [hGt1_sub, Matrix.mul_sub, hPp1_2, hPp1Pm1, sub_zero]
    have hMGt : Pm1 * tiltedGt cs sn ct1 st1 = -Pm1 := by rw [hGt1_sub, Matrix.mul_sub, hPm1Pp1, hPm1_2, zero_sub]
    have hGt2_V0h : V0ᴴ * tiltedGt cs sn ct2 st2 = tiltedGt cs sn ct1 st1 * V0ᴴ := by
      have h := congrArg Matrix.conjTranspose hV0_Gt
      have h1 : (tiltedGt cs sn ct1 st1)ᴴ = tiltedGt cs sn ct1 st1 := (tiltedGt_herm cs sn ct1 st1).eq
      have h2 : (tiltedGt cs sn ct2 st2)ᴴ = tiltedGt cs sn ct2 st2 := (tiltedGt_herm cs sn ct2 st2).eq
      rw [Matrix.conjTranspose_mul V0 (tiltedGt cs sn ct1 st1),
          Matrix.conjTranspose_mul (tiltedGt cs sn ct2 st2) V0, h1, h2] at h
      exact h.symm
    have hT1_anti : (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * tiltedGt cs sn ct2 st2 +
        tiltedGt cs sn ct2 st2 * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) = 0 := by
      have hR : (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * tiltedGt cs sn ct2 st2 =
          -(V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) := by
        calc (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * tiltedGt cs sn ct2 st2
            = V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * (Pm1 * tiltedGt cs sn ct1 st1) * V0ᴴ := by
              simp only [Matrix.mul_assoc, hGt2_V0h]
          _ = -(V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) := by
              rw [hMGt]; simp only [Matrix.mul_neg, Matrix.neg_mul]
      have hL : tiltedGt cs sn ct2 st2 * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) =
          V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ := by
        calc tiltedGt cs sn ct2 st2 * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ)
            = (tiltedGt cs sn ct2 st2 * V0) * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = V0 * (tiltedGt cs sn ct1 st1 * Pp1) * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ := by
              rw [← hV0_Gt]; simp only [Matrix.mul_assoc]
          _ = V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ := by rw [hGtP]
      rw [hR, hL, neg_add_cancel]
    have hT2_anti : (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * tiltedGt cs sn ct2 st2 +
        tiltedGt cs sn ct2 st2 * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) = 0 := by
      have hR : (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * tiltedGt cs sn ct2 st2 =
          V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ := by
        calc (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * tiltedGt cs sn ct2 st2
            = V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * (Pp1 * tiltedGt cs sn ct1 st1) * V0ᴴ := by
              simp only [Matrix.mul_assoc, hGt2_V0h]
          _ = V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ := by rw [hPGt]
      have hL : tiltedGt cs sn ct2 st2 * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) =
          -(V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) := by
        calc tiltedGt cs sn ct2 st2 * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ)
            = (tiltedGt cs sn ct2 st2 * V0) * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = V0 * (tiltedGt cs sn ct1 st1 * Pm1) * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ := by
              rw [← hV0_Gt]; simp only [Matrix.mul_assoc]
          _ = -(V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) := by
              rw [hGtM]; simp only [Matrix.mul_neg, Matrix.neg_mul]
      rw [hR, hL, add_neg_cancel]
    rw [hR01_eq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul]
    have hComb :
        (-(α * α * α * β)) • (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ * tiltedGt cs sn ct2 st2) +
          (β * star α) • (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ * tiltedGt cs sn ct2 st2) +
        ((-(α * α * α * β)) • (tiltedGt cs sn ct2 st2 * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ)) +
          (β * star α) • (tiltedGt cs sn ct2 st2 * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ))) =
        (-(α * α * α * β)) • ((V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * tiltedGt cs sn ct2 st2 +
            tiltedGt cs sn ct2 st2 * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ)) +
        (β * star α) • ((V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * tiltedGt cs sn ct2 st2 +
            tiltedGt cs sn ct2 st2 * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ)) := by
      simp only [smul_add]; abel
    rw [hComb, hT1_anti, hT2_anti, smul_zero, smul_zero, add_zero]
  obtain ⟨lamR, hR01_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L_all cs sn ct2 st2
    hcs hcs_ne hsn_ne hct2 _ hR01_L hR01_anti
  let ch : ℝ := ca1 * ca2 + sa1 * sa2
  let sh : ℝ := ca1 * sa2 - sa1 * ca2
  have hch_sh_ne : (ch : ℂ) * (sh : ℂ) ≠ 0 := by
    have h2 : 2 * ch * sh = ct1 * st2 - st1 * ct2 := by simp only [ch, sh, ct1, st1, ct2, st2]; ring
    have hne : ch * sh ≠ 0 := fun h0 => hSinNe (by linarith)
    exact_mod_cast hne
  have hQ12 : Q1ᴴ * Q2 = rotQ4 ch sh := tiltedQ_mul_tiltedQ_eq_rotQ4 cs sn ca1 sa1 ca2 sa2 hcs
  have hQ21 : Q2ᴴ * Q1 = (rotQ4 ch sh)ᴴ := by
    rw [← hQ12, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hR01_tr : trBlock2 (Q2ᴴ * (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ) * Q2) =
      (-(α * α * α * β * (ch : ℂ) * (sh : ℂ) * star μ1 * star μ2)) •
        (A * (A * matY2 * Aᴴ) * matY2 * Bᴴ) := by
    have hV0_Q : Q2ᴴ * V0 * Q1 = blockDiag2 A B := by
      calc Q2ᴴ * V0 * Q1 = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Q1) := by simp only [V0, Matrix.mul_assoc]
        _ = blockDiag2 A B := by rw [hQ2l, hQ1l, Matrix.one_mul, Matrix.mul_one]
    have hV0h_Q : Q1ᴴ * V0ᴴ * Q2 = blockDiag2 Aᴴ Bᴴ := by
      have h := congrArg Matrix.conjTranspose hV0_Q
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        blockDiag2_conjTranspose, Matrix.mul_assoc] using h
    have hPp1_in : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
      calc Q1ᴴ * Pp1 * Q1 = (Q1ᴴ * Q1) * blockDiag2 1 0 * (Q1ᴴ * Q1) := by simp only [hPp1_Q1, Matrix.mul_assoc]
        _ = blockDiag2 1 0 := by rw [hQ1l, Matrix.one_mul, Matrix.mul_one]
    have hPm1_in : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
      calc Q1ᴴ * Pm1 * Q1 = (Q1ᴴ * Q1) * blockDiag2 0 1 * (Q1ᴴ * Q1) := by simp only [hPm1_Q1, Matrix.mul_assoc]
        _ = blockDiag2 0 1 := by rw [hQ1l, Matrix.one_mul, Matrix.mul_one]
    have hWh_in : Q1ᴴ * Wᴴ * Q1 = blockDiag2 (star μ1 • matY2) (star μ2 • matY2) := by
      calc Q1ᴴ * Wᴴ * Q1 = (Q1ᴴ * Q1) * blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * (Q1ᴴ * Q1) := by
            simp only [hWh, Matrix.mul_assoc]
        _ = blockDiag2 (star μ1 • matY2) (star μ2 • matY2) := by rw [hQ1l, Matrix.one_mul, Matrix.mul_one]
    have hTermA : Q2ᴴ * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * Q2 =
        blockDiag2 A 0 * (Q1ᴴ * Q2) * blockDiag2 (star μ1 • (A * matY2 * Aᴴ)) 0 *
          (Q2ᴴ * Q1) * blockDiag2 0 (star μ2 • (matY2 * Bᴴ)) := by
      have h1 : Q2ᴴ * V0 * Pp1 * Q1 = blockDiag2 A 0 := by
        calc Q2ᴴ * V0 * Pp1 * Q1 = (Q2ᴴ * V0 * Q1) * (Q1ᴴ * Pp1 * Q1) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul]
          _ = blockDiag2 A B * blockDiag2 1 0 := by rw [hV0_Q, hPp1_in]
          _ = blockDiag2 A 0 := by rw [blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
      have h2 : Q2ᴴ * V0 * Pp1 * Wᴴ * V0ᴴ * Q2 = blockDiag2 (star μ1 • (A * matY2 * Aᴴ)) 0 := by
        calc Q2ᴴ * V0 * Pp1 * Wᴴ * V0ᴴ * Q2
            = (Q2ᴴ * V0 * Pp1 * Q1) * (Q1ᴴ * Wᴴ * Q1) * (Q1ᴴ * V0ᴴ * Q2) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
                  ← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul]
          _ = blockDiag2 A 0 * blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * blockDiag2 Aᴴ Bᴴ := by
              rw [h1, hWh_in, hV0h_Q]
          _ = blockDiag2 (star μ1 • (A * matY2 * Aᴴ)) 0 := by
              rw [blockDiag2_mul, blockDiag2_mul]
              simp only [Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, smul_zero]
      have h3 : Q1ᴴ * Wᴴ * Pm1 * V0ᴴ * Q2 = blockDiag2 0 (star μ2 • (matY2 * Bᴴ)) := by
        calc Q1ᴴ * Wᴴ * Pm1 * V0ᴴ * Q2
            = (Q1ᴴ * Wᴴ * Q1) * (Q1ᴴ * Pm1 * Q1) * (Q1ᴴ * V0ᴴ * Q2) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
                  ← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul]
          _ = blockDiag2 (star μ1 • matY2) (star μ2 • matY2) * blockDiag2 0 1 * blockDiag2 Aᴴ Bᴴ := by
              rw [hWh_in, hPm1_in, hV0h_Q]
          _ = blockDiag2 0 (star μ2 • (matY2 * Bᴴ)) := by
              rw [blockDiag2_mul, blockDiag2_mul]
              simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.smul_mul]
      calc Q2ᴴ * (V0 * Pp1 * V0 * Pp1 * Wᴴ * V0ᴴ * Wᴴ * Pm1 * V0ᴴ) * Q2
          = (Q2ᴴ * V0 * Pp1 * Q1) * (Q1ᴴ * Q2) * (Q2ᴴ * V0 * Pp1 * Wᴴ * V0ᴴ * Q2) * (Q2ᴴ * Q1) *
              (Q1ᴴ * Wᴴ * Pm1 * V0ᴴ * Q2) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul,
              ← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul,
              ← Matrix.mul_assoc Q2 Q2ᴴ, hQ2r, Matrix.one_mul,
              ← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul]
        _ = blockDiag2 A 0 * (Q1ᴴ * Q2) * blockDiag2 (star μ1 • (A * matY2 * Aᴴ)) 0 *
              (Q2ᴴ * Q1) * blockDiag2 0 (star μ2 • (matY2 * Bᴴ)) := by
            rw [h1, h2, h3]
    have hTermB_tr : trBlock2 (Q2ᴴ * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * Q2) = 0 := by
      have hLeft : Q2ᴴ * V0 * Pm1 = blockDiag2 0 B * Q1ᴴ := by
        calc Q2ᴴ * V0 * Pm1 = (Q2ᴴ * V0 * Q1) * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Q1 Q1ᴴ, hQ1r, Matrix.one_mul, Matrix.mul_one]
          _ = blockDiag2 A B * blockDiag2 0 1 * Q1ᴴ := by rw [hV0_Q, hPm1_in]
          _ = blockDiag2 0 B * Q1ᴴ := by rw [blockDiag2_mul, Matrix.mul_zero, Matrix.mul_one]
      have hTopZero : ∀ (X : CMatrix (Fin 4) (Fin 4)) (r : Fin 2) (c : Fin 4),
          (blockDiag2 (0 : CMatrix (Fin 2) (Fin 2)) B * X) (Fin.castAdd 2 r) c = 0 := by
        intro X r c; fin_cases r <;> simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]
      have hRe : Q2ᴴ * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * Q2 =
          blockDiag2 0 B * (Q1ᴴ * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ * Q2) := by
        calc Q2ᴴ * (V0 * Pm1 * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ) * Q2
            = (Q2ᴴ * V0 * Pm1) * (W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ * Q2) := by simp only [Matrix.mul_assoc]
          _ = blockDiag2 0 B * (Q1ᴴ * W * V0 * Pm1 * Wᴴ * V0ᴴ * Pp1 * V0ᴴ * Q2) := by
              rw [hLeft]; simp only [Matrix.mul_assoc]
      rw [hRe]; ext i j; fin_cases i <;> fin_cases j
      · simpa [trBlock2] using hTopZero _ 0 2
      · simpa [trBlock2] using hTopZero _ 0 3
      · simpa [trBlock2] using hTopZero _ 1 2
      · simpa [trBlock2] using hTopZero _ 1 3
    have hTrAdd : ∀ X Y : CMatrix (Fin 4) (Fin 4), trBlock2 (X + Y) = trBlock2 X + trBlock2 Y := by
      intro X Y; ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2]
    have hTrSmul : ∀ (c : ℂ) (X : CMatrix (Fin 4) (Fin 4)), trBlock2 (c • X) = c • trBlock2 X := by
      intro c X; ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2]
    rw [hR01_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, hTrAdd, hTrSmul, hTrSmul, hTermB_tr, smul_zero, add_zero,
      hTermA, hQ21, hQ12, trBlock2_rotQ4_sandwich]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  -- Simplify `A * (A * matY2 * Aᴴ) * matY2 * Bᴴ = (ε * star κ) • matY2`!
  have hProd_Y2 : A * (A * matY2 * Aᴴ) * matY2 * Bᴴ = (ε * star κ) • matY2 := by
    have hBh : Bᴴ = star κ • (Aᴴ * matY2) := by
      rw [hB_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, matY2_herm.eq]
    rw [hA_Y2, hBh]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc matY2 matY2, matY2_sq, Matrix.one_mul,
      ← Matrix.mul_assoc A Aᴴ, hAr, Matrix.one_mul, mul_comm]
  have hR01_rhs : trBlock2 (Q2ᴴ * (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ) * Q2) = lamR • 1 := by
    rw [hR01_lam, Matrix.mul_smul, Matrix.smul_mul, tiltedQ_conj_tiltedGtPerp cs sn ca2 sa2 hcs hca2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [trBlock2, blockSwap4]
  -- Equate `const • matY2 = lamR • 1` (`const ≠ 0`)!
  have hEq : (-(α * α * α * β * (ch : ℂ) * (sh : ℂ) * star μ1 * star μ2) * (ε * star κ)) • matY2 =
      lamR • (1 : CMatrix (Fin 2) (Fin 2)) := by
    have h1 := hR01_tr.symm.trans hR01_rhs
    rw [hProd_Y2, smul_smul] at h1
    exact h1
  have h01 := congrFun (congrFun hEq 0) 1
  have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα_n
  have hβ_ne : β ≠ 0 := fun h0 => by simp [h0] at hβ_n
  have hμ1_ne : μ1 ≠ 0 := fun h0 => by simp [h0] at hμ1_n
  have hμ2_ne : μ2 ≠ 0 := fun h0 => by simp [h0] at hμ2_n
  have hch_ne : ch ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hch_sh_ne
  have hsh_ne : sh ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hch_sh_ne
  simp [matY2, hα_ne, hβ_ne, hch_ne, hsh_ne, hμ1_ne, hμ2_ne, hε_ne, hκ_ne] at h01

/-! ### Section 1C: Complete R1 Same-Tilt Lock (`weightedSignedC4_alpha_tilted_same_tilt_forced`) -/

/-- Upper `Fin 2` slice of a `Fin 4` vector. -/
def topVec2 (v : Fin 4 → ℂ) : Fin 2 → ℂ := fun i => v (Fin.castAdd 2 i)

/-- Lower `Fin 2` slice of a `Fin 4` vector. -/
def botVec2 (v : Fin 4 → ℂ) : Fin 2 → ℂ := fun i => v (Fin.natAdd 2 i)

theorem topBlock2_ketBra (v : Fin 4 → ℂ) :
    topBlock2 (ketBra v v) = ketBra (topVec2 v) (topVec2 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem botBlock2_ketBra (v : Fin 4 → ℂ) :
    botBlock2 (ketBra v v) = ketBra (botVec2 v) (botVec2 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem topBlock2_add (X Y : CMatrix (Fin 4) (Fin 4)) :
    topBlock2 (X + Y) = topBlock2 X + topBlock2 Y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem botBlock2_add (X Y : CMatrix (Fin 4) (Fin 4)) :
    botBlock2 (X + Y) = botBlock2 X + botBlock2 Y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem topBlock2_smul (c : ℂ) (X : CMatrix (Fin 4) (Fin 4)) :
    topBlock2 (c • X) = c • topBlock2 X := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem botBlock2_smul (c : ℂ) (X : CMatrix (Fin 4) (Fin 4)) :
    botBlock2 (c • X) = c • botBlock2 X := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ketBra_conj_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (U : CMatrix n n) (v : n → ℂ) :
    U * ketBra v v * Uᴴ = ketBra (U.mulVec v) (U.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem star_row_eq_conjTranspose_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : CMatrix n n) (k : n) :
    (fun m => star (M k m)) = Mᴴ.mulVec (Pi.single k 1) := by
  ext m
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]

theorem ketBra_phase_inv {n : Type*} (c : ℂ) (v : n → ℂ) (hc : star c * c = 1) :
    ketBra (c • v) (c • v) = ketBra v v := by
  ext i j
  simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  calc c * v i * (star c * star (v j)) = (star c * c) * (v i * star (v j)) := by ring
    _ = v i * star (v j) := by rw [hc, one_mul]

theorem ketBra_blockDiag2_top_comm_Zbip (X : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    ketBra ((blockDiag2 X 0).mulVec w) ((blockDiag2 X 0).mulVec w) * weightedSignedC4Zbip =
    weightedSignedC4Zbip * ketBra ((blockDiag2 X 0).mulVec w) ((blockDiag2 X 0).mulVec w) := by
  have hv : ∀ i : Fin 4, i = 2 ∨ i = 3 → (blockDiag2 X 0).mulVec w i = 0 := by
    intro i hi; rcases hi with rfl | rfl <;>
      simp [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    weightedSignedC4Zbip, Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [hv 2 (Or.inl rfl), hv 3 (Or.inr rfl)]

theorem ketBra_blockDiag2_bot_comm_Zbip (Y : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    ketBra ((blockDiag2 0 Y).mulVec w) ((blockDiag2 0 Y).mulVec w) * weightedSignedC4Zbip =
    weightedSignedC4Zbip * ketBra ((blockDiag2 0 Y).mulVec w) ((blockDiag2 0 Y).mulVec w) := by
  have hv : ∀ i : Fin 4, i = 0 ∨ i = 1 → (blockDiag2 0 Y).mulVec w i = 0 := by
    intro i hi; rcases hi with rfl | rfl <;>
      simp [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    weightedSignedC4Zbip, Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [hv 0 (Or.inl rfl), hv 1 (Or.inr rfl)]

theorem topVec2_blockDiag2_top (X : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    topVec2 ((blockDiag2 X 0).mulVec w) = X.mulVec (topVec2 w) := by
  ext i; fin_cases i <;>
    simp [topVec2, blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

theorem topVec2_blockDiag2_bot (Y : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    topVec2 ((blockDiag2 0 Y).mulVec w) = 0 := by
  ext i; fin_cases i <;>
    simp [topVec2, blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem botVec2_blockDiag2_top (X : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    botVec2 ((blockDiag2 X 0).mulVec w) = 0 := by
  ext i; fin_cases i <;>
    simp [botVec2, blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem botVec2_blockDiag2_bot (Y : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ) :
    botVec2 ((blockDiag2 0 Y).mulVec w) = Y.mulVec (botVec2 w) := by
  ext i; fin_cases i <;>
    simp [botVec2, blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

theorem vecIP_unitary_mulVec (U : CMatrix (Fin 2) (Fin 2)) (hUl : Uᴴ * U = 1) (w : Fin 2 → ℂ) :
    vecIP (U.mulVec w) (U.mulVec w) = vecIP w w := by
  calc vecIP (U.mulVec w) (U.mulVec w)
      = dotProduct (star w) ((Uᴴ * U).mulVec w) := by
        simp [vecIP, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two]; ring
    _ = vecIP w w := by rw [hUl, Matrix.one_mulVec]; rfl

theorem vecIP_unitary_mulVec₂ (U : CMatrix (Fin 2) (Fin 2)) (hUl : Uᴴ * U = 1) (u v : Fin 2 → ℂ) :
    vecIP (U.mulVec u) (U.mulVec v) = vecIP u v := by
  have h1 : vecIP (U.mulVec u) (U.mulVec v) = dotProduct (star u) ((Uᴴ * U).mulVec v) := by
    simp [vecIP, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]; ring
  rw [h1, hUl, Matrix.one_mulVec]; rfl

theorem dotProduct_conj_mulVec_AWAh (A W : CMatrix (Fin 2) (Fin 2)) (y : Fin 2 → ℂ) :
    dotProduct (star y) ((A * W * Aᴴ).mulVec y) = vecIP ((Wᴴ * Aᴴ).mulVec y) (Aᴴ.mulVec y) := by
  simp [vecIP, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]; ring

theorem tiltedQ_topVec2_norms_ne_zero (cs sn ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hca : ca ≠ 0) (hsa : sa ≠ 0) :
    let Q := tiltedQ cs sn ca sa
    vecIP (topVec2 (Qᴴ.mulVec (Pi.single 0 1))) (topVec2 (Qᴴ.mulVec (Pi.single 0 1))) ≠ 0 ∧
    vecIP (topVec2 (Qᴴ.mulVec (Pi.single 1 1))) (topVec2 (Qᴴ.mulVec (Pi.single 1 1))) ≠ 0 ∧
    vecIP (topVec2 (Qᴴ.mulVec (Pi.single 2 1))) (topVec2 (Qᴴ.mulVec (Pi.single 2 1))) ≠ 0 := by
  intro Q
  have hQt : Qᴴ = Qᵀ := tiltedQ_conjTranspose cs sn ca sa
  refine ⟨?_, ?_, ?_⟩
  · rw [hQt]; simp [Q, topVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, hca]
  · rw [hQt]; simp [Q, topVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, hca]
  · rw [hQt]
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hsaC : (sa : ℂ) ≠ 0 := by exact_mod_cast hsa
    simp [Q, topVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    intro h0
    have hsq : (sa : ℂ) ^ 2 = 0 := by linear_combination h0 - (sa : ℂ) ^ 2 * hcsC
    exact pow_ne_zero 2 hsaC hsq

theorem tiltedQ_botVec2_norms_ne_zero (cs sn ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hca : ca ≠ 0) (hsa : sa ≠ 0) :
    let Q := tiltedQ cs sn ca sa
    vecIP (botVec2 (Qᴴ.mulVec (Pi.single 0 1))) (botVec2 (Qᴴ.mulVec (Pi.single 0 1))) ≠ 0 ∧
    vecIP (botVec2 (Qᴴ.mulVec (Pi.single 1 1))) (botVec2 (Qᴴ.mulVec (Pi.single 1 1))) ≠ 0 ∧
    vecIP (botVec2 (Qᴴ.mulVec (Pi.single 2 1))) (botVec2 (Qᴴ.mulVec (Pi.single 2 1))) ≠ 0 := by
  intro Q
  have hQt : Qᴴ = Qᵀ := tiltedQ_conjTranspose cs sn ca sa
  refine ⟨?_, ?_, ?_⟩
  · rw [hQt]; simp [Q, botVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, hsa]
  · rw [hQt]; simp [Q, botVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two, hsa]
  · rw [hQt]
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hcaC : (ca : ℂ) ≠ 0 := by exact_mod_cast hca
    simp [Q, botVec2, vecIP, tiltedQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    intro h0
    have hsq : (ca : ℂ) ^ 2 = 0 := by linear_combination h0 - (ca : ℂ) ^ 2 * hcsC
    exact pow_ne_zero 2 hcaC hsq

theorem quad_blockDiag2_top_eq (Q : CMatrix (Fin 4) (Fin 4)) (M : CMatrix (Fin 2) (Fin 2)) (k : Fin 4) :
    (Q * blockDiag2 M 0 * Qᴴ) k k =
      dotProduct (star (topVec2 (Qᴴ.mulVec (Pi.single k 1))))
        (M.mulVec (topVec2 (Qᴴ.mulVec (Pi.single k 1)))) := by
  have hQh : ∀ i j : Fin 4, Qᴴ i j = star (Q j i) := fun _ _ => rfl
  simp only [topVec2, dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, blockDiag2,
    Fin.sum_univ_four, Fin.sum_univ_two, hQh, Pi.single_apply]
  fin_cases k <;> simp <;> ring

theorem quad_blockDiag2_bot_eq (Q : CMatrix (Fin 4) (Fin 4)) (M : CMatrix (Fin 2) (Fin 2)) (k : Fin 4) :
    (Q * blockDiag2 0 M * Qᴴ) k k =
      dotProduct (star (botVec2 (Qᴴ.mulVec (Pi.single k 1))))
        (M.mulVec (botVec2 (Qᴴ.mulVec (Pi.single k 1)))) := by
  have hQh : ∀ i j : Fin 4, Qᴴ i j = star (Q j i) := fun _ _ => rfl
  simp only [botVec2, dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, blockDiag2,
    Fin.sum_univ_four, Fin.sum_univ_two, hQh, Pi.single_apply]
  fin_cases k <;> simp <;> ring

theorem blockDiag2_smul_add_one (a b : ℂ) :
    a • blockDiag2 1 0 + b • blockDiag2 0 1 = blockDiag2 (a • 1) (b • 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

theorem half_one_add_Zbip_eq_blockDiag2 :
    ((1 / 2 : ℝ) : ℂ) • ((1 : CMatrix (Fin 4) (Fin 4)) + weightedSignedC4Zbip) = blockDiag2 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring

theorem half_one_sub_Zbip_eq_blockDiag2 :
    ((1 / 2 : ℝ) : ℂ) • ((1 : CMatrix (Fin 4) (Fin 4)) - weightedSignedC4Zbip) = blockDiag2 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring

theorem topBlock2_blockDiag2 (A B : CMatrix (Fin 2) (Fin 2)) :
    topBlock2 (blockDiag2 A B) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem botBlock2_blockDiag2 (A B : CMatrix (Fin 2) (Fin 2)) :
    botBlock2 (blockDiag2 A B) = B := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **5-Line `2 × 2` Rank-2 Equal-Norm Orthogonality Lemma:**
If `(p0 : ℂ) • |u⟩⟨u| + (p1 : ℂ) • |v⟩⟨v| = a • I_2` with `p0, p1 > 0, p0 + p1 = 1`
and `vecIP u u = vecIP v v = r` (`r ≠ 0`), then `vecIP v u = 0`, `p0 = 1 / 2`, `p1 = 1 / 2`! -/
theorem two_rank1_equal_norm_2x2_orth
    (p0 p1 : ℝ) (_hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (u v : Fin 2 → ℂ) (r a : ℂ) (hr : r ≠ 0)
    (hu : vecIP u u = r) (hv : vecIP v v = r)
    (hEq : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v = a • (1 : CMatrix (Fin 2) (Fin 2))) :
    vecIP v u = 0 ∧ p0 = 1 / 2 ∧ p1 = 1 / 2 := by
  have hTr : r = 2 * a := by
    have h := congrArg Matrix.trace hEq
    have hTrKB : ∀ w : Fin 2 → ℂ, Matrix.trace (ketBra w w) = vecIP w w := fun w => by
      simp [Matrix.trace, Matrix.diag, ketBra, Matrix.vecMulVec_apply, vecIP, Fin.sum_univ_two,
        mul_comm]
    simp only [Matrix.trace_add, Matrix.trace_smul, hTrKB, hu, hv, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat] at h
    have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
    linear_combination h - r * hSumC
  have ha_ne : a ≠ 0 := fun h0 => hr (by rw [hTr, h0, mul_zero])
  have hp1C : (p1 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp1
  let uPerp : Fin 2 → ℂ := orthQubitVec u
  have huPerp_orth : vecIP uPerp u = 0 := by
    simp [uPerp, orthQubitVec, vecIP, Fin.sum_univ_two]; ring
  have huPerp_norm : vecIP uPerp uPerp = r := by
    have h := orthQubitVec_norm_eq u
    simpa [uPerp, hu] using h
  have hQuad : ∀ x y : Fin 2 → ℂ,
      dotProduct (star x) ((((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v)).mulVec y) =
      (p0 : ℂ) * vecIP x u * vecIP u y + (p1 : ℂ) * vecIP x v * vecIP v y := fun x y => by
    simp [dotProduct, Matrix.mulVec, ketBra, Matrix.vecMulVec_apply, vecIP, Fin.sum_univ_two]
    ring
  have hQuadR : ∀ x y : Fin 2 → ℂ,
      dotProduct (star x) ((a • (1 : CMatrix (Fin 2) (Fin 2))).mulVec y) = a * vecIP x y := fun x y => by
    simp [dotProduct, Matrix.mulVec, vecIP, Fin.sum_univ_two]; ring
  have hOff : (p1 : ℂ) * vecIP uPerp v * vecIP v u = 0 := by
    have h1 := congrArg (fun M => dotProduct (star uPerp) (M.mulVec u)) hEq
    dsimp only at h1
    rw [hQuad, hQuadR, huPerp_orth, mul_zero, zero_mul, zero_add, mul_zero] at h1
    exact h1
  have hDiagPerp : (p1 : ℂ) * vecIP uPerp v * vecIP v uPerp = a * r := by
    have h1 := congrArg (fun M => dotProduct (star uPerp) (M.mulVec uPerp)) hEq
    dsimp only at h1
    rw [hQuad, hQuadR, huPerp_orth, mul_zero, zero_mul, zero_add, huPerp_norm] at h1
    exact h1
  have hvPerp_ne : vecIP uPerp v ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hDiagPerp
    exact mul_ne_zero ha_ne hr hDiagPerp.symm
  have hIP0 : vecIP v u = 0 :=
    (mul_eq_zero.mp hOff).resolve_left (mul_ne_zero hp1C hvPerp_ne)
  have hDiagU : (p0 : ℂ) * r * r = a * r := by
    have h1 := congrArg (fun M => dotProduct (star u) (M.mulVec u)) hEq
    dsimp only at h1
    rw [hQuad, hQuadR, hu, hIP0, mul_zero, add_zero] at h1
    exact h1
  have hp0C : (p0 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have h2 : (2 * (p0 : ℂ) - 1) * (r * r) = 0 := by
      linear_combination 2 * hDiagU - r * hTr
    have h3 : 2 * (p0 : ℂ) - 1 = 0 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hr hr)
    push_cast; linear_combination h3 / 2
  have hp0_eq : p0 = 1 / 2 := by exact_mod_cast hp0C
  exact ⟨hIP0, hp0_eq, by linarith⟩

/-- **Modular Helper 1 (`POP(g)` ⇒ `A * W1 * Aᴴ = lam1 • matY2` for `st1 ≠ 0, st2 ≠ 0`):** -/
theorem tilted_pop_forces_AW1_eq_smul_Y2
    (cs sn ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca1_ne : ca1 ≠ 0) (hsa1_ne : sa1 ≠ 0)
    (_hca2 : ca2 ^ 2 + sa2 ^ 2 = 1) (hca2_ne : ca2 ≠ 0) (hsa2_ne : sa2 ≠ 0)
    (A B W1 W2 : CMatrix (Fin 2) (Fin 2))
    (hAl : Aᴴ * A = 1) (hAr : A * Aᴴ = 1) (hW1l : W1ᴴ * W1 = 1) (hW1r : W1 * W1ᴴ = 1)
    (α β : ℂ) (hα_n : star α * α = 1) (hβ_n : star β * β = 1)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (hB00 : gBlk g 0 0 = α • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0))
    (hB10 : gBlk g 1 0 = β • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1))
    (hB01 : gBlk g 0 1 = (-star β) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hB11 : gBlk g 1 1 = (star α) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    ∃ lam1 : ℂ, star lam1 * lam1 = 1 ∧ A * W1 * Aᴴ = lam1 • matY2 := by
  let Q1 := tiltedQ cs sn ca1 sa1; let Q2 := tiltedQ cs sn ca2 sa2
  have hQ1l := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
  let Pp1 := tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0
  let Pm1 := tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1
  let Gt1 := tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1)
  have hst1' : 2 * ca1 * sa1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hca1_ne) hsa1_ne
  have hPp1_in : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    calc Q1ᴴ * Pp1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 + Q1ᴴ * Gt1 * Q1) := by
          simp only [Pp1, Gt1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ1l, hZ]
      _ = blockDiag2 1 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
  have hPm1_in : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    calc Q1ᴴ * Pm1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 - Q1ᴴ * Gt1 * Q1) := by
          simp only [Pm1, Gt1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ1l, hZ]
      _ = blockDiag2 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, weightedSignedC4Zbip] <;> ring
  have hPp1_Q1 : Pp1 = Q1 * blockDiag2 1 0 * Q1ᴴ := by
    calc Pp1 = (Q1 * Q1ᴴ) * Pp1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pp1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 1 0 * Q1ᴴ := by rw [hPp1_in]
  have hPm1_Q1 : Pm1 = Q1 * blockDiag2 0 1 * Q1ᴴ := by
    calc Pm1 = (Q1 * Q1ᴴ) * Pm1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 0 1 * Q1ᴴ := by rw [hPm1_in]
  have hStep : ∀ k : Fin 4,
      let yk : Fin 2 → ℂ := topVec2 (Q2ᴴ.mulVec (Pi.single k 1))
      vecIP yk yk ≠ 0 →
      (Q2 * blockDiag2 (A * W1 * Aᴴ) 0 * Q2ᴴ) k k = 0 := by
    intro k yk hyk_ne
    let Dk := (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                          ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
              (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                          ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))
    have hQ1_00 : Q1ᴴ.mulVec (fun m => star (gBlk g 0 0 k m)) =
        (star α) • (blockDiag2 Aᴴ 0 * Q2ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hB00, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, (tiltedP_herm cs sn _ _ 0).eq, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q1ᴴ * (Pp1 * (Q2 * blockDiag2 A B * Q1ᴴ)ᴴ)
          = (Q1ᴴ * Pp1 * Q1) * blockDiag2 Aᴴ Bᴴ * Q2ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              blockDiag2_conjTranspose, Matrix.mul_assoc]
        _ = blockDiag2 Aᴴ 0 * Q2ᴴ := by rw [hPp1_in, blockDiag2_mul, Matrix.one_mul, Matrix.zero_mul]
    have hQ1_10 : Q1ᴴ.mulVec (fun m => star (gBlk g 1 0 k m)) =
        (star β) • (blockDiag2 0 Bᴴ * Q2ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hB10, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, (tiltedP_herm cs sn _ _ 1).eq, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q1ᴴ * (Pm1 * (Q2 * blockDiag2 A B * Q1ᴴ)ᴴ)
          = (Q1ᴴ * Pm1 * Q1) * blockDiag2 Aᴴ Bᴴ * Q2ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              blockDiag2_conjTranspose, Matrix.mul_assoc]
        _ = blockDiag2 0 Bᴴ * Q2ᴴ := by rw [hPm1_in, blockDiag2_mul, Matrix.zero_mul, Matrix.one_mul]
    have hQ1_01 : Q1ᴴ.mulVec (fun m => star (gBlk g 0 1 k m)) =
        (-β) • (blockDiag2 0 (W2ᴴ * Bᴴ) * Q2ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hB01, Matrix.conjTranspose_smul, star_neg, star_star,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q1ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pm1 * (Q1 * blockDiag2 W1 W2 * Q1ᴴ))ᴴ
          = (Q1ᴴ * Q1) * blockDiag2 W1ᴴ W2ᴴ * (Q1ᴴ * Pm1 * Q1) * blockDiag2 Aᴴ Bᴴ * Q2ᴴ := by
            have hPm1h : Pm1ᴴ = Pm1 := (tiltedP_herm cs sn _ _ 1).eq
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hPm1h, blockDiag2_conjTranspose, Matrix.mul_assoc]
        _ = blockDiag2 0 (W2ᴴ * Bᴴ) * Q2ᴴ := by
            rw [hQ1l, Matrix.one_mul, hPm1_in, blockDiag2_mul, blockDiag2_mul,
              Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul]
    have hQ1_11 : Q1ᴴ.mulVec (fun m => star (gBlk g 1 1 k m)) =
        α • (blockDiag2 (W1ᴴ * Aᴴ) 0 * Q2ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hB11, Matrix.conjTranspose_smul, star_star,
        Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q1ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pp1 * (Q1 * blockDiag2 W1 W2 * Q1ᴴ))ᴴ
          = (Q1ᴴ * Q1) * blockDiag2 W1ᴴ W2ᴴ * (Q1ᴴ * Pp1 * Q1) * blockDiag2 Aᴴ Bᴴ * Q2ᴴ := by
            have hPp1h : Pp1ᴴ = Pp1 := (tiltedP_herm cs sn _ _ 0).eq
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              hPp1h, blockDiag2_conjTranspose, Matrix.mul_assoc]
        _ = blockDiag2 (W1ᴴ * Aᴴ) 0 * Q2ᴴ := by
            rw [hQ1l, Matrix.one_mul, hPp1_in, blockDiag2_mul, blockDiag2_mul,
              Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
    have hα_n' : star (star α) * star α = 1 := by rw [star_star, mul_comm]; exact hα_n
    have hβ_n' : star (star β) * star β = 1 := by rw [star_star, mul_comm]; exact hβ_n
    have hnβ_n : star (-β) * (-β) = 1 := by rw [star_neg, neg_mul_neg]; exact hβ_n
    have hQ1_Dk : Q1ᴴ * Dk * Q1 =
        (p0 : ℂ) • (ketBra ((blockDiag2 Aᴴ 0 * Q2ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 Aᴴ 0 * Q2ᴴ).mulVec (Pi.single k 1)) +
                    ketBra ((blockDiag2 0 Bᴴ * Q2ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 0 Bᴴ * Q2ᴴ).mulVec (Pi.single k 1))) +
        (p1 : ℂ) • (ketBra ((blockDiag2 0 (W2ᴴ * Bᴴ) * Q2ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 0 (W2ᴴ * Bᴴ) * Q2ᴴ).mulVec (Pi.single k 1)) +
                    ketBra ((blockDiag2 (W1ᴴ * Aᴴ) 0 * Q2ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 (W1ᴴ * Aᴴ) 0 * Q2ᴴ).mulVec (Pi.single k 1))) := by
      simp only [Dk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hQ1h : Q1 = (Q1ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose Q1).symm
      nth_rw 2 [hQ1h]; nth_rw 4 [hQ1h]; nth_rw 6 [hQ1h]; nth_rw 8 [hQ1h]
      rw [ketBra_conj_mulVec, ketBra_conj_mulVec, ketBra_conj_mulVec, ketBra_conj_mulVec,
        hQ1_00, hQ1_10, hQ1_01, hQ1_11,
        ketBra_phase_inv (star α) _ hα_n', ketBra_phase_inv (star β) _ hβ_n',
        ketBra_phase_inv (-β) _ hnβ_n, ketBra_phase_inv α _ hα_n]
    have hDk_comm : Dk * Gt1 = Gt1 * Dk := by
      have hCommZ : (Q1ᴴ * Dk * Q1) * weightedSignedC4Zbip = weightedSignedC4Zbip * (Q1ᴴ * Dk * Q1) := by
        rw [hQ1_Dk]
        simp only [← Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, ketBra_blockDiag2_top_comm_Zbip, ketBra_blockDiag2_bot_comm_Zbip]
      have hZ1 := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
      have hGt1_Q : Gt1 = Q1 * weightedSignedC4Zbip * Q1ᴴ := by
        calc Gt1 = (Q1 * Q1ᴴ) * Gt1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
          _ = Q1 * (Q1ᴴ * Gt1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q1 * weightedSignedC4Zbip * Q1ᴴ := by rw [hZ1]
      calc Dk * Gt1 = (Q1 * Q1ᴴ) * Dk * (Q1 * weightedSignedC4Zbip * Q1ᴴ) := by
            rw [hQ1r, Matrix.one_mul, ← hGt1_Q]
        _ = Q1 * ((Q1ᴴ * Dk * Q1) * weightedSignedC4Zbip) * Q1ᴴ := by simp only [Matrix.mul_assoc]
        _ = Q1 * (weightedSignedC4Zbip * (Q1ᴴ * Dk * Q1)) * Q1ᴴ := by rw [hCommZ]
        _ = (Q1 * weightedSignedC4Zbip * Q1ᴴ) * Dk * (Q1 * Q1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Gt1 * Dk := by rw [← hGt1_Q, hQ1r, Matrix.mul_one]
    obtain ⟨ak, bk, hDk_scal⟩ := weightedSignedC4_tilted_commutant_in_L cs sn _ _ hcs_ne hsn_ne hst1'
      Dk (hPop k) hDk_comm
    have hTopRHS : topBlock2 (Q1ᴴ * Dk * Q1) = ak • (1 : CMatrix (Fin 2) (Fin 2)) := by
      have h1 : Q1ᴴ * Dk * Q1 = blockDiag2 (ak • 1) (bk • 1) := by
        rw [hDk_scal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        change ak • (Q1ᴴ * Pp1 * Q1) + bk • (Q1ᴴ * Pm1 * Q1) = blockDiag2 (ak • 1) (bk • 1)
        rw [hPp1_in, hPm1_in, blockDiag2_smul_add_one]
      rw [h1, topBlock2_blockDiag2]
    have hTopLHS : topBlock2 (Q1ᴴ * Dk * Q1) =
        (p0 : ℂ) • ketBra (Aᴴ.mulVec yk) (Aᴴ.mulVec yk) +
        (p1 : ℂ) • ketBra ((W1ᴴ * Aᴴ).mulVec yk) ((W1ᴴ * Aᴴ).mulVec yk) := by
      rw [hQ1_Dk, topBlock2_add, topBlock2_smul, topBlock2_smul, topBlock2_add, topBlock2_add,
        topBlock2_ketBra, topBlock2_ketBra, topBlock2_ketBra, topBlock2_ketBra]
      simp only [← Matrix.mulVec_mulVec, topVec2_blockDiag2_top, topVec2_blockDiag2_bot]
      have hkb0 : ketBra (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ) = 0 := by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      rw [hkb0, add_zero, zero_add]
    have hW1A_l : (W1ᴴ * Aᴴ)ᴴ * (W1ᴴ * Aᴴ) = 1 := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W1 W1ᴴ, hW1r, Matrix.one_mul, hAr]
    have hOrth := (two_rank1_equal_norm_2x2_orth p0 p1 hp0 hp1 hpSum
      (Aᴴ.mulVec yk) ((W1ᴴ * Aᴴ).mulVec yk) (vecIP yk yk) ak hyk_ne
      (vecIP_unitary_mulVec Aᴴ (by rwa [Matrix.conjTranspose_conjTranspose]) yk)
      (vecIP_unitary_mulVec (W1ᴴ * Aᴴ) hW1A_l yk)
      (hTopLHS.symm.trans hTopRHS)).1
    have hQuadEq : (Q2 * blockDiag2 (A * W1 * Aᴴ) 0 * Q2ᴴ) k k =
        vecIP ((W1ᴴ * Aᴴ).mulVec yk) (Aᴴ.mulVec yk) := by
      rw [quad_blockDiag2_top_eq]
      exact dotProduct_conj_mulVec_AWAh A W1 yk
    rw [hQuadEq]; exact hOrth
  obtain ⟨hY0, hY1, hY2⟩ := tiltedQ_topVec2_norms_ne_zero cs sn ca2 sa2 hcs hca2_ne hsa2_ne
  have hAW1_diag := (tiltedQ_diag_vanish_top_bot cs sn ca2 sa2 hcs_ne hsn_ne (A * W1 * Aᴴ)).1 hca2_ne
    (hStep 0 hY0) (hStep 1 hY1)
  have hAW1_skew := (tiltedQ_diag_vanish_top_bot cs sn ca2 sa2 hcs_ne hsn_ne (A * W1 * Aᴴ)).2.1 hsa2_ne
    hAW1_diag.1 hAW1_diag.2 (hStep 2 hY2)
  have hAW1_unit : (A * W1 * Aᴴ)ᴴ * (A * W1 * Aᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hAl, Matrix.one_mul, ← Matrix.mul_assoc W1ᴴ W1, hW1l,
      Matrix.one_mul, hAr]
  exact mat2_zero_diag_skew_unitary_eq_smul_Y2 (A * W1 * Aᴴ) hAW1_unit hAW1_diag.1 hAW1_diag.2 hAW1_skew

/-- **Modular Helper 2 (`POP(gᴴ)` ⇒ `W1 = μ1 • matY2 ∧ W2 = μ2 • matY2` for `st1 ≠ 0, st2 ≠ 0`):** -/
theorem tilted_popAdj_forces_W_eq_smul_Y2
    (cs sn ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca1_ne : ca1 ≠ 0) (hsa1_ne : sa1 ≠ 0)
    (hca2 : ca2 ^ 2 + sa2 ^ 2 = 1) (hca2_ne : ca2 ≠ 0) (hsa2_ne : sa2 ≠ 0)
    (A B W1 W2 : CMatrix (Fin 2) (Fin 2))
    (hAl : Aᴴ * A = 1) (hBl : Bᴴ * B = 1) (hW1l : W1ᴴ * W1 = 1) (hW2l : W2ᴴ * W2 = 1)
    (α β : ℂ) (hα_n : star α * α = 1) (hβ_n : star β * β = 1)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (hB00 : gBlk g 0 0 = α • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0))
    (hB10 : gBlk g 1 0 = β • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1))
    (hB01 : gBlk g 0 1 = (-star β) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hB11 : gBlk g 1 1 = (star α) • (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ *
      tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 *
      (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPopAdj : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m))))) :
    (∃ μ1 : ℂ, star μ1 * μ1 = 1 ∧ W1 = μ1 • matY2) ∧
    (∃ μ2 : ℂ, star μ2 * μ2 = 1 ∧ W2 = μ2 • matY2) := by
  let Q1 := tiltedQ cs sn ca1 sa1; let Q2 := tiltedQ cs sn ca2 sa2
  have hQ1l := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ2l := tiltedQ_transpose_mul_self cs sn ca2 sa2 hcs hca2
  have hQ2r := tiltedQ_mul_conjTranspose_self cs sn ca2 sa2 hcs hca2
  let Pp1 := tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0
  let Pm1 := tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1
  let Gt2 := tiltedGt cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2)
  have hst2' : 2 * ca2 * sa2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hca2_ne) hsa2_ne
  have hPp1_in : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    calc Q1ᴴ * Pp1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 + Q1ᴴ * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * Q1) := by
          simp only [Pp1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ1l, hZ]
      _ = blockDiag2 1 0 := half_one_add_Zbip_eq_blockDiag2
  have hPm1_in : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
    have hZ := tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    calc Q1ᴴ * Pm1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 - Q1ᴴ * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * Q1) := by
          simp only [Pm1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ1l, hZ]
      _ = blockDiag2 0 1 := half_one_sub_Zbip_eq_blockDiag2
  have hStep : ∀ k : Fin 4,
      let xk : Fin 2 → ℂ := topVec2 (Q1ᴴ.mulVec (Pi.single k 1))
      let zk : Fin 2 → ℂ := botVec2 (Q1ᴴ.mulVec (Pi.single k 1))
      (vecIP xk xk ≠ 0 → (Q1 * blockDiag2 W1 0 * Q1ᴴ) k k = 0) ∧
      (vecIP zk zk ≠ 0 → (Q1 * blockDiag2 0 W2 * Q1ᴴ) k k = 0) := by
    intro k xk zk
    let Dk := (p0 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                          ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
              (p1 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                          ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))
    have hgAdjBlk : ∀ r s : Qubit, (gBlk gᴴ r s)ᴴ = gBlk g s r := fun r s => by
      ext i j; simp [gBlk, Matrix.conjTranspose_apply]
    have hQ2_00 : Q2ᴴ.mulVec (fun m => star (gBlk gᴴ 0 0 k m)) =
        α • (blockDiag2 A 0 * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hgAdjBlk 0 0, hB00, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      have hPp1_Q1 : Pp1 = Q1 * blockDiag2 1 0 * Q1ᴴ := by
        have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
        calc Pp1 = (Q1 * Q1ᴴ) * Pp1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
          _ = Q1 * (Q1ᴴ * Pp1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q1 * blockDiag2 1 0 * Q1ᴴ := by rw [hPp1_in]
      calc Q2ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pp1)
          = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 1 0 * Q1ᴴ := by
            simp only [hPp1_Q1, Matrix.mul_assoc]
        _ = blockDiag2 A 0 * Q1ᴴ := by
            rw [hQ2l, hQ1l, Matrix.one_mul, Matrix.mul_one, blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
    have hQ2_10 : Q2ᴴ.mulVec (fun m => star (gBlk gᴴ 1 0 k m)) =
        (-star β) • (blockDiag2 0 (B * W2) * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hgAdjBlk 1 0, hB01, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q2ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pm1 * (Q1 * blockDiag2 W1 W2 * Q1ᴴ))
          = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Pm1 * Q1) * blockDiag2 W1 W2 * Q1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = blockDiag2 0 (B * W2) * Q1ᴴ := by
            rw [hQ2l, Matrix.one_mul, hPm1_in, blockDiag2_mul, blockDiag2_mul,
              Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul]
    have hQ2_01 : Q2ᴴ.mulVec (fun m => star (gBlk gᴴ 0 1 k m)) =
        β • (blockDiag2 0 B * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hgAdjBlk 0 1, hB10, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      have hPm1_Q1 : Pm1 = Q1 * blockDiag2 0 1 * Q1ᴴ := by
        have hQ1r := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
        calc Pm1 = (Q1 * Q1ᴴ) * Pm1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
          _ = Q1 * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q1 * blockDiag2 0 1 * Q1ᴴ := by rw [hPm1_in]
      calc Q2ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pm1)
          = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 0 1 * Q1ᴴ := by
            simp only [hPm1_Q1, Matrix.mul_assoc]
        _ = blockDiag2 0 B * Q1ᴴ := by
            rw [hQ2l, hQ1l, Matrix.one_mul, Matrix.mul_one, blockDiag2_mul, Matrix.mul_zero, Matrix.mul_one]
    have hQ2_11 : Q2ᴴ.mulVec (fun m => star (gBlk gᴴ 1 1 k m)) =
        (star α) • (blockDiag2 (A * W1) 0 * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hgAdjBlk 1 1, hB11, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      congr 1; congr 1
      calc Q2ᴴ * (Q2 * blockDiag2 A B * Q1ᴴ * Pp1 * (Q1 * blockDiag2 W1 W2 * Q1ᴴ))
          = (Q2ᴴ * Q2) * blockDiag2 A B * (Q1ᴴ * Pp1 * Q1) * blockDiag2 W1 W2 * Q1ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = blockDiag2 (A * W1) 0 * Q1ᴴ := by
            rw [hQ2l, Matrix.one_mul, hPp1_in, blockDiag2_mul, blockDiag2_mul,
              Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
    have hα_n' : star (star α) * star α = 1 := by rw [star_star, mul_comm]; exact hα_n
    have hnsβ_n : star (-star β) * (-star β) = 1 := by
      rw [star_neg, star_star, neg_mul_neg, mul_comm]; exact hβ_n
    have hQ2_Dk : Q2ᴴ * Dk * Q2 =
        (p0 : ℂ) • (ketBra ((blockDiag2 A 0 * Q1ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 A 0 * Q1ᴴ).mulVec (Pi.single k 1)) +
                    ketBra ((blockDiag2 0 (B * W2) * Q1ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 0 (B * W2) * Q1ᴴ).mulVec (Pi.single k 1))) +
        (p1 : ℂ) • (ketBra ((blockDiag2 0 B * Q1ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 0 B * Q1ᴴ).mulVec (Pi.single k 1)) +
                    ketBra ((blockDiag2 (A * W1) 0 * Q1ᴴ).mulVec (Pi.single k 1))
                           ((blockDiag2 (A * W1) 0 * Q1ᴴ).mulVec (Pi.single k 1))) := by
      simp only [Dk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hQ2h : Q2 = (Q2ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose Q2).symm
      nth_rw 2 [hQ2h]; nth_rw 4 [hQ2h]; nth_rw 6 [hQ2h]; nth_rw 8 [hQ2h]
      rw [ketBra_conj_mulVec, ketBra_conj_mulVec, ketBra_conj_mulVec, ketBra_conj_mulVec,
        hQ2_00, hQ2_10, hQ2_01, hQ2_11,
        ketBra_phase_inv α _ hα_n, ketBra_phase_inv (-star β) _ hnsβ_n,
        ketBra_phase_inv β _ hβ_n, ketBra_phase_inv (star α) _ hα_n']
    have hDk_comm : Dk * Gt2 = Gt2 * Dk := by
      have hCommZ : (Q2ᴴ * Dk * Q2) * weightedSignedC4Zbip = weightedSignedC4Zbip * (Q2ᴴ * Dk * Q2) := by
        rw [hQ2_Dk]
        simp only [← Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, ketBra_blockDiag2_top_comm_Zbip, ketBra_blockDiag2_bot_comm_Zbip]
      have hZ2 := tiltedQ_conj_tiltedGt cs sn ca2 sa2 hcs hca2
      have hGt2_Q : Gt2 = Q2 * weightedSignedC4Zbip * Q2ᴴ := by
        calc Gt2 = (Q2 * Q2ᴴ) * Gt2 * (Q2 * Q2ᴴ) := by rw [hQ2r, Matrix.one_mul, Matrix.mul_one]
          _ = Q2 * (Q2ᴴ * Gt2 * Q2) * Q2ᴴ := by simp only [Matrix.mul_assoc]
          _ = Q2 * weightedSignedC4Zbip * Q2ᴴ := by rw [hZ2]
      calc Dk * Gt2 = (Q2 * Q2ᴴ) * Dk * (Q2 * weightedSignedC4Zbip * Q2ᴴ) := by
            rw [hQ2r, Matrix.one_mul, ← hGt2_Q]
        _ = Q2 * ((Q2ᴴ * Dk * Q2) * weightedSignedC4Zbip) * Q2ᴴ := by simp only [Matrix.mul_assoc]
        _ = Q2 * (weightedSignedC4Zbip * (Q2ᴴ * Dk * Q2)) * Q2ᴴ := by rw [hCommZ]
        _ = (Q2 * weightedSignedC4Zbip * Q2ᴴ) * Dk * (Q2 * Q2ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Gt2 * Dk := by rw [← hGt2_Q, hQ2r, Matrix.mul_one]
    obtain ⟨ak, bk, hDk_scal⟩ := weightedSignedC4_tilted_commutant_in_L cs sn _ _ hcs_ne hsn_ne hst2'
      Dk (hPopAdj k) hDk_comm
    have hQ2_Dk_scal : Q2ᴴ * Dk * Q2 = blockDiag2 (ak • 1) (bk • 1) := by
      have hZ2 := tiltedQ_conj_tiltedGt cs sn ca2 sa2 hcs hca2
      have hPp2_in : Q2ᴴ * tiltedP cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) 0 * Q2 = blockDiag2 1 0 := by
        calc Q2ᴴ * tiltedP cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) 0 * Q2
            = ((1 / 2 : ℝ) : ℂ) • (Q2ᴴ * Q2 + Q2ᴴ * Gt2 * Q2) := by
              simp only [Gt2, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one]
          _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ2l, hZ2]
          _ = blockDiag2 1 0 := half_one_add_Zbip_eq_blockDiag2
      have hPm2_in : Q2ᴴ * tiltedP cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) 1 * Q2 = blockDiag2 0 1 := by
        calc Q2ᴴ * tiltedP cs sn (ca2 ^ 2 - sa2 ^ 2) (2 * ca2 * sa2) 1 * Q2
            = ((1 / 2 : ℝ) : ℂ) • (Q2ᴴ * Q2 - Q2ᴴ * Gt2 * Q2) := by
              simp only [Gt2, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
                Matrix.sub_mul, Matrix.mul_one]
          _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ2l, hZ2]
          _ = blockDiag2 0 1 := half_one_sub_Zbip_eq_blockDiag2
      rw [hDk_scal, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hPp2_in, hPm2_in, blockDiag2_smul_add_one]
    have hkb0 : ketBra (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ) = 0 := by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    constructor
    · intro hxk_ne
      have hTopEq : (p0 : ℂ) • ketBra (A.mulVec xk) (A.mulVec xk) +
          (p1 : ℂ) • ketBra ((A * W1).mulVec xk) ((A * W1).mulVec xk) = ak • (1 : CMatrix (Fin 2) (Fin 2)) := by
        have h := congrArg topBlock2 (hQ2_Dk.symm.trans hQ2_Dk_scal)
        rw [topBlock2_add, topBlock2_smul, topBlock2_smul, topBlock2_add, topBlock2_add,
          topBlock2_ketBra, topBlock2_ketBra, topBlock2_ketBra, topBlock2_ketBra,
          topBlock2_blockDiag2] at h
        simp only [← Matrix.mulVec_mulVec, topVec2_blockDiag2_top, topVec2_blockDiag2_bot, hkb0,
          add_zero, zero_add] at h
        simpa only [Matrix.mulVec_mulVec] using h
      have hAW1_l : (A * W1)ᴴ * (A * W1) = 1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Aᴴ A, hAl, Matrix.one_mul, hW1l]
      have hOrth := (two_rank1_equal_norm_2x2_orth p0 p1 hp0 hp1 hpSum
        (A.mulVec xk) ((A * W1).mulVec xk) (vecIP xk xk) ak hxk_ne
        (vecIP_unitary_mulVec A hAl xk) (vecIP_unitary_mulVec (A * W1) hAW1_l xk) hTopEq).1
      have hIpW1 : vecIP (W1.mulVec xk) xk = 0 := by
        rw [← Matrix.mulVec_mulVec, vecIP_unitary_mulVec₂ A hAl] at hOrth
        exact hOrth
      have hStarEq : star ((Q1 * blockDiag2 W1 0 * Q1ᴴ) k k) = vecIP (W1.mulVec xk) xk := by
        rw [quad_blockDiag2_top_eq]
        simp [xk, vecIP, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_add, star_mul']; ring
      exact star_eq_zero.mp (hStarEq.trans hIpW1)
    · intro hzk_ne
      have hBotEq : (p0 : ℂ) • ketBra ((B * W2).mulVec zk) ((B * W2).mulVec zk) +
          (p1 : ℂ) • ketBra (B.mulVec zk) (B.mulVec zk) = bk • (1 : CMatrix (Fin 2) (Fin 2)) := by
        have h := congrArg botBlock2 (hQ2_Dk.symm.trans hQ2_Dk_scal)
        rw [botBlock2_add, botBlock2_smul, botBlock2_smul, botBlock2_add, botBlock2_add,
          botBlock2_ketBra, botBlock2_ketBra, botBlock2_ketBra, botBlock2_ketBra,
          botBlock2_blockDiag2] at h
        simp only [← Matrix.mulVec_mulVec, botVec2_blockDiag2_top, botVec2_blockDiag2_bot, hkb0,
          add_zero, zero_add] at h
        simpa only [Matrix.mulVec_mulVec] using h
      have hBW2_l : (B * W2)ᴴ * (B * W2) = 1 := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Bᴴ B, hBl, Matrix.one_mul, hW2l]
      have hOrth := (two_rank1_equal_norm_2x2_orth p0 p1 hp0 hp1 hpSum
        ((B * W2).mulVec zk) (B.mulVec zk) (vecIP zk zk) bk hzk_ne
        (vecIP_unitary_mulVec (B * W2) hBW2_l zk) (vecIP_unitary_mulVec B hBl zk) hBotEq).1
      have hIpW2 : vecIP zk (W2.mulVec zk) = 0 := by
        rw [← Matrix.mulVec_mulVec, vecIP_unitary_mulVec₂ B hBl] at hOrth
        exact hOrth
      have hQuadEq : (Q1 * blockDiag2 0 W2 * Q1ᴴ) k k = vecIP zk (W2.mulVec zk) := by
        rw [quad_blockDiag2_bot_eq]; rfl
      exact hQuadEq.trans hIpW2
  obtain ⟨hX0, hX1, hX2⟩ := tiltedQ_topVec2_norms_ne_zero cs sn ca1 sa1 hcs hca1_ne hsa1_ne
  obtain ⟨hZ0, hZ1, hZ2⟩ := tiltedQ_botVec2_norms_ne_zero cs sn ca1 sa1 hcs hca1_ne hsa1_ne
  have hW1_diag := (tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W1).1 hca1_ne
    ((hStep 0).1 hX0) ((hStep 1).1 hX1)
  have hW1_skew := (tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W1).2.1 hsa1_ne
    hW1_diag.1 hW1_diag.2 ((hStep 2).1 hX2)
  have hW2_diag := (tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W2).2.2.1 hsa1_ne
    ((hStep 0).2 hZ0) ((hStep 1).2 hZ1)
  have hW2_skew := (tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W2).2.2.2 hca1_ne
    hW2_diag.1 hW2_diag.2 ((hStep 2).2 hZ2)
  exact ⟨mat2_zero_diag_skew_unitary_eq_smul_Y2 W1 hW1l hW1_diag.1 hW1_diag.2 hW1_skew,
         mat2_zero_diag_skew_unitary_eq_smul_Y2 W2 hW2l hW2_diag.1 hW2_diag.2 hW2_skew⟩

/-- **Step 1C-1 (`st2 ≠ 0` Shifted-Tilt Kill):**
If `F : ActiveSliceForm (weightedSignedC4H cs sn) g` has `F.Gtilde = tiltedGt cs sn ct1 st1` (`st1 ≠ 0`),
`‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`, and `F.V0 * Gt1 * F.V0ᴴ = tiltedGt cs sn ct2 st2` with `st2 ≠ 0` AND
`ct1 * st2 - st1 * ct2 ≠ 0`, then `MAT(gᴴ) + POP(g) + POP(gᴴ) + MAT(g^2) + MAT((g^2)ᴴ)` yields `False`! -/
theorem weightedSignedC4_alpha_tilted_shifted_st2_ne_zero_false
    (cs sn ct1 st1 ct2 st2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (hct2 : ct2 ^ 2 + st2 ^ 2 = 1) (hst2_ne : st2 ≠ 0)
    (hSinNe : ct1 * st2 - st1 * ct2 ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct1 st1)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hV0_Gt : F.V0 * tiltedGt cs sn ct1 st1 * F.V0ᴴ = tiltedGt cs sn ct2 st2)
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hPopAdj : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))))
    (hC01_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0))
    (hR01_g2_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ)) :
    False := by
  obtain ⟨hWh_Pp1, hWh_Pm1, hu0p, hu0m⟩ :=
    weightedSignedC4_alpha_tilted_W_comm_and_monomial cs sn ct1 st1 ct2 st2
      hcs hcs_ne hsn_ne hct1 hst1_ne hct2 hst2_ne g hUnit_r F hGt hAlpha hV0_Gt
      hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop
  have hCore : ∀ (ct1' st1' ct2' st2' : ℝ),
      ct1' ^ 2 + st1' ^ 2 = 1 → st1' ≠ 0 →
      ct2' ^ 2 + st2' ^ 2 = 1 → st2' ≠ 0 →
      ct1' * st2' - st1' * ct2' ≠ 0 →
      F.V0 * tiltedGt cs sn ct1' st1' * F.V0ᴴ = tiltedGt cs sn ct2' st2' →
      F.Wᴴ * tiltedP cs sn ct1' st1' 0 = tiltedP cs sn ct1' st1' 0 * F.Wᴴ →
      F.Wᴴ * tiltedP cs sn ct1' st1' 1 = tiltedP cs sn ct1' st1' 1 * F.Wᴴ →
      ∀ (α β : ℂ), star α * α = 1 → star β * β = 1 →
      gBlk g 0 0 = α • (F.V0 * tiltedP cs sn ct1' st1' 0) →
      gBlk g 1 0 = β • (F.V0 * tiltedP cs sn ct1' st1' 1) →
      gBlk g 0 1 = (-star β) • (F.V0 * tiltedP cs sn ct1' st1' 1 * F.W) →
      gBlk g 1 1 = (star α) • (F.V0 * tiltedP cs sn ct1' st1' 0 * F.W) → False := by
    intro ct1' st1' ct2' st2' hct1' hst1' hct2' hst2' hSin' hV0' hWhP' hWhM'
      α β hα_n hβ_n hB00 hB10 hB01 hB11
    obtain ⟨ca1, sa1, hca1, hct1_eq, hst1_eq⟩ := exists_half_angle_real ct1' st1' hct1'
    obtain ⟨ca2, sa2, hca2, hct2_eq, hst2_eq⟩ := exists_half_angle_real ct2' st2' hct2'
    have hca1_ne : ca1 ≠ 0 := fun h0 => hst1' (by rw [← hst1_eq, h0]; ring)
    have hsa1_ne : sa1 ≠ 0 := fun h0 => hst1' (by rw [← hst1_eq, h0]; ring)
    have hca2_ne : ca2 ≠ 0 := fun h0 => hst2' (by rw [← hst2_eq, h0]; ring)
    have hsa2_ne : sa2 ≠ 0 := fun h0 => hst2' (by rw [← hst2_eq, h0]; ring)
    subst hct1_eq; subst hst1_eq; subst hct2_eq; subst hst2_eq
    obtain ⟨A, B, hAl, hAr, hBl, _, hV0_fac⟩ := unitary_intertwining_tiltedGt_factor
      cs sn ca1 sa1 ca2 sa2 hcs hca1 hca2 F.V0 F.hV0_l F.hV0_r hV0'
    let Gt1 := tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1)
    have hW_comm_Gt1 : F.W * Gt1 = Gt1 * F.W := by
      have h1 : F.Wᴴ * Gt1 = Gt1 * F.Wᴴ := by
        have hSub : Gt1 = tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 -
            tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 := by
          ext i j; simp [Gt1, tiltedP_zero, tiltedP_one]; ring
        rw [hSub, Matrix.mul_sub, Matrix.sub_mul, hWhP', hWhM']
      have h2 := congrArg Matrix.conjTranspose h1
      have hGt1h : Gt1ᴴ = Gt1 := (tiltedGt_herm cs sn _ _).eq
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGt1h] at h2
      exact h2.symm
    obtain ⟨W1, W2, hW1l, hW1r, hW2l, _, hW_fac⟩ := unitary_intertwining_tiltedGt_factor
      cs sn ca1 sa1 ca1 sa1 hcs hca1 hca1 F.W F.hW_l F.hW_r (by
        calc F.W * Gt1 * F.Wᴴ = Gt1 * (F.W * F.Wᴴ) := by rw [hW_comm_Gt1, Matrix.mul_assoc]
          _ = Gt1 := by rw [F.hW_r, Matrix.mul_one])
    rw [hV0_fac] at hB00 hB10 hB01 hB11
    rw [hW_fac] at hB01 hB11
    obtain ⟨lam1, hlam1_n, hAW1_eq⟩ := tilted_pop_forces_AW1_eq_smul_Y2 cs sn ca1 sa1 ca2 sa2
      hcs hcs_ne hsn_ne hca1 hca1_ne hsa1_ne hca2 hca2_ne hsa2_ne A B W1 W2 hAl hAr hW1l hW1r
      α β hα_n hβ_n g hB00 hB10 hB01 hB11 p0 p1 hp0 hp1 hpSum hPop
    obtain ⟨⟨μ1, hμ1_n, hW1_eq⟩, ⟨μ2, hμ2_n, hW2_eq⟩⟩ := tilted_popAdj_forces_W_eq_smul_Y2
      cs sn ca1 sa1 ca2 sa2 hcs hcs_ne hsn_ne hca1 hca1_ne hsa1_ne hca2 hca2_ne hsa2_ne
      A B W1 W2 hAl hBl hW1l hW2l α β hα_n hβ_n g hB00 hB10 hB01 hB11 p0 p1 hp0 hp1 hpSum hPopAdj
    have hA_Y2 : A * matY2 * Aᴴ = (lam1 * star μ1) • matY2 := by
      have h1 := hAW1_eq
      rw [hW1_eq, Matrix.mul_smul, Matrix.smul_mul] at h1
      calc A * matY2 * Aᴴ = (star μ1 * μ1) • (A * matY2 * Aᴴ) := by rw [hμ1_n, one_smul]
        _ = star μ1 • (μ1 • (A * matY2 * Aᴴ)) := by rw [smul_smul]
        _ = star μ1 • (lam1 • matY2) := by rw [h1]
        _ = (lam1 * star μ1) • matY2 := by rw [smul_smul, mul_comm]
    have hε_ne : lam1 * star μ1 ≠ 0 :=
      mul_ne_zero (fun h0 => by simp [h0] at hlam1_n) (fun h0 => by simp [h0] at hμ1_n)
    rw [hW1_eq, hW2_eq] at hB01 hB11
    obtain ⟨κ, hκ_ne, hB_eq⟩ := weightedSignedC4_g2_c01_forces_B_eq_Y2A cs sn ca1 sa1 ca2 sa2
      hcs hcs_ne hsn_ne hca1 hca2 hSin' A B hAl hAr hBl α β μ1 μ2 hα_n hβ_n hμ1_n g
      hB00 hB10 hB01 hB11 hC01_g2_L
    exact weightedSignedC4_g2_r01_I2_vs_Y2_false cs sn ca1 sa1 ca2 sa2
      hcs hcs_ne hsn_ne hca1 hca2 hSin' A B hAr α β μ1 μ2 κ (lam1 * star μ1)
      hα_n hβ_n hμ1_n hμ2_n hκ_ne hε_ne hB_eq hA_Y2 g hB00 hB10 hB01 hB11 hR01_g2_L
  have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
    have h := congrArg Complex.re hu
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [hr, hr] at h
  have hu0p_sum : ‖F.u0p 0‖ ^ 2 + ‖F.u0p 1‖ ^ 2 = 1 := huR F.u0p F.hu0p
  have hu0m_sum : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := huR F.u0m F.hu0m
  rcases mul_eq_zero.mp hu0p with hp0_z | hp1_z
  · have hm1_z : F.u0m 1 = 0 := by
      rcases mul_eq_zero.mp hu0m with hm0_z | hm1_z
      · exfalso; apply hAlpha; rw [hp0_z, hm0_z]
      · exact hm1_z
    have hα_n : star (F.u0m 0) * F.u0m 0 = 1 := by
      have h := F.hu0m; simp [vecIP, Fin.sum_univ_two, hm1_z] at h; exact h
    have hβ_n : star (F.u0p 1) * F.u0p 1 = 1 := by
      have h := F.hu0p; simp [vecIP, Fin.sum_univ_two, hp0_z] at h; exact h
    have hP0_flip : tiltedP cs sn (-ct1) (-st1) 0 = tiltedP cs sn ct1 st1 1 := by
      ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
    have hP1_flip : tiltedP cs sn (-ct1) (-st1) 1 = tiltedP cs sn ct1 st1 0 := by
      ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
    have hGt_flip : ∀ a b : ℝ, tiltedGt cs sn (-a) (-b) = -tiltedGt cs sn a b := fun a b => by
      ext i j; simp [tiltedGt]; ring
    have hV0_flip : F.V0 * tiltedGt cs sn (-ct1) (-st1) * F.V0ᴴ = tiltedGt cs sn (-ct2) (-st2) := by
      rw [hGt_flip, hGt_flip, Matrix.mul_neg, Matrix.neg_mul, hV0_Gt]
    have hB00 : gBlk g 0 0 = F.u0m 0 • (F.V0 * tiltedP cs sn (-ct1) (-st1) 0) := by
      have h := F.hBlk0 0; rw [hGt, hp0_z, zero_smul, zero_add] at h
      simpa only [hP0_flip, tiltedP_one] using h
    have hB10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * tiltedP cs sn (-ct1) (-st1) 1) := by
      have h := F.hBlk0 1; rw [hGt, hm1_z, zero_smul, add_zero] at h
      simpa only [hP1_flip, tiltedP_zero] using h
    have hB01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * tiltedP cs sn (-ct1) (-st1) 1 * F.W) := by
      have h := F.hBlk1 0; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_zero, hm1_z, star_zero, neg_zero, zero_smul, add_zero] at h
      simpa only [hP1_flip, tiltedP_zero] using h
    have hB11 : gBlk g 1 1 = (star (F.u0m 0)) • (F.V0 * tiltedP cs sn (-ct1) (-st1) 0 * F.W) := by
      have h := F.hBlk1 1; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, hp0_z, star_zero, zero_smul, zero_add] at h
      simpa only [hP0_flip, tiltedP_one] using h
    exact hCore (-ct1) (-st1) (-ct2) (-st2) (by linarith) (neg_ne_zero.mpr hst1_ne)
      (by linarith) (neg_ne_zero.mpr hst2_ne) (fun h0 => hSinNe (by linear_combination h0)) hV0_flip
      (by rw [hP0_flip]; exact hWh_Pm1) (by rw [hP1_flip]; exact hWh_Pp1)
      (F.u0m 0) (F.u0p 1) hα_n hβ_n hB00 hB10 hB01 hB11
  · have hm0_z : F.u0m 0 = 0 := by
      rcases mul_eq_zero.mp hu0m with hm0_z | hm1_z
      · exact hm0_z
      · exfalso; apply hAlpha
        have h1 : ‖F.u0p 0‖ ^ 2 = 1 := by rw [hp1_z] at hu0p_sum; simpa using hu0p_sum
        have h2 : ‖F.u0m 0‖ ^ 2 = 1 := by rw [hm1_z] at hu0m_sum; simpa using hu0m_sum
        linarith
    have hα_n : star (F.u0p 0) * F.u0p 0 = 1 := by
      have h := F.hu0p; simp [vecIP, Fin.sum_univ_two, hp1_z] at h; exact h
    have hβ_n : star (F.u0m 1) * F.u0m 1 = 1 := by
      have h := F.hu0m; simp [vecIP, Fin.sum_univ_two, hm0_z] at h; exact h
    have hB00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * tiltedP cs sn ct1 st1 0) := by
      have h := F.hBlk0 0; rw [hGt, hm0_z, zero_smul, add_zero] at h
      simpa only [tiltedP_zero] using h
    have hB10 : gBlk g 1 0 = F.u0m 1 • (F.V0 * tiltedP cs sn ct1 st1 1) := by
      have h := F.hBlk0 1; rw [hGt, hp1_z, zero_smul, zero_add] at h
      simpa only [tiltedP_one] using h
    have hB01 : gBlk g 0 1 = (-star (F.u0m 1)) • (F.V0 * tiltedP cs sn ct1 st1 1 * F.W) := by
      have h := F.hBlk1 0; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_zero, hp1_z, star_zero, neg_zero, zero_smul, zero_add] at h
      simpa only [tiltedP_one] using h
    have hB11 : gBlk g 1 1 = (star (F.u0p 0)) • (F.V0 * tiltedP cs sn ct1 st1 0 * F.W) := by
      have h := F.hBlk1 1; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, hm0_z, star_zero, zero_smul, add_zero] at h
      simpa only [tiltedP_zero] using h
    exact hCore ct1 st1 ct2 st2 hct1 hst1_ne hct2 hst2_ne hSinNe hV0_Gt hWh_Pp1 hWh_Pm1
      (F.u0p 0) (F.u0m 1) hα_n hβ_n hB00 hB10 hB01 hB11

/-- Any matrix in `InStrictB2L (weightedSignedC4H cs sn)` commuting with `weightedSignedC4Zbip`
(`cs ≠ 0`) is strictly diagonal. -/
theorem inStrictB2L_comm_Zbip_diag (cs sn : ℝ) (hcs_ne : cs ≠ 0)
    (M : CMatrix (Fin 4) (Fin 4))
    (hM_L : InStrictB2L (weightedSignedC4H cs sn) M)
    (hComm : M * weightedSignedC4Zbip = weightedSignedC4Zbip * M) :
    ∀ i j : Fin 4, i ≠ j → M i j = 0 := by
  rcases hM_L with ⟨d, γ, rfl⟩
  have h02 := congrFun (congrFun hComm 0) 2
  simp [Matrix.mul_apply, weightedSignedC4Zbip, weightedSignedC4H, Fin.sum_univ_four] at h02
  have hγ : γ = 0 := by
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    have h1 : γ * (cs : ℂ) = 0 := by linear_combination -h02 / 2
    exact (mul_eq_zero.mp h1).resolve_right hcsC
  intro i j hij
  simp [hγ, hij]

/-- If `M` is a `2 × 2` unitary with zero diagonal, then `((1/2) • (|y⟩⟨y| + |M y⟩⟨M y|))`
has equal diagonal entries `((1/2) * ‖y‖^2)`, so vanishing off-diagonals force it to equal
`((1/2) * ‖y‖^2) • 1`! -/
theorem mat2_zero_diag_unitary_add_ketBra_diag_eq_smul
    (M : CMatrix (Fin 2) (Fin 2)) (hMl : Mᴴ * M = 1)
    (hM00 : M 0 0 = 0) (hM11 : M 1 1 = 0)
    (y : Fin 2 → ℂ)
    (hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra y y + ketBra (M.mulVec y) (M.mulVec y))) 0 1 = 0)
    (hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra y y + ketBra (M.mulVec y) (M.mulVec y))) 1 0 = 0) :
    ((1 / 2 : ℝ) : ℂ) • (ketBra y y + ketBra (M.mulVec y) (M.mulVec y)) =
      (((1 / 2 : ℝ) : ℂ) * vecIP y y) • (1 : CMatrix (Fin 2) (Fin 2)) := by
  have hM10_n : (starRingEnd ℂ) (M 1 0) * M 1 0 = 1 := by
    have h := congrFun (congrFun hMl 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hM00] at h; exact h
  have hM01_n : (starRingEnd ℂ) (M 0 1) * M 0 1 = 1 := by
    have h := congrFun (congrFun hMl 1) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hM11] at h; exact h
  ext i j; fin_cases i <;> fin_cases j
  · simp [ketBra, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM00, vecIP]
    linear_combination (y 1 * (starRingEnd ℂ) (y 1)) * hM01_n
  · simpa using hOff01
  · simpa using hOff10
  · simp [ketBra, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM11, vecIP]
    linear_combination (y 0 * (starRingEnd ℂ) (y 0)) * hM10_n

/-- If `M1` has zero diagonal and `(tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * M1 * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 = 0`
(`cs ≠ 0, sn ≠ 0`), then `M1 0 1 + M1 1 0 = 0`! -/
theorem mat2_zero_diag_rot_Y2_conj_skew (cs sn : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (M1 : CMatrix (Fin 2) (Fin 2)) (h00 : M1 0 0 = 0) (h11 : M1 1 1 = 0)
    (h22 : (tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * M1 * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 = 0) :
    M1 0 1 + M1 1 0 = 0 := by
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  rw [tiltedQ_conjTranspose] at h22
  simp [Matrix.mul_apply, tiltedQ, blockDiag2, matY2, Fin.sum_univ_four, Fin.sum_univ_two,
    h00, h11] at h22
  have hFact : (cs : ℂ) * (sn : ℂ) * (M1 0 1 + M1 1 0) = 0 := by
    linear_combination h22 + (cs : ℂ) * (sn : ℂ) * (M1 0 1 + M1 1 0) * Complex.I_sq
  exact (mul_eq_zero.mp hFact).resolve_left (mul_ne_zero hcsC hsnC)

theorem blockDiag2_one_zero_mul_zero_one :
    blockDiag2 (1 : CMatrix (Fin 2) (Fin 2)) 0 * blockDiag2 0 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem blockDiag2_zero_one_mul_one_zero :
    blockDiag2 (0 : CMatrix (Fin 2) (Fin 2)) 1 * blockDiag2 1 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem Zbip_mul_blockDiag2_one_zero :
    weightedSignedC4Zbip * blockDiag2 1 0 = blockDiag2 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem blockDiag2_one_zero_mul_Zbip :
    blockDiag2 1 0 * weightedSignedC4Zbip = blockDiag2 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem Zbip_mul_blockDiag2_zero_one :
    weightedSignedC4Zbip * blockDiag2 0 1 = -blockDiag2 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem blockDiag2_zero_one_mul_Zbip :
    blockDiag2 0 1 * weightedSignedC4Zbip = -blockDiag2 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

/-- Companion to `mat2_zero_diag_rot_Y2_conj_skew` for `tiltedQ cs sn 0 1`. -/
theorem mat2_zero_diag_rot_conj_skew (cs sn : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (M1 : CMatrix (Fin 2) (Fin 2)) (h00 : M1 0 0 = 0) (h11 : M1 1 1 = 0)
    (h22 : (tiltedQ cs sn 0 1 * blockDiag2 M1 0 * (tiltedQ cs sn 0 1)ᴴ) 2 2 = 0) :
    M1 0 1 + M1 1 0 = 0 := by
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  rw [tiltedQ_conjTranspose] at h22
  simp [Matrix.mul_apply, tiltedQ, blockDiag2, Fin.sum_univ_four, h00, h11] at h22
  have hFact : (cs : ℂ) * (sn : ℂ) * (M1 0 1 + M1 1 0) = 0 := by linear_combination -h22
  exact (mul_eq_zero.mp hFact).resolve_left (mul_ne_zero hcsC hsnC)

/-- Helper 1 for Step 1C-2a: if `V0 * Gt1 * V0ᴴ = Z_bip` (`st1 ≠ 0`) and `‖v0p 0‖^2 ≠ ‖v0m 0‖^2`,
then `Row01, Row11 ∈ L_H` forces `Wᴴ` to commute with `tiltedP 0` and `tiltedP 1`. -/
theorem tilted_zbip_W_comm
    (cs sn ct1 st1 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (V0 W : CMatrix (Fin 4) (Fin 4))
    (hV0_l : V0ᴴ * V0 = 1) (hV0_r : V0 * V0ᴴ = 1)
    (hV0_Z : V0 * tiltedGt cs sn ct1 st1 * V0ᴴ = weightedSignedC4Zbip)
    (v0p v0m : Qubit → ℂ)
    (hv0p : vecIP v0p v0p = 1) (hv0m : vecIP v0m v0m = 1) (hvip : ‖vecIP v0p v0m‖ < 1)
    (hAlp : ‖v0p 0‖ ^ 2 ≠ ‖v0m 0‖ ^ 2)
    (hB0 : ∀ a' : Qubit, gBlk g a' 0 = v0p a' • (V0 * tiltedP cs sn ct1 st1 0) +
                                        v0m a' • (V0 * tiltedP cs sn ct1 st1 1))
    (hB1 : ∀ a' : Qubit, gBlk g a' 1 = orthQubitVec v0p a' • (V0 * tiltedP cs sn ct1 st1 0 * W) +
                                        orthQubitVec v0m a' • (V0 * tiltedP cs sn ct1 st1 1 * W))
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ)) :
    Wᴴ * tiltedP cs sn ct1 st1 0 = tiltedP cs sn ct1 st1 0 * Wᴴ ∧
    Wᴴ * tiltedP cs sn ct1 st1 1 = tiltedP cs sn ct1 st1 1 * Wᴴ := by
  let H := weightedSignedC4H cs sn
  let Gt1 := tiltedGt cs sn ct1 st1
  let Pp1 := tiltedP cs sn ct1 st1 0
  let Pm1 := tiltedP cs sn ct1 st1 1
  let Pp2 : CMatrix (Fin 4) (Fin 4) := blockDiag2 1 0
  let Pm2 : CMatrix (Fin 4) (Fin 4) := blockDiag2 0 1
  have hPp1_2 : Pp1 * Pp1 = Pp1 := tiltedP_idem cs sn ct1 st1 hcs hct1 0
  have hPm1_2 : Pm1 * Pm1 = Pm1 := tiltedP_idem cs sn ct1 st1 hcs hct1 1
  have hPp1Pm1 : Pp1 * Pm1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 0 1 (by decide)
  have hPm1Pp1 : Pm1 * Pp1 = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
  have hSum1 : Pp1 + Pm1 = 1 := tiltedP_sum cs sn ct1 st1
  have hPp1_h : (tiltedP cs sn ct1 st1 0)ᴴ = tiltedP cs sn ct1 st1 0 := (tiltedP_herm cs sn ct1 st1 0).eq
  have hPm1_h : (tiltedP cs sn ct1 st1 1)ᴴ = tiltedP cs sn ct1 st1 1 := (tiltedP_herm cs sn ct1 st1 1).eq
  have hVPp : V0 * Pp1 * V0ᴴ = Pp2 := by
    calc V0 * Pp1 * V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (V0 * V0ᴴ + V0 * Gt1 * V0ᴴ) := by
          simp only [Pp1, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hV0_r, hV0_Z]
      _ = Pp2 := half_one_add_Zbip_eq_blockDiag2
  have hVPm : V0 * Pm1 * V0ᴴ = Pm2 := by
    calc V0 * Pm1 * V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (V0 * V0ᴴ - V0 * Gt1 * V0ᴴ) := by
          simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hV0_r, hV0_Z]
      _ = Pm2 := half_one_sub_Zbip_eq_blockDiag2
  have hPp2_2 : Pp2 * Pp2 = Pp2 := by rw [blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
  have hPm2_2 : Pm2 * Pm2 = Pm2 := by rw [blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
  have hPp2Pm2 : Pp2 * Pm2 = 0 := blockDiag2_one_zero_mul_zero_one
  have hPm2Pp2 : Pm2 * Pp2 = 0 := blockDiag2_zero_one_mul_one_zero
  have hPp2_T : Pp2ᵀ = Pp2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hPm2_T : Pm2ᵀ = Pm2 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hRow01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      V0 * ((-(v0p 0 * v0p 1)) • (Pp1 * Wᴴ * Pp1) + (-(v0p 0 * v0m 1)) • (Pp1 * Wᴴ * Pm1) +
            (-(v0m 0 * v0p 1)) • (Pm1 * Wᴴ * Pp1) + (-(v0m 0 * v0m 1)) • (Pm1 * Wᴴ * Pm1)) * V0ᴴ := by
    rw [hB0 0, hB1 0]
    simp only [orthQubitVec, Matrix.cons_val_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, star_neg, star_star, hPp1_h, hPm1_h, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    ext i j; simp only [Pp1, Pm1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hRow11 : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      V0 * ((v0p 1 * v0p 0) • (Pp1 * Wᴴ * Pp1) + (v0p 1 * v0m 0) • (Pp1 * Wᴴ * Pm1) +
            (v0m 1 * v0p 0) • (Pm1 * Wᴴ * Pp1) + (v0m 1 * v0m 0) • (Pm1 * Wᴴ * Pm1)) * V0ᴴ := by
    rw [hB0 1, hB1 1]
    simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_star, hPp1_h, hPm1_h, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    ext i j; simp only [Pp1, Pm1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSumR : gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      (v0p 1 * v0m 0 - v0p 0 * v0m 1) • (V0 * (Pp1 * Wᴴ * Pm1 - Pm1 * Wᴴ * Pp1) * V0ᴴ) := by
    rw [hRow01, hRow11]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hDetNe : v0p 1 * v0m 0 - v0p 0 * v0m 1 ≠ 0 :=
    qubit_det_ne_zero_of_ip_lt_one v0p v0m hv0p hv0m hvip
  let K : CMatrix (Fin 4) (Fin 4) := V0 * (Pp1 * Wᴴ * Pm1 - Pm1 * Wᴴ * Pp1) * V0ᴴ
  have hK_L : InStrictB2L H K := by
    have hEq : K = (v0p 1 * v0m 0 - v0p 0 * v0m 1)⁻¹ •
        (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
      rw [hSumR, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]
    rw [hEq]; exact inStrictB2L_smul _ (inStrictB2L_add hRow01_L hRow11_L)
  have hLift1 : ∀ X : CMatrix (Fin 4) (Fin 4),
      V0 * (Pp1 * X * Pm1) * V0ᴴ = Pp2 * (V0 * X * V0ᴴ) * Pm2 := fun X => by
    rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul,
        ← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul]
  have hLift2 : ∀ X : CMatrix (Fin 4) (Fin 4),
      V0 * (Pm1 * X * Pp1) * V0ᴴ = Pm2 * (V0 * X * V0ᴴ) * Pp2 := fun X => by
    rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul,
        ← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul]
  have hK_split : K = Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2 - Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2 := by
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, hLift1, hLift2]
  have hK_anti : K * tiltedGt cs sn 1 0 + tiltedGt cs sn 1 0 * K = 0 := by
    have hGtZ : tiltedGt cs sn 1 0 = weightedSignedC4Zbip := by ext i j; simp [tiltedGt]
    have hZPp2 : weightedSignedC4Zbip * Pp2 = Pp2 := Zbip_mul_blockDiag2_one_zero
    have hPp2Z : Pp2 * weightedSignedC4Zbip = Pp2 := blockDiag2_one_zero_mul_Zbip
    have hZPm2 : weightedSignedC4Zbip * Pm2 = -Pm2 := Zbip_mul_blockDiag2_zero_one
    have hPm2Z : Pm2 * weightedSignedC4Zbip = -Pm2 := blockDiag2_zero_one_mul_Zbip
    rw [hGtZ, hK_split, Matrix.sub_mul, Matrix.mul_sub]
    have h1 : Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2 * weightedSignedC4Zbip = -(Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2) := by
      rw [Matrix.mul_assoc (Pp2 * (V0 * Wᴴ * V0ᴴ)) Pm2, hPm2Z, Matrix.mul_neg]
    have h2 : Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2 * weightedSignedC4Zbip = Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2 := by
      rw [Matrix.mul_assoc (Pm2 * (V0 * Wᴴ * V0ᴴ)) Pp2, hPp2Z]
    have h3 : weightedSignedC4Zbip * (Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2) = Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZPp2]
    have h4 : weightedSignedC4Zbip * (Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2) = -(Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZPm2, Matrix.neg_mul, Matrix.neg_mul]
    rw [h1, h2, h3, h4]; abel
  obtain ⟨lam, hK_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L_all cs sn 1 0
    hcs hcs_ne hsn_ne (by norm_num) K hK_L hK_anti
  have hGtPerpH : tiltedGtPerp cs sn 1 0 = H := by ext i j; simp [tiltedGtPerp, H]
  rw [hGtPerpH] at hK_lam
  have hLam0 : lam = 0 := by
    let M := gBlk g 0 0 * (gBlk g 0 1)ᴴ
    have hM_T : Mᵀ = M := inStrictB2L_weightedSignedC4_transpose cs sn hRow01_L
    have hPMP_T : (Pp2 * M * Pm2)ᵀ = Pm2 * M * Pp2 := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPm2_T, hM_T, hPp2_T, ← Matrix.mul_assoc]
    have hK_PM : Pp2 * K * Pm2 = V0 * (Pp1 * Wᴴ * Pm1) * V0ᴴ := by
      rw [hK_split, hLift1]
      simp only [Matrix.mul_sub, Matrix.mul_assoc,
        ← Matrix.mul_assoc Pp2 Pp2, hPp2_2, ← Matrix.mul_assoc Pp2 Pm2, hPp2Pm2, Matrix.zero_mul, sub_zero]
      simp only [← Matrix.mul_assoc, hPm2_2]
    have hK_MP : Pm2 * K * Pp2 = -(V0 * (Pm1 * Wᴴ * Pp1) * V0ᴴ) := by
      rw [hK_split, hLift2]
      have h1 : Pm2 * (Pp2 * (V0 * Wᴴ * V0ᴴ) * Pm2) * Pp2 = 0 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm2 Pp2, hPm2Pp2, Matrix.zero_mul]
      have h2 : Pm2 * (Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2) * Pp2 = Pm2 * (V0 * Wᴴ * V0ᴴ) * Pp2 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm2 Pm2, hPm2_2]
        simp only [← Matrix.mul_assoc, hPp2_2]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, zero_sub]
    have hM_PM : Pp2 * M * Pm2 = (-(v0p 0 * v0m 1) * lam) • (Pp2 * H * Pm2) := by
      have h1 : Pp2 * M * Pm2 = (-(v0p 0 * v0m 1)) • (V0 * (Pp1 * Wᴴ * Pm1) * V0ᴴ) := by
        change Pp2 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * Pm2 = _
        rw [hRow01]
        have hL : ∀ X, Pp2 * (V0 * X * V0ᴴ) * Pm2 = V0 * (Pp1 * X * Pm1) * V0ᴴ := fun X => by
          rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul,
              ← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul]
        rw [hL]
        have hSub : Pp1 * ((-(v0p 0 * v0p 1)) • (Pp1 * Wᴴ * Pp1) +
            (-(v0p 0 * v0m 1)) • (Pp1 * Wᴴ * Pm1) + (-(v0m 0 * v0p 1)) • (Pm1 * Wᴴ * Pp1) +
            (-(v0m 0 * v0m 1)) • (Pm1 * Wᴴ * Pm1)) * Pm1 =
            (-(v0p 0 * v0m 1)) • (Pp1 * Wᴴ * Pm1) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pp1 Pp1, hPp1_2, ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1, Matrix.zero_mul,
            smul_zero, add_zero]
          simp only [← Matrix.mul_assoc, hPm1_2, Matrix.mul_zero, smul_zero, zero_add]
        rw [hSub, Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, ← hK_PM, hK_lam, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hM_MP : Pm2 * M * Pp2 = ((v0m 0 * v0p 1) * lam) • (Pm2 * H * Pp2) := by
      have h1 : Pm2 * M * Pp2 = (-(v0m 0 * v0p 1)) • (V0 * (Pm1 * Wᴴ * Pp1) * V0ᴴ) := by
        change Pm2 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * Pp2 = _
        rw [hRow01]
        have hL : ∀ X, Pm2 * (V0 * X * V0ᴴ) * Pp2 = V0 * (Pm1 * X * Pp1) * V0ᴴ := fun X => by
          rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul,
              ← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul]
        rw [hL]
        have hSub : Pm1 * ((-(v0p 0 * v0p 1)) • (Pp1 * Wᴴ * Pp1) +
            (-(v0p 0 * v0m 1)) • (Pp1 * Wᴴ * Pm1) + (-(v0m 0 * v0p 1)) • (Pm1 * Wᴴ * Pp1) +
            (-(v0m 0 * v0m 1)) • (Pm1 * Wᴴ * Pm1)) * Pp1 =
            (-(v0m 0 * v0p 1)) • (Pm1 * Wᴴ * Pp1) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pm1 Pm1, hPm1_2, ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1, Matrix.zero_mul,
            smul_zero, add_zero, zero_add]
          simp only [← Matrix.mul_assoc, hPp1_2, Matrix.mul_zero, smul_zero, add_zero]
        rw [hSub, Matrix.mul_smul, Matrix.smul_mul]
      have hNeg : V0 * (Pm1 * Wᴴ * Pp1) * V0ᴴ = -(Pm2 * K * Pp2) := by rw [hK_MP, neg_neg]
      rw [h1, hNeg, hK_lam, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul]
      ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hT_eq : (-(v0p 0 * v0m 1) * lam) • (Pm2 * H * Pp2) =
        ((v0m 0 * v0p 1) * lam) • (Pm2 * H * Pp2) := by
      have h := hPMP_T
      rw [hM_PM, hM_MP, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hPm2_T, weightedSignedC4H_transpose, hPp2_T] at h
      simpa only [Matrix.mul_assoc] using h
    have h20 := congrFun (congrFun hT_eq 2) 0
    simp [Pm2, Pp2, blockDiag2, H, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four] at h20
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    have hCoeff : (v0p 0 * v0m 1 + v0m 0 * v0p 1) * lam = 0 := by
      have h1 : (v0p 0 * v0m 1 + v0m 0 * v0p 1) * lam * (cs : ℂ) = 0 := by linear_combination -h20
      exact (mul_eq_zero.mp h1).resolve_right hcsC
    by_contra hLamNe
    have hSum0 : v0p 0 * v0m 1 = -(v0m 0 * v0p 1) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hCoeff).resolve_right hLamNe)
    have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
      have h := congrArg Complex.re hu
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hr, hr] at h
    have hpR := huR v0p hv0p; have hmR := huR v0m hv0m
    have hNormEq : ‖v0p 0 * v0m 1‖ ^ 2 = ‖v0m 0 * v0p 1‖ ^ 2 := by rw [hSum0, norm_neg]
    simp only [norm_mul, mul_pow] at hNormEq
    have hp1' : ‖v0p 1‖ ^ 2 = 1 - ‖v0p 0‖ ^ 2 := by linarith
    have hm1' : ‖v0m 1‖ ^ 2 = 1 - ‖v0m 0‖ ^ 2 := by linarith
    rw [hp1', hm1'] at hNormEq; exact hAlp (by linarith)
  have hK0 : K = 0 := by rw [hK_lam, hLam0, zero_smul]
  have hDiff0 : Pp1 * Wᴴ * Pm1 - Pm1 * Wᴴ * Pp1 = 0 := by
    calc Pp1 * Wᴴ * Pm1 - Pm1 * Wᴴ * Pp1 = V0ᴴ * K * V0 := by
          simp only [K, Matrix.mul_assoc, hV0_l, Matrix.mul_one]
          rw [← Matrix.mul_assoc V0ᴴ V0, hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  have hPpWPm : Pp1 * Wᴴ * Pm1 = 0 := by
    have h := congrArg (fun X => Pp1 * X * Pm1) hDiff0
    simp only [Matrix.mul_sub, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pp1 Pp1, hPp1_2, ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1, sub_zero] at h
    simpa only [← Matrix.mul_assoc, hPm1_2] using h
  have hPmWPp : Pm1 * Wᴴ * Pp1 = 0 := by
    have h := congrArg (fun X => Pm1 * X * Pp1) hDiff0
    have h1 : Pm1 * (Pp1 * Wᴴ * Pm1) * Pp1 = 0 := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1, Matrix.zero_mul]
    have h2 : Pm1 * (Pm1 * Wᴴ * Pp1) * Pp1 = Pm1 * Wᴴ * Pp1 := by
      calc Pm1 * (Pm1 * Wᴴ * Pp1) * Pp1 = (Pm1 * Pm1) * Wᴴ * (Pp1 * Pp1) := by simp only [Matrix.mul_assoc]
        _ = Pm1 * Wᴴ * Pp1 := by rw [hPm1_2, hPp1_2]
    dsimp only at h
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, zero_sub, Matrix.mul_zero, Matrix.zero_mul,
      neg_eq_zero] at h; exact h
  constructor
  · calc Wᴴ * Pp1 = (Pp1 + Pm1) * Wᴴ * Pp1 := by rw [hSum1, Matrix.one_mul]
      _ = Pp1 * Wᴴ * Pp1 + Pm1 * Wᴴ * Pp1 := by simp only [Matrix.add_mul]
      _ = Pp1 * Wᴴ * Pp1 + Pp1 * Wᴴ * Pm1 := by rw [hPmWPp, hPpWPm]
      _ = Pp1 * Wᴴ * (Pp1 + Pm1) := by rw [← Matrix.mul_add]
      _ = Pp1 * Wᴴ := by rw [hSum1, Matrix.mul_one]
  · calc Wᴴ * Pm1 = (Pp1 + Pm1) * Wᴴ * Pm1 := by rw [hSum1, Matrix.one_mul]
      _ = Pp1 * Wᴴ * Pm1 + Pm1 * Wᴴ * Pm1 := by simp only [Matrix.add_mul]
      _ = Pm1 * Wᴴ * Pp1 + Pm1 * Wᴴ * Pm1 := by rw [hPpWPm, hPmWPp]
      _ = Pm1 * Wᴴ * (Pp1 + Pm1) := by rw [← Matrix.mul_add]
      _ = Pm1 * Wᴴ := by rw [hSum1, Matrix.mul_one]

theorem tiltedQ_10_mul_blockDiag2_top (cs sn : ℝ) (X : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 1 0 * blockDiag2 X 0 = blockDiag2 X 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four]

theorem tiltedQ_10_mul_blockDiag2_bot (cs sn : ℝ) (Y : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 1 0 * blockDiag2 0 Y =
      blockDiag2 0 ((Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]) * Y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem tiltedQ_01_mul_blockDiag2_top (cs sn : ℝ) (X : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 0 1 * blockDiag2 X 0 =
      blockDiag2 0 ((Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]) * X) * blockSwap4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, blockDiag2, blockSwap4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem tiltedQ_01_mul_blockDiag2_bot (cs sn : ℝ) (Y : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 0 1 * blockDiag2 0 Y = blockDiag2 (-Y) 0 * blockSwap4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tiltedQ, blockDiag2, blockSwap4, Matrix.mul_apply, Fin.sum_univ_four]

theorem mat2_zero_diag_unitary_add_ketBra_orth
    (M : CMatrix (Fin 2) (Fin 2)) (hMl : Mᴴ * M = 1)
    (hM00 : M 0 0 = 0) (hM11 : M 1 1 = 0)
    (v : Fin 2 → ℂ) (hv_n : vecIP v v ≠ 0)
    (hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra (M.mulVec v) (M.mulVec v))) 0 1 = 0)
    (hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra (M.mulVec v) (M.mulVec v))) 1 0 = 0) :
    vecIP v (M.mulVec v) = 0 := by
  have hScal := mat2_zero_diag_unitary_add_ketBra_diag_eq_smul M hMl hM00 hM11 v hOff01 hOff10
  rw [smul_add, add_comm] at hScal
  exact (two_rank1_equal_norm_2x2_orth (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (M.mulVec v) v (vecIP v v) (((1 / 2 : ℝ) : ℂ) * vecIP v v) hv_n
    (vecIP_unitary_mulVec M hMl v) rfl hScal).1

theorem tiltedQ_10_conj_blockDiag2 (cs sn : ℝ) (X Y : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 1 0 * blockDiag2 X Y * (tiltedQ cs sn 1 0)ᴴ =
      blockDiag2 X ((Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]) * Y *
        (Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]])ᴴ) := by
  let R : CMatrix (Fin 2) (Fin 2) := Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]
  have hQ : tiltedQ cs sn 1 0 = blockDiag2 1 R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tiltedQ, blockDiag2, R]
  rw [hQ, blockDiag2_conjTranspose, blockDiag2_mul, blockDiag2_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem tiltedQ_01_conj_blockDiag2 (cs sn : ℝ) (X Y : CMatrix (Fin 2) (Fin 2)) :
    tiltedQ cs sn 0 1 * blockDiag2 X Y * (tiltedQ cs sn 0 1)ᴴ =
      blockDiag2 Y ((Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]) * X *
        (Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]])ᴴ) := by
  let R : CMatrix (Fin 2) (Fin 2) := Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]
  let S : CMatrix (Fin 4) (Fin 4) := Matrix.of fun i j =>
    match i, j with
    | 0, 2 => -1 | 1, 3 => -1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
  have hQ : tiltedQ cs sn 0 1 = blockDiag2 1 R * S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tiltedQ, blockDiag2, R, S, Matrix.mul_apply, Fin.sum_univ_four]
  have hSconj : S * blockDiag2 X Y * Sᴴ = blockDiag2 Y X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, blockDiag2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  rw [hQ, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc S, ← Matrix.mul_assoc (S * blockDiag2 X Y), hSconj,
    ← Matrix.mul_assoc, blockDiag2_conjTranspose, blockDiag2_mul, blockDiag2_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

set_option maxHeartbeats 600000 in
/-- Helper 2 for Step 1C-2a (unified `(ca2, sa2) ∈ {(1, 0), (0, 1)}` monomial kill):
Once `V0 = Q2 * blockDiag2 A B * Q1ᴴ`, `W = Q1 * blockDiag2 W1 W2 * Q1ᴴ`, `diag(V0 * Wᴴ * V0ᴴ) = 0`,
and `g` is qubit-monomial in `(Pp1, Pm1)`, `POP(gᴴ)` (at `p0 = p1 = 1/2`) + `C01(g^2)` + `R01(g^2)`
yields `False`! -/
theorem tilted_zbip_monomial_false
    (cs sn ct1 st1 ca1 sa1 ca2 sa2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (_hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (hca1 : ca1 ^ 2 + sa1 ^ 2 = 1) (hca1_ne : ca1 ≠ 0) (hsa1_ne : sa1 ≠ 0)
    (hct1_eq : ca1 ^ 2 - sa1 ^ 2 = ct1) (hst1_eq : 2 * ca1 * sa1 = st1)
    (hca2_cases : (ca2 = 1 ∧ sa2 = 0) ∨ (ca2 = 0 ∧ sa2 = 1))
    (A B W1 W2 : CMatrix (Fin 2) (Fin 2))
    (hAl : Aᴴ * A = 1) (hAr : A * Aᴴ = 1) (hBl : Bᴴ * B = 1) (hBr : B * Bᴴ = 1)
    (hW1l : W1ᴴ * W1 = 1) (_hW1r : W1 * W1ᴴ = 1) (hW2l : W2ᴴ * W2 = 1) (_hW2r : W2 * W2ᴴ = 1)
    (hDiag0 : ∀ k : Fin 4,
      ((tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ) *
       (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)ᴴ *
       (tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ)ᴴ) k k = 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (α β : ℂ) (hα_n : star α * α = 1) (hβ_n : star β * β = 1)
    (hG00 : gBlk g 0 0 = α • ((tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ) *
                               tiltedP cs sn ct1 st1 0))
    (hG10 : gBlk g 1 0 = β • ((tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ) *
                               tiltedP cs sn ct1 st1 1))
    (hG01 : gBlk g 0 1 = (-star β) • ((tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ) *
                                       tiltedP cs sn ct1 st1 1 *
                                       (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hG11 : gBlk g 1 1 = (star α) • ((tiltedQ cs sn ca2 sa2 * blockDiag2 A B * (tiltedQ cs sn ca1 sa1)ᴴ) *
                                      tiltedP cs sn ct1 st1 0 *
                                      (tiltedQ cs sn ca1 sa1 * blockDiag2 W1 W2 * (tiltedQ cs sn ca1 sa1)ᴴ)))
    (hPopAdj : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        (((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                              ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
         ((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                              ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))))
    (hC01_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0))
    (hR01_g2_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ)) :
    False := by
  let H := weightedSignedC4H cs sn
  let Q1 := tiltedQ cs sn ca1 sa1
  let Q2 := tiltedQ cs sn ca2 sa2
  let V0 := Q2 * blockDiag2 A B * Q1ᴴ
  let W := Q1 * blockDiag2 W1 W2 * Q1ᴴ
  let Pp1 := tiltedP cs sn ct1 st1 0
  let Pm1 := tiltedP cs sn ct1 st1 1
  let R : CMatrix (Fin 2) (Fin 2) := Matrix.of ![![(cs : ℂ), -(sn : ℂ)], ![(sn : ℂ), (cs : ℂ)]]
  have hQ1l : Q1ᴴ * Q1 = 1 := tiltedQ_transpose_mul_self cs sn ca1 sa1 hcs hca1
  have hQ1r : Q1 * Q1ᴴ = 1 := tiltedQ_mul_conjTranspose_self cs sn ca1 sa1 hcs hca1
  have hca2 : ca2 ^ 2 + sa2 ^ 2 = 1 := by
    rcases hca2_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hRl : Rᴴ * R = 1 := by
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      first | linear_combination hcsC | ring
  have hRr : R * Rᴴ = 1 := by
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      first | linear_combination hcsC | ring
  have hPp1_Q1 : Pp1 = Q1 * blockDiag2 1 0 * Q1ᴴ := by
    have hZ : Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1 = weightedSignedC4Zbip := by
      rw [← hct1_eq, ← hst1_eq]; exact tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pp1 * Q1 = blockDiag2 1 0 := by
      calc Q1ᴴ * Pp1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 + Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pp1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 1 0 := half_one_add_Zbip_eq_blockDiag2
    calc Pp1 = (Q1 * Q1ᴴ) * Pp1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pp1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 1 0 * Q1ᴴ := by rw [h1]
  have hPm1_Q1 : Pm1 = Q1 * blockDiag2 0 1 * Q1ᴴ := by
    have hZ : Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1 = weightedSignedC4Zbip := by
      rw [← hct1_eq, ← hst1_eq]; exact tiltedQ_conj_tiltedGt cs sn ca1 sa1 hcs hca1
    have h1 : Q1ᴴ * Pm1 * Q1 = blockDiag2 0 1 := by
      calc Q1ᴴ * Pm1 * Q1 = ((1 / 2 : ℝ) : ℂ) • (Q1ᴴ * Q1 - Q1ᴴ * tiltedGt cs sn ct1 st1 * Q1) := by
            simp only [Pm1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [hQ1l, hZ]
        _ = blockDiag2 0 1 := half_one_sub_Zbip_eq_blockDiag2
    calc Pm1 = (Q1 * Q1ᴴ) * Pm1 * (Q1 * Q1ᴴ) := by rw [hQ1r, Matrix.one_mul, Matrix.mul_one]
      _ = Q1 * (Q1ᴴ * Pm1 * Q1) * Q1ᴴ := by simp only [Matrix.mul_assoc]
      _ = Q1 * blockDiag2 0 1 * Q1ᴴ := by rw [h1]
  -- Express `V0 * W * V0ᴴ` explicitly as `Q2 * blockDiag2 (A * W1 * Aᴴ) (B * W2 * Bᴴ) * Q2ᴴ`:
  have hV0WV0h : V0 * W * V0ᴴ = Q2 * blockDiag2 (A * W1 * Aᴴ) (B * W2 * Bᴴ) * Q2ᴴ := by
    calc V0 * W * V0ᴴ
        = Q2 * (blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 W1 W2 * (Q1ᴴ * Q1) * blockDiag2 Aᴴ Bᴴ) * Q2ᴴ := by
          simp only [V0, W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            blockDiag2_conjTranspose, Matrix.mul_assoc]
      _ = Q2 * (blockDiag2 A B * blockDiag2 W1 W2 * blockDiag2 Aᴴ Bᴴ) * Q2ᴴ := by rw [hQ1l, Matrix.mul_one, Matrix.mul_one]
      _ = Q2 * blockDiag2 (A * W1 * Aᴴ) (B * W2 * Bᴴ) * Q2ᴴ := by rw [blockDiag2_mul, blockDiag2_mul]
  have hDiagW : ∀ k : Fin 4, (V0 * W * V0ᴴ) k k = 0 := fun k => by
    have hAdj : (V0 * W * V0ᴴ) = (V0 * Wᴴ * V0ᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hAdj, Matrix.conjTranspose_apply, hDiag0 k, star_zero]
  have hQ2_10 : ∀ X Y : CMatrix (Fin 2) (Fin 2),
      tiltedQ cs sn 1 0 * blockDiag2 X Y * (tiltedQ cs sn 1 0)ᴴ = blockDiag2 X (R * Y * Rᴴ) :=
    tiltedQ_10_conj_blockDiag2 cs sn
  have hQ2_01 : ∀ X Y : CMatrix (Fin 2) (Fin 2),
      tiltedQ cs sn 0 1 * blockDiag2 X Y * (tiltedQ cs sn 0 1)ᴴ = blockDiag2 Y (R * X * Rᴴ) :=
    tiltedQ_01_conj_blockDiag2 cs sn
  -- Also exact formulas for `V0 * Pp1`, `V0 * Pm1`, `V0 * Pp1 * W`, `V0 * Pm1 * W`:
  have hV0Pp1 : V0 * Pp1 = Q2 * blockDiag2 A 0 * Q1ᴴ := by
    calc V0 * Pp1 = Q2 * (blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 1 0) * Q1ᴴ := by
          rw [hPp1_Q1]; simp only [V0, Matrix.mul_assoc]
      _ = Q2 * blockDiag2 A 0 * Q1ᴴ := by rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
  have hV0Pm1 : V0 * Pm1 = Q2 * blockDiag2 0 B * Q1ᴴ := by
    calc V0 * Pm1 = Q2 * (blockDiag2 A B * (Q1ᴴ * Q1) * blockDiag2 0 1) * Q1ᴴ := by
          rw [hPm1_Q1]; simp only [V0, Matrix.mul_assoc]
      _ = Q2 * blockDiag2 0 B * Q1ᴴ := by rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.mul_zero, Matrix.mul_one]
  have hV0Pp1W : V0 * Pp1 * W = Q2 * blockDiag2 (A * W1) 0 * Q1ᴴ := by
    calc V0 * Pp1 * W = Q2 * (blockDiag2 A 0 * (Q1ᴴ * Q1) * blockDiag2 W1 W2) * Q1ᴴ := by
          rw [hV0Pp1]; simp only [W, Matrix.mul_assoc]
      _ = Q2 * blockDiag2 (A * W1) 0 * Q1ᴴ := by rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.zero_mul]
  have hV0Pm1W : V0 * Pm1 * W = Q2 * blockDiag2 0 (B * W2) * Q1ᴴ := by
    calc V0 * Pm1 * W = Q2 * (blockDiag2 0 B * (Q1ᴴ * Q1) * blockDiag2 W1 W2) * Q1ᴴ := by
          rw [hV0Pm1]; simp only [W, Matrix.mul_assoc]
      _ = Q2 * blockDiag2 0 (B * W2) * Q1ᴴ := by rw [hQ1l, Matrix.mul_one, blockDiag2_mul, Matrix.zero_mul]
  -- Simplify `D_k(gᴴ)` using `(gBlk gᴴ r s)ᴴ = gBlk g s r`:
  have hBlkAdj : ∀ r s : Qubit, (gBlk gᴴ r s)ᴴ = gBlk g s r := fun r s => by
    ext i j; simp [gBlk, Matrix.conjTranspose_apply]
  have hDk_eq : ∀ k : Fin 4,
      let v1 := (Q2 * blockDiag2 A 0 * Q1ᴴ).mulVec (Pi.single k 1)
      let v2 := (Q2 * blockDiag2 0 (B * W2) * Q1ᴴ).mulVec (Pi.single k 1)
      let v3 := (Q2 * blockDiag2 0 B * Q1ᴴ).mulVec (Pi.single k 1)
      let v4 := (Q2 * blockDiag2 (A * W1) 0 * Q1ᴴ).mulVec (Pi.single k 1)
      (((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                            ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
       ((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                            ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))) =
      ((1 / 2 : ℝ) : ℂ) • (ketBra v1 v1 + ketBra v4 v4 + ketBra v3 v3 + ketBra v2 v2) := by
    intro k
    have hs00 : (fun m => star (gBlk gᴴ 0 0 k m)) = α • (Q2 * blockDiag2 A 0 * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hBlkAdj 0 0, hG00, Matrix.smul_mulVec]
      change α • (V0 * Pp1).mulVec (Pi.single k 1) = _; rw [hV0Pp1]
    have hs10 : (fun m => star (gBlk gᴴ 1 0 k m)) = (-star β) • (Q2 * blockDiag2 0 (B * W2) * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hBlkAdj 1 0, hG01, Matrix.smul_mulVec]
      change (-star β) • (V0 * Pm1 * W).mulVec (Pi.single k 1) = _; rw [hV0Pm1W]
    have hs01 : (fun m => star (gBlk gᴴ 0 1 k m)) = β • (Q2 * blockDiag2 0 B * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hBlkAdj 0 1, hG10, Matrix.smul_mulVec]
      change β • (V0 * Pm1).mulVec (Pi.single k 1) = _; rw [hV0Pm1]
    have hs11 : (fun m => star (gBlk gᴴ 1 1 k m)) = (star α) • (Q2 * blockDiag2 (A * W1) 0 * Q1ᴴ).mulVec (Pi.single k 1) := by
      rw [star_row_eq_conjTranspose_mulVec, hBlkAdj 1 1, hG11, Matrix.smul_mulVec]
      change (star α) • (V0 * Pp1 * W).mulVec (Pi.single k 1) = _; rw [hV0Pp1W]
    have hnb : star (-star β) * (-star β) = 1 := by
      rw [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm]; exact hβ_n
    have hsa : star (star α) * star α = 1 := by
      rw [star_star, mul_comm]; exact hα_n
    rw [hs00, hs10, hs01, hs11,
      ketBra_phase_inv α _ hα_n, ketBra_phase_inv (-star β) _ hnb,
      ketBra_phase_inv β _ hβ_n, ketBra_phase_inv (star α) _ hsa]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  -- Helper: from `Q2 * blockDiag2 X 0` & `Q2 * blockDiag2 0 Y` extract `W1 = μ1 • Y2, W2 = μ2 • Y2`:
  have hW_Y2 : ∃ μ1 μ2 : ℂ, star μ1 * μ1 = 1 ∧ star μ2 * μ2 = 1 ∧ W1 = μ1 • matY2 ∧ W2 = μ2 • matY2 := by
    have hTopNorms := tiltedQ_topVec2_norms_ne_zero cs sn ca1 sa1 hcs hca1_ne hsa1_ne
    have hBotNorms := tiltedQ_botVec2_norms_ne_zero cs sn ca1 sa1 hcs hca1_ne hsa1_ne
    have hOrth : (∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 →
          dotProduct (star (topVec2 (Q1ᴴ.mulVec (Pi.single k 1))))
            (W1.mulVec (topVec2 (Q1ᴴ.mulVec (Pi.single k 1)))) = 0) ∧
        (∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 →
          dotProduct (star (botVec2 (Q1ᴴ.mulVec (Pi.single k 1))))
            (W2.mulVec (botVec2 (Q1ᴴ.mulVec (Pi.single k 1)))) = 0) := by
      -- Extract orthogonality from `D_k(gᴴ)` being diagonal via `inStrictB2L_comm_Zbip_diag`:
      have hQ2_act10 : ∀ (X Y : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ),
          (tiltedQ cs sn 1 0 * blockDiag2 X 0).mulVec w = (blockDiag2 X 0).mulVec w ∧
          (tiltedQ cs sn 1 0 * blockDiag2 0 Y).mulVec w = (blockDiag2 0 (R * Y)).mulVec w := fun X Y w =>
        ⟨congrArg (·.mulVec w) (tiltedQ_10_mul_blockDiag2_top cs sn X),
         congrArg (·.mulVec w) (tiltedQ_10_mul_blockDiag2_bot cs sn Y)⟩
      have hQ2_act01 : ∀ (X Y : CMatrix (Fin 2) (Fin 2)) (w : Fin 4 → ℂ),
          (tiltedQ cs sn 0 1 * blockDiag2 X 0).mulVec w = (blockDiag2 0 (R * X)).mulVec (blockSwap4.mulVec w) ∧
          (tiltedQ cs sn 0 1 * blockDiag2 0 Y).mulVec w = (blockDiag2 (-Y) 0).mulVec (blockSwap4.mulVec w) := fun X Y w =>
        ⟨by rw [tiltedQ_01_mul_blockDiag2_top cs sn X, ← Matrix.mulVec_mulVec],
         by rw [tiltedQ_01_mul_blockDiag2_bot cs sn Y, ← Matrix.mulVec_mulVec]⟩
      have hSwap_top : ∀ w : Fin 4 → ℂ, topVec2 (blockSwap4.mulVec w) = botVec2 w := fun w => by
        ext i; fin_cases i <;> simp [topVec2, botVec2, blockSwap4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hSwap_bot : ∀ w : Fin 4 → ℂ, botVec2 (blockSwap4.mulVec w) = topVec2 w := fun w => by
        ext i; fin_cases i <;> simp [topVec2, botVec2, blockSwap4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hkb2_0 : ketBra (0 : Fin 2 → ℂ) (0 : Fin 2 → ℂ) = 0 := by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
      rcases hca2_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- Case `(ca2, sa2) = (1, 0)`:
        have hDiagD : ∀ k : Fin 4, ∀ i j : Fin 4, i ≠ j →
            (((1 / 2 : ℝ) : ℂ) • (ketBra ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1)))
                                          ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
                                  ketBra ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1)))
                                          ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
                                  ketBra ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1)))
                                          ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
                                  ketBra ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1)))
                                          ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1))))) i j = 0 := by
          intro k
          have hDk_L := hPopAdj k
          rw [hDk_eq k] at hDk_L
          rw [← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 A 0),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 (A * W1) 0),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 0 B),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 0 (B * W2))] at hDk_L
          dsimp only [Q2] at hDk_L
          rw [(hQ2_act10 A 0 _).1, (hQ2_act10 (A * W1) 0 _).1,
              (hQ2_act10 0 B _).2, (hQ2_act10 0 (B * W2) _).2] at hDk_L
          refine inStrictB2L_comm_Zbip_diag cs sn hcs_ne _ hDk_L ?_
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            ketBra_blockDiag2_top_comm_Zbip, ketBra_blockDiag2_bot_comm_Zbip]
        have hM1_eq := hQ2_10 (A * W1 * Aᴴ) (B * W2 * Bᴴ)
        rw [← hV0WV0h] at hM1_eq
        have hAW1_00 : (A * W1 * Aᴴ) 0 0 = 0 := by
          have h := hDiagW 0; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hAW1_11 : (A * W1 * Aᴴ) 1 1 = 0 := by
          have h := hDiagW 1; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hRBW2_00 : (R * (B * W2 * Bᴴ) * Rᴴ) 0 0 = 0 := by
          have h := hDiagW 2; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hRBW2_11 : (R * (B * W2 * Bᴴ) * Rᴴ) 1 1 = 0 := by
          have h := hDiagW 3; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hM1u : (A * W1 * Aᴴ)ᴴ * (A * W1 * Aᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Aᴴ A, hAl, Matrix.one_mul, ← Matrix.mul_assoc W1ᴴ W1, hW1l, Matrix.one_mul, hAr]
        have hM2u : (R * (B * W2 * Bᴴ) * Rᴴ)ᴴ * (R * (B * W2 * Bᴴ) * Rᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Rᴴ R, hRl, Matrix.one_mul, ← Matrix.mul_assoc Bᴴ B, hBl, Matrix.one_mul,
              ← Matrix.mul_assoc W2ᴴ W2, hW2l, Matrix.one_mul, ← Matrix.mul_assoc B Bᴴ, hBr, Matrix.one_mul, hRr]
        constructor
        · intro k hk
          let y := topVec2 (Q1ᴴ.mulVec (Pi.single k 1))
          let v := A.mulVec y
          have hEqM : (A * W1).mulVec y = (A * W1 * Aᴴ).mulVec v := by
            simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAl, Matrix.mul_one]
          have hTopEq : topBlock2 (((1 / 2 : ℝ) : ℂ) •
              (ketBra ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1))))) =
              ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((A * W1 * Aᴴ).mulVec v) ((A * W1 * Aᴴ).mulVec v)) := by
            simp only [topBlock2_smul, topBlock2_add, topBlock2_ketBra, topVec2_blockDiag2_top,
              topVec2_blockDiag2_bot, hkb2_0, add_zero]
            change ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((A * W1).mulVec y) ((A * W1).mulVec y)) = _
            rw [hEqM]
          have hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((A * W1 * Aᴴ).mulVec v) ((A * W1 * Aᴴ).mulVec v))) 0 1 = 0 := by
            rw [← hTopEq]; exact hDiagD k 0 1 (by decide)
          have hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((A * W1 * Aᴴ).mulVec v) ((A * W1 * Aᴴ).mulVec v))) 1 0 = 0 := by
            rw [← hTopEq]; exact hDiagD k 1 0 (by decide)
          have hv_n : vecIP v v ≠ 0 := by
            rw [vecIP_unitary_mulVec A hAl]
            rcases hk with rfl | rfl | rfl
            · exact hTopNorms.1
            · exact hTopNorms.2.1
            · exact hTopNorms.2.2
          have hIP0 := mat2_zero_diag_unitary_add_ketBra_orth _ hM1u hAW1_00 hAW1_11 v hv_n hOff01 hOff10
          have hConv : vecIP v ((A * W1 * Aᴴ).mulVec v) = dotProduct (star y) (W1.mulVec y) := by
            rw [← hEqM, show (A * W1).mulVec y = A.mulVec (W1.mulVec y) by rw [Matrix.mulVec_mulVec],
                vecIP_unitary_mulVec₂ A hAl]; rfl
          exact hConv.symm.trans hIP0
        · intro k hk
          let z := botVec2 (Q1ᴴ.mulVec (Pi.single k 1))
          let v := (R * B).mulVec z
          have hRBl : (R * B)ᴴ * (R * B) = 1 := by
            calc (R * B)ᴴ * (R * B) = Bᴴ * (Rᴴ * R) * B := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hRl, Matrix.mul_one, hBl]
          have hEqM : (R * (B * W2)).mulVec z = (R * (B * W2 * Bᴴ) * Rᴴ).mulVec v := by
            simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ R, hRl, Matrix.one_mul,
              hBl, Matrix.mul_one]
          have hBotEq : botBlock2 (((1 / 2 : ℝ) : ℂ) •
              (ketBra ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 A 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 (A * W1) 0).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 0 (R * B)).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) +
               ketBra ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1))) ((blockDiag2 0 (R * (B * W2))).mulVec (Q1ᴴ.mulVec (Pi.single k 1))))) =
              ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v) ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v)) := by
            simp only [botBlock2_smul, botBlock2_add, botBlock2_ketBra, botVec2_blockDiag2_top,
              botVec2_blockDiag2_bot, hkb2_0, zero_add]
            change ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (B * W2)).mulVec z) ((R * (B * W2)).mulVec z)) = _
            rw [hEqM]
          have hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v) ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v))) 0 1 = 0 := by
            rw [← hBotEq]; exact hDiagD k 2 3 (by decide)
          have hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v) ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v))) 1 0 = 0 := by
            rw [← hBotEq]; exact hDiagD k 3 2 (by decide)
          have hv_n : vecIP v v ≠ 0 := by
            rw [vecIP_unitary_mulVec (R * B) hRBl]
            rcases hk with rfl | rfl | rfl
            · exact hBotNorms.1
            · exact hBotNorms.2.1
            · exact hBotNorms.2.2
          have hIP0 := mat2_zero_diag_unitary_add_ketBra_orth _ hM2u hRBW2_00 hRBW2_11 v hv_n hOff01 hOff10
          have hConv : vecIP v ((R * (B * W2 * Bᴴ) * Rᴴ).mulVec v) = dotProduct (star z) (W2.mulVec z) := by
            rw [← hEqM, show (R * (B * W2)).mulVec z = (R * B).mulVec (W2.mulVec z) by
              rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec], vecIP_unitary_mulVec₂ (R * B) hRBl]; rfl
          exact hConv.symm.trans hIP0
      · -- Case `(ca2, sa2) = (0, 1)`:
        have hDiagD : ∀ k : Fin 4, ∀ i j : Fin 4, i ≠ j →
            (((1 / 2 : ℝ) : ℂ) •
              (ketBra ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))))) i j = 0 := by
          intro k
          have hDk_L := hPopAdj k
          rw [hDk_eq k] at hDk_L
          rw [← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 A 0),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 (A * W1) 0),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 0 B),
              ← Matrix.mulVec_mulVec (Pi.single k 1) (Q2 * blockDiag2 0 (B * W2))] at hDk_L
          dsimp only [Q2] at hDk_L
          rw [(hQ2_act01 A 0 _).1, (hQ2_act01 (A * W1) 0 _).1,
              (hQ2_act01 0 B _).2, (hQ2_act01 0 (B * W2) _).2] at hDk_L
          refine inStrictB2L_comm_Zbip_diag cs sn hcs_ne _ hDk_L ?_
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            ketBra_blockDiag2_top_comm_Zbip, ketBra_blockDiag2_bot_comm_Zbip]
        have hM1_eq := hQ2_01 (A * W1 * Aᴴ) (B * W2 * Bᴴ)
        rw [← hV0WV0h] at hM1_eq
        have hBW2_00 : (B * W2 * Bᴴ) 0 0 = 0 := by
          have h := hDiagW 0; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hBW2_11 : (B * W2 * Bᴴ) 1 1 = 0 := by
          have h := hDiagW 1; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hRAW1_00 : (R * (A * W1 * Aᴴ) * Rᴴ) 0 0 = 0 := by
          have h := hDiagW 2; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hRAW1_11 : (R * (A * W1 * Aᴴ) * Rᴴ) 1 1 = 0 := by
          have h := hDiagW 3; rw [hM1_eq] at h; simpa [blockDiag2] using h
        have hM1u : (R * (A * W1 * Aᴴ) * Rᴴ)ᴴ * (R * (A * W1 * Aᴴ) * Rᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Rᴴ R, hRl, Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A, hAl, Matrix.one_mul,
              ← Matrix.mul_assoc W1ᴴ W1, hW1l, Matrix.one_mul, ← Matrix.mul_assoc A Aᴴ, hAr, Matrix.one_mul, hRr]
        have hM2u : (B * W2 * Bᴴ)ᴴ * (B * W2 * Bᴴ) = 1 := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Bᴴ B, hBl, Matrix.one_mul, ← Matrix.mul_assoc W2ᴴ W2, hW2l, Matrix.one_mul, hBr]
        constructor
        · intro k hk
          let y := topVec2 (Q1ᴴ.mulVec (Pi.single k 1))
          let v := (R * A).mulVec y
          have hRAl : (R * A)ᴴ * (R * A) = 1 := by
            calc (R * A)ᴴ * (R * A) = Aᴴ * (Rᴴ * R) * A := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hRl, Matrix.mul_one, hAl]
          have hEqM : (R * (A * W1)).mulVec y = (R * (A * W1 * Aᴴ) * Rᴴ).mulVec v := by
            simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ R, hRl, Matrix.one_mul,
              hAl, Matrix.mul_one]
          have hBotEq : botBlock2 (((1 / 2 : ℝ) : ℂ) •
              (ketBra ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))))) =
              ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v) ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v)) := by
            simp only [botBlock2_smul, botBlock2_add, botBlock2_ketBra, botVec2_blockDiag2_top,
              botVec2_blockDiag2_bot, hSwap_bot, hkb2_0, add_zero]
            change ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (A * W1)).mulVec y) ((R * (A * W1)).mulVec y)) = _
            rw [hEqM]
          have hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v) ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v))) 0 1 = 0 := by
            rw [← hBotEq]; exact hDiagD k 2 3 (by decide)
          have hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v) ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v))) 1 0 = 0 := by
            rw [← hBotEq]; exact hDiagD k 3 2 (by decide)
          have hv_n : vecIP v v ≠ 0 := by
            rw [vecIP_unitary_mulVec (R * A) hRAl]
            rcases hk with rfl | rfl | rfl
            · exact hTopNorms.1
            · exact hTopNorms.2.1
            · exact hTopNorms.2.2
          have hIP0 := mat2_zero_diag_unitary_add_ketBra_orth _ hM1u hRAW1_00 hRAW1_11 v hv_n hOff01 hOff10
          have hConv : vecIP v ((R * (A * W1 * Aᴴ) * Rᴴ).mulVec v) = dotProduct (star y) (W1.mulVec y) := by
            rw [← hEqM, show (R * (A * W1)).mulVec y = (R * A).mulVec (W1.mulVec y) by
              rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec], vecIP_unitary_mulVec₂ (R * A) hRAl]; rfl
          exact hConv.symm.trans hIP0
        · intro k hk
          let z := botVec2 (Q1ᴴ.mulVec (Pi.single k 1))
          let v := (-B).mulVec z
          have hNegBl : (-B)ᴴ * (-B) = 1 := by simp [Matrix.conjTranspose_neg, hBl]
          have hEqM : (-(B * W2)).mulVec z = (B * W2 * Bᴴ).mulVec v := by
            simp only [v, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBl, Matrix.mul_one]
          have hTopEq : topBlock2 (((1 / 2 : ℝ) : ℂ) •
              (ketBra ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * A)).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 0 (R * (A * W1))).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-B) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))) +
               ketBra ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1))))
                      ((blockDiag2 (-(B * W2)) 0).mulVec (blockSwap4.mulVec (Q1ᴴ.mulVec (Pi.single k 1)))))) =
              ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((B * W2 * Bᴴ).mulVec v) ((B * W2 * Bᴴ).mulVec v)) := by
            simp only [topBlock2_smul, topBlock2_add, topBlock2_ketBra, topVec2_blockDiag2_top,
              topVec2_blockDiag2_bot, hSwap_top, hkb2_0, zero_add]
            change ((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((-(B * W2)).mulVec z) ((-(B * W2)).mulVec z)) = _
            rw [hEqM]
          have hOff01 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((B * W2 * Bᴴ).mulVec v) ((B * W2 * Bᴴ).mulVec v))) 0 1 = 0 := by
            rw [← hTopEq]; exact hDiagD k 0 1 (by decide)
          have hOff10 : (((1 / 2 : ℝ) : ℂ) • (ketBra v v + ketBra ((B * W2 * Bᴴ).mulVec v) ((B * W2 * Bᴴ).mulVec v))) 1 0 = 0 := by
            rw [← hTopEq]; exact hDiagD k 1 0 (by decide)
          have hv_n : vecIP v v ≠ 0 := by
            rw [vecIP_unitary_mulVec (-B) hNegBl]
            rcases hk with rfl | rfl | rfl
            · exact hBotNorms.1
            · exact hBotNorms.2.1
            · exact hBotNorms.2.2
          have hIP0 := mat2_zero_diag_unitary_add_ketBra_orth _ hM2u hBW2_00 hBW2_11 v hv_n hOff01 hOff10
          have hConv : vecIP v ((B * W2 * Bᴴ).mulVec v) = dotProduct (star z) (W2.mulVec z) := by
            rw [← hEqM, show (-(B * W2)).mulVec z = (-B).mulVec (W2.mulVec z) by
              simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec], vecIP_unitary_mulVec₂ (-B) hNegBl]; rfl
          exact hConv.symm.trans hIP0
    have hW1t := tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W1
    have hW1_01 := hW1t.1 hca1_ne
      (by rw [quad_blockDiag2_top_eq]; exact hOrth.1 0 (Or.inl rfl))
      (by rw [quad_blockDiag2_top_eq]; exact hOrth.1 1 (Or.inr (Or.inl rfl)))
    have hW1_sk := hW1t.2.1 hsa1_ne hW1_01.1 hW1_01.2
      (by rw [quad_blockDiag2_top_eq]; exact hOrth.1 2 (Or.inr (Or.inr rfl)))
    have hW2t := tiltedQ_diag_vanish_top_bot cs sn ca1 sa1 hcs_ne hsn_ne W2
    have hW2_01 := hW2t.2.2.1 hsa1_ne
      (by rw [quad_blockDiag2_bot_eq]; exact hOrth.2 0 (Or.inl rfl))
      (by rw [quad_blockDiag2_bot_eq]; exact hOrth.2 1 (Or.inr (Or.inl rfl)))
    have hW2_sk := hW2t.2.2.2 hca1_ne hW2_01.1 hW2_01.2
      (by rw [quad_blockDiag2_bot_eq]; exact hOrth.2 2 (Or.inr (Or.inr rfl)))
    obtain ⟨μ1, hμ1_n, hW1_eq⟩ := mat2_zero_diag_skew_unitary_eq_smul_Y2 W1 hW1l hW1_01.1 hW1_01.2 hW1_sk
    obtain ⟨μ2, hμ2_n, hW2_eq⟩ := mat2_zero_diag_skew_unitary_eq_smul_Y2 W2 hW2l hW2_01.1 hW2_01.2 hW2_sk
    exact ⟨μ1, μ2, hμ1_n, hμ2_n, hW1_eq, hW2_eq⟩
  obtain ⟨μ1, μ2, hμ1_n, hμ2_n, hW1_eq, hW2_eq⟩ := hW_Y2
  have hμ1_ne : μ1 ≠ 0 := fun h0 => by simp [h0] at hμ1_n
  have hμ2_ne : μ2 ≠ 0 := fun h0 => by simp [h0] at hμ2_n
  -- Apply `weightedSignedC4_g2_c01_forces_B_eq_Y2A` to obtain `B = κ • (matY2 * A)`!
  have hSinNe : (ca1 ^ 2 - sa1 ^ 2) * (2 * ca2 * sa2) - (2 * ca1 * sa1) * (ca2 ^ 2 - sa2 ^ 2) ≠ 0 := by
    rw [hct1_eq, hst1_eq]
    rcases hca2_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hst1_ne]
  have hG00' : gBlk g 0 0 = α • (V0 * tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0) := by
    rw [hct1_eq, hst1_eq]; exact hG00
  have hG10' : gBlk g 1 0 = β • (V0 * tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1) := by
    rw [hct1_eq, hst1_eq]; exact hG10
  have hG01' : gBlk g 0 1 = (-star β) • (V0 * tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 1 *
      (Q1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * Q1ᴴ)) := by
    rw [hct1_eq, hst1_eq, ← hW1_eq, ← hW2_eq]; exact hG01
  have hG11' : gBlk g 1 1 = (star α) • (V0 * tiltedP cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) 0 *
      (Q1 * blockDiag2 (μ1 • matY2) (μ2 • matY2) * Q1ᴴ)) := by
    rw [hct1_eq, hst1_eq, ← hW1_eq, ← hW2_eq]; exact hG11
  obtain ⟨κ, hκ_ne, hB_eq⟩ := weightedSignedC4_g2_c01_forces_B_eq_Y2A cs sn ca1 sa1 ca2 sa2
    hcs hcs_ne hsn_ne hca1 hca2 hSinNe A B hAl hAr hBl α β μ1 μ2 hα_n hβ_n hμ1_n
    g hG00' hG10' hG01' hG11' hC01_g2_L
  -- Deduce `A * matY2 * Aᴴ = ε • matY2` from `hDiagW` + `B = κ • (matY2 * A)`!
  have hκ_n : star κ * κ = 1 := by
    have h1 : Bᴴ * B = (star κ * κ) • (1 : CMatrix (Fin 2) (Fin 2)) := by
      rw [hB_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, matY2_herm.eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc matY2 matY2, matY2_sq, Matrix.one_mul, hAl]
    rw [hBl] at h1
    have h00 := congrFun (congrFun h1 0) 0; simpa using h00.symm
  have hA_Y2_u : (A * matY2 * Aᴴ)ᴴ * (A * matY2 * Aᴴ) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, matY2_herm.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hAl, Matrix.one_mul, ← Matrix.mul_assoc matY2 matY2, matY2_sq, Matrix.one_mul, hAr]
  have hB_Y2_eq : B * matY2 * Bᴴ = matY2 * (A * matY2 * Aᴴ) * matY2 := by
    rw [hB_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, matY2_herm.eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [hκ_n, one_smul]
  have hAY2_prop : (A * matY2 * Aᴴ) 0 0 = 0 ∧ (A * matY2 * Aᴴ) 1 1 = 0 ∧
      (A * matY2 * Aᴴ) 0 1 + (A * matY2 * Aᴴ) 1 0 = 0 := by
    rcases hca2_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hM := hQ2_10 (A * W1 * Aᴴ) (B * W2 * Bᴴ); rw [← hV0WV0h] at hM
      have h00 : (A * matY2 * Aᴴ) 0 0 = 0 := by
        have h := hDiagW 0; rw [hM, hW1_eq] at h
        simp only [blockDiag2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp (by simpa using h)).resolve_left hμ1_ne
      have h11 : (A * matY2 * Aᴴ) 1 1 = 0 := by
        have h := hDiagW 1; rw [hM, hW1_eq] at h
        simp only [blockDiag2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp (by simpa using h)).resolve_left hμ1_ne
      have h22 : (tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * (A * matY2 * Aᴴ) * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 = 0 := by
        have h := hDiagW 2; rw [hM, hW2_eq] at h
        have hEq2 : (R * (B * (μ2 • matY2) * Bᴴ) * Rᴴ) 0 0 =
            μ2 * (tiltedQ cs sn 1 0 * blockDiag2 0 (matY2 * (A * matY2 * Aᴴ) * matY2) * (tiltedQ cs sn 1 0)ᴴ) 2 2 := by
          rw [hQ2_10, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hB_Y2_eq]
          simp [blockDiag2]
        have h' : (R * (B * (μ2 • matY2) * Bᴴ) * Rᴴ) 0 0 = 0 := by simpa [blockDiag2] using h
        rw [hEq2] at h'
        exact (mul_eq_zero.mp h').resolve_left hμ2_ne
      exact ⟨h00, h11, mat2_zero_diag_rot_Y2_conj_skew cs sn hcs_ne hsn_ne (A * matY2 * Aᴴ) h00 h11 h22⟩
    · have hM := hQ2_01 (A * W1 * Aᴴ) (B * W2 * Bᴴ); rw [← hV0WV0h] at hM
      have h11 : (A * matY2 * Aᴴ) 1 1 = 0 := by
        have h := hDiagW 0; rw [hM, hW2_eq] at h
        have h' : (B * (μ2 • matY2) * Bᴴ) 0 0 = 0 := by simpa [blockDiag2] using h
        rw [Matrix.mul_smul, Matrix.smul_mul, hB_Y2_eq, Matrix.smul_apply, smul_eq_mul] at h'
        have h0 := (mul_eq_zero.mp h').resolve_left hμ2_ne
        generalize hM0 : A * matY2 * Aᴴ = M0 at h0 ⊢
        simp [matY2, Matrix.mul_apply, Fin.sum_univ_two] at h0
        simpa [Complex.I_sq] using h0
      have h00 : (A * matY2 * Aᴴ) 0 0 = 0 := by
        have h := hDiagW 1; rw [hM, hW2_eq] at h
        have h' : (B * (μ2 • matY2) * Bᴴ) 1 1 = 0 := by simpa [blockDiag2] using h
        rw [Matrix.mul_smul, Matrix.smul_mul, hB_Y2_eq, Matrix.smul_apply, smul_eq_mul] at h'
        have h0 := (mul_eq_zero.mp h').resolve_left hμ2_ne
        generalize hM0 : A * matY2 * Aᴴ = M0 at h0 ⊢
        simp [matY2, Matrix.mul_apply, Fin.sum_univ_two] at h0
        simpa [Complex.I_sq] using h0
      have h22 : (tiltedQ cs sn 0 1 * blockDiag2 (A * matY2 * Aᴴ) 0 * (tiltedQ cs sn 0 1)ᴴ) 2 2 = 0 := by
        have h := hDiagW 2; rw [hM, hW1_eq] at h
        have hEq2 : (R * (A * (μ1 • matY2) * Aᴴ) * Rᴴ) 0 0 =
            μ1 * (tiltedQ cs sn 0 1 * blockDiag2 (A * matY2 * Aᴴ) 0 * (tiltedQ cs sn 0 1)ᴴ) 2 2 := by
          rw [hQ2_01, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
          simp [blockDiag2]
        have h' : (R * (A * (μ1 • matY2) * Aᴴ) * Rᴴ) 0 0 = 0 := by simpa [blockDiag2] using h
        rw [hEq2] at h'
        exact (mul_eq_zero.mp h').resolve_left hμ1_ne
      exact ⟨h00, h11, mat2_zero_diag_rot_conj_skew cs sn hcs_ne hsn_ne (A * matY2 * Aᴴ) h00 h11 h22⟩
  obtain ⟨ε, hε_n, hA_Y2⟩ := mat2_zero_diag_skew_unitary_eq_smul_Y2 (A * matY2 * Aᴴ) hA_Y2_u
    hAY2_prop.1 hAY2_prop.2.1 hAY2_prop.2.2
  have hε_ne : ε ≠ 0 := fun h0 => by simp [h0] at hε_n
  exact weightedSignedC4_g2_r01_I2_vs_Y2_false cs sn ca1 sa1 ca2 sa2 hcs hcs_ne hsn_ne hca1 hca2 hSinNe
    A B hAr α β μ1 μ2 κ ε hα_n hβ_n hμ1_n hμ2_n hκ_ne hε_ne hB_eq hA_Y2
    g hG00' hG10' hG01' hG11' hR01_g2_L

set_option maxHeartbeats 400000 in
/-- **Step 1C-2a (`G2 = ± Z_bip`, i.e., `st2 = 0` Shifted-Tilt Kill):**
If `F : ActiveSliceForm (weightedSignedC4H cs sn) g` has `F.Gtilde = tiltedGt cs sn ct1 st1` (`st1 ≠ 0`),
`‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`, and `F.V0 * Gt1 * F.V0ᴴ = weightedSignedC4Zbip` (or `-weightedSignedC4Zbip`),
then `MAT(gᴴ) + POP(g) + POP(gᴴ) + MAT(g^2) + MAT((g^2)ᴴ)` yields `False`! -/
theorem weightedSignedC4_alpha_tilted_shifted_Zbip_false
    (cs sn ct1 st1 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct1 st1)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hV0_Z : F.V0 * tiltedGt cs sn ct1 st1 * F.V0ᴴ = weightedSignedC4Zbip ∨
             F.V0 * tiltedGt cs sn ct1 st1 * F.V0ᴴ = -weightedSignedC4Zbip)
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hPopAdj : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))))
    (hC01_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0))
    (hR01_g2_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ)) :
    False := by
  let H := weightedSignedC4H cs sn
  -- Normalize sign so `F.V0 * tiltedGt ct1' st1' * F.V0ᴴ = Z_bip` (`st1' ≠ 0`):
  have hPosCase : ∀ (ct1' st1' : ℝ), ct1' ^ 2 + st1' ^ 2 = 1 → st1' ≠ 0 →
      F.V0 * tiltedGt cs sn ct1' st1' * F.V0ᴴ = weightedSignedC4Zbip →
      ∀ (v0p v0m : Qubit → ℂ),
        vecIP v0p v0p = 1 → vecIP v0m v0m = 1 → ‖vecIP v0p v0m‖ < 1 →
        ‖v0p 0‖ ^ 2 ≠ ‖v0m 0‖ ^ 2 →
        (∀ a' : Qubit, gBlk g a' 0 = v0p a' • (F.V0 * tiltedP cs sn ct1' st1' 0) +
                                     v0m a' • (F.V0 * tiltedP cs sn ct1' st1' 1)) →
        (∀ a' : Qubit, gBlk g a' 1 = orthQubitVec v0p a' • (F.V0 * tiltedP cs sn ct1' st1' 0 * F.W) +
                                     orthQubitVec v0m a' • (F.V0 * tiltedP cs sn ct1' st1' 1 * F.W)) →
        False := by
    intro ct1' st1' hct1' hst1' hV0_Z' v0p v0m hv0p hv0m hvip hAlp' hB0' hB1'
    let Pp1 := tiltedP cs sn ct1' st1' 0
    let Pm1 := tiltedP cs sn ct1' st1' 1
    have hPp1_h : (tiltedP cs sn ct1' st1' 0)ᴴ = tiltedP cs sn ct1' st1' 0 := (tiltedP_herm cs sn ct1' st1' 0).eq
    have hPm1_h : (tiltedP cs sn ct1' st1' 1)ᴴ = tiltedP cs sn ct1' st1' 1 := (tiltedP_herm cs sn ct1' st1' 1).eq
    -- Step 1: `Wᴴ` commutes with `Pp1, Pm1`:
    obtain ⟨hWh_Pp1, hWh_Pm1⟩ := tilted_zbip_W_comm cs sn ct1' st1' hcs hcs_ne hsn_ne hct1'
      g F.V0 F.W F.hV0_l F.hV0_r hV0_Z' v0p v0m hv0p hv0m hvip hAlp' hB0' hB1' hRow01_L hRow11_L
    -- Step 2: `POP(g)` at `k = 0, 1, 2, 3` via `weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP`
    -- gives `p0 = 1/2, p1 = 1/2` AND `(F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0` for all `k`!
    have hPop_v : ∀ k : Fin 4,
        let v := fun m => star (F.V0 k m)
        InStrictB2L H
          ((p0 : ℂ) • ketBra (Pp1.mulVec v) (Pp1.mulVec v) + (p0 : ℂ) • ketBra (Pm1.mulVec v) (Pm1.mulVec v) +
           (p0 : ℂ) • (vecIP v0p v0m • ketBra (Pp1.mulVec v) (Pm1.mulVec v) +
                       star (vecIP v0p v0m) • ketBra (Pm1.mulVec v) (Pp1.mulVec v)) +
           (p1 : ℂ) • ketBra (F.Wᴴ.mulVec (Pp1.mulVec v)) (F.Wᴴ.mulVec (Pp1.mulVec v)) +
           (p1 : ℂ) • ketBra (F.Wᴴ.mulVec (Pm1.mulVec v)) (F.Wᴴ.mulVec (Pm1.mulVec v)) +
           (p1 : ℂ) • (star (vecIP v0p v0m) • ketBra (F.Wᴴ.mulVec (Pp1.mulVec v)) (F.Wᴴ.mulVec (Pm1.mulVec v)) +
                       vecIP v0p v0m • ketBra (F.Wᴴ.mulVec (Pm1.mulVec v)) (F.Wᴴ.mulVec (Pp1.mulVec v)))) := by
      intro k
      have hS := hPop k
      let v : Fin 4 → ℂ := fun m => star (F.V0 k m)
      have hv_eq : F.V0ᴴ.mulVec (Pi.single k 1) = v := (star_row_eq_conjTranspose_mulVec F.V0 k).symm
      have hv_row : ∀ (a : Qubit),
          (fun m => star (gBlk g a 0 k m)) = star (v0p a) • Pp1.mulVec v + star (v0m a) • Pm1.mulVec v := fun a => by
        rw [star_row_eq_conjTranspose_mulVec, hB0' a]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp1_h, hPm1_h, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv_eq]
        rfl
      have hv_row1 : ∀ (a : Qubit),
          (fun m => star (gBlk g a 1 k m)) =
            star (orthQubitVec v0p a) • F.Wᴴ.mulVec (Pp1.mulVec v) +
            star (orthQubitVec v0m a) • F.Wᴴ.mulVec (Pm1.mulVec v) := fun a => by
        rw [star_row_eq_conjTranspose_mulVec, hB1' a]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp1_h, hPm1_h, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv_eq]
        rfl
      have h0_eq : ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
          ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) =
          ketBra (Pp1.mulVec v) (Pp1.mulVec v) + ketBra (Pm1.mulVec v) (Pm1.mulVec v) +
          vecIP v0p v0m • ketBra (Pp1.mulVec v) (Pm1.mulVec v) +
          star (vecIP v0p v0m) • ketBra (Pm1.mulVec v) (Pp1.mulVec v) := by
        rw [hv_row 0, hv_row 1]
        ext i j
        simp only [ketBra, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star]
        have hp' : star (v0p 0) * v0p 0 + star (v0p 1) * v0p 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two] using hv0p
        have hm' : star (v0m 0) * v0m 0 + star (v0m 1) * v0m 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two] using hv0m
        simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
        linear_combination (Pp1.mulVec v i * star (Pp1.mulVec v j)) * hp' +
          (Pm1.mulVec v i * star (Pm1.mulVec v j)) * hm'
      have h1_eq : ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
          ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
          ketBra (F.Wᴴ.mulVec (Pp1.mulVec v)) (F.Wᴴ.mulVec (Pp1.mulVec v)) +
          ketBra (F.Wᴴ.mulVec (Pm1.mulVec v)) (F.Wᴴ.mulVec (Pm1.mulVec v)) +
          star (vecIP v0p v0m) • ketBra (F.Wᴴ.mulVec (Pp1.mulVec v)) (F.Wᴴ.mulVec (Pm1.mulVec v)) +
          vecIP v0p v0m • ketBra (F.Wᴴ.mulVec (Pm1.mulVec v)) (F.Wᴴ.mulVec (Pp1.mulVec v)) := by
        rw [hv_row1 0, hv_row1 1]
        ext i j
        simp only [ketBra, orthQubitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_neg, star_star]
        have hp' : star (v0p 0) * v0p 0 + star (v0p 1) * v0p 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two] using hv0p
        have hm' : star (v0m 0) * v0m 0 + star (v0m 1) * v0m 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two] using hv0m
        simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
        linear_combination (F.Wᴴ.mulVec (Pp1.mulVec v) i * star (F.Wᴴ.mulVec (Pp1.mulVec v) j)) * hp' +
          (F.Wᴴ.mulVec (Pm1.mulVec v) i * star (F.Wᴴ.mulVec (Pm1.mulVec v) j)) * hm'
      rw [h0_eq, h1_eq] at hS
      convert hS using 1
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hV0_Gt_row : ∀ k : Fin 4,
        let v := fun m => star (F.V0 k m)
        (k = 0 ∨ k = 1 → Pp1.mulVec v = v ∧ Pm1.mulVec v = 0) ∧
        (k = 2 ∨ k = 3 → Pm1.mulVec v = v ∧ Pp1.mulVec v = 0) := by
      intro k
      have hVGt : F.V0 * tiltedGt cs sn ct1' st1' = weightedSignedC4Zbip * F.V0 := by
        calc F.V0 * tiltedGt cs sn ct1' st1' = (F.V0 * tiltedGt cs sn ct1' st1' * F.V0ᴴ) * F.V0 := by
              simp only [Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          _ = weightedSignedC4Zbip * F.V0 := by rw [hV0_Z']
      have hGt_v : (tiltedGt cs sn ct1' st1').mulVec (fun m => star (F.V0 k m)) =
          weightedSignedC4Zbip k k • (fun m => star (F.V0 k m)) := by
        have hAdj := congrArg Matrix.conjTranspose hVGt
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (tiltedGt_herm cs sn ct1' st1').eq] at hAdj
        have hZb_h : weightedSignedC4Zbipᴴ = weightedSignedC4Zbip := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, Matrix.conjTranspose_apply]
        rw [hZb_h] at hAdj
        have hApp := congrArg (fun M => M.mulVec (Pi.single k (1 : ℂ))) hAdj
        simp only [← Matrix.mulVec_mulVec] at hApp
        have h1 : F.V0ᴴ.mulVec (Pi.single k (1 : ℂ)) = (fun m => star (F.V0 k m)) :=
          (star_row_eq_conjTranspose_mulVec F.V0 k).symm
        have h2 : weightedSignedC4Zbip.mulVec (Pi.single k (1 : ℂ)) =
            weightedSignedC4Zbip k k • (Pi.single k (1 : ℂ) : Fin 4 → ℂ) := by
          ext i; fin_cases k <;> fin_cases i <;>
            simp [weightedSignedC4Zbip, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [h1, h2, Matrix.mulVec_smul, h1] at hApp; exact hApp
      constructor
      · intro hk
        have hz : weightedSignedC4Zbip k k = 1 := by rcases hk with rfl | rfl <;> simp [weightedSignedC4Zbip]
        rw [hz, one_smul] at hGt_v
        constructor
        · change (((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt cs sn ct1' st1')).mulVec _ = _
          rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hGt_v]
          ext i; simp; ring
        · change (((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt cs sn ct1' st1')).mulVec _ = 0
          rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hGt_v, sub_self, smul_zero]
      · intro hk
        have hz : weightedSignedC4Zbip k k = -1 := by rcases hk with rfl | rfl <;> simp [weightedSignedC4Zbip]
        rw [hz, neg_one_smul] at hGt_v
        constructor
        · change (((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt cs sn ct1' st1')).mulVec _ = _
          rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hGt_v]
          ext i; simp; ring
        · change (((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt cs sn ct1' st1')).mulVec _ = 0
          rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hGt_v, add_neg_cancel, smul_zero]
    have hv_norm : ∀ k : Fin 4, ∑ i : Fin 4, star (star (F.V0 k i)) * star (F.V0 k i) = 1 := fun k => by
      have h := congrFun (congrFun F.hV0_r k) k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_star] using h
    have hWv_norm : ∀ k : Fin 4,
        ∑ i : Fin 4, star (F.Wᴴ.mulVec (fun m => star (F.V0 k m)) i) *
                     F.Wᴴ.mulVec (fun m => star (F.V0 k m)) i = 1 := fun k => by
      have h := congrFun (congrFun (show (F.V0 * F.W) * (F.V0 * F.W)ᴴ = 1 by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F.W F.Wᴴ, F.hW_r, Matrix.one_mul, F.hV0_r]) k) k
      have h1 : F.Wᴴ.mulVec (fun m => star (F.V0 k m)) = fun m => star ((F.V0 * F.W) k m) := by
        rw [star_row_eq_conjTranspose_mulVec, star_row_eq_conjTranspose_mulVec,
            Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
      rw [h1]
      have h2 : ∑ i : Fin 4, star (star ((F.V0 * F.W) k i)) * star ((F.V0 * F.W) k i) =
          ((F.V0 * F.W) * (F.V0 * F.W)ᴴ) k k := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_star]
      rw [h2, h, Matrix.one_apply_eq]
    have hkb0l : ∀ u : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) u = 0 := fun u => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hkb0r : ∀ u : Fin 4 → ℂ, ketBra u (0 : Fin 4 → ℂ) = 0 := fun u => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hIpEq : ∀ k : Fin 4, (F.V0 * F.Wᴴ * F.V0ᴴ) k k =
        ∑ i : Fin 4, star (star (F.V0 k i)) * F.Wᴴ.mulVec (fun m => star (F.V0 k m)) i := fun k => by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_star,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hPop_k01 : ∀ k : Fin 4, k = 0 ∨ k = 1 →
        p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ (F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0 := by
      intro k hk
      obtain ⟨hPp_v, hPm_v⟩ := (hV0_Gt_row k).1 hk
      have hD_L := hPop_v k
      dsimp only at hD_L
      simp only [hPp_v, hPm_v, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero] at hD_L
      have hRes := weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP cs sn ct1' st1' hcs hcs_ne hsn_ne
        hct1' hst1' p0 p1 hp0 hp1 hpSum (fun m => star (F.V0 k m))
        (F.Wᴴ.mulVec (fun m => star (F.V0 k m))) (hv_norm k) (hWv_norm k) hPp_v hD_L
      exact ⟨hRes.2.1, hRes.2.2.1, (hIpEq k).trans hRes.2.2.2.2⟩
    have hPop_k23 : ∀ k : Fin 4, k = 2 ∨ k = 3 → (F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0 := by
      intro k hk
      obtain ⟨hPm_v, hPp_v⟩ := (hV0_Gt_row k).2 hk
      have hD_L := hPop_v k
      dsimp only at hD_L
      simp only [hPm_v, hPp_v, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero, zero_add] at hD_L
      have hPm_flip : tiltedP cs sn (-ct1') (-st1') 0 = Pm1 := by
        ext i j; simp [Pm1, tiltedP_zero, tiltedP_one, tiltedGt]; ring
      have hRes := weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP cs sn (-ct1') (-st1') hcs hcs_ne hsn_ne
        (by linarith) (neg_ne_zero.mpr hst1') p0 p1 hp0 hp1 hpSum (fun m => star (F.V0 k m))
        (F.Wᴴ.mulVec (fun m => star (F.V0 k m))) (hv_norm k) (hWv_norm k) (by rw [hPm_flip]; exact hPm_v) hD_L
      exact (hIpEq k).trans hRes.2.2.2.2
    obtain ⟨hp0_half, hp1_half, hD0⟩ := hPop_k01 0 (Or.inl rfl)
    have hDiag0 : ∀ k : Fin 4, (F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0 := fun k => by
      fin_cases k
      · exact hD0
      · exact (hPop_k01 1 (Or.inr rfl)).2.2
      · exact hPop_k23 2 (Or.inl rfl)
      · exact hPop_k23 3 (Or.inr rfl)
    -- Step 3: From `Row01 ∈ L_H` and `(V0 * Wᴴ * V0ᴴ) k k = 0`, extract `v0p 0 * v0p 1 = 0 ∧ v0m 0 * v0m 1 = 0`!
    -- Indeed, `Row01 = -(v0p 0 * v0p 1) • (Pp2 * V0 Wᴴ V0ᴴ * Pp2) - (v0m 0 * v0m 1) • (Pm2 * V0 Wᴴ V0ᴴ * Pm2)`
    -- commutes with `Z_bip`, hence is diagonal (`inStrictB2L_comm_Zbip_diag`), and has zero diagonal ⇒ `Row01 = 0`!
    have hVPp : F.V0 * Pp1 * F.V0ᴴ = blockDiag2 1 0 := by
      calc F.V0 * Pp1 * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * tiltedGt cs sn ct1' st1' * F.V0ᴴ) := by
            simp only [Pp1, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + weightedSignedC4Zbip) := by rw [F.hV0_r, hV0_Z']
        _ = blockDiag2 1 0 := half_one_add_Zbip_eq_blockDiag2
    have hVPm : F.V0 * Pm1 * F.V0ᴴ = blockDiag2 0 1 := by
      calc F.V0 * Pm1 * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * tiltedGt cs sn ct1' st1' * F.V0ᴴ) := by
            simp only [Pm1, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - weightedSignedC4Zbip) := by rw [F.hV0_r, hV0_Z']
        _ = blockDiag2 0 1 := half_one_sub_Zbip_eq_blockDiag2
    have hPp1_2 : Pp1 * Pp1 = Pp1 := tiltedP_idem cs sn ct1' st1' hcs hct1' 0
    have hPm1_2 : Pm1 * Pm1 = Pm1 := tiltedP_idem cs sn ct1' st1' hcs hct1' 1
    have hPp1Pm1 : Pp1 * Pm1 = 0 := tiltedP_orth cs sn ct1' st1' hcs hct1' 0 1 (by decide)
    have hPm1Pp1 : Pm1 * Pp1 = 0 := tiltedP_orth cs sn ct1' st1' hcs hct1' 1 0 (by decide)
    have hRow01_bd : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
        (-(v0p 0 * v0p 1)) • (blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0) +
        (-(v0m 0 * v0m 1)) • (blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1) := by
      have hPpWPm : Pp1 * F.Wᴴ * Pm1 = 0 := by
        rw [← hWh_Pp1, Matrix.mul_assoc, hPp1Pm1, Matrix.mul_zero]
      have hPmWPp : Pm1 * F.Wᴴ * Pp1 = 0 := by
        rw [← hWh_Pm1, Matrix.mul_assoc, hPm1Pp1, Matrix.mul_zero]
      have h1 : F.V0 * (Pp1 * F.Wᴴ * Pp1) * F.V0ᴴ = blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0 := by
        rw [← hVPp]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      have h2 : F.V0 * (Pm1 * F.Wᴴ * Pm1) * F.V0ᴴ = blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1 := by
        rw [← hVPm]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      rw [hB0' 0, hB1' 0]
      simp only [orthQubitVec, Matrix.cons_val_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, star_neg, star_star, hPp1_h, hPm1_h, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      have hR1 : F.V0 * (tiltedP cs sn ct1' st1' 0 * (F.Wᴴ * (tiltedP cs sn ct1' st1' 1 * F.V0ᴴ))) = 0 := by
        change F.V0 * (Pp1 * (F.Wᴴ * (Pm1 * F.V0ᴴ))) = 0
        rw [← Matrix.mul_assoc Pp1 F.Wᴴ, ← Matrix.mul_assoc (Pp1 * F.Wᴴ) Pm1, hPpWPm, Matrix.zero_mul, Matrix.mul_zero]
      have hR2 : F.V0 * (tiltedP cs sn ct1' st1' 1 * (F.Wᴴ * (tiltedP cs sn ct1' st1' 0 * F.V0ᴴ))) = 0 := by
        change F.V0 * (Pm1 * (F.Wᴴ * (Pp1 * F.V0ᴴ))) = 0
        rw [← Matrix.mul_assoc Pm1 F.Wᴴ, ← Matrix.mul_assoc (Pm1 * F.Wᴴ) Pp1, hPmWPp, Matrix.zero_mul, Matrix.mul_zero]
      rw [hR1, hR2, smul_zero, smul_zero, add_zero, zero_add]
      have h1' : F.V0 * (tiltedP cs sn ct1' st1' 0 * (F.Wᴴ * (tiltedP cs sn ct1' st1' 0 * F.V0ᴴ))) =
          blockDiag2 1 0 * (F.V0 * (F.Wᴴ * (F.V0ᴴ * blockDiag2 1 0))) := by
        simpa only [Pp1, Matrix.mul_assoc] using h1
      have h2' : F.V0 * (tiltedP cs sn ct1' st1' 1 * (F.Wᴴ * (tiltedP cs sn ct1' st1' 1 * F.V0ᴴ))) =
          blockDiag2 0 1 * (F.V0 * (F.Wᴴ * (F.V0ᴴ * blockDiag2 0 1))) := by
        simpa only [Pm1, Matrix.mul_assoc] using h2
      rw [h1', h2', smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have hRow01_zero : gBlk g 0 0 * (gBlk g 0 1)ᴴ = 0 := by
      have hComm : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * weightedSignedC4Zbip =
          weightedSignedC4Zbip * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
        rw [hRow01_bd, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_smul]
        congr 1
        · congr 1
          calc blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0 * weightedSignedC4Zbip
              = blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * (blockDiag2 1 0 * weightedSignedC4Zbip) := by rw [Matrix.mul_assoc]
            _ = (weightedSignedC4Zbip * blockDiag2 1 0) * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0 := by
                rw [blockDiag2_one_zero_mul_Zbip, Zbip_mul_blockDiag2_one_zero]
            _ = weightedSignedC4Zbip * (blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0) := by
                simp only [Matrix.mul_assoc]
        · congr 1
          calc blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1 * weightedSignedC4Zbip
              = blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * (blockDiag2 0 1 * weightedSignedC4Zbip) := by rw [Matrix.mul_assoc]
            _ = (weightedSignedC4Zbip * blockDiag2 0 1) * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1 := by
                rw [blockDiag2_zero_one_mul_Zbip, Zbip_mul_blockDiag2_zero_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
            _ = weightedSignedC4Zbip * (blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1) := by
                simp only [Matrix.mul_assoc]
      have hOff := inStrictB2L_comm_Zbip_diag cs sn hcs_ne _ hRow01_L hComm
      ext i j
      by_cases hij : i = j
      · subst hij; rw [hRow01_bd]
        generalize hX : F.V0 * F.Wᴴ * F.V0ᴴ = X at hDiag0 ⊢
        fin_cases i <;> simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, hDiag0 0, hDiag0 1, hDiag0 2, hDiag0 3]
      · exact hOff i j hij
    have hv0p_m : v0p 0 * v0p 1 = 0 := by
      have hMul : blockDiag2 1 0 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * blockDiag2 1 0 = 0 := by
        rw [hRow01_zero, Matrix.mul_zero, Matrix.zero_mul]
      rw [hRow01_bd] at hMul
      have hPp2_2 : (blockDiag2 (1 : CMatrix (Fin 2) (Fin 2)) 0) * blockDiag2 1 0 = blockDiag2 1 0 := by
        rw [blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (blockDiag2 1 0) (blockDiag2 1 0), hPp2_2,
        ← Matrix.mul_assoc (blockDiag2 1 0) (blockDiag2 0 1), blockDiag2_one_zero_mul_zero_one,
        Matrix.zero_mul, smul_zero, add_zero] at hMul
      simp only [← Matrix.mul_assoc] at hMul
      by_contra hne
      have hB0 : blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0 = 0 := by
        have h := congrArg ((-(v0p 0 * v0p 1))⁻¹ • ·) hMul
        dsimp only at h
        rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul, smul_zero] at h
        simpa only [Matrix.mul_assoc] using h
      have hUW : (blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0) *
          (blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0)ᴴ = blockDiag2 1 0 := by
        have h1 : blockDiag2 1 0 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 1 0 = F.V0 * (Pp1 * F.Wᴴ * Pp1) * F.V0ᴴ := by
          rw [← hVPp]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        have hPp1_h' : Pp1ᴴ = Pp1 := hPp1_h
        rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hPp1_h']
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        have hInn : Pp1 * (F.Wᴴ * (Pp1 * (Pp1 * (F.W * Pp1)))) = Pp1 := by
          calc Pp1 * (F.Wᴴ * (Pp1 * (Pp1 * (F.W * Pp1))))
              = Pp1 * (F.Wᴴ * Pp1) * (F.W * Pp1) := by rw [← Matrix.mul_assoc Pp1 Pp1, hPp1_2]; simp only [Matrix.mul_assoc]
            _ = Pp1 * (Pp1 * F.Wᴴ) * (F.W * Pp1) := by rw [hWh_Pp1]
            _ = (Pp1 * Pp1) * (F.Wᴴ * F.W) * Pp1 := by simp only [Matrix.mul_assoc]
            _ = Pp1 := by rw [hPp1_2, F.hW_l, Matrix.mul_one, hPp1_2]
        have hEq : F.V0 * (Pp1 * (F.Wᴴ * (Pp1 * (Pp1 * (F.W * (Pp1 * F.V0ᴴ)))))) =
            F.V0 * (Pp1 * (F.Wᴴ * (Pp1 * (Pp1 * (F.W * Pp1))))) * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        rw [hEq, hInn, hVPp]
      rw [hB0, Matrix.zero_mul] at hUW
      have h00 := congrFun (congrFun hUW 0) 0; simp [blockDiag2] at h00
    have hv0m_m : v0m 0 * v0m 1 = 0 := by
      have hMul : blockDiag2 0 1 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * blockDiag2 0 1 = 0 := by
        rw [hRow01_zero, Matrix.mul_zero, Matrix.zero_mul]
      rw [hRow01_bd] at hMul
      have hPm2_2 : (blockDiag2 (0 : CMatrix (Fin 2) (Fin 2)) 1) * blockDiag2 0 1 = blockDiag2 0 1 := by
        rw [blockDiag2_mul, Matrix.mul_one, Matrix.mul_zero]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (blockDiag2 0 1) (blockDiag2 0 1), hPm2_2,
        ← Matrix.mul_assoc (blockDiag2 0 1) (blockDiag2 1 0), blockDiag2_zero_one_mul_one_zero,
        Matrix.zero_mul, smul_zero, zero_add] at hMul
      simp only [← Matrix.mul_assoc] at hMul
      by_contra hne
      have hB0 : blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1 = 0 := by
        have h := congrArg ((-(v0m 0 * v0m 1))⁻¹ • ·) hMul
        dsimp only at h
        rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul, smul_zero] at h
        simpa only [Matrix.mul_assoc] using h
      have hUW : (blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1) *
          (blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1)ᴴ = blockDiag2 0 1 := by
        have h1 : blockDiag2 0 1 * (F.V0 * F.Wᴴ * F.V0ᴴ) * blockDiag2 0 1 = F.V0 * (Pm1 * F.Wᴴ * Pm1) * F.V0ᴴ := by
          rw [← hVPm]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        have hPm1_h' : Pm1ᴴ = Pm1 := hPm1_h
        rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hPm1_h']
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        have hInn : Pm1 * (F.Wᴴ * (Pm1 * (Pm1 * (F.W * Pm1)))) = Pm1 := by
          calc Pm1 * (F.Wᴴ * (Pm1 * (Pm1 * (F.W * Pm1))))
              = Pm1 * (F.Wᴴ * Pm1) * (F.W * Pm1) := by rw [← Matrix.mul_assoc Pm1 Pm1, hPm1_2]; simp only [Matrix.mul_assoc]
            _ = Pm1 * (Pm1 * F.Wᴴ) * (F.W * Pm1) := by rw [hWh_Pm1]
            _ = (Pm1 * Pm1) * (F.Wᴴ * F.W) * Pm1 := by simp only [Matrix.mul_assoc]
            _ = Pm1 := by rw [hPm1_2, F.hW_l, Matrix.mul_one, hPm1_2]
        have hEq : F.V0 * (Pm1 * (F.Wᴴ * (Pm1 * (Pm1 * (F.W * (Pm1 * F.V0ᴴ)))))) =
            F.V0 * (Pm1 * (F.Wᴴ * (Pm1 * (Pm1 * (F.W * Pm1))))) * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        rw [hEq, hInn, hVPm]
      rw [hB0, Matrix.zero_mul] at hUW
      have h22 := congrFun (congrFun hUW 2) 2; simp [blockDiag2] at h22
    -- Step 4: Dispatch the two qubit-monomial patterns to unified `tilted_zbip_monomial_false`!
    have hPopAdj' : ∀ k : Fin 4,
        InStrictB2L H
          (((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                                ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
           ((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                                ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))) := by
      intro k; have h := hPopAdj k; rwa [hp0_half, hp1_half] at h
    have hv0p_sum : ‖v0p 0‖ ^ 2 + ‖v0p 1‖ ^ 2 = 1 := by
      have h := congrArg Complex.re hv0p
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hr, hr] at h
    have hv0m_sum : ‖v0m 0‖ ^ 2 + ‖v0m 1‖ ^ 2 = 1 := by
      have h := congrArg Complex.re hv0m
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
      have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rwa [hr, hr] at h
    have hW_Gt1 : F.W * tiltedGt cs sn ct1' st1' * F.Wᴴ = tiltedGt cs sn ct1' st1' := by
      have hW_Pp1 : F.W * Pp1 = Pp1 * F.W := by
        have h := congrArg Matrix.conjTranspose hWh_Pp1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPp1_h] at h
        exact h.symm
      have hW_Pm1 : F.W * Pm1 = Pm1 * F.W := by
        have h := congrArg Matrix.conjTranspose hWh_Pm1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPm1_h] at h
        exact h.symm
      have hGt_sub : tiltedGt cs sn ct1' st1' = Pp1 - Pm1 := by
        ext i j; simp [Pp1, Pm1, tiltedP_zero, tiltedP_one]; ring
      rw [hGt_sub, Matrix.mul_sub, hW_Pp1, hW_Pm1, ← Matrix.sub_mul, Matrix.mul_assoc, F.hW_r, Matrix.mul_one]
    rcases mul_eq_zero.mp hv0p_m with hp0_z | hp1_z
    · -- `v0p 0 = 0`, `v0m 1 = 0`: flip `(ct1', st1') → (-ct1', -st1')`, use `(ca2, sa2) = (0, 1)`!
      have hm1_z : v0m 1 = 0 := by
        rcases mul_eq_zero.mp hv0m_m with hm0_z | hm1_z
        · exfalso; apply hAlp'
          rw [hp0_z, hm0_z]
        · exact hm1_z
      have hα_n : star (v0m 0) * v0m 0 = 1 := by
        have h := hv0m; simp [vecIP, Fin.sum_univ_two, hm1_z] at h; exact h
      have hβ_n : star (v0p 1) * v0p 1 = 1 := by
        have h := hv0p; simp [vecIP, Fin.sum_univ_two, hp0_z] at h; exact h
      obtain ⟨ca1, sa1, hca1, hct1_eq, hst1_eq⟩ := exists_half_angle_real (-ct1') (-st1') (by linarith)
      have hca1_ne : ca1 ≠ 0 := fun h0 => neg_ne_zero.mpr hst1' (by rw [← hst1_eq, h0]; ring)
      have hsa1_ne : sa1 ≠ 0 := fun h0 => neg_ne_zero.mpr hst1' (by rw [← hst1_eq, h0]; ring)
      have hV0_negZ : F.V0 * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * F.V0ᴴ =
          tiltedGt cs sn (0 ^ 2 - 1 ^ 2) (2 * 0 * 1) := by
        rw [hct1_eq, hst1_eq]
        have h1 : tiltedGt cs sn (-ct1') (-st1') = -tiltedGt cs sn ct1' st1' := by ext i j; simp [tiltedGt]; ring
        have h2 : tiltedGt cs sn (0 ^ 2 - 1 ^ 2) (2 * 0 * 1) = -weightedSignedC4Zbip := by
          ext i j; simp [tiltedGt]
        rw [h1, h2, Matrix.mul_neg, Matrix.neg_mul, hV0_Z']
      have hW_Gt1' : F.W * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * F.Wᴴ =
          tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) := by
        rw [hct1_eq, hst1_eq]
        have h1 : tiltedGt cs sn (-ct1') (-st1') = -tiltedGt cs sn ct1' st1' := by ext i j; simp [tiltedGt]; ring
        rw [h1, Matrix.mul_neg, Matrix.neg_mul, hW_Gt1]
      obtain ⟨A, B, hAl, hAr, hBl, hBr, hV0_fac⟩ := unitary_intertwining_tiltedGt_factor cs sn ca1 sa1 0 1
        hcs hca1 (by norm_num) F.V0 F.hV0_l F.hV0_r hV0_negZ
      obtain ⟨W1, W2, hW1l, hW1r, hW2l, hW2r, hW_fac⟩ := unitary_intertwining_tiltedGt_factor cs sn ca1 sa1 ca1 sa1
        hcs hca1 hca1 F.W F.hW_l F.hW_r hW_Gt1'
      have hP0f : tiltedP cs sn (-ct1') (-st1') 0 = tiltedP cs sn ct1' st1' 1 := by
        ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
      have hP1f : tiltedP cs sn (-ct1') (-st1') 1 = tiltedP cs sn ct1' st1' 0 := by
        ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
      exact tilted_zbip_monomial_false cs sn (-ct1') (-st1') ca1 sa1 0 1 hcs hcs_ne hsn_ne
        (by linarith) (neg_ne_zero.mpr hst1') hca1 hca1_ne hsa1_ne hct1_eq hst1_eq (Or.inr ⟨rfl, rfl⟩)
        A B W1 W2 hAl hAr hBl hBr hW1l hW1r hW2l hW2r
        (fun k => by rw [← hV0_fac, ← hW_fac]; exact hDiag0 k)
        g (v0m 0) (v0p 1) hα_n hβ_n
        (by have h := hB0' 0; rw [hp0_z, zero_smul, zero_add, hV0_fac, ← hP0f] at h; exact h)
        (by have h := hB0' 1; rw [hm1_z, zero_smul, add_zero, hV0_fac, ← hP1f] at h; exact h)
        (by have h := hB1' 0
            simp only [orthQubitVec, Matrix.cons_val_zero, hm1_z, star_zero, neg_zero, zero_smul, add_zero] at h
            rw [hV0_fac, hW_fac, ← hP1f] at h; exact h)
        (by have h := hB1' 1
            simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, hp0_z, star_zero, zero_smul, zero_add] at h
            rw [hV0_fac, hW_fac, ← hP0f] at h; exact h)
        hPopAdj' hC01_g2_L hR01_g2_L
    · -- `v0p 1 = 0`, `v0m 0 = 0`: direct `(ca2, sa2) = (1, 0)`!
      have hm0_z : v0m 0 = 0 := by
        rcases mul_eq_zero.mp hv0m_m with hm0_z | hm1_z
        · exact hm0_z
        · exfalso; apply hAlp'
          have h1 : ‖v0p 0‖ ^ 2 = 1 := by rw [hp1_z] at hv0p_sum; simpa using hv0p_sum
          have h2 : ‖v0m 0‖ ^ 2 = 1 := by rw [hm1_z] at hv0m_sum; simpa using hv0m_sum
          linarith
      have hα_n : star (v0p 0) * v0p 0 = 1 := by
        have h := hv0p; simp [vecIP, Fin.sum_univ_two, hp1_z] at h; exact h
      have hβ_n : star (v0m 1) * v0m 1 = 1 := by
        have h := hv0m; simp [vecIP, Fin.sum_univ_two, hm0_z] at h; exact h
      obtain ⟨ca1, sa1, hca1, hct1_eq, hst1_eq⟩ := exists_half_angle_real ct1' st1' hct1'
      have hca1_ne : ca1 ≠ 0 := fun h0 => hst1' (by rw [← hst1_eq, h0]; ring)
      have hsa1_ne : sa1 ≠ 0 := fun h0 => hst1' (by rw [← hst1_eq, h0]; ring)
      have hV0_Z2 : F.V0 * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * F.V0ᴴ =
          tiltedGt cs sn (1 ^ 2 - 0 ^ 2) (2 * 1 * 0) := by
        rw [hct1_eq, hst1_eq, hV0_Z']; ext i j; simp [tiltedGt]
      have hW_Gt1' : F.W * tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) * F.Wᴴ =
          tiltedGt cs sn (ca1 ^ 2 - sa1 ^ 2) (2 * ca1 * sa1) := by
        rw [hct1_eq, hst1_eq]; exact hW_Gt1
      obtain ⟨A, B, hAl, hAr, hBl, hBr, hV0_fac⟩ := unitary_intertwining_tiltedGt_factor cs sn ca1 sa1 1 0
        hcs hca1 (by norm_num) F.V0 F.hV0_l F.hV0_r hV0_Z2
      obtain ⟨W1, W2, hW1l, hW1r, hW2l, hW2r, hW_fac⟩ := unitary_intertwining_tiltedGt_factor cs sn ca1 sa1 ca1 sa1
        hcs hca1 hca1 F.W F.hW_l F.hW_r hW_Gt1'
      exact tilted_zbip_monomial_false cs sn ct1' st1' ca1 sa1 1 0 hcs hcs_ne hsn_ne
        hct1' hst1' hca1 hca1_ne hsa1_ne hct1_eq hst1_eq (Or.inl ⟨rfl, rfl⟩)
        A B W1 W2 hAl hAr hBl hBr hW1l hW1r hW2l hW2r
        (fun k => by rw [← hV0_fac, ← hW_fac]; exact hDiag0 k)
        g (v0p 0) (v0m 1) hα_n hβ_n
        (by have h := hB0' 0; rw [hm0_z, zero_smul, add_zero, hV0_fac] at h; exact h)
        (by have h := hB0' 1; rw [hp1_z, zero_smul, zero_add, hV0_fac] at h; exact h)
        (by have h := hB1' 0
            simp only [orthQubitVec, Matrix.cons_val_zero, hp1_z, star_zero, neg_zero, zero_smul, zero_add] at h
            rw [hV0_fac, hW_fac] at h; exact h)
        (by have h := hB1' 1
            simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, hm0_z, star_zero, zero_smul, add_zero] at h
            rw [hV0_fac, hW_fac] at h; exact h)
        hPopAdj' hC01_g2_L hR01_g2_L
  rcases hV0_Z with hPos | hNeg
  · exact hPosCase ct1 st1 hct1 hst1_ne hPos F.u0p F.u0m F.hu0p F.hu0m F.hip_lt hAlpha
      (fun a' => by have h := F.hBlk0 a'; rw [hGt] at h; simpa only [tiltedP_zero, tiltedP_one] using h)
      (fun a' => by have h := F.hBlk1 a'; rw [hGt] at h; simpa only [tiltedP_zero, tiltedP_one] using h)
  · have hV0_flip : F.V0 * tiltedGt cs sn (-ct1) (-st1) * F.V0ᴴ = weightedSignedC4Zbip := by
      have hNegGt : tiltedGt cs sn (-ct1) (-st1) = -tiltedGt cs sn ct1 st1 := by
        ext i j; simp [tiltedGt]; ring
      rw [hNegGt, Matrix.mul_neg, Matrix.neg_mul, hNeg, neg_neg]
    have hP0_flip : tiltedP cs sn (-ct1) (-st1) 0 = tiltedP cs sn ct1 st1 1 := by
      ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
    have hP1_flip : tiltedP cs sn (-ct1) (-st1) 1 = tiltedP cs sn ct1 st1 0 := by
      ext i j; simp [tiltedP_zero, tiltedP_one, tiltedGt]; ring
    have hvip_flip : ‖vecIP F.u0m F.u0p‖ < 1 := by
      have hConj : vecIP F.u0m F.u0p = star (vecIP F.u0p F.u0m) := by
        simp [vecIP, Fin.sum_univ_two, star_add, star_mul', mul_comm]
      rw [hConj, norm_star]; exact F.hip_lt
    exact hPosCase (-ct1) (-st1) (by linarith) (neg_ne_zero.mpr hst1_ne) hV0_flip F.u0m F.u0p
      F.hu0m F.hu0p hvip_flip hAlpha.symm
      (fun a' => by
        have h := F.hBlk0 a'; rw [hGt] at h
        rw [hP0_flip, hP1_flip, add_comm]; simpa only [tiltedP_zero, tiltedP_one] using h)
      (fun a' => by
        have h := F.hBlk1 a'; rw [hGt] at h
        rw [hP0_flip, hP1_flip, add_comm]; simpa only [tiltedP_zero, tiltedP_one] using h)

set_option maxHeartbeats 400000 in
/-- **Step 1C-2b (All 4 Adjacent Balanced Diagonal Involutions Kill):**
If `F : ActiveSliceForm (weightedSignedC4H cs sn) g` has `F.Gtilde = tiltedGt cs sn ct1 st1` (`st1 ≠ 0`),
`‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`, and `F.V0 * Gt1 * F.V0ᴴ = diag(s)` with `s i ∈ {±1}`, `s 0 ≠ s 1`, `s 2 ≠ s 3`,
then `MAT(gᴴ) + POP(g) + MAT(g^2)` (`c0_00(g^2)`) yields `False`! -/
theorem weightedSignedC4_alpha_tilted_adj_diag_false
    (cs sn ct1 st1 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct1 st1)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hs01 : s 0 ≠ s 1) (hs23 : s 2 ≠ s 3)
    (hV0_D : F.V0 * tiltedGt cs sn ct1 st1 * F.V0ᴴ = Matrix.diagonal (fun i => (s i : ℂ)))
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hC00_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0)) :
    False := by
  let H := weightedSignedC4H cs sn
  let Gt1 := tiltedGt cs sn ct1 st1
  let Pp1 := tiltedP cs sn ct1 st1 0
  let Pm1 := tiltedP cs sn ct1 st1 1
  let D : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (s i : ℂ))
  let PpD : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (((1 + s i) / 2 : ℝ) : ℂ))
  let PmD : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => (((1 - s i) / 2 : ℝ) : ℂ))
  have hPp1_2 := tiltedP_idem cs sn ct1 st1 hcs hct1 0
  have hPm1_2 := tiltedP_idem cs sn ct1 st1 hcs hct1 1
  have hPp1Pm1 := tiltedP_orth cs sn ct1 st1 hcs hct1 0 1 (by decide)
  have hPm1Pp1 := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
  have hSum1 := tiltedP_sum cs sn ct1 st1
  have hPp1_h : Pp1ᴴ = Pp1 := (tiltedP_herm cs sn ct1 st1 0).eq
  have hPm1_h : Pm1ᴴ = Pm1 := (tiltedP_herm cs sn ct1 st1 1).eq
  have hVPp : F.V0 * Pp1 * F.V0ᴴ = PpD := by
    calc F.V0 * Pp1 * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * Gt1 * F.V0ᴴ) := by
          simp only [Pp1, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 + D) := by rw [F.hV0_r, hV0_D]
      _ = PpD := by
          ext i j; simp only [PpD, D, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          by_cases h : i = j
          · subst h; simp; ring
          · simp [h]
  have hVPm : F.V0 * Pm1 * F.V0ᴴ = PmD := by
    calc F.V0 * Pm1 * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * Gt1 * F.V0ᴴ) := by
          simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (1 - D) := by rw [F.hV0_r, hV0_D]
      _ = PmD := by
          ext i j; simp only [PmD, D, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          by_cases h : i = j
          · subst h; simp; ring
          · simp [h]
  -- Pick `i0, i1 ∈ {0, 1}` with `s i0 = 1, s i1 = -1` and `j0, j1 ∈ {2, 3}` with `s j0 = 1, s j1 = -1`:
  have hIdx01 : ∃ i0 i1 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ (i1 = 0 ∨ i1 = 1) ∧ s i0 = 1 ∧ s i1 = -1 := by
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hs01
    · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, h0, h1⟩
    · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, h1, h0⟩
    · exact absurd (h0.trans h1.symm) hs01
  have hIdx23 : ∃ j0 j1 : Fin 4, (j0 = 2 ∨ j0 = 3) ∧ (j1 = 2 ∨ j1 = 3) ∧ s j0 = 1 ∧ s j1 = -1 := by
    rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3
    · exact absurd (h2.trans h3.symm) hs23
    · exact ⟨2, 3, Or.inl rfl, Or.inr rfl, h2, h3⟩
    · exact ⟨3, 2, Or.inr rfl, Or.inl rfl, h3, h2⟩
    · exact absurd (h2.trans h3.symm) hs23
  obtain ⟨i0, i1, hi0, hi1, hsi0, hsi1⟩ := hIdx01
  obtain ⟨j0, j1, hj0, hj1, hsj0, hsj1⟩ := hIdx23
  have hEdgeNe : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → H a b ≠ 0 := by
    intro a b ha hb
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simpa [H, weightedSignedC4H] using hcsC
    · simpa [H, weightedSignedC4H] using hsnC
    · simpa [H, weightedSignedC4H] using neg_ne_zero.mpr hsnC
    · simpa [H, weightedSignedC4H] using hcsC
  have hNe_01_23 : ∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → a ≠ b := by
    intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  -- Step 1: `K := V0 (Pp1 Wᴴ Pm1 - Pm1 Wᴴ Pp1) V0ᴴ ∈ L_H` anticommutes with `D` ⇒ `K = 0` directly!
  obtain ⟨_, hRow01, hSumR⟩ := activeSliceForm_row_grams F
  rw [hGt] at hRow01 hSumR
  have hDetNe := qubit_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m F.hip_lt
  let K := F.V0 * (Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1) * F.V0ᴴ
  have hK_L : InStrictB2L H K := by
    have hEq : K = (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1)⁻¹ •
        (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
      rw [hSumR, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]; rfl
    rw [hEq]; exact inStrictB2L_smul _ (inStrictB2L_add hRow01_L hRow11_L)
  have hK_anti : K * D + D * K = 0 := by
    have hAnti1 : (Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1) * Gt1 +
        Gt1 * (Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1) = 0 := by
      have hGtPp : Gt1 * Pp1 = Pp1 := by
        simp only [Pp1, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; rw [add_comm]
      have hPpGt : Pp1 * Gt1 = Pp1 := by
        simp only [Pp1, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; rw [add_comm]
      have hGtPm : Gt1 * Pm1 = -Pm1 := by
        simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; ext i j; simp; ring
      have hPmGt : Pm1 * Gt1 = -Pm1 := by
        simp only [Pm1, tiltedP_one, Gt1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; ext i j; simp; ring
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hPmGt, hPpGt,
        ← Matrix.mul_assoc Gt1 Pp1, hGtPp, ← Matrix.mul_assoc Gt1 Pm1, hGtPm,
        Matrix.mul_neg, Matrix.neg_mul]; abel
    calc K * D + D * K = F.V0 * ((Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1) * Gt1 +
          Gt1 * (Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1)) * F.V0ᴴ := by
          have hDeq : D = F.V0 * Gt1 * F.V0ᴴ := hV0_D.symm
          rw [hDeq]; simp only [K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
              ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hAnti1, Matrix.mul_zero, Matrix.zero_mul]
  have hK0 : K = 0 := by
    rcases hK_L with ⟨d, γ, hK_eq⟩
    rw [hK_eq] at hK_anti
    have hγ0 : γ = 0 := by
      have hE := congrFun (congrFun hK_anti i0) j0
      simp only [D, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.zero_apply, if_neg (hNe_01_23 i0 j0 hi0 hj0), hsi0, hsj0,
        smul_eq_mul, zero_add, Complex.ofReal_one, mul_one, one_mul] at hE
      have h1 : γ * H i0 j0 = 0 := by linear_combination hE / 2
      exact (mul_eq_zero.mp h1).resolve_right (hEdgeNe i0 j0 hi0 hj0)
    have hd0 : ∀ i, d i = 0 := fun i => by
      have hE := congrFun (congrFun hK_anti i) i
      simp only [D, hγ0, zero_smul, add_zero, Matrix.add_apply, Matrix.mul_diagonal,
        Matrix.diagonal_apply, Matrix.zero_apply, ↓reduceIte] at hE
      have hsi_ne : (s i : ℂ) ≠ 0 := by
        rcases hs i with h | h <;> rw [h] <;> norm_num
      have h1 : d i * (s i : ℂ) = 0 := by linear_combination hE / 2
      exact (mul_eq_zero.mp h1).resolve_right hsi_ne
    rw [hK_eq, hγ0, zero_smul, add_zero]; ext i j; simp [Matrix.diagonal_apply, hd0]
  have hDiff0 : Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1 = 0 := by
    calc Pp1 * F.Wᴴ * Pm1 - Pm1 * F.Wᴴ * Pp1 = F.V0ᴴ * K * F.V0 := by
          simp only [K, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  have hPpWPm : Pp1 * F.Wᴴ * Pm1 = 0 := by
    have h := congrArg (fun X => Pp1 * X * Pm1) hDiff0
    dsimp only at h
    have h1 : Pp1 * (Pp1 * F.Wᴴ * Pm1) * Pm1 = Pp1 * F.Wᴴ * Pm1 := by
      calc Pp1 * (Pp1 * F.Wᴴ * Pm1) * Pm1 = (Pp1 * Pp1) * F.Wᴴ * (Pm1 * Pm1) := by simp only [Matrix.mul_assoc]
        _ = Pp1 * F.Wᴴ * Pm1 := by rw [hPp1_2, hPm1_2]
    have h2 : Pp1 * (Pm1 * F.Wᴴ * Pp1) * Pm1 = 0 := by
      calc Pp1 * (Pm1 * F.Wᴴ * Pp1) * Pm1 = (Pp1 * Pm1) * F.Wᴴ * Pp1 * Pm1 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPp1Pm1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_zero, Matrix.mul_zero, Matrix.zero_mul] at h; exact h
  have hPmWPp : Pm1 * F.Wᴴ * Pp1 = 0 := by
    have h := congrArg (fun X => Pm1 * X * Pp1) hDiff0
    dsimp only at h
    have h1 : Pm1 * (Pp1 * F.Wᴴ * Pm1) * Pp1 = 0 := by
      calc Pm1 * (Pp1 * F.Wᴴ * Pm1) * Pp1 = (Pm1 * Pp1) * F.Wᴴ * Pm1 * Pp1 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPm1Pp1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have h2 : Pm1 * (Pm1 * F.Wᴴ * Pp1) * Pp1 = Pm1 * F.Wᴴ * Pp1 := by
      calc Pm1 * (Pm1 * F.Wᴴ * Pp1) * Pp1 = (Pm1 * Pm1) * F.Wᴴ * (Pp1 * Pp1) := by simp only [Matrix.mul_assoc]
        _ = Pm1 * F.Wᴴ * Pp1 := by rw [hPm1_2, hPp1_2]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, zero_sub, Matrix.mul_zero, Matrix.zero_mul,
      neg_eq_zero] at h; exact h
  have hWh_Pp1 : F.Wᴴ * Pp1 = Pp1 * F.Wᴴ := by
    calc F.Wᴴ * Pp1 = (Pp1 + Pm1) * F.Wᴴ * Pp1 := by rw [hSum1, Matrix.one_mul]
      _ = Pp1 * F.Wᴴ * Pp1 + Pm1 * F.Wᴴ * Pp1 := by simp only [Matrix.add_mul]
      _ = Pp1 * F.Wᴴ * Pp1 + Pp1 * F.Wᴴ * Pm1 := by rw [hPmWPp, hPpWPm]
      _ = Pp1 * F.Wᴴ * (Pp1 + Pm1) := by rw [← Matrix.mul_add]
      _ = Pp1 * F.Wᴴ := by rw [hSum1, Matrix.mul_one]
  have hWh_Pm1 : F.Wᴴ * Pm1 = Pm1 * F.Wᴴ := by
    calc F.Wᴴ * Pm1 = (Pp1 + Pm1) * F.Wᴴ * Pm1 := by rw [hSum1, Matrix.one_mul]
      _ = Pp1 * F.Wᴴ * Pm1 + Pm1 * F.Wᴴ * Pm1 := by simp only [Matrix.add_mul]
      _ = Pm1 * F.Wᴴ * Pp1 + Pm1 * F.Wᴴ * Pm1 := by rw [hPpWPm, hPmWPp]
      _ = Pm1 * F.Wᴴ * (Pp1 + Pm1) := by rw [← Matrix.mul_add]
      _ = Pm1 * F.Wᴴ := by rw [hSum1, Matrix.mul_one]
  -- Step 2: `B00 B01ᴴ ∈ L_H` commutes with `D` ⇒ diagonal!
  have hRow01_simp : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (PpD * (F.V0 * F.Wᴴ * F.V0ᴴ) * PpD) +
      (-(F.u0m 0 * F.u0m 1)) • (PmD * (F.V0 * F.Wᴴ * F.V0ᴴ) * PmD) := by
    have hL1 : F.V0 * (Pp1 * F.Wᴴ * Pp1) * F.V0ᴴ = PpD * (F.V0 * F.Wᴴ * F.V0ᴴ) * PpD := by
      rw [← hVPp]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    have hL2 : F.V0 * (Pm1 * F.Wᴴ * Pm1) * F.V0ᴴ = PmD * (F.V0 * F.Wᴴ * F.V0ᴴ) * PmD := by
      rw [← hVPm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    have hR01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
        F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp1 * F.Wᴴ * Pp1) + (-(F.u0p 0 * F.u0m 1)) • (Pp1 * F.Wᴴ * Pm1) +
                (-(F.u0m 0 * F.u0p 1)) • (Pm1 * F.Wᴴ * Pp1) + (-(F.u0m 0 * F.u0m 1)) • (Pm1 * F.Wᴴ * Pm1)) * F.V0ᴴ := hRow01
    rw [hR01, hPpWPm, hPmWPp, smul_zero, smul_zero, add_zero, add_zero]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hL1, hL2]
  have hRow01_diag : ∀ a b : Fin 4, a ≠ b → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) a b = 0 := by
    rcases hRow01_L with ⟨d, γ, hM_eq⟩
    have hComm : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * D = D * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
      have hPpD : PpD * D = PpD ∧ D * PpD = PpD := by
        constructor
        · ext a b; simp only [PpD, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : a = b
          · subst h; simp; rcases hs a with hs' | hs' <;> simp [hs']
          · simp [h]
        · ext a b; simp only [PpD, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : a = b
          · subst h; simp; rcases hs a with hs' | hs' <;> simp [hs']
          · simp [h]
      have hPmD : PmD * D = -PmD ∧ D * PmD = -PmD := by
        constructor
        · ext a b; simp only [PmD, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.neg_apply]
          by_cases h : a = b
          · subst h; simp; rcases hs a with hs' | hs' <;> simp [hs']
          · simp [h]
        · ext a b; simp only [PmD, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.neg_apply]
          by_cases h : a = b
          · subst h; simp; rcases hs a with hs' | hs' <;> simp [hs']
          · simp [h]
      rw [hRow01_simp]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
        hPpD.1, hPmD.1, ← Matrix.mul_assoc D PpD, hPpD.2, ← Matrix.mul_assoc D PmD, hPmD.2,
        Matrix.mul_neg, Matrix.neg_mul]
    rw [hM_eq] at hComm
    have hE := congrFun (congrFun hComm i0) j1
    simp only [D, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply,
      Matrix.smul_apply, if_neg (hNe_01_23 i0 j1 hi0 hj1), hsi0, hsj1, smul_eq_mul, zero_add] at hE
    have hγ0 : γ = 0 := by
      push_cast at hE
      have h1 : γ * H i0 j1 = 0 := by linear_combination -hE / 2
      exact (mul_eq_zero.mp h1).resolve_right (hEdgeNe i0 j1 hi0 hj1)
    intro a b hab; rw [hM_eq, hγ0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hab]
  -- Step 3: `POP(g)` at `i0` / `i1` via `weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP` directly gives `(V0 Wᴴ V0ᴴ)_{k,k} = 0`!
  have hIpVW : ∀ k : Fin 4,
      (∑ i : Fin 4, star (star (F.V0 k i)) * (F.Wᴴ.mulVec (fun m => star (F.V0 k m))) i) =
      (F.V0 * F.Wᴴ * F.V0ᴴ) k k := fun k => by
    simp only [star_star, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hDiagPop : ∀ k : Fin 4, s k = 1 → (F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0 := by
    intro k hsk
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    have hPm_w : Pm1.mulVec w = 0 := by
      change Pm1.mulVec (fun m => star (F.V0 k m)) = 0
      rw [star_row_eq_conjTranspose_mulVec, Matrix.mulVec_mulVec]
      have hPmV : Pm1 * F.V0ᴴ = F.V0ᴴ * PmD := by
        calc Pm1 * F.V0ᴴ = F.V0ᴴ * (F.V0 * Pm1 * F.V0ᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = F.V0ᴴ * PmD := by rw [hVPm]
      rw [hPmV, ← Matrix.mulVec_mulVec]
      have hZ : PmD.mulVec (Pi.single k 1) = 0 := by
        funext i; simp [PmD, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
        intro hi; subst hi; rw [hsk]; norm_num
      rw [hZ, Matrix.mulVec_zero]
    have hPp_w : Pp1.mulVec w = w := by
      calc Pp1.mulVec w = (Pp1 + Pm1).mulVec w := by rw [Matrix.add_mulVec, hPm_w, add_zero]
        _ = w := by rw [hSum1, Matrix.one_mulVec]
    obtain ⟨hS0, hS1, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0 hS1
    have hkb0l : ∀ v, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hkb0r : ∀ v, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hDk_eq : (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                              ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
                  (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                              ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
                  (p0 : ℂ) • ketBra w w + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec w) (F.Wᴴ.mulVec w) := by
      rw [hS0, hS1]
      change (p0 : ℂ) • (ketBra (Pp1.mulVec w) (Pp1.mulVec w) + ketBra (Pm1.mulVec w) (Pm1.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp1.mulVec w) (Pm1.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm1.mulVec w) (Pp1.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp1.mulVec w)) (F.Wᴴ.mulVec (Pp1.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm1.mulVec w)) (F.Wᴴ.mulVec (Pm1.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp1.mulVec w)) (F.Wᴴ.mulVec (Pm1.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm1.mulVec w)) (F.Wᴴ.mulVec (Pp1.mulVec w))) = _
      simp only [hPm_w, hPp_w, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero]
    have hDk_L := hPop k; rw [hDk_eq] at hDk_L
    have hw_n : ∑ i : Fin 4, star (w i) * w i = 1 := by
      have h2 : ∑ i : Fin 4, star (w i) * w i = (F.V0 * F.V0ᴴ) k k := by
        simp [w, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h2, F.hV0_r, Matrix.one_apply_eq]
    have hWw_n : ∑ i : Fin 4, star ((F.Wᴴ.mulVec w) i) * (F.Wᴴ.mulVec w) i = 1 := by
      have h1 : (∑ i : Fin 4, star ((F.Wᴴ.mulVec w) i) * (F.Wᴴ.mulVec w) i) =
          dotProduct (star w) ((F.W * F.Wᴴ).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1, F.hW_r, Matrix.one_mulVec]; exact hw_n
    have hOrth := (weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP cs sn ct1 st1 hcs hcs_ne hsn_ne
      hct1 hst1_ne p0 p1 hp0 hp1 hpSum w (F.Wᴴ.mulVec w) hw_n hWw_n hPp_w hDk_L).2.2.2.2
    rw [← hIpVW k]; exact hOrth
  have hDiagPopM : ∀ k : Fin 4, s k = -1 → (F.V0 * F.Wᴴ * F.V0ᴴ) k k = 0 := by
    intro k hsk
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    have hPp_w : Pp1.mulVec w = 0 := by
      change Pp1.mulVec (fun m => star (F.V0 k m)) = 0
      rw [star_row_eq_conjTranspose_mulVec, Matrix.mulVec_mulVec]
      have hPpV : Pp1 * F.V0ᴴ = F.V0ᴴ * PpD := by
        calc Pp1 * F.V0ᴴ = F.V0ᴴ * (F.V0 * Pp1 * F.V0ᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
          _ = F.V0ᴴ * PpD := by rw [hVPp]
      rw [hPpV, ← Matrix.mulVec_mulVec]
      have hZ : PpD.mulVec (Pi.single k 1) = 0 := by
        funext i; simp [PpD, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
        intro hi; subst hi; rw [hsk]; norm_num
      rw [hZ, Matrix.mulVec_zero]
    have hPm_w : Pm1.mulVec w = w := by
      calc Pm1.mulVec w = (Pp1 + Pm1).mulVec w := by rw [Matrix.add_mulVec, hPp_w, zero_add]
        _ = w := by rw [hSum1, Matrix.one_mulVec]
    obtain ⟨hS0, hS1, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0 hS1
    have hkb0l : ∀ v, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hkb0r : ∀ v, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
    have hDk_eq : (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                              ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
                  (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                              ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
                  (p0 : ℂ) • ketBra w w + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec w) (F.Wᴴ.mulVec w) := by
      rw [hS0, hS1]
      change (p0 : ℂ) • (ketBra (Pp1.mulVec w) (Pp1.mulVec w) + ketBra (Pm1.mulVec w) (Pm1.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp1.mulVec w) (Pm1.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm1.mulVec w) (Pp1.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp1.mulVec w)) (F.Wᴴ.mulVec (Pp1.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm1.mulVec w)) (F.Wᴴ.mulVec (Pm1.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp1.mulVec w)) (F.Wᴴ.mulVec (Pm1.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm1.mulVec w)) (F.Wᴴ.mulVec (Pp1.mulVec w))) = _
      simp only [hPp_w, hPm_w, Matrix.mulVec_zero, hkb0l, hkb0r, smul_zero, add_zero, zero_add]
    have hDk_L := hPop k; rw [hDk_eq] at hDk_L
    have hw_n : ∑ i : Fin 4, star (w i) * w i = 1 := by
      have h2 : ∑ i : Fin 4, star (w i) * w i = (F.V0 * F.V0ᴴ) k k := by
        simp [w, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [h2, F.hV0_r, Matrix.one_apply_eq]
    have hWw_n : ∑ i : Fin 4, star ((F.Wᴴ.mulVec w) i) * (F.Wᴴ.mulVec w) i = 1 := by
      have h1 : (∑ i : Fin 4, star ((F.Wᴴ.mulVec w) i) * (F.Wᴴ.mulVec w) i) =
          dotProduct (star w) ((F.W * F.Wᴴ).mulVec w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1, F.hW_r, Matrix.one_mulVec]; exact hw_n
    have hP1_flip : Pm1 = tiltedP cs sn (-ct1) (-st1) 0 := by ext i j; simp [Pm1, tiltedP_zero, tiltedP_one, tiltedGt]; ring
    have hOrth := (weightedSignedC4_rank2_psd_in_L_eq_half_tiltedP cs sn (-ct1) (-st1) hcs hcs_ne hsn_ne
      (by linarith) (neg_ne_zero.mpr hst1_ne) p0 p1 hp0 hp1 hpSum w (F.Wᴴ.mulVec w) hw_n hWw_n
      (by rwa [← hP1_flip]) hDk_L).2.2.2.2
    rw [← hIpVW k]; exact hOrth
  -- Deduce `u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0` from `(V0 Wᴴ V0ᴴ)_{i0, j0} ≠ 0` and `(V0 Wᴴ V0ᴴ)_{i1, j1} ≠ 0`:
  have hVW_comm_D : (F.V0 * F.Wᴴ * F.V0ᴴ) * D = D * (F.V0 * F.Wᴴ * F.V0ᴴ) := by
    have hWh_Gt : F.Wᴴ * Gt1 = Gt1 * F.Wᴴ := by
      have hSub : Gt1 = Pp1 - Pm1 := by ext i j; simp [Gt1, Pp1, Pm1, tiltedP_zero, tiltedP_one]; ring
      rw [hSub, Matrix.mul_sub, Matrix.sub_mul, hWh_Pp1, hWh_Pm1]
    have hD_eq : D = F.V0 * Gt1 * F.V0ᴴ := hV0_D.symm
    calc (F.V0 * F.Wᴴ * F.V0ᴴ) * D = F.V0 * (F.Wᴴ * Gt1) * F.V0ᴴ := by
          rw [hD_eq]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      _ = F.V0 * (Gt1 * F.Wᴴ) * F.V0ᴴ := by rw [hWh_Gt]
      _ = D * (F.V0 * F.Wᴴ * F.V0ᴴ) := by
          rw [hD_eq]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
  have hVW_zero_opp : ∀ a b : Fin 4, s a ≠ s b → (F.V0 * F.Wᴴ * F.V0ᴴ) a b = 0 := by
    intro a b hab
    have hE := congrFun (congrFun hVW_comm_D a) b
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
    have hSub : ((s b : ℂ) - (s a : ℂ)) * (F.V0 * F.Wᴴ * F.V0ᴴ) a b = 0 := by linear_combination hE
    have hNe : (s b : ℂ) - (s a : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
    exact (mul_eq_zero.mp hSub).resolve_left hNe
  have hVW_unit : (F.V0 * F.Wᴴ * F.V0ᴴ) * (F.V0 * F.Wᴴ * F.V0ᴴ)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc F.Wᴴ F.W, F.hW_l,
      Matrix.one_mul, F.hV0_r]
  have hVW_i0j0_ne : (F.V0 * F.Wᴴ * F.V0ᴴ) i0 j0 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hVW_unit i0) i0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hAll0 : ∀ l : Fin 4, (F.V0 * F.Wᴴ * F.V0ᴴ) i0 l * (F.V0 * F.Wᴴ * F.V0ᴴ)ᴴ l i0 = 0 := by
      intro l
      by_cases hl : l = i0
      · rw [hl, hDiagPop i0 hsi0, zero_mul]
      · by_cases hl2 : l = j0
        · subst hl2; rw [h0, zero_mul]
        · have hsl : s l = -1 := by
            have h01 : i0 ≠ i1 := fun h => by rw [h, hsi1] at hsi0; norm_num at hsi0
            have h23 : j0 ≠ j1 := fun h => by rw [h, hsj1] at hsj0; norm_num at hsj0
            have hl_or : l = i1 ∨ l = j1 := by
              rcases hi0 with rfl | rfl <;> rcases hi1 with rfl | rfl <;> (try exact absurd rfl h01) <;>
                rcases hj0 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> (try exact absurd rfl h23) <;>
                fin_cases l <;> first | exact absurd rfl hl | exact absurd rfl hl2 | exact Or.inl rfl | exact Or.inr rfl
            rcases hl_or with rfl | rfl <;> assumption
          rw [hVW_zero_opp i0 l (by rw [hsi0, hsl]; norm_num), zero_mul]
    rw [Finset.sum_eq_zero fun l _ => hAll0 l] at h1; exact zero_ne_one h1
  have hVW_i1j1_ne : (F.V0 * F.Wᴴ * F.V0ᴴ) i1 j1 ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hVW_unit i1) i1
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hAll0 : ∀ l : Fin 4, (F.V0 * F.Wᴴ * F.V0ᴴ) i1 l * (F.V0 * F.Wᴴ * F.V0ᴴ)ᴴ l i1 = 0 := by
      intro l
      by_cases hl : l = i1
      · rw [hl, hDiagPopM i1 hsi1, zero_mul]
      · by_cases hl2 : l = j1
        · subst hl2; rw [h0, zero_mul]
        · have hsl : s l = 1 := by
            have h01 : i0 ≠ i1 := fun h => by rw [h, hsi1] at hsi0; norm_num at hsi0
            have h23 : j0 ≠ j1 := fun h => by rw [h, hsj1] at hsj0; norm_num at hsj0
            have hl_or : l = i0 ∨ l = j0 := by
              rcases hi0 with rfl | rfl <;> rcases hi1 with rfl | rfl <;> (try exact absurd rfl h01) <;>
                rcases hj0 with rfl | rfl <;> rcases hj1 with rfl | rfl <;> (try exact absurd rfl h23) <;>
                fin_cases l <;> first | exact absurd rfl hl | exact absurd rfl hl2 | exact Or.inl rfl | exact Or.inr rfl
            rcases hl_or with rfl | rfl <;> assumption
          rw [hVW_zero_opp i1 l (by rw [hsi1, hsl]; norm_num), zero_mul]
    rw [Finset.sum_eq_zero fun l _ => hAll0 l] at h1; exact zero_ne_one h1
  have hu0p_mono : F.u0p 0 * F.u0p 1 = 0 := by
    have hE := hRow01_diag i0 j0 (hNe_01_23 i0 j0 hi0 hj0)
    rw [hRow01_simp] at hE
    simp only [PpD, PmD, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hsi0, hsj0, smul_eq_mul] at hE
    have h1 : -(F.u0p 0 * F.u0p 1) * (F.V0 * F.Wᴴ * F.V0ᴴ) i0 j0 = 0 := by
      simpa using hE
    exact neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hVW_i0j0_ne)
  have hu0m_mono : F.u0m 0 * F.u0m 1 = 0 := by
    have hE := hRow01_diag i1 j1 (hNe_01_23 i1 j1 hi1 hj1)
    rw [hRow01_simp] at hE
    simp only [PpD, PmD, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hsi1, hsj1, smul_eq_mul] at hE
    have h1 : -(F.u0m 0 * F.u0m 1) * (F.V0 * F.Wᴴ * F.V0ᴴ) i1 j1 = 0 := by
      simpa using hE
    exact neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hVW_i1j1_ne)
  -- Step 4: Finishing 5-line kill from `C00(g^2) = (gBlk (g*g) 0 0)ᴴ * gBlk (g*g) 0 0 ∈ L_H`!
  -- Because `g` is monomial with `W` commuting with `Pp1, Pm1`, `C00(g^2) = Pp1 (V0ᴴ Pp1 V0) Pp1 + Pm1 (V0ᴴ Pm1 V0) Pm1`
  -- (or with `Pp1 ↔ Pm1`), which commutes with `Gt1` (`st1 ≠ 0`), hence equals `a • Pp1 + b • Pm1`!
  -- Conjugating by `V0` and restricting to `(i0, j0)` gives `Pp1 i0 j0 = (1/2) st1 H i0 j0 = 0`, contradiction!
  have hW_Pp1 : F.W * Pp1 = Pp1 * F.W := by
    have h := congrArg Matrix.conjTranspose hWh_Pp1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPp1_h] at h
    exact h.symm
  have hW_Pm1 : F.W * Pm1 = Pm1 * F.W := by
    have h := congrArg Matrix.conjTranspose hWh_Pm1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPm1_h] at h
    exact h.symm
  have hFinish : ∀ (P Q PD : CMatrix (Fin 4) (Fin 4)) (a b : Fin 4),
      (P = Pp1 ∧ Q = Pm1 ∧ PD = PpD ∧ s a = 1 ∧ s b = 1) ∨
      (P = Pm1 ∧ Q = Pp1 ∧ PD = PmD ∧ s a = -1 ∧ s b = -1) →
      (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) →
      ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0 =
        P * (F.V0ᴴ * P * F.V0) * P + Q * (F.V0ᴴ * Q * F.V0) * Q) → False := by
    intro P Q PD a b hPQ ha hb hC00_eq
    have hCommGt : ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0) * Gt1 =
        Gt1 * ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0) := by
      have hGtPp : Gt1 * Pp1 = Pp1 := by
        simp only [Pp1, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; rw [add_comm]
      have hPpGt : Pp1 * Gt1 = Pp1 := by
        simp only [Pp1, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; rw [add_comm]
      have hGtPm : Gt1 * Pm1 = -Pm1 := by
        simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; ext i j; simp; ring
      have hPmGt : Pm1 * Gt1 = -Pm1 := by
        simp only [Pm1, tiltedP_one, Gt1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
          tiltedGt_sq cs sn ct1 st1 hcs hct1]; ext i j; simp; ring
      rw [hC00_eq]
      rcases hPQ with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;>
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hPpGt, hPmGt,
          ← Matrix.mul_assoc Gt1 Pp1, hGtPp, ← Matrix.mul_assoc Gt1 Pm1, hGtPm,
          Matrix.mul_neg, Matrix.neg_mul]
    obtain ⟨cA, cB, hC00_scal⟩ := weightedSignedC4_tilted_commutant_in_L cs sn ct1 st1
      hcs_ne hsn_ne hst1_ne _ hC00_g2_L hCommGt
    -- Project `PD * (V0 * C00 * V0ᴴ) * PD = c * PD` and equate with `PD * P * PD`!
    have hProj : PD * P * PD = (if P = Pp1 then cA else cB) • PD := by
      have h1 := congrArg (fun X => PD * (F.V0 * X * F.V0ᴴ) * PD) (hC00_eq.symm.trans hC00_scal)
      rcases hPQ with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩
      · have hVP : F.V0 * Pp1 * F.V0ᴴ = PpD := hVPp
        have hVQ : F.V0 * Pm1 * F.V0ᴴ = PmD := hVPm
        have hPpD2 : PpD * PpD = PpD := by
          ext i j; simp only [PpD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst h; simp; rcases hs i with hs' | hs' <;> simp [hs']
          · simp [h]
        have hPpDPmD : PpD * PmD = 0 := by
          ext i j; simp only [PpD, PmD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
          by_cases h : i = j
          · subst h; simp; rcases hs i with hs' | hs' <;> simp [hs']
          · simp [h]
        have hL : PpD * (F.V0 * (Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1 + Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1) * F.V0ᴴ) * PpD =
            PpD * Pp1 * PpD := by
          have hT1 : F.V0 * (Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1) * F.V0ᴴ = PpD * Pp1 * PpD := by
            rw [← hVP]; simp only [Matrix.mul_assoc]
          have hT2 : F.V0 * (Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1) * F.V0ᴴ = PmD * Pm1 * PmD := by
            rw [← hVQ]; simp only [Matrix.mul_assoc]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, hT1, hT2]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc PpD PpD, hPpD2,
            ← Matrix.mul_assoc PpD PmD, hPpDPmD, Matrix.zero_mul, add_zero]
        have hR : PpD * (F.V0 * (cA • Pp1 + cB • Pm1) * F.V0ᴴ) * PpD = cA • PpD := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hVP, hVQ]
          simp only [hPpD2, hPpDPmD, Matrix.zero_mul, smul_zero, add_zero]
        have h1' : PpD * (F.V0 * (Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1 + Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1) * F.V0ᴴ) * PpD =
            PpD * (F.V0 * (cA • Pp1 + cB • Pm1) * F.V0ᴴ) * PpD := h1
        rw [hL, hR] at h1'; simpa using h1'
      · have hVP : F.V0 * Pm1 * F.V0ᴴ = PmD := hVPm
        have hVQ : F.V0 * Pp1 * F.V0ᴴ = PpD := hVPp
        have hPmD2 : PmD * PmD = PmD := by
          ext i j; simp only [PmD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst h; simp; rcases hs i with hs' | hs' <;> simp [hs']
          · simp [h]
        have hPmDPpD : PmD * PpD = 0 := by
          ext i j; simp only [PmD, PpD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
          by_cases h : i = j
          · subst h; simp; rcases hs i with hs' | hs' <;> simp [hs']
          · simp [h]
        have hNeP : Pm1 ≠ Pp1 := by
          intro hEq; have h := congrFun (congrFun hEq i0) j0
          simp only [Pm1, Pp1, tiltedP_one, tiltedP_zero, tiltedGt, weightedSignedC4Zbip,
            Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
            Matrix.diagonal_apply, if_neg (hNe_01_23 i0 j0 hi0 hj0), smul_eq_mul, zero_sub, zero_add] at h
          have hstC : (st1 : ℂ) ≠ 0 := by exact_mod_cast hst1_ne
          push_cast at h
          have h1 : (st1 : ℂ) * H i0 j0 = 0 := by linear_combination -h
          exact hEdgeNe i0 j0 hi0 hj0 ((mul_eq_zero.mp h1).resolve_left hstC)
        have hL : PmD * (F.V0 * (Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1 + Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1) * F.V0ᴴ) * PmD =
            PmD * Pm1 * PmD := by
          have hT1 : F.V0 * (Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1) * F.V0ᴴ = PmD * Pm1 * PmD := by
            rw [← hVP]; simp only [Matrix.mul_assoc]
          have hT2 : F.V0 * (Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1) * F.V0ᴴ = PpD * Pp1 * PpD := by
            rw [← hVQ]; simp only [Matrix.mul_assoc]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, hT1, hT2]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc PmD PmD, hPmD2,
            ← Matrix.mul_assoc PmD PpD, hPmDPpD, Matrix.zero_mul, add_zero]
        have hR : PmD * (F.V0 * (cA • Pp1 + cB • Pm1) * F.V0ᴴ) * PmD = cB • PmD := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hVP, hVQ]
          simp only [hPmD2, hPmDPpD, Matrix.zero_mul, smul_zero, zero_add]
        have h1' : PmD * (F.V0 * (Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1 + Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1) * F.V0ᴴ) * PmD =
            PmD * (F.V0 * (cA • Pp1 + cB • Pm1) * F.V0ᴴ) * PmD := h1
        rw [hL, hR] at h1'; simpa [hNeP] using h1'
    -- Evaluate `hProj` at `(a, b)` (`a ≠ b`, `H a b ≠ 0`):
    have hE := congrFun (congrFun hProj a) b
    have hstC : (st1 : ℂ) ≠ 0 := by exact_mod_cast hst1_ne
    rcases hPQ with ⟨rfl, rfl, rfl, hsa, hsb⟩ | ⟨rfl, rfl, rfl, hsa, hsb⟩
    · simp only [PpD, Pp1, tiltedP_zero, tiltedGt, weightedSignedC4Zbip, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_apply, if_neg (hNe_01_23 a b ha hb), hsa, hsb, smul_eq_mul, zero_add,
        mul_zero, ↓reduceIte] at hE
      push_cast at hE
      have h1 : (st1 : ℂ) * H a b = 0 := by linear_combination 2 * hE
      exact hEdgeNe a b ha hb ((mul_eq_zero.mp h1).resolve_left hstC)
    · simp only [PmD, Pm1, tiltedP_one, tiltedGt, weightedSignedC4Zbip, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_apply, if_neg (hNe_01_23 a b ha hb), hsa, hsb, smul_eq_mul, zero_add,
        zero_sub, mul_zero] at hE
      push_cast at hE
      have h1 : (st1 : ℂ) * H a b = 0 := by linear_combination -2 * hE
      exact hEdgeNe a b ha hb ((mul_eq_zero.mp h1).resolve_left hstC)
  have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
    have h := congrArg Complex.re hu
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
    have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rwa [hr, hr] at h
  have hu0p_sum := huR F.u0p F.hu0p; have hu0m_sum := huR F.u0m F.hu0m
  have hG00_mul : gBlk (g * g) 0 0 = gBlk g 0 0 * gBlk g 0 0 + gBlk g 0 1 * gBlk g 1 0 := by
    ext r c; simp [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases mul_eq_zero.mp hu0p_mono with hp0_z | hp1_z
  · have hm1_z : F.u0m 1 = 0 := by
      rcases mul_eq_zero.mp hu0m_mono with hm0_z | hm1_z
      · exfalso; apply hAlpha; rw [hp0_z, hm0_z]
      · exact hm1_z
    have hα_n : star (F.u0m 0) * F.u0m 0 = 1 := by
      have h := F.hu0m; simp [vecIP, Fin.sum_univ_two, hm1_z] at h; exact h
    have hβ_n : star (F.u0p 1) * F.u0p 1 = 1 := by
      have h := F.hu0p; simp [vecIP, Fin.sum_univ_two, hp0_z] at h; exact h
    have hB00 : gBlk g 0 0 = F.u0m 0 • (F.V0 * Pm1) := by
      have h := F.hBlk0 0; rw [hGt, hp0_z, zero_smul, zero_add] at h; simpa only [tiltedP_one] using h
    have hB10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp1) := by
      have h := F.hBlk0 1; rw [hGt, hm1_z, zero_smul, add_zero] at h; simpa only [tiltedP_zero] using h
    have hB01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp1 * F.W) := by
      have h := F.hBlk1 0; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_zero, hm1_z, star_zero, neg_zero, zero_smul, add_zero] at h
      simpa only [tiltedP_zero] using h
    apply hFinish Pm1 Pp1 PmD i1 j1 (Or.inr ⟨rfl, rfl, rfl, hsi1, hsj1⟩) hi1 hj1
    rw [hG00_mul, hB00, hB10, hB01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.add_mul, Matrix.mul_add, hPp1_h, hPm1_h,
      Matrix.mul_assoc]
    have hX1 : Pm1 * (F.V0ᴴ * (Pm1 * (F.V0ᴴ * (F.V0 * (Pp1 * (F.W * (F.V0 * Pp1))))))) = 0 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero]
    have hX2 : Pp1 * (F.V0ᴴ * (F.Wᴴ * (Pp1 * (F.V0ᴴ * (F.V0 * (Pm1 * (F.V0 * Pm1))))))) = 0 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have hT1 : Pm1 * (F.V0ᴴ * (Pm1 * (F.V0ᴴ * (F.V0 * (Pm1 * (F.V0 * Pm1)))))) = Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pm1, hPm1_2]
      simp only [Matrix.mul_assoc]; rfl
    have hT2 : Pp1 * (F.V0ᴴ * (F.Wᴴ * (Pp1 * (F.V0ᴴ * (F.V0 * (Pp1 * (F.W * (F.V0 * Pp1)))))))) =
        Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pp1, hPp1_2,
        ← Matrix.mul_assoc Pp1 F.W, ← hW_Pp1, Matrix.mul_assoc F.W, ← Matrix.mul_assoc F.Wᴴ F.W,
        F.hW_l, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hX1, hX2, hT1, hT2, smul_zero, smul_zero, add_zero, zero_add]
    simp only [smul_smul, Matrix.mul_assoc]
    have hC1 : F.u0m 0 * F.u0m 0 * star (F.u0m 0 * F.u0m 0) = 1 := by
      rw [star_mul']
      calc F.u0m 0 * F.u0m 0 * (star (F.u0m 0) * star (F.u0m 0))
          = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 0) * F.u0m 0) := by ring
        _ = 1 := by rw [hα_n, mul_one]
    have hC2 : F.u0p 1 * -star (F.u0p 1) * star (F.u0p 1 * -star (F.u0p 1)) = 1 := by
      rw [star_mul', star_neg, star_star]
      calc F.u0p 1 * -star (F.u0p 1) * (star (F.u0p 1) * -F.u0p 1)
          = (star (F.u0p 1) * F.u0p 1) * (star (F.u0p 1) * F.u0p 1) := by ring
        _ = 1 := by rw [hβ_n, mul_one]
    rw [hC1, hC2, one_smul, one_smul]
  · have hm0_z : F.u0m 0 = 0 := by
      rcases mul_eq_zero.mp hu0m_mono with hm0_z | hm1_z
      · exact hm0_z
      · exfalso; apply hAlpha
        have h1 : ‖F.u0p 0‖ ^ 2 = 1 := by rw [hp1_z] at hu0p_sum; simpa using hu0p_sum
        have h2 : ‖F.u0m 0‖ ^ 2 = 1 := by rw [hm1_z] at hu0m_sum; simpa using hu0m_sum
        linarith
    have hα_n : star (F.u0p 0) * F.u0p 0 = 1 := by
      have h := F.hu0p; simp [vecIP, Fin.sum_univ_two, hp1_z] at h; exact h
    have hβ_n : star (F.u0m 1) * F.u0m 1 = 1 := by
      have h := F.hu0m; simp [vecIP, Fin.sum_univ_two, hm0_z] at h; exact h
    have hB00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp1) := by
      have h := F.hBlk0 0; rw [hGt, hm0_z, zero_smul, add_zero] at h; simpa only [tiltedP_zero] using h
    have hB10 : gBlk g 1 0 = F.u0m 1 • (F.V0 * Pm1) := by
      have h := F.hBlk0 1; rw [hGt, hp1_z, zero_smul, zero_add] at h; simpa only [tiltedP_one] using h
    have hB01 : gBlk g 0 1 = (-star (F.u0m 1)) • (F.V0 * Pm1 * F.W) := by
      have h := F.hBlk1 0; rw [hGt] at h
      simp only [orthQubitVec, Matrix.cons_val_zero, hp1_z, star_zero, neg_zero, zero_smul, zero_add] at h
      simpa only [tiltedP_one] using h
    apply hFinish Pp1 Pm1 PpD i0 j0 (Or.inl ⟨rfl, rfl, rfl, hsi0, hsj0⟩) hi0 hj0
    rw [hG00_mul, hB00, hB10, hB01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.add_mul, Matrix.mul_add, hPp1_h, hPm1_h,
      Matrix.mul_assoc]
    have hX1 : Pp1 * (F.V0ᴴ * (Pp1 * (F.V0ᴴ * (F.V0 * (Pm1 * (F.W * (F.V0 * Pm1))))))) = 0 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pm1, hPp1Pm1, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero]
    have hX2 : Pm1 * (F.V0ᴴ * (F.Wᴴ * (Pm1 * (F.V0ᴴ * (F.V0 * (Pp1 * (F.V0 * Pp1))))))) = 0 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pp1, hPm1Pp1, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    have hT1 : Pp1 * (F.V0ᴴ * (Pp1 * (F.V0ᴴ * (F.V0 * (Pp1 * (F.V0 * Pp1)))))) = Pp1 * (F.V0ᴴ * Pp1 * F.V0) * Pp1 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pp1 Pp1, hPp1_2]
      simp only [Matrix.mul_assoc]; rfl
    have hT2 : Pm1 * (F.V0ᴴ * (F.Wᴴ * (Pm1 * (F.V0ᴴ * (F.V0 * (Pm1 * (F.W * (F.V0 * Pm1)))))))) =
        Pm1 * (F.V0ᴴ * Pm1 * F.V0) * Pm1 := by
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, ← Matrix.mul_assoc Pm1 Pm1, hPm1_2,
        ← Matrix.mul_assoc Pm1 F.W, ← hW_Pm1, Matrix.mul_assoc F.W, ← Matrix.mul_assoc F.Wᴴ F.W,
        F.hW_l, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hX1, hX2, hT1, hT2, smul_zero, smul_zero, add_zero, zero_add]
    simp only [smul_smul, Matrix.mul_assoc]
    have hC1 : F.u0p 0 * F.u0p 0 * star (F.u0p 0 * F.u0p 0) = 1 := by
      rw [star_mul']
      calc F.u0p 0 * F.u0p 0 * (star (F.u0p 0) * star (F.u0p 0))
          = (star (F.u0p 0) * F.u0p 0) * (star (F.u0p 0) * F.u0p 0) := by ring
        _ = 1 := by rw [hα_n, mul_one]
    have hC2 : F.u0m 1 * -star (F.u0m 1) * star (F.u0m 1 * -star (F.u0m 1)) = 1 := by
      rw [star_mul', star_neg, star_star]
      calc F.u0m 1 * -star (F.u0m 1) * (star (F.u0m 1) * -F.u0m 1)
          = (star (F.u0m 1) * F.u0m 1) * (star (F.u0m 1) * F.u0m 1) := by ring
        _ = 1 := by rw [hβ_n, mul_one]
    rw [hC1, hC2, one_smul, one_smul]

/-- **Non-Scalarity Export (`hNoScalP` & `hNoScalM`) for Same-Tilt Active Weighted Signed-`C_4` Gates:**
Directly from `POP(g)` when `F.W` commutes with `Pp_t, Pm_t`, proves neither `Pp_t * F.W * Pp_t`
nor `Pm_t * F.W * Pm_t` can be a scalar multiple of `Pp_t` or `Pm_t` (used by `weightedSignedC4_cross_tilt_lock`!). -/
theorem weightedSignedC4_alpha_tilted_no_scal_W
    (cs sn ct st : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct st)
    (hWh_Pp : F.Wᴴ * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1 * F.Wᴴ)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    (∀ μ : ℂ, tiltedP cs sn ct st 0 * F.W * tiltedP cs sn ct st 0 = μ • tiltedP cs sn ct st 0 → False) ∧
    (∀ μ : ℂ, tiltedP cs sn ct st 1 * F.W * tiltedP cs sn ct st 1 = μ • tiltedP cs sn ct st 1 → False) := by
  let H := weightedSignedC4H cs sn
  let Pp := tiltedP cs sn ct st 0; let Pm := tiltedP cs sn ct st 1
  have hHerm := weightedSignedC4H_herm cs sn
  have hDiag := weightedSignedC4H_diag_zero cs sn
  have hSq := weightedSignedC4H_sq cs sn hcs
  have hConn : IsConnectedGraph H := by
    have hE02 : H 0 2 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast hcs_ne : (cs : ℂ) ≠ 0)
    have hE03 : H 0 3 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast hsn_ne : (sn : ℂ) ≠ 0)
    have hE12 : H 1 2 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast neg_ne_zero.mpr hsn_ne : -(sn : ℂ) ≠ 0)
    have hR02 : graphReach H 0 2 := Relation.ReflTransGen.single ⟨by decide, hE02⟩
    have hR03 : graphReach H 0 3 := Relation.ReflTransGen.single ⟨by decide, hE03⟩
    have hR21 : graphReach H 2 1 := Relation.ReflTransGen.single ⟨by decide, by
      have h1 := congrFun (congrFun hHerm.eq 2) 1
      change weightedSignedC4H cs sn 2 1 ≠ 0; rw [← h1]; simpa [Matrix.conjTranspose_apply] using hE12⟩
    have hAll : ∀ v : Fin 4, graphReach H 0 v := fun v => by
      fin_cases v; exact Relation.ReflTransGen.refl; exact hR02.trans hR21; exact hR02; exact hR03
    intro u v; exact ((graphReach_equiv H hHerm).symm (hAll u)).trans (hAll v)
  have hPp_h : Ppᴴ = Pp := (tiltedP_herm cs sn ct st 0).eq
  have hPm_h : Pmᴴ = Pm := (tiltedP_herm cs sn ct st 1).eq
  have hPp2 : Pp * Pp = Pp := tiltedP_idem cs sn ct st hcs hct 0
  have hPm2 : Pm * Pm = Pm := tiltedP_idem cs sn ct st hcs hct 1
  have hPpPm : Pp * Pm = 0 := tiltedP_orth cs sn ct st hcs hct 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := tiltedP_orth cs sn ct st hcs hct 1 0 (by decide)
  have hTrPp : Matrix.trace Pp = 2 := by
    simp [Pp, tiltedP_zero, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Fin.sum_univ_four]; ring
  have hTrPm : Matrix.trace Pm = 2 := by
    simp [Pm, tiltedP_one, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Fin.sum_univ_four]; ring
  obtain ⟨dR, cR, hdR_nn, hdR_sum, hcR_sum, hDk_eq⟩ :=
    activeSliceForm_pop_real_coeffs hHerm hDiag hSq hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  have hMulKB : ∀ (Q : CMatrix (Fin 4) (Fin 4)), Qᴴ = Q → ∀ x y : Fin 4 → ℂ,
      Q * ketBra x y * Q = ketBra (Q.mulVec x) (Q.mulVec y) := fun Q hQ x y => by
    ext i j; simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hkb0l : ∀ v, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hkb0r : ∀ v, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  constructor
  · intro μ hμ
    change Pp * F.W * Pp = μ • Pp at hμ
    have hμ' : Pp * F.Wᴴ * Pp = star μ • Pp := by
      have h := congrArg Matrix.conjTranspose hμ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        hPp_h, ← Matrix.mul_assoc] at h
      exact h
    have hEx : ∃ k : Fin 4, 0 ≤ cR k * st := by
      by_contra hNeg; push_neg at hNeg
      have hSumNeg : ∑ k : Fin 4, cR k * st < 0 := Finset.sum_neg (fun k _ => hNeg k) (by simp)
      rw [← Finset.sum_mul, hcR_sum, zero_mul] at hSumNeg; linarith
    obtain ⟨k, hck⟩ := hEx
    obtain ⟨hS0, hS1, _⟩ := activeSliceForm_pop_slices F k; rw [hGt] at hS0 hS1
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m); let u := Pp.mulVec w
    have hWu : F.Wᴴ.mulVec u = star μ • u := by
      have h1 : F.Wᴴ * Pp = Pp * F.Wᴴ * Pp := by
        calc F.Wᴴ * Pp = F.Wᴴ * (Pp * Pp) := by rw [hPp2]
          _ = (F.Wᴴ * Pp) * Pp := by rw [Matrix.mul_assoc]
          _ = Pp * F.Wᴴ * Pp := by rw [hWh_Pp]
      calc F.Wᴴ.mulVec u = (F.Wᴴ * Pp).mulVec w := by simp [u, Matrix.mulVec_mulVec]
        _ = (star μ • Pp).mulVec w := by rw [h1, hμ']
        _ = star μ • u := by simp [u, Matrix.smul_mulVec]
    have hμ_n : star (star μ) * star μ = 1 := by
      have hW_id : (Pp * F.Wᴴ * Pp)ᴴ * (Pp * F.Wᴴ * Pp) = Pp := by
        have hAdj : (Pp * F.Wᴴ * Pp)ᴴ = Pp * F.W * Pp := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pp * F.W * Pp) * (Pp * F.Wᴴ * Pp) = Pp * F.W * (Pp * Pp) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (Pp * F.Wᴴ) * Pp := by rw [hPp2]; simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (F.Wᴴ * Pp) * Pp := by rw [← hWh_Pp]
          _ = Pp * (F.W * F.Wᴴ) * (Pp * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hW_r, Matrix.mul_one, hPp2, hPp2]
      rw [hμ', Matrix.conjTranspose_smul, hPp_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPp2] at hW_id
      have hTr := congrArg Matrix.trace hW_id; rw [Matrix.trace_smul, hTrPp, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp = ketBra u u := by
      rw [← hDk_eq k, hS0, hS1]
      change Pp * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pp = ketBra u u
      have hPu : Pp.mulVec (Pp.mulVec w) = u := by rw [Matrix.mulVec_mulVec, hPp2]
      have hPz : Pp.mulVec (Pm.mulVec w) = 0 := by rw [Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
      have hPWz : Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hWh_Pp, ← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]
      have hPWu : Pp.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = star μ • u := by
        change Pp.mulVec (F.Wᴴ.mulVec u) = _; rw [hWu, Matrix.mulVec_smul]; rw [show Pp.mulVec u = u from hPu]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pp hPp_h,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, ketBra_phase_inv (star μ) u hμ_n, smul_zero, add_zero]
      rw [← add_smul, show (p0 : ℂ) + (p1 : ℂ) = 1 by exact_mod_cast hpSum, one_smul]
    obtain ⟨hc0, hdProd⟩ := weightedSignedC4_tilted_rank1_kills_c_ge0 cs sn ct st hcs hcs_ne hsn_ne
      hct hst_ne (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck u hRank1
    have hDk_d := hDk_eq k; rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_d
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_d
  · intro μ hμ
    change Pm * F.W * Pm = μ • Pm at hμ
    have hμ' : Pm * F.Wᴴ * Pm = star μ • Pm := by
      have h := congrArg Matrix.conjTranspose hμ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        hPm_h, ← Matrix.mul_assoc] at h
      exact h
    have hEx : ∃ k : Fin 4, cR k * st ≤ 0 := by
      by_contra hPos; push_neg at hPos
      have hSumPos : 0 < ∑ k : Fin 4, cR k * st := Finset.sum_pos (fun k _ => hPos k) (by simp)
      rw [← Finset.sum_mul, hcR_sum, zero_mul] at hSumPos; linarith
    obtain ⟨k, hck⟩ := hEx
    obtain ⟨hS0, hS1, _⟩ := activeSliceForm_pop_slices F k; rw [hGt] at hS0 hS1
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m); let z := Pm.mulVec w
    have hWz : F.Wᴴ.mulVec z = star μ • z := by
      have h1 : F.Wᴴ * Pm = Pm * F.Wᴴ * Pm := by
        calc F.Wᴴ * Pm = F.Wᴴ * (Pm * Pm) := by rw [hPm2]
          _ = (F.Wᴴ * Pm) * Pm := by rw [Matrix.mul_assoc]
          _ = Pm * F.Wᴴ * Pm := by rw [hWh_Pm]
      calc F.Wᴴ.mulVec z = (F.Wᴴ * Pm).mulVec w := by simp [z, Matrix.mulVec_mulVec]
        _ = (star μ • Pm).mulVec w := by rw [h1, hμ']
        _ = star μ • z := by simp [z, Matrix.smul_mulVec]
    have hμ_n : star (star μ) * star μ = 1 := by
      have hW_id : (Pm * F.Wᴴ * Pm)ᴴ * (Pm * F.Wᴴ * Pm) = Pm := by
        have hAdj : (Pm * F.Wᴴ * Pm)ᴴ = Pm * F.W * Pm := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPm_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pm * F.W * Pm) * (Pm * F.Wᴴ * Pm) = Pm * F.W * (Pm * Pm) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (Pm * F.Wᴴ) * Pm := by rw [hPm2]; simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (F.Wᴴ * Pm) * Pm := by rw [← hWh_Pm]
          _ = Pm * (F.W * F.Wᴴ) * (Pm * Pm) := by simp only [Matrix.mul_assoc]
          _ = Pm := by rw [F.hW_r, Matrix.mul_one, hPm2, hPm2]
      rw [hμ', Matrix.conjTranspose_smul, hPm_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPm2] at hW_id
      have hTr := congrArg Matrix.trace hW_id; rw [Matrix.trace_smul, hTrPm, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm = ketBra z z := by
      rw [← hDk_eq k, hS0, hS1]
      change Pm * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pm = ketBra z z
      have hPz : Pm.mulVec (Pm.mulVec w) = z := by rw [Matrix.mulVec_mulVec, hPm2]
      have hPu : Pm.mulVec (Pp.mulVec w) = 0 := by rw [Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
      have hPWu : Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hWh_Pm, ← Matrix.mulVec_mulVec, hPu, Matrix.mulVec_zero]
      have hPWz : Pm.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = star μ • z := by
        change Pm.mulVec (F.Wᴴ.mulVec z) = _; rw [hWz, Matrix.mulVec_smul]; rw [show Pm.mulVec z = z from hPz]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pm hPm_h,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, ketBra_phase_inv (star μ) z hμ_n, smul_zero, add_zero, zero_add]
      rw [← add_smul, show (p0 : ℂ) + (p1 : ℂ) = 1 by exact_mod_cast hpSum, one_smul]
    obtain ⟨hc0, hdProd⟩ := weightedSignedC4_tilted_rank1_kills_c_le0 cs sn ct st hcs hcs_ne hsn_ne
      hct hst_ne (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck z hRank1
    have hDk_d := hDk_eq k; rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_d
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_d

/-- **MASTER R1 THEOREM (`weightedSignedC4_alpha_tilted_same_tilt_forced`):**
Completely eliminates the `hV0_sym` (`V0 * Gt * V0ᴴ = ± Gt`) assumption from `ConnectedGe3`!
For ANY `F : ActiveSliceForm (weightedSignedC4H cs sn) g` with `F.Gtilde = tiltedGt cs sn ct st`
(`ct^2 + st^2 = 1`, `st ≠ 0`) and Possibility `(α)` (`‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`), directly from
single-site `MAT(gᴴ) + POP(g) + POP(gᴴ) + MAT(g^2) + MAT((g^2)ᴴ)` (ZERO `hV0_sym` hypothesis!):
1. **`F.V0 * Gt * F.V0ᴴ = Gt ∨ F.V0 * Gt * F.V0ᴴ = -Gt`** (same-tilt lock!),
2. **`F.Wᴴ` commutes with `Pp_t` and `Pm_t`** (hence `F.W` commutes with `Pp_t` and `Pm_t`),
3. **`F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0`** (qubit-monomial!),
4. **`∀ μ, Pp_t * F.W * Pp_t = μ • Pp_t → False`** and **`∀ μ, Pm_t * F.W * Pm_t = μ • Pm_t → False`**! -/
theorem weightedSignedC4_alpha_tilted_same_tilt_forced
    (cs sn ct st : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct st)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hRow00_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 0)ᴴ))
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hPopAdj : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 0 k m)) (fun m => star (gBlk gᴴ 0 0 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 0 k m)) (fun m => star (gBlk gᴴ 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gᴴ 0 1 k m)) (fun m => star (gBlk gᴴ 0 1 k m)) +
                     ketBra (fun m => star (gBlk gᴴ 1 1 k m)) (fun m => star (gBlk gᴴ 1 1 k m)))))
    (hC00_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0))
    (hC01_g2_L : InStrictB2L (weightedSignedC4H cs sn) ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0))
    (hR01_g2_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ)) :
    (F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = tiltedGt cs sn ct st ∨
     F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = -tiltedGt cs sn ct st) ∧
    (F.Wᴴ * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0 * F.Wᴴ) ∧
    (F.Wᴴ * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1 * F.Wᴴ) ∧
    (F.u0p 0 * F.u0p 1 = 0) ∧ (F.u0m 0 * F.u0m 1 = 0) ∧
    (∀ μ : ℂ, tiltedP cs sn ct st 0 * F.W * tiltedP cs sn ct st 0 = μ • tiltedP cs sn ct st 0 → False) ∧
    (∀ μ : ℂ, tiltedP cs sn ct st 1 * F.W * tiltedP cs sn ct st 1 = μ • tiltedP cs sn ct st 1 → False) := by
  let H := weightedSignedC4H cs sn
  let Gt := tiltedGt cs sn ct st
  let G2 := F.V0 * Gt * F.V0ᴴ
  -- Extract `G2 ∈ L_H`, `G2.IsHermitian`, `G2 * G2 = 1`, `Tr(G2) = 0`:
  obtain ⟨hRow00, _, _⟩ := activeSliceForm_row_grams F
  rw [hGt] at hRow00
  have hG2_L : InStrictB2L H G2 := by
    have hDiffNe : (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by
      have hR : (‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hAlpha) (by norm_num)
      exact_mod_cast hR
    have hLin : gBlk g 0 0 * (gBlk g 0 0)ᴴ =
        (((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) +
        (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • G2 := by
      rw [hRow00]
      have hVPp : F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gt)) * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 + G2) := by
        simp only [G2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, F.hV0_r]
      have hVPm : F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 - G2) := by
        simp only [G2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, F.hV0_r]
      change ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gt)) * F.V0ᴴ) +
             ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) • (F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) * F.V0ᴴ) = _
      rw [hVPp, hVPm]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hId_L : InStrictB2L H (1 : CMatrix (Fin 4) (Fin 4)) :=
      ⟨fun _ => 1, 0, by ext i j; simp [Matrix.one_apply]⟩
    have hG2_eq : G2 = (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹ •
        (gBlk g 0 0 * (gBlk g 0 0)ᴴ +
         (-(((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)) • (1 : CMatrix (Fin 4) (Fin 4))) := by
      rw [hLin]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hInv := inv_mul_cancel₀ hDiffNe
      linear_combination -(G2 i j) * hInv
    rw [hG2_eq]
    exact inStrictB2L_smul _ (inStrictB2L_add hRow00_L (inStrictB2L_smul _ hId_L))
  have hG2_herm : G2.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hGth : Gtᴴ = Gt := (tiltedGt_herm cs sn ct st).eq
    simp only [G2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGth, Matrix.mul_assoc]
  have hG2_sq : G2 * G2 = 1 := by
    calc G2 * G2 = F.V0 * Gt * (F.V0ᴴ * F.V0) * Gt * F.V0ᴴ := by simp only [G2, Matrix.mul_assoc]
      _ = F.V0 * (Gt * Gt) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [tiltedGt_sq cs sn ct st hcs hct, Matrix.mul_one, F.hV0_r]
  have hG2_tr : Matrix.trace G2 = 0 := by
    calc Matrix.trace G2 = Matrix.trace ((F.V0 * Gt) * F.V0ᴴ) := rfl
      _ = Matrix.trace (F.V0ᴴ * (F.V0 * Gt)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace Gt := by rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
      _ = 0 := by simp [Gt, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Fin.sum_univ_four]
  -- Apply `weightedSignedC4_involution_dichotomy` to `G2`!
  have hV0_sym : G2 = Gt ∨ G2 = -Gt := by
    rcases weightedSignedC4_involution_dichotomy cs sn hcs hcs_ne hsn_ne G2 hG2_L hG2_herm hG2_sq with
      ⟨s, hs, hG2_diag⟩ | ⟨ct2, st2, hct2, hst2_ne, hG2_tilt⟩
    · exfalso
      have hSumS : s 0 + s 1 + s 2 + s 3 = 0 := by
        rw [hG2_diag] at hG2_tr
        have hC : ((s 0 + s 1 + s 2 + s 3 : ℝ) : ℂ) = 0 := by
          simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hG2_tr
        exact_mod_cast hC
      by_cases hs01 : s 0 = s 1
      · have hZ : G2 = weightedSignedC4Zbip ∨ G2 = -weightedSignedC4Zbip := by
          rcases hs 0 with h0 | h0
          · left; rw [hG2_diag]; ext i j
            have h1 : s 1 = 1 := hs01.symm.trans h0
            have h23 : s 2 = -1 ∧ s 3 = -1 := by
              rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;> first | linarith | exact ⟨h2, h3⟩
            fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, h0, h1, h23.1, h23.2]
          · right; rw [hG2_diag]; ext i j
            have h1 : s 1 = -1 := hs01.symm.trans h0
            have h23 : s 2 = 1 ∧ s 3 = 1 := by
              rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;> first | linarith | exact ⟨h2, h3⟩
            fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, h0, h1, h23.1, h23.2]
        exact weightedSignedC4_alpha_tilted_shifted_Zbip_false cs sn ct st hcs hcs_ne hsn_ne
          hct hst_ne g F hGt hAlpha hZ hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop hPopAdj hC01_g2_L hR01_g2_L
      · have hs23 : s 2 ≠ s 3 := by
          intro hEq
          rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
            (try exact absurd (h0.trans h1.symm) hs01) <;> linarith
        exact weightedSignedC4_alpha_tilted_adj_diag_false cs sn ct st hcs hcs_ne hsn_ne
          hct hst_ne g F hGt hAlpha s hs hs01 hs23 hG2_diag hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop hC00_g2_L
    · by_cases hSin : ct * st2 - st * ct2 = 0
      · have hCol : (ct2 = ct ∧ st2 = st) ∨ (ct2 = -ct ∧ st2 = -st) := by
          have h1 : (ct * ct2 + st * st2) ^ 2 = 1 := by
            have hId : (ct * ct2 + st * st2) ^ 2 + (ct * st2 - st * ct2) ^ 2 =
                (ct ^ 2 + st ^ 2) * (ct2 ^ 2 + st2 ^ 2) := by ring
            rw [hSin, hct, hct2] at hId; linarith
          rcases sq_eq_one_iff.mp h1 with hDot | hDot
          · left; constructor
            · have : ct2 = ct * (ct * ct2 + st * st2) - st * (ct * st2 - st * ct2) := by
                linear_combination -ct2 * hct
              rw [hDot, hSin] at this; linarith
            · have : st2 = st * (ct * ct2 + st * st2) + ct * (ct * st2 - st * ct2) := by
                linear_combination -st2 * hct
              rw [hDot, hSin] at this; linarith
          · right; constructor
            · have : ct2 = ct * (ct * ct2 + st * st2) - st * (ct * st2 - st * ct2) := by
                linear_combination -ct2 * hct
              rw [hDot, hSin] at this; linarith
            · have : st2 = st * (ct * ct2 + st * st2) + ct * (ct * st2 - st * ct2) := by
                linear_combination -st2 * hct
              rw [hDot, hSin] at this; linarith
        rcases hCol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hG2_tilt
        · right; rw [hG2_tilt]; ext i j; simp [Gt, tiltedGt]; ring
      · exfalso
        exact weightedSignedC4_alpha_tilted_shifted_st2_ne_zero_false cs sn ct st ct2 st2
          hcs hcs_ne hsn_ne hct hst_ne hct2 hst2_ne hSin g hUnit_r F hGt hAlpha hG2_tilt
          hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop hPopAdj hC01_g2_L hR01_g2_L
  -- Now extract `Wᴴ` commutation, qubit-monomial, and `hNoScalP / hNoScalM`!
  have hWM : (F.Wᴴ * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0 * F.Wᴴ) ∧
      (F.Wᴴ * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1 * F.Wᴴ) ∧
      F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
    rcases hV0_sym with hPos | hNeg
    · exact weightedSignedC4_alpha_tilted_W_comm_and_monomial cs sn ct st ct st
        hcs hcs_ne hsn_ne hct hst_ne hct hst_ne g hUnit_r F hGt hAlpha hPos
        hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop
    · have hNeg' : F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = tiltedGt cs sn (-ct) (-st) := by
        change G2 = tiltedGt cs sn (-ct) (-st)
        rw [hNeg]; ext i j; simp [Gt, tiltedGt]; ring
      exact weightedSignedC4_alpha_tilted_W_comm_and_monomial cs sn ct st (-ct) (-st)
        hcs hcs_ne hsn_ne hct hst_ne (by linarith) (neg_ne_zero.mpr hst_ne) g hUnit_r F hGt
        hAlpha hNeg' hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop
  obtain ⟨hNoP, hNoM⟩ := weightedSignedC4_alpha_tilted_no_scal_W cs sn ct st hcs hcs_ne hsn_ne
    hct hst_ne g hUnit_r F hGt hWM.1 hWM.2.1 p0 p1 hp0 hp1 hpSum hPop
  exact ⟨hV0_sym, hWM.1, hWM.2.1, hWM.2.2.1, hWM.2.2.2, hNoP, hNoM⟩

end WeightedSignedC4SameTiltLock


/-! ### Section 2 (R4): Auto-Derived Site-`B` Marginal, Literal Site-`B` Extraction & Two-Site Cross-Tilt Lock -/

section LiteralSiteBAndCrossTiltLock

/-- Reduced `B`-qubit marginal `ω_B(b1, b2) = ∑_a ω((a, b1), (a, b2))`. -/
def matterMarginalB (ω : CMatrix Path Path) : CMatrix Qubit Qubit :=
  fun b1 b2 => ∑ a : Qubit, ω (a, b1) (a, b2)

/-- **Auto-Derivation of Site-`B` Rank-2 Linear Independence, Positive Diagonal Marginal &
Nonzero `A`-Slice Tilt Bias (`r2_typeI_diag_siteB_auto`):**
From ONLY diagonal `ω = diag(w)` (`w ≥ 0`), `B0, B1` linear independence, and `p0 + p1 = 1`
(zero extra assumptions!), derives:
1. `det := w(0,0)*w(1,1) - w(0,1)*w(1,0) ≠ 0`,
2. Site-`B` diagonal slices `A0 = diag(w(0,0), w(1,0))`, `A1 = diag(w(0,1), w(1,1))` linearly independent,
3. `ω((a1, b1), (a2, b2)) = if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0`,
4. `q0 = w(0,0) + w(1,0) > 0`, `q1 = w(0,1) + w(1,1) > 0`, `q0 + q1 = 1`, and `matterMarginalB ω = diag(q0, q1)`,
5. `(w(0,0) - w(0,1)) ≠ 0 ∨ (w(1,0) - w(1,1)) ≠ 0`! -/
theorem r2_typeI_diag_siteB_auto
    (ω : CMatrix Path Path) (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ω = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ω (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ω a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0) :
    let A0 : CMatrix Qubit Qubit := Matrix.diagonal (fun a => (w (a, 0) : ℂ))
    let A1 : CMatrix Qubit Qubit := Matrix.diagonal (fun a => (w (a, 1) : ℂ))
    let q0 : ℝ := w (0, 0) + w (1, 0)
    let q1 : ℝ := w (0, 1) + w (1, 1)
    (w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0) ∧
    (∀ c0 c1 : ℂ, c0 • A0 + c1 • A1 = 0 → c0 = 0 ∧ c1 = 0) ∧
    (∀ a1 b1 a2 b2 : Qubit,
      ω (a1, b1) (a2, b2) =
        if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0) ∧
    (0 < q0 ∧ 0 < q1 ∧ q0 + q1 = 1) ∧
    (∀ b1 b2 : Qubit,
      matterMarginalB ω b1 b2 =
        if b1 = b2 then (if b1 = 0 then (q0 : ℂ) else (q1 : ℂ)) else 0) ∧
    (w (0, 0) - w (0, 1) ≠ 0 ∨ w (1, 0) - w (1, 1) ≠ 0) := by
  have hB0 : B0 = Matrix.diagonal (fun b => (w (0, b) : ℂ)) := by
    ext b1 b2
    have h := hω_r2 0 b1 0 b2
    rw [hω_diag] at h
    by_cases hb : b1 = b2
    · subst hb; simpa [Matrix.diagonal_apply] using h.symm
    · have hne : ((0 : Qubit), b1) ≠ (0, b2) := fun h0 => hb (congrArg Prod.snd h0)
      simpa [Matrix.diagonal_apply, hb, hne] using h.symm
  have hB1 : B1 = Matrix.diagonal (fun b => (w (1, b) : ℂ)) := by
    ext b1 b2
    have h := hω_r2 1 b1 1 b2
    rw [hω_diag] at h
    by_cases hb : b1 = b2
    · subst hb; simpa [Matrix.diagonal_apply] using h.symm
    · have hne : ((1 : Qubit), b1) ≠ (1, b2) := fun h0 => hb (congrArg Prod.snd h0)
      simpa [Matrix.diagonal_apply, hb, hne] using h.symm
  have hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0 := by
    intro h0
    have hDetC : (w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ) = 0 := by
      exact_mod_cast h0
    by_cases hw1 : w (1, 0) = 0 ∧ w (1, 1) = 0
    · have hB1_zero : B1 = 0 := by
        rw [hB1]; ext b1 b2; fin_cases b1 <;> fin_cases b2 <;> simp [hw1.1, hw1.2]
      have hRes := hIndep 0 1 (by simp [hB1_zero])
      exact one_ne_zero hRes.2
    · by_cases hw10 : w (1, 0) ≠ 0
      · have hLin : (w (1, 0) : ℂ) • B0 + (-(w (0, 0) : ℂ)) • B1 = 0 := by
          rw [hB0, hB1]; ext b1 b2; fin_cases b1 <;> fin_cases b2 <;> simp
          · ring
          · linear_combination -hDetC
        have hRes := hIndep (w (1, 0) : ℂ) (-(w (0, 0) : ℂ)) hLin
        exact hw10 (by exact_mod_cast hRes.1)
      · push_neg at hw10
        have hw11 : w (1, 1) ≠ 0 := fun h11 => hw1 ⟨hw10, h11⟩
        have hLin : (w (1, 1) : ℂ) • B0 + (-(w (0, 1) : ℂ)) • B1 = 0 := by
          rw [hB0, hB1]; ext b1 b2; fin_cases b1 <;> fin_cases b2 <;> simp
          · linear_combination hDetC
          · ring
        have hRes := hIndep (w (1, 1) : ℂ) (-(w (0, 1) : ℂ)) hLin
        exact hw11 (by exact_mod_cast hRes.1)
  have hDetC : (w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ) ≠ 0 := by
    exact_mod_cast hDet
  refine ⟨hDet, ?_, ?_, ?_, ?_, ?_⟩
  · intro c0 c1 hEq
    have h0 := congrFun (congrFun hEq 0) 0
    have h1 := congrFun (congrFun hEq 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      ↓reduceIte, smul_eq_mul] at h0 h1
    have hc0 : ((w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ)) * c0 = 0 := by
      linear_combination (w (1, 1) : ℂ) * h0 - (w (0, 1) : ℂ) * h1
    have hc1 : ((w (0, 0) : ℂ) * (w (1, 1) : ℂ) - (w (0, 1) : ℂ) * (w (1, 0) : ℂ)) * c1 = 0 := by
      linear_combination -(w (1, 0) : ℂ) * h0 + (w (0, 0) : ℂ) * h1
    exact ⟨(mul_eq_zero.mp hc0).resolve_left hDetC, (mul_eq_zero.mp hc1).resolve_left hDetC⟩
  · intro a1 b1 a2 b2
    rw [hω_diag]
    by_cases hb : b1 = b2
    · subst hb; fin_cases b1 <;>
      · by_cases ha : a1 = a2
        · subst ha; simp
        · have hne : (a1, (0 : Qubit)) ≠ (a2, 0) := fun h0 => ha (congrArg Prod.fst h0)
          have hne1 : (a1, (1 : Qubit)) ≠ (a2, 1) := fun h0 => ha (congrArg Prod.fst h0)
          simp [ha, hne, hne1]
    · have hne : (a1, b1) ≠ (a2, b2) := fun h0 => hb (congrArg Prod.snd h0)
      simp [hb, hne]
  · have hp0_eq : w (0, 0) + w (0, 1) = p0 := by
      have h := hMargA 0 0
      rw [matterMarginalA, hω_diag] at h
      simp only [Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte] at h
      exact_mod_cast h
    have hp1_eq : w (1, 0) + w (1, 1) = p1 := by
      have h := hMargA 1 1
      rw [matterMarginalA, hω_diag] at h
      simp only [Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte, one_ne_zero] at h
      exact_mod_cast h
    have hq0_pos : 0 < w (0, 0) + w (1, 0) := by
      have hnn : 0 ≤ w (0, 0) + w (1, 0) := add_nonneg (hw (0, 0)) (hw (1, 0))
      rcases lt_or_eq_of_le hnn with hlt | heq
      · exact hlt
      · exfalso
        have hw00 : w (0, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
        have hw10 : w (1, 0) = 0 := by linarith [hw (0, 0), hw (1, 0)]
        apply hDet; rw [hw00, hw10]; ring
    have hq1_pos : 0 < w (0, 1) + w (1, 1) := by
      have hnn : 0 ≤ w (0, 1) + w (1, 1) := add_nonneg (hw (0, 1)) (hw (1, 1))
      rcases lt_or_eq_of_le hnn with hlt | heq
      · exact hlt
      · exfalso
        have hw01 : w (0, 1) = 0 := by linarith [hw (0, 1), hw (1, 1)]
        have hw11 : w (1, 1) = 0 := by linarith [hw (0, 1), hw (1, 1)]
        apply hDet; rw [hw01, hw11]; ring
    exact ⟨hq0_pos, hq1_pos, by linarith⟩
  · intro b1 b2
    rw [matterMarginalB, hω_diag]
    by_cases hb : b1 = b2
    · subst hb; fin_cases b1 <;> simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two, hb, ↓reduceIte, Matrix.diagonal_apply]
      have h0 : ((0 : Qubit), b1) ≠ (0, b2) := fun h => hb (congrArg Prod.snd h)
      have h1 : ((1 : Qubit), b1) ≠ (1, b2) := fun h => hb (congrArg Prod.snd h)
      simp [h0, h1]
  · by_contra hNot
    push_neg at hNot
    apply hDet
    have h1 : w (0, 0) = w (0, 1) := sub_eq_zero.mp hNot.1
    have h2 : w (1, 0) = w (1, 1) := sub_eq_zero.mp hNot.2
    rw [h1, h2]; ring

theorem localLiftB_unitary_left {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M))
    (hU : (localLiftB h)ᴴ * localLiftB h = 1) :
    hᴴ * h = 1 := by
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul] at hU
  ext ⟨b', m'⟩ ⟨b, m⟩
  have h1 := congrFun (congrFun hU ((0, b'), m')) ((0, b), m)
  simpa [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.one_apply] using h1

theorem localLiftB_unitary_right {M : Type*} [Fintype M] [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M))
    (hU : localLiftB h * (localLiftB h)ᴴ = 1) :
    h * hᴴ = 1 := by
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul] at hU
  ext ⟨b', m'⟩ ⟨b, m⟩
  have h1 := congrFun (congrFun hU ((0, b'), m')) ((0, b), m)
  simpa [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Matrix.one_apply] using h1

/-- Exact entry formula for `partialTraceRight (localLiftB h * (ω ⊗ₖ X) * (localLiftB h)ᴴ)`. -/
theorem partialTraceRight_localLiftB_entry {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (h : CMatrix (Qubit × M) (Qubit × M)) (X : CMatrix M M)
    (a1' b1' a2' b2' : Qubit) :
    partialTraceRight (localLiftB h * (ω ⊗ₖ X) * (localLiftB h)ᴴ) (a1', b1') (a2', b2') =
      Matrix.trace
        ((∑ b1 : Qubit, ∑ b2 : Qubit,
          ω (a1', b1) (a2', b2) • ((gBlk h b2' b2)ᴴ * gBlk h b1' b1)) * X) := by
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, Fintype.sum_prod_type]
  have hLHS :
      (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          (if a1' = a1 then h (b1', m') (b1, m1) else 0) * (ω (a1, b1) (a2, b2) * X m1 m2)) *
        star (if a2' = a2 then h (b2', m') (b2, m2) else 0)) =
      ∑ m' : M, ∑ b2 : Qubit, ∑ m2 : M, ∑ b1 : Qubit, ∑ m1 : M,
        ω (a1', b1) (a2', b2) * star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1) * X m1 m2 := by
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single a2']
    · refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun m2 _ => ?_
      simp only [↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_eq_single a1']
      · refine Finset.sum_congr rfl fun b1 _ => ?_
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun m1 _ => by ring
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro m1 _
        simp [Ne.symm ha1]
      · intro hh; exact (hh (Finset.mem_univ a1')).elim
    · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _; apply Finset.sum_eq_zero; intro m2 _
      simp [Ne.symm ha2]
    · intro hh; exact (hh (Finset.mem_univ a2')).elim
  rw [hLHS]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, gBlk]
  have hRHS :
      (∑ m2 : M, ∑ m1 : M,
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          ω (a1', b1) (a2', b2) * ∑ m' : M, star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1)) * X m1 m2) =
      ∑ m' : M, ∑ b2 : Qubit, ∑ m2 : M, ∑ b1 : Qubit, ∑ m1 : M,
        ω (a1', b1) (a2', b2) * star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1) * X m1 m2 := by
    calc (∑ m2 : M, ∑ m1 : M,
          (∑ b1 : Qubit, ∑ b2 : Qubit,
            ω (a1', b1) (a2', b2) * ∑ m' : M, star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1)) * X m1 m2)
        = ∑ m2 : M, ∑ m1 : M, ∑ b1 : Qubit, ∑ b2 : Qubit, ∑ m' : M,
            ω (a1', b1) (a2', b2) * star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1) * X m1 m2 := by
          refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => by ring
      _ = ∑ m' : M, ∑ b2 : Qubit, ∑ m2 : M, ∑ b1 : Qubit, ∑ m1 : M,
            ω (a1', b1) (a2', b2) * star (h (b2', m') (b2, m2)) * h (b1', m') (b1, m1) * X m1 m2 := by
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1; arg 2; ext b1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => ?_
          conv_lhs =>
            arg 2; ext m2; arg 2; ext m1
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext m2
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_comm]
  rw [hRHS]

theorem localB_matter_weighted_gram_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (a1' a2' b1' b2' : Qubit) :
    InStrictB2L H
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        ctx.ω.matrix (a1', b1) (a2', b2) • ((gBlk h b2' b2)ᴴ * gBlk h b1' b1)) := by
  apply mem_L_complex_of_ann_kern H hDiag hNe
  intro X hXd hTrH
  have hAnn := (ctx.hAnn (localLiftB h) hh X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
  have hEnt := congrFun (congrFun hAnn (a1', b1')) (a2', b2')
  rw [partialTraceRight_localLiftB_entry] at hEnt
  simpa using hEnt

/-- Site-`B` mirror of `localA_r2_typeI_slice_grams_in_L`. -/
theorem localB_r2_typeI_slice_grams_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (A0 A1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • A0 + c1 • A1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (b1' b2' : Qubit) :
    InStrictB2L H ((gBlk h b2' 0)ᴴ * gBlk h b1' 0) ∧
    InStrictB2L H ((gBlk h b2' 1)ᴴ * gBlk h b1' 1) := by
  obtain ⟨p1, q1, p2, q2, hDet⟩ := exists_det_ne_zero_of_linearIndep_qubit A0 A1 hIndep
  let G0 := (gBlk h b2' 0)ᴴ * gBlk h b1' 0
  let G1 := (gBlk h b2' 1)ᴴ * gBlk h b1' 1
  have hCombo : ∀ p q : Qubit, InStrictB2L H (A0 p q • G0 + A1 p q • G1) := by
    intro p q
    have hW := localB_matter_weighted_gram_in_L ctx H hDiag hNe hKern h hh p q b1' b2'
    have hEq : (∑ b1 : Qubit, ∑ b2 : Qubit,
          ctx.ω.matrix (p, b1) (q, b2) • ((gBlk h b2' b2)ᴴ * gBlk h b1' b1)) =
        A0 p q • G0 + A1 p q • G1 := by
      simp only [Fin.sum_univ_two, hω, ↓reduceIte, zero_ne_one, one_ne_zero, zero_smul,
        add_zero, zero_add, G0, G1]
    rwa [hEq] at hW
  have hL1 := hCombo p1 q1
  have hL2 := hCombo p2 q2
  let det : ℂ := A0 p1 q1 * A1 p2 q2 - A0 p2 q2 * A1 p1 q1
  have hG0 : InStrictB2L H G0 := by
    have hComb := inStrictB2L_smul det⁻¹
      (inStrictB2L_add (inStrictB2L_smul (A1 p2 q2) hL1) (inStrictB2L_smul (-A1 p1 q1) hL2))
    have hEq : det⁻¹ • (A1 p2 q2 • (A0 p1 q1 • G0 + A1 p1 q1 • G1) +
        (-A1 p1 q1) • (A0 p2 q2 • G0 + A1 p2 q2 • G1)) = G0 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : A1 p2 q2 * (A0 p1 q1 * G0 i j + A1 p1 q1 * G1 i j) +
          -A1 p1 q1 * (A0 p2 q2 * G0 i j + A1 p2 q2 * G1 i j) = det * G0 i j := by
        simp only [det]; ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
    rwa [hEq] at hComb
  have hG1 : InStrictB2L H G1 := by
    have hComb := inStrictB2L_smul det⁻¹
      (inStrictB2L_add (inStrictB2L_smul (-A0 p2 q2) hL1) (inStrictB2L_smul (A0 p1 q1) hL2))
    have hEq : det⁻¹ • ((-A0 p2 q2) • (A0 p1 q1 • G0 + A1 p1 q1 • G1) +
        A0 p1 q1 • (A0 p2 q2 • G0 + A1 p2 q2 • G1)) = G1 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      have h1 : -A0 p2 q2 * (A0 p1 q1 * G0 i j + A1 p1 q1 * G1 i j) +
          A0 p1 q1 * (A0 p2 q2 * G0 i j + A1 p2 q2 * G1 i j) = det * G1 i j := by
        simp only [det]; ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hDet, one_mul]
    rwa [hEq] at hComb
  exact ⟨hG0, hG1⟩

/-- Adjoint companion of `localB_r2_typeI_slice_grams_in_L`. -/
theorem localB_r2_typeI_adj_slice_grams_in_L {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (A0 A1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • A0 + c1 • A1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (b1 b2 : Qubit) :
    InStrictB2L H (gBlk h 0 b2 * (gBlk h 0 b1)ᴴ) ∧
    InStrictB2L H (gBlk h 1 b2 * (gBlk h 1 b1)ᴴ) := by
  have hhAdj : localLiftB hᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]; exact ctx.hG_adj _ hh
  have h1 := localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω hᴴ hhAdj b1 b2
  have hBlk : ∀ r s : Qubit, gBlk hᴴ r s = (gBlk h s r)ᴴ := fun r s => by ext i j; rfl
  simpa only [hBlk, Matrix.conjTranspose_conjTranspose] using h1

/-- Exact reduced `B`-marginal identity for `compressedEffect ω (localLiftB h) k`. -/
theorem compressedEffect_localLiftB_eq {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (h : CMatrix (Qubit × M) (Qubit × M)) (k : M) :
    compressedEffect ω (localLiftB h) k =
      ∑ b1 : Qubit, ∑ b2 : Qubit,
        matterMarginalB ω b1 b2 •
          ∑ b' : Qubit, ketBra (fun m => star (gBlk h b' b2 k m)) (fun m => star (gBlk h b' b1 k m)) := by
  ext m1 m2
  simp only [compressedEffect, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply,
    HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star, gBlk,
    matterMarginalB, smul_eq_mul, Fintype.sum_prod_type]
  have hStep1 : ∀ a1 b1 a2 b2 : Qubit,
      (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ m3 : M,
          star (if a3 = a2 then h (b3, m3) (b2, m1) else 0) *
            ((if (a3, b3) = (a', b') then (1 : ℂ) else 0) *
              (if k = m3 ∧ k = m' then (1 : ℂ) else 0))) *
        (if a' = a1 then h (b', m') (b1, m2) else 0)) =
      if a1 = a2 then ∑ b' : Qubit, star (h (b', k) (b2, m1)) * h (b', k) (b1, m2) else 0 := by
    intro a1 b1 a2 b2
    have hInner : ∀ a' b' : Qubit, ∀ m' : M,
        (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ m3 : M,
          star (if a3 = a2 then h (b3, m3) (b2, m1) else 0) *
            ((if (a3, b3) = (a', b') then (1 : ℂ) else 0) *
              (if k = m3 ∧ k = m' then (1 : ℂ) else 0))) =
        if k = m' then (if a' = a2 then star (h (b', k) (b2, m1)) else 0) else 0 := by
      intro a' b' m'
      by_cases hmk : k = m'
      · subst hmk
        rw [Finset.sum_eq_single a']
        · rw [Finset.sum_eq_single b']
          · rw [Finset.sum_eq_single k]
            · by_cases ha : a' = a2 <;> simp [ha]
            · intro m3 _ hm3; simp [Ne.symm hm3]
            · intro hh; exact (hh (Finset.mem_univ k)).elim
          · intro b3 _ hb3; apply Finset.sum_eq_zero; intro m3 _; simp [hb3]
          · intro hh; exact (hh (Finset.mem_univ b')).elim
        · intro a3 _ ha3; apply Finset.sum_eq_zero; intro b3 _; apply Finset.sum_eq_zero; intro m3 _
          simp [ha3]
        · intro hh; exact (hh (Finset.mem_univ a')).elim
      · simp only [hmk, ↓reduceIte, and_false, mul_zero, Finset.sum_const_zero]
    have hCollapse :
        (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
          (if k = m' then (if a' = a2 then star (h (b', k) (b2, m1)) else 0) else 0) *
          (if a' = a1 then h (b', m') (b1, m2) else 0)) =
        if a1 = a2 then ∑ b' : Qubit, star (h (b', k) (b2, m1)) * h (b', k) (b1, m2) else 0 := by
      rw [Finset.sum_eq_single a1]
      · refine (by
          by_cases ha : a1 = a2
          · subst ha
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro m' _ hm'; simp [Ne.symm hm']
            · intro hh; exact (hh (Finset.mem_univ k)).elim
          · simp only [ha, ↓reduceIte]
            apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _
            by_cases hmk : k = m' <;> simp [hmk])
      · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro m' _
        simp [ha']
      · intro hh; exact (hh (Finset.mem_univ a1)).elim
    rw [← hCollapse]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun m' _ => by rw [hInner a' b' m']
  have hLHS' :
      (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
        ω (a1, b1) (a2, b2) *
          (∑ a' : Qubit, ∑ b' : Qubit, ∑ m' : M,
            (∑ a3 : Qubit, ∑ b3 : Qubit, ∑ m3 : M,
              star (if a3 = a2 then h (b3, m3) (b2, m1) else 0) *
                ((if (a3, b3) = (a', b') then (1 : ℂ) else 0) *
                  (if k = m3 ∧ k = m' then (1 : ℂ) else 0))) *
            (if a' = a1 then h (b', m') (b1, m2) else 0))) =
      ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
        ω (a1, b1) (a1, b2) * ∑ b' : Qubit, star (h (b', k) (b2, m1)) * h (b', k) (b1, m2) := by
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_eq_single a1]
    · refine Finset.sum_congr rfl fun b2 _ => by rw [hStep1 a1 b1 a1 b2]; simp
    · intro a2 _ ha2; apply Finset.sum_eq_zero; intro b2 _
      rw [hStep1 a1 b1 a2 b2, if_neg (Ne.symm ha2), mul_zero]
    · intro hh; exact (hh (Finset.mem_univ a1)).elim
  rw [hLHS']
  conv_lhs =>
    arg 2; ext a1
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b2
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  rw [Finset.sum_mul]

/-- Mixed diagonal-`B` input specialization (`localB_mixed_diagB_pop_in_L_real`). -/
theorem localB_mixed_diagB_pop_in_L_real {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (q0 q1 : ℝ)
    (hMarg : ∀ b1 b2 : Qubit,
      matterMarginalB ctx.ω.matrix b1 b2 =
        if b1 = b2 then (if b1 = 0 then (q0 : ℂ) else (q1 : ℂ)) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (k : Qubit × B) :
    compressedEffect ctx.ω.matrix (localLiftB h) k =
      (q0 : ℂ) •
        (ketBra (fun m => star (gBlk h 0 0 k m)) (fun m => star (gBlk h 0 0 k m)) +
         ketBra (fun m => star (gBlk h 1 0 k m)) (fun m => star (gBlk h 1 0 k m))) +
      (q1 : ℂ) •
        (ketBra (fun m => star (gBlk h 0 1 k m)) (fun m => star (gBlk h 0 1 k m)) +
         ketBra (fun m => star (gBlk h 1 1 k m)) (fun m => star (gBlk h 1 1 k m))) ∧
    InStrictB2LReal H (compressedEffect ctx.ω.matrix (localLiftB h) k) := by
  refine ⟨?_, compressedEffect_in_L_real ctx H hH hDiag hNe hKern _ hh k⟩
  rw [compressedEffect_localLiftB_eq]
  simp only [Fin.sum_univ_two, hMarg]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_smul, add_zero, zero_add]

/-- Every `ActiveSliceForm (weightedSignedC4H cs sn) g` automatically has `F.Gtilde = tiltedGt cs sn ct st`
with `ct ^ 2 + st ^ 2 = 1` and `st ≠ 0` (since `F.hγ0_ne : F.γ0 ≠ 0` forbids the diagonal branch of
`weightedSignedC4_involution_dichotomy`)! -/
theorem activeSliceForm_weightedSignedC4_tiltedGt
    (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g) :
    ∃ ct st : ℝ, ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧ F.Gtilde = tiltedGt cs sn ct st := by
  have hGt_L : InStrictB2L (weightedSignedC4H cs sn) F.Gtilde := by
    refine ⟨fun i => ((F.ρ0⁻¹ : ℝ) : ℂ) * (F.s0 i : ℂ), ((F.ρ0⁻¹ : ℝ) : ℂ) * (F.γ0 : ℂ), ?_⟩
    rw [F.hGtilde_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j <;> (simp [hij]; ring)
  rcases weightedSignedC4_involution_dichotomy cs sn hcs hcs_ne hsn_ne F.Gtilde hGt_L
      F.hGtilde_herm F.hGtilde_sq with ⟨s, _, hDiag⟩ | hTilt
  · exfalso
    have h02 := congrFun (congrFun (hDiag.symm.trans F.hGtilde_def) 0) 2
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply,
      show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte, zero_add, smul_eq_mul,
      weightedSignedC4H] at h02
    have hProd : ((F.ρ0⁻¹ * F.γ0 * cs : ℝ) : ℂ) = 0 := by
      push_cast at h02 ⊢
      linear_combination -h02
    have hProdR : F.ρ0⁻¹ * F.γ0 * cs = 0 := by exact_mod_cast hProd
    have hNe : F.ρ0⁻¹ * F.γ0 * cs ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero (ne_of_gt F.hρ0_pos)) F.hγ0_ne) hcs_ne
    exact hNe hProdR
  · exact hTilt

/-- Helper: transporting `gaugeTiltedSectorP G ct2 st2` to `gaugeTiltedSectorP G ct1 st1`
whenever `(ct1, st1)` and `(ct2, st2)` are collinear unit vectors (`ct1 * st2 - st1 * ct2 = 0`). -/
theorem isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear
    {B : Type} [Fintype B] [DecidableEq B]
    {H : CMatrix (Qubit × B) (Qubit × B)}
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (ct1 st1 ct2 st2 : ℝ) (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hct2 : ct2 ^ 2 + st2 ^ 2 = 1)
    (hSin : ct1 * st2 - st1 * ct2 = 0)
    (U : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hMono : IsSectorMonomialABPerm (gaugeTiltedSectorP G ct2 st2) U) :
    IsSectorMonomialABPerm (gaugeTiltedSectorP G ct1 st1) U := by
  have hCol : (ct2 = ct1 ∧ st2 = st1) ∨ (ct2 = -ct1 ∧ st2 = -st1) := by
    have h1 : (ct1 * ct2 + st1 * st2) ^ 2 = 1 := by
      have hId : (ct1 * ct2 + st1 * st2) ^ 2 + (ct1 * st2 - st1 * ct2) ^ 2 =
          (ct1 ^ 2 + st1 ^ 2) * (ct2 ^ 2 + st2 ^ 2) := by ring
      rw [hSin, hct1, hct2] at hId; linarith
    rcases sq_eq_one_iff.mp h1 with hDot | hDot
    · left; constructor
      · have : ct2 = ct1 * (ct1 * ct2 + st1 * st2) - st1 * (ct1 * st2 - st1 * ct2) := by
          linear_combination -ct2 * hct1
        rw [hDot, hSin] at this; linarith
      · have : st2 = st1 * (ct1 * ct2 + st1 * st2) + ct1 * (ct1 * st2 - st1 * ct2) := by
          linear_combination -st2 * hct1
        rw [hDot, hSin] at this; linarith
    · right; constructor
      · have : ct2 = ct1 * (ct1 * ct2 + st1 * st2) - st1 * (ct1 * st2 - st1 * ct2) := by
          linear_combination -ct2 * hct1
        rw [hDot, hSin] at this; linarith
      · have : st2 = st1 * (ct1 * ct2 + st1 * st2) + ct1 * (ct1 * st2 - st1 * ct2) := by
          linear_combination -st2 * hct1
        rw [hDot, hSin] at this; linarith
  rcases hCol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hMono
  · have hPswap : ∀ s : Qubit,
        gaugeTiltedSectorP G (-ct1) (-st1) s = gaugeTiltedSectorP G ct1 st1 (Equiv.swap 0 1 s) := by
      intro s
      simp only [gaugeTiltedSectorP]
      congr 1
      fin_cases s
      · ext i j; simp [tiltedP, tiltedGt]; ring
      · ext i j; simp [tiltedP, tiltedGt]; ring
    obtain ⟨πA, πB, σ, V, hU⟩ := hMono
    let sw : Equiv.Perm Qubit := Equiv.swap 0 1
    refine ⟨fun s => πA (sw s), fun s => πB (sw s), sw.trans (σ.trans sw), fun a b s => V a b (sw s),
      fun a' b' m' a b m => ?_⟩
    rw [hU a' b' m' a b m]
    have hSwapSum : ∀ f : Qubit → ℂ, ∑ s : Qubit, f s = ∑ s : Qubit, f (sw s) := fun f => by
      simp [Fin.sum_univ_two, sw, add_comm]
    rw [hSwapSum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.trans_apply, hPswap]
    have hsw2 : sw (sw s) = s := Equiv.swap_apply_self 0 1 s
    rw [hsw2]

/-- **Literal-`ctx` Single-Site Active `A`-Gate Tilted Monomial Extraction (NO `hV0_sym` Wrapper!):**
Directly from `localLiftA g ∈ ctx.G`, `¬ IsPassiveColSlice g 0`, and no Possibility `(β)` on `G.toCanonLocal g`,
invokes `active_slice_normal_form` + `activeSliceForm_weightedSignedC4_tiltedGt` +
`weightedSignedC4_alpha_tilted_same_tilt_forced` (using `ctx.hG_adj` and `ctx.hG_mul` on `g * g`)! -/
theorem ctx_weightedSignedC4_activeA_tilted_monomial
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hNe : H ≠ 0) (G : WeightedSignedC4Gauge (Qubit × B) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hNotPass : ¬ IsPassiveColSlice g 0)
    (hNoBeta : ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ∃ (ct st : ℝ) (F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g)),
      ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧ F.Gtilde = tiltedGt G.cs G.sn ct st ∧
      (F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
       F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st) ∧
      (F.Wᴴ * tiltedP G.cs G.sn ct st 0 = tiltedP G.cs G.sn ct st 0 * F.Wᴴ) ∧
      (F.Wᴴ * tiltedP G.cs G.sn ct st 1 = tiltedP G.cs G.sn ct st 1 * F.Wᴴ) ∧
      (F.u0p 0 * F.u0p 1 = 0) ∧ (F.u0m 0 * F.u0m 1 = 0) ∧
      (∀ μ : ℂ, tiltedP G.cs G.sn ct st 0 * F.W * tiltedP G.cs G.sn ct st 0 = μ • tiltedP G.cs G.sn ct st 0 → False) ∧
      (∀ μ : ℂ, tiltedP G.cs G.sn ct st 1 * F.W * tiltedP G.cs G.sn ct st 1 = μ • tiltedP G.cs G.sn ct st 1 → False) := by
  let Hc := weightedSignedC4H G.cs G.sn
  let gC := G.toCanonLocal g
  have hg_l : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hg_r : g * gᴴ = 1 := mul_eq_one_comm.mp hg_l
  have hToCanonOne : G.toCanonLocal 1 = 1 := by
    ext ⟨a', i'⟩ ⟨a, i⟩
    simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a' = a ∧ i' = i
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one]
      calc star (G.φ i') * G.φ i' = G.φ i' * star (G.φ i') := mul_comm _ _
        _ = 1 := G.hφ i'
    · have h1' : ¬ (a' = a ∧ G.e i' = G.e i) := fun h0 => h1 ⟨h0.1, G.e.injective h0.2⟩
      rw [if_neg h1', if_neg h1]; ring
  have hgC_l : gCᴴ * gC = 1 := by
    rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hg_l, hToCanonOne]
  have hgC_r : gC * gCᴴ = 1 := mul_eq_one_comm.mp hgC_l
  have hInL_can : ∀ A : CMatrix (Qubit × B) (Qubit × B),
      InStrictB2L H A → InStrictB2L Hc (G.toCanon A) := fun A hA => (G.inStrictB2L_iff A).mp hA
  have hHc_ne : Hc ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 0) 2
    simp [Hc, weightedSignedC4H] at h
    exact G.hcs_ne h
  have hHc_conn : IsConnectedGraph Hc := by
    have hE02 : Hc 0 2 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hcs_ne
    have hE20 : Hc 2 0 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hcs_ne
    have hE03 : Hc 0 3 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE30 : Hc 3 0 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE12 : Hc 1 2 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE21 : Hc 2 1 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hR0 : ∀ j : Fin 4, graphReach Hc 0 j := fun j => by
      fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single ⟨by decide, hE02⟩).trans (Relation.ReflTransGen.single ⟨by decide, hE21⟩)
      · exact Relation.ReflTransGen.single ⟨by decide, hE02⟩
      · exact Relation.ReflTransGen.single ⟨by decide, hE03⟩
    have hTo0 : ∀ i : Fin 4, graphReach Hc i 0 := fun i => by
      fin_cases i
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single ⟨by decide, hE12⟩).trans (Relation.ReflTransGen.single ⟨by decide, hE20⟩)
      · exact Relation.ReflTransGen.single ⟨by decide, hE20⟩
      · exact Relation.ReflTransGen.single ⟨by decide, hE30⟩
    exact fun i j => (hTo0 i).trans (hR0 j)
  have hG0 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk gC r 0)ᴴ * gBlk gC s 0) := by
    intro r s
    have h := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).1
    have hEq : (gBlk gC r 0)ᴴ * gBlk gC s 0 = G.toCanon ((gBlk g r 0)ᴴ * gBlk g s 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hG1 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk gC r 1)ᴴ * gBlk gC s 1) := by
    intro r s
    have h := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).2
    have hEq : (gBlk gC r 1)ᴴ * gBlk gC s 1 = G.toCanon ((gBlk g r 1)ᴴ * gBlk g s 1) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hNotPassC : ¬ IsPassiveColSlice gC 0 := by
    intro hPc; apply hNotPass
    intro r s m1 m2 hm
    have hEq : (gBlk gC r 0)ᴴ * gBlk gC s 0 = G.toCanon ((gBlk g r 0)ᴴ * gBlk g s 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    have h0 := hPc r s (G.e.symm m1) (G.e.symm m2) (fun h => hm (G.e.symm.injective h))
    rw [hEq, G.toCanon_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
    have hφ1 : star (G.φ (G.e.symm m1)) ≠ 0 := by
      intro hz; have := G.hφ (G.e.symm m1); rw [hz, mul_zero] at this; exact one_ne_zero this.symm
    have hφ2 : G.φ (G.e.symm m2) ≠ 0 := by
      intro hz; have := G.hφ (G.e.symm m2); rw [hz, zero_mul] at this; exact one_ne_zero this.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hφ2)).resolve_left hφ1
  obtain ⟨F⟩ := active_slice_normal_form Hc (weightedSignedC4H_herm G.cs G.sn)
    (weightedSignedC4H_diag_zero G.cs G.sn) hHc_ne (weightedSignedC4H_sq G.cs G.sn G.hcs)
    hHc_conn gC hgC_l hgC_r hG0 hG1 hNotPassC
  obtain ⟨ct, st, hct, hst_ne, hGt⟩ :=
    activeSliceForm_weightedSignedC4_tiltedGt G.cs G.sn G.hcs G.hcs_ne G.hsn_ne gC F
  have hRow00_L : InStrictB2L Hc (gBlk gC 0 0 * (gBlk gC 0 0)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 0 0).1
    have hEq : gBlk gC 0 0 * (gBlk gC 0 0)ᴴ = G.toCanon (gBlk g 0 0 * (gBlk g 0 0)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hRow01_L : InStrictB2L Hc (gBlk gC 0 0 * (gBlk gC 0 1)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).1
    have hEq : gBlk gC 0 0 * (gBlk gC 0 1)ᴴ = G.toCanon (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hRow11_L : InStrictB2L Hc (gBlk gC 1 0 * (gBlk gC 1 1)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
    have hEq : gBlk gC 1 0 * (gBlk gC 1 1)ᴴ = G.toCanon (gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hPopExtract : ∀ u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftA u ∈ ctx.G → ∀ k : Fin 4,
      InStrictB2L Hc
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal u) 0 0 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 0 0 k m)) +
                     ketBra (fun m => star (gBlk (G.toCanonLocal u) 1 0 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal u) 0 1 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 0 1 k m)) +
                     ketBra (fun m => star (gBlk (G.toCanonLocal u) 1 1 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 1 1 k m)))) := by
    intro u hu k
    obtain ⟨hPopEq, dM, cM, hDM⟩ :=
      localA_mixed_diagA_pop_in_L_real ctx H hHerm hDiag hNe hKern p0 p1 hMargA u hu (G.e k)
    have hCan := hInL_can _ ⟨fun i => (dM i : ℂ), (cM : ℂ), hDM⟩
    have hKB : ∀ a' a : Qubit,
        G.toCanon (ketBra (fun m => star (gBlk u a' a (G.e k) m))
                          (fun m => star (gBlk u a' a (G.e k) m))) =
        ketBra (fun i => star (gBlk (G.toCanonLocal u) a' a k i))
               (fun i => star (gBlk (G.toCanonLocal u) a' a k i)) := by
      intro a' a; ext i j
      rw [G.toCanon_apply]
      simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, star_star, star_mul']
      linear_combination -(star (G.φ i) * star (u (a', G.e k) (a, G.e i)) *
        u (a', G.e k) (a, G.e j) * G.φ j) * G.hφ k
    rw [hPopEq, G.toCanon_add, G.toCanon_smul, G.toCanon_smul, G.toCanon_add, G.toCanon_add,
      hKB 0 0, hKB 1 0, hKB 0 1, hKB 1 1] at hCan
    exact hCan
  have hPop := hPopExtract g hg
  have hgAdj : localLiftA gᴴ ∈ ctx.G := by rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hPopAdj : ∀ k : Fin 4, InStrictB2L Hc ((p0 : ℂ) • (ketBra (fun m => star (gBlk gCᴴ 0 0 k m)) (fun m => star (gBlk gCᴴ 0 0 k m)) + ketBra (fun m => star (gBlk gCᴴ 1 0 k m)) (fun m => star (gBlk gCᴴ 1 0 k m))) + (p1 : ℂ) • (ketBra (fun m => star (gBlk gCᴴ 0 1 k m)) (fun m => star (gBlk gCᴴ 0 1 k m)) + ketBra (fun m => star (gBlk gCᴴ 1 1 k m)) (fun m => star (gBlk gCᴴ 1 1 k m)))) := by
    intro k
    have h := hPopExtract gᴴ hgAdj k
    rwa [G.toCanonLocal_conjTranspose] at h
  have hg2 : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
  have hC00_g2_L : InStrictB2L Hc ((gBlk (gC * gC) 0 0)ᴴ * gBlk (gC * gC) 0 0) := by
    have h := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 (g * g) hg2 0 0).1
    have hEq : (gBlk (gC * gC) 0 0)ᴴ * gBlk (gC * gC) 0 0 =
        G.toCanon ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hC01_g2_L : InStrictB2L Hc ((gBlk (gC * gC) 0 0)ᴴ * gBlk (gC * gC) 1 0) := by
    have h := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 (g * g) hg2 1 0).1
    have hEq : (gBlk (gC * gC) 0 0)ᴴ * gBlk (gC * gC) 1 0 =
        G.toCanon ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 1 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul,
        G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  have hR01_g2_L : InStrictB2L Hc (gBlk (gC * gC) 0 0 * (gBlk (gC * gC) 0 1)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 (g * g) hg2 1 0).1
    have hEq : gBlk (gC * gC) 0 0 * (gBlk (gC * gC) 0 1)ᴴ =
        G.toCanon (gBlk (g * g) 0 0 * (gBlk (g * g) 0 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul,
        G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h
  obtain ⟨hV0_sym, hW_Pp, hW_Pm, hu0p_m, hu0m_m, hNoP, hNoM⟩ :=
    weightedSignedC4_alpha_tilted_same_tilt_forced G.cs G.sn ct st G.hcs G.hcs_ne G.hsn_ne hct hst_ne
      gC hgC_r F hGt (hNoBeta F) hRow00_L hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPop hPopAdj
      hC00_g2_L hC01_g2_L hR01_g2_L
  exact ⟨ct, st, F, hct, hst_ne, hGt, hV0_sym, hW_Pp, hW_Pm, hu0p_m, hu0m_m, hNoP, hNoM⟩

/-- **Literal-`ctx` Single-Site Active `B`-Gate Tilted Monomial Extraction (NO `hV0_sym` Wrapper!):**
Exact Site-`B` mirror of `ctx_weightedSignedC4_activeA_tilted_monomial`. -/
theorem ctx_weightedSignedC4_activeB_tilted_monomial
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hNe : H ≠ 0) (G : WeightedSignedC4Gauge (Qubit × B) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (A0 A1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • A0 + c1 • A1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0)
    (q0 q1 : ℝ) (hq0 : 0 < q0) (hq1 : 0 < q1) (hqSum : q0 + q1 = 1)
    (hMargB : ∀ b1 b2 : Qubit,
      matterMarginalB ctx.ω.matrix b1 b2 =
        if b1 = b2 then (if b1 = 0 then (q0 : ℂ) else (q1 : ℂ)) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hNotPass : ¬ IsPassiveColSlice h 0)
    (hNoBeta : ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ∃ (ct st : ℝ) (F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h)),
      ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧ F.Gtilde = tiltedGt G.cs G.sn ct st ∧
      (F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
       F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st) ∧
      (F.Wᴴ * tiltedP G.cs G.sn ct st 0 = tiltedP G.cs G.sn ct st 0 * F.Wᴴ) ∧
      (F.Wᴴ * tiltedP G.cs G.sn ct st 1 = tiltedP G.cs G.sn ct st 1 * F.Wᴴ) ∧
      (F.u0p 0 * F.u0p 1 = 0) ∧ (F.u0m 0 * F.u0m 1 = 0) ∧
      (∀ μ : ℂ, tiltedP G.cs G.sn ct st 0 * F.W * tiltedP G.cs G.sn ct st 0 = μ • tiltedP G.cs G.sn ct st 0 → False) ∧
      (∀ μ : ℂ, tiltedP G.cs G.sn ct st 1 * F.W * tiltedP G.cs G.sn ct st 1 = μ • tiltedP G.cs G.sn ct st 1 → False) := by
  let Hc := weightedSignedC4H G.cs G.sn
  let hC := G.toCanonLocal h
  have hh_l : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
  have hh_r : h * hᴴ = 1 := mul_eq_one_comm.mp hh_l
  have hToCanonOne : G.toCanonLocal 1 = 1 := by
    ext ⟨a', i'⟩ ⟨a, i⟩
    simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a' = a ∧ i' = i
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, mul_one]
      calc star (G.φ i') * G.φ i' = G.φ i' * star (G.φ i') := mul_comm _ _
        _ = 1 := G.hφ i'
    · have h1' : ¬ (a' = a ∧ G.e i' = G.e i) := fun h0 => h1 ⟨h0.1, G.e.injective h0.2⟩
      rw [if_neg h1', if_neg h1]; ring
  have hhC_l : hCᴴ * hC = 1 := by
    rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hh_l, hToCanonOne]
  have hhC_r : hC * hCᴴ = 1 := mul_eq_one_comm.mp hhC_l
  have hInL_can : ∀ A : CMatrix (Qubit × B) (Qubit × B),
      InStrictB2L H A → InStrictB2L Hc (G.toCanon A) := fun A hA => (G.inStrictB2L_iff A).mp hA
  have hHc_ne : Hc ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) 2
    simp [Hc, weightedSignedC4H] at h1
    exact G.hcs_ne h1
  have hHc_conn : IsConnectedGraph Hc := by
    have hE02 : Hc 0 2 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hcs_ne
    have hE20 : Hc 2 0 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hcs_ne
    have hE03 : Hc 0 3 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE30 : Hc 3 0 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE12 : Hc 1 2 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hE21 : Hc 2 1 ≠ 0 := by simp [Hc, weightedSignedC4H]; exact G.hsn_ne
    have hR0 : ∀ j : Fin 4, graphReach Hc 0 j := fun j => by
      fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single ⟨by decide, hE02⟩).trans (Relation.ReflTransGen.single ⟨by decide, hE21⟩)
      · exact Relation.ReflTransGen.single ⟨by decide, hE02⟩
      · exact Relation.ReflTransGen.single ⟨by decide, hE03⟩
    have hTo0 : ∀ i : Fin 4, graphReach Hc i 0 := fun i => by
      fin_cases i
      · exact Relation.ReflTransGen.refl
      · exact (Relation.ReflTransGen.single ⟨by decide, hE12⟩).trans (Relation.ReflTransGen.single ⟨by decide, hE20⟩)
      · exact Relation.ReflTransGen.single ⟨by decide, hE20⟩
      · exact Relation.ReflTransGen.single ⟨by decide, hE30⟩
    exact fun i j => (hTo0 i).trans (hR0 j)
  have hG0 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk hC r 0)ᴴ * gBlk hC s 0) := by
    intro r s
    have h1 := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 h hh s r).1
    have hEq : (gBlk hC r 0)ᴴ * gBlk hC s 0 = G.toCanon ((gBlk h r 0)ᴴ * gBlk h s 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hG1 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk hC r 1)ᴴ * gBlk hC s 1) := by
    intro r s
    have h1 := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 h hh s r).2
    have hEq : (gBlk hC r 1)ᴴ * gBlk hC s 1 = G.toCanon ((gBlk h r 1)ᴴ * gBlk h s 1) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hNotPassC : ¬ IsPassiveColSlice hC 0 := by
    intro hPc; apply hNotPass
    intro r s m1 m2 hm
    have hEq : (gBlk hC r 0)ᴴ * gBlk hC s 0 = G.toCanon ((gBlk h r 0)ᴴ * gBlk h s 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    have h0 := hPc r s (G.e.symm m1) (G.e.symm m2) (fun h1 => hm (G.e.symm.injective h1))
    rw [hEq, G.toCanon_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h0
    have hφ1 : star (G.φ (G.e.symm m1)) ≠ 0 := by
      intro hz; have := G.hφ (G.e.symm m1); rw [hz, mul_zero] at this; exact one_ne_zero this.symm
    have hφ2 : G.φ (G.e.symm m2) ≠ 0 := by
      intro hz; have := G.hφ (G.e.symm m2); rw [hz, zero_mul] at this; exact one_ne_zero this.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hφ2)).resolve_left hφ1
  obtain ⟨F⟩ := active_slice_normal_form Hc (weightedSignedC4H_herm G.cs G.sn)
    (weightedSignedC4H_diag_zero G.cs G.sn) hHc_ne (weightedSignedC4H_sq G.cs G.sn G.hcs)
    hHc_conn hC hhC_l hhC_r hG0 hG1 hNotPassC
  obtain ⟨ct, st, hct, hst_ne, hGt⟩ :=
    activeSliceForm_weightedSignedC4_tiltedGt G.cs G.sn G.hcs G.hcs_ne G.hsn_ne hC F
  have hRow00_L : InStrictB2L Hc (gBlk hC 0 0 * (gBlk hC 0 0)ᴴ) := by
    have h1 := (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 h hh 0 0).1
    have hEq : gBlk hC 0 0 * (gBlk hC 0 0)ᴴ = G.toCanon (gBlk h 0 0 * (gBlk h 0 0)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hRow01_L : InStrictB2L Hc (gBlk hC 0 0 * (gBlk hC 0 1)ᴴ) := by
    have h1 := (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 h hh 1 0).1
    have hEq : gBlk hC 0 0 * (gBlk hC 0 1)ᴴ = G.toCanon (gBlk h 0 0 * (gBlk h 0 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hRow11_L : InStrictB2L Hc (gBlk hC 1 0 * (gBlk hC 1 1)ᴴ) := by
    have h1 := (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 h hh 1 0).2
    have hEq : gBlk hC 1 0 * (gBlk hC 1 1)ᴴ = G.toCanon (gBlk h 1 0 * (gBlk h 1 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hPopExtract : ∀ u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)),
      localLiftB u ∈ ctx.G → ∀ k : Fin 4,
      InStrictB2L Hc
        ((q0 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal u) 0 0 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 0 0 k m)) +
                     ketBra (fun m => star (gBlk (G.toCanonLocal u) 1 0 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 1 0 k m))) +
         (q1 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal u) 0 1 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 0 1 k m)) +
                     ketBra (fun m => star (gBlk (G.toCanonLocal u) 1 1 k m))
                            (fun m => star (gBlk (G.toCanonLocal u) 1 1 k m)))) := by
    intro u hu k
    obtain ⟨hPopEq, dM, cM, hDM⟩ :=
      localB_mixed_diagB_pop_in_L_real ctx H hHerm hDiag hNe hKern q0 q1 hMargB u hu (G.e k)
    have hCan := hInL_can _ ⟨fun i => (dM i : ℂ), (cM : ℂ), hDM⟩
    have hKB : ∀ a' a : Qubit,
        G.toCanon (ketBra (fun m => star (gBlk u a' a (G.e k) m))
                          (fun m => star (gBlk u a' a (G.e k) m))) =
        ketBra (fun i => star (gBlk (G.toCanonLocal u) a' a k i))
               (fun i => star (gBlk (G.toCanonLocal u) a' a k i)) := by
      intro a' a; ext i j
      rw [G.toCanon_apply]
      simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, star_star, star_mul']
      linear_combination -(star (G.φ i) * star (u (a', G.e k) (a, G.e i)) *
        u (a', G.e k) (a, G.e j) * G.φ j) * G.hφ k
    rw [hPopEq, G.toCanon_add, G.toCanon_smul, G.toCanon_smul, G.toCanon_add, G.toCanon_add,
      hKB 0 0, hKB 1 0, hKB 0 1, hKB 1 1] at hCan
    exact hCan
  have hPop := hPopExtract h hh
  have hhAdj : localLiftB hᴴ ∈ ctx.G := by rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]; exact ctx.hG_adj _ hh
  have hPopAdj : ∀ k : Fin 4, InStrictB2L Hc ((q0 : ℂ) • (ketBra (fun m => star (gBlk hCᴴ 0 0 k m)) (fun m => star (gBlk hCᴴ 0 0 k m)) + ketBra (fun m => star (gBlk hCᴴ 1 0 k m)) (fun m => star (gBlk hCᴴ 1 0 k m))) + (q1 : ℂ) • (ketBra (fun m => star (gBlk hCᴴ 0 1 k m)) (fun m => star (gBlk hCᴴ 0 1 k m)) + ketBra (fun m => star (gBlk hCᴴ 1 1 k m)) (fun m => star (gBlk hCᴴ 1 1 k m)))) := by
    intro k
    have h1 := hPopExtract hᴴ hhAdj k
    rwa [G.toCanonLocal_conjTranspose] at h1
  have hh2 : localLiftB (h * h) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh _ hh
  have hC00_h2_L : InStrictB2L Hc ((gBlk (hC * hC) 0 0)ᴴ * gBlk (hC * hC) 0 0) := by
    have h1 := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 (h * h) hh2 0 0).1
    have hEq : (gBlk (hC * hC) 0 0)ᴴ * gBlk (hC * hC) 0 0 =
        G.toCanon ((gBlk (h * h) 0 0)ᴴ * gBlk (h * h) 0 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hC01_h2_L : InStrictB2L Hc ((gBlk (hC * hC) 0 0)ᴴ * gBlk (hC * hC) 1 0) := by
    have h1 := (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 (h * h) hh2 1 0).1
    have hEq : (gBlk (hC * hC) 0 0)ᴴ * gBlk (hC * hC) 1 0 =
        G.toCanon ((gBlk (h * h) 0 0)ᴴ * gBlk (h * h) 1 0) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul,
        G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  have hR01_h2_L : InStrictB2L Hc (gBlk (hC * hC) 0 0 * (gBlk (hC * hC) 0 1)ᴴ) := by
    have h1 := (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndep hω_r2 (h * h) hh2 1 0).1
    have hEq : gBlk (hC * hC) 0 0 * (gBlk (hC * hC) 0 1)ᴴ =
        G.toCanon (gBlk (h * h) 0 0 * (gBlk (h * h) 0 1)ᴴ) := by
      rw [G.toCanon_mul, G.toCanon_conjTranspose, ← G.toCanonLocal_mul,
        G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
    rw [hEq]; exact hInL_can _ h1
  obtain ⟨hV0_sym, hW_Pp, hW_Pm, hu0p_m, hu0m_m, hNoP, hNoM⟩ :=
    weightedSignedC4_alpha_tilted_same_tilt_forced G.cs G.sn ct st G.hcs G.hcs_ne G.hsn_ne hct hst_ne
      hC hhC_r F hGt (hNoBeta F) hRow00_L hRow01_L hRow11_L q0 q1 hq0 hq1 hqSum hPop hPopAdj
      hC00_h2_L hC01_h2_L hR01_h2_L
  exact ⟨ct, st, F, hct, hst_ne, hGt, hV0_sym, hW_Pp, hW_Pm, hu0p_m, hu0m_m, hNoP, hNoM⟩

/-- Exact two-site product entry formula for `localLiftB h * localLiftA g`. -/
theorem localLiftB_mul_localLiftA_apply {M : Type*} [Fintype M] [DecidableEq M]
    (h g : CMatrix (Qubit × M) (Qubit × M)) (a' b' a b : Qubit) (m' m : M) :
    (localLiftB h * localLiftA g) ((a', b'), m') ((a, b), m) =
      (gBlk h b' b * gBlk g a' a) m' m := by
  simp only [Matrix.mul_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, Fintype.sum_prod_type, gBlk]
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b0 _ hb0; apply Finset.sum_eq_zero; intro m0 _; simp [hb0]
    · intro hh; exact (hh (Finset.mem_univ b)).elim
  · intro a0 _ ha0; apply Finset.sum_eq_zero; intro b0 _; apply Finset.sum_eq_zero; intro m0 _
    simp [Ne.symm ha0]
  · intro hh; exact (hh (Finset.mem_univ a')).elim

set_option maxHeartbeats 600000 in
/-- Exact diagonal-`ω` entry formula for `partialTraceRight ((localLiftB h * localLiftA g) * (ω ⊗ₖ X) * ...)`. -/
theorem partialTraceRight_localLiftB_mul_localLiftA_diag_entry {M : Type*} [Fintype M] [DecidableEq M]
    (w : Path → ℝ) (h g : CMatrix (Qubit × M) (Qubit × M)) (X : CMatrix M M)
    (a1' b1' a2' b2' : Qubit) :
    partialTraceRight ((localLiftB h * localLiftA g) *
        (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ X) *
        (localLiftB h * localLiftA g)ᴴ) (a1', b1') (a2', b2') =
      Matrix.trace
        ((∑ a : Qubit,
          (gBlk g a2' a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2' b)ᴴ * gBlk h b1' b)) *
          gBlk g a1' a) * X) := by
  have hU_entry_raw : ∀ a' b' a b m' m,
      (localLiftB h * localLiftA g) ((a', b'), m') ((a, b), m) = (gBlk h b' b * gBlk g a' a) m' m :=
    localLiftB_mul_localLiftA_apply h g
  generalize hU_def : localLiftB h * localLiftA g = U
  have hU_entry : ∀ a' b' a b m' m,
      U ((a', b'), m') ((a, b), m) = (gBlk h b' b * gBlk g a' a) m' m := by
    rw [← hU_def]; exact hU_entry_raw
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
  have hLHS :
      (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          U ((a1', b1'), m') ((a1, b1), m1) *
            ((if (a1, b1) = (a2, b2) then (w (a1, b1) : ℂ) else 0) * X m1 m2)) *
        star (U ((a2', b2'), m') ((a2, b2), m2))) =
      ∑ a : Qubit, ∑ b : Qubit, ∑ m2 : M, ∑ m1 : M, ∑ m' : M,
        (w (a, b) : ℂ) * star ((gBlk h b2' b * gBlk g a2' a) m' m2) *
          (gBlk h b1' b * gBlk g a1' a) m' m1 * X m1 m2 := by
    have hStep : ∀ m' : M, ∀ a2 b2 : Qubit, ∀ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          U ((a1', b1'), m') ((a1, b1), m1) *
            ((if (a1, b1) = (a2, b2) then (w (a1, b1) : ℂ) else 0) * X m1 m2)) =
        ∑ m1 : M, (w (a2, b2) : ℂ) * U ((a1', b1'), m') ((a2, b2), m1) * X m1 m2 := by
      intro m' a2 b2 m2
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single b2]
        · refine Finset.sum_congr rfl fun m1 _ => by simp; ring
        · intro b1 _ hb1; apply Finset.sum_eq_zero; intro m1 _
          have hne : (a2, b1) ≠ (a2, b2) := fun h0 => hb1 (congrArg Prod.snd h0)
          simp [hne]
        · intro hh; exact (hh (Finset.mem_univ b2)).elim
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro m1 _
        have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha1 (congrArg Prod.fst h0)
        simp [hne]
      · intro hh; exact (hh (Finset.mem_univ a2)).elim
    calc (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
          (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
            U ((a1', b1'), m') ((a1, b1), m1) *
              ((if (a1, b1) = (a2, b2) then (w (a1, b1) : ℂ) else 0) * X m1 m2)) *
          star (U ((a2', b2'), m') ((a2, b2), m2)))
        = ∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M, ∑ m1 : M,
            (w (a2, b2) : ℂ) * star ((gBlk h b2' b2 * gBlk g a2' a2) m' m2) *
              (gBlk h b1' b2 * gBlk g a1' a2) m' m1 * X m1 m2 := by
          refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun m2 _ => ?_
          rw [hStep m' a2 b2 m2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m1 _ => ?_
          rw [hU_entry, hU_entry]; ring
      _ = ∑ a : Qubit, ∑ b : Qubit, ∑ m2 : M, ∑ m1 : M, ∑ m' : M,
            (w (a, b) : ℂ) * star ((gBlk h b2' b * gBlk g a2' a) m' m2) *
              (gBlk h b1' b * gBlk g a1' a) m' m1 * X m1 m2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m2 _ => ?_
          rw [Finset.sum_comm]
  change (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          U ((a1', b1'), m') ((a1, b1), m1) *
            ((if (a1, b1) = (a2, b2) then (w (a1, b1) : ℂ) else 0) * X m1 m2)) *
        star (U ((a2', b2'), m') ((a2, b2), m2))) = _
  rw [hLHS]
  -- Simplify RHS to the exact same 5-fold sum!
  have hInnerEq : ∀ a : Qubit,
      (gBlk g a2' a)ᴴ *
        (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2' b)ᴴ * gBlk h b1' b)) *
        gBlk g a1' a =
      ∑ b : Qubit, (w (a, b) : ℂ) •
        ((gBlk h b2' b * gBlk g a2' a)ᴴ * (gBlk h b1' b * gBlk g a1' a)) := by
    intro a
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [hInnerEq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  calc ∑ a : Qubit, ∑ b : Qubit, ∑ m2 : M, ∑ m1 : M, ∑ m' : M,
          (w (a, b) : ℂ) * star ((gBlk h b2' b * gBlk g a2' a) m' m2) *
            (gBlk h b1' b * gBlk g a1' a) m' m1 * X m1 m2
      = ∑ m2 : M, ∑ m1 : M, ∑ a : Qubit, ∑ b : Qubit, ∑ m' : M,
          (w (a, b) : ℂ) * star ((gBlk h b2' b * gBlk g a2' a) m' m2) *
            (gBlk h b1' b * gBlk g a1' a) m' m1 * X m1 m2 := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ m2 : M, ∑ m1 : M,
          (∑ a : Qubit, ∑ b : Qubit,
            (w (a, b) : ℂ) * ∑ m' : M, star ((gBlk h b2' b * gBlk g a2' a) m' m2) *
              (gBlk h b1' b * gBlk g a1' a) m' m1) * X m1 m2 := by
        refine Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => by ring

set_option maxHeartbeats 800000 in
/-- **Literal Two-Site Cross-Tilt Lock (`ctx_weightedSignedC4_cross_tilt_lock`):**
Directly from `ctx.hAnn` on `localLiftB h * localLiftA g ∈ ctx.G` and
`localLiftB h * (localLiftA g)ᴴ ∈ ctx.G` (via `ctx.hG_mul`, `ctx.hG_adj`), locks ANY active tilted
monomial `A`-gate `g` (tilt `ct1, st1`) and ANY active tilted monomial `B`-gate `h` (tilt `ct2, st2`)
to the SAME tilt axis **`ct1 * st2 - st1 * ct2 = 0`** (`Gt2 = ± Gt1`) whenever
`w (0, 0) - w (0, 1) ≠ 0 ∨ w (1, 0) - w (1, 1) ≠ 0`! -/
theorem ctx_weightedSignedC4_cross_tilt_lock
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hα_or : w (0, 0) - w (0, 1) ≠ 0 ∨ w (1, 0) - w (1, 1) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (ct1 st1 ct2 st2 : ℝ) (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (hct2 : ct2 ^ 2 + st2 ^ 2 = 1)
    (Fg : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g))
    (hGt1 : Fg.Gtilde = tiltedGt G.cs G.sn ct1 st1)
    (hAlpha_g : ‖Fg.u0p 0‖ ^ 2 ≠ ‖Fg.u0m 0‖ ^ 2)
    (hV1_sym : Fg.V0 * tiltedGt G.cs G.sn ct1 st1 * Fg.V0ᴴ = tiltedGt G.cs G.sn ct1 st1 ∨
               Fg.V0 * tiltedGt G.cs G.sn ct1 st1 * Fg.V0ᴴ = -tiltedGt G.cs G.sn ct1 st1)
    (hW1h_Pp : Fg.Wᴴ * tiltedP G.cs G.sn ct1 st1 0 = tiltedP G.cs G.sn ct1 st1 0 * Fg.Wᴴ)
    (hW1h_Pm : Fg.Wᴴ * tiltedP G.cs G.sn ct1 st1 1 = tiltedP G.cs G.sn ct1 st1 1 * Fg.Wᴴ)
    (hu1p_m : Fg.u0p 0 * Fg.u0p 1 = 0) (hu1m_m : Fg.u0m 0 * Fg.u0m 1 = 0)
    (hNoScalP : ∀ μ : ℂ, tiltedP G.cs G.sn ct1 st1 0 * Fg.W * tiltedP G.cs G.sn ct1 st1 0 = μ • tiltedP G.cs G.sn ct1 st1 0 → False)
    (hNoScalM : ∀ μ : ℂ, tiltedP G.cs G.sn ct1 st1 1 * Fg.W * tiltedP G.cs G.sn ct1 st1 1 = μ • tiltedP G.cs G.sn ct1 st1 1 → False)
    (Fh : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h))
    (hGt2 : Fh.Gtilde = tiltedGt G.cs G.sn ct2 st2)
    (hAlpha_h : ‖Fh.u0p 0‖ ^ 2 ≠ ‖Fh.u0m 0‖ ^ 2)
    (hW2h_Pp : Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 0 = tiltedP G.cs G.sn ct2 st2 0 * Fh.Wᴴ)
    (hW2h_Pm : Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 1 = tiltedP G.cs G.sn ct2 st2 1 * Fh.Wᴴ)
    (hu2p_m : Fh.u0p 0 * Fh.u0p 1 = 0) (hu2m_m : Fh.u0m 0 * Fh.u0m 1 = 0) :
    ct1 * st2 - st1 * ct2 = 0 := by
  let Hc := weightedSignedC4H G.cs G.sn
  let gC := G.toCanonLocal g
  let hC := G.toCanonLocal h
  -- Helper: extract `M_eff(u, v) ∈ InStrictB2L Hc` for any `localLiftB u ∈ ctx.G, localLiftA v ∈ ctx.G`:
  have hTwoSiteL : ∀ (u v : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB u ∈ ctx.G → localLiftA v ∈ ctx.G →
      ∀ a1' b1' a2' b2' : Qubit,
        InStrictB2L Hc
          (∑ a : Qubit,
            (gBlk (G.toCanonLocal v) a2' a)ᴴ *
            (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk (G.toCanonLocal u) b2' b)ᴴ * gBlk (G.toCanonLocal u) b1' b)) *
            gBlk (G.toCanonLocal v) a1' a) := by
    intro u v hu hv a1' b1' a2' b2'
    have hM_H : InStrictB2L H
        (∑ a : Qubit,
          (gBlk v a2' a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk u b2' b)ᴴ * gBlk u b1' b)) *
          gBlk v a1' a) := by
      apply mem_L_complex_of_ann_kern H hDiag hNe
      intro X hXd hTrH
      have hProdMem : localLiftB u * localLiftA v ∈ ctx.G := ctx.hG_mul _ hu _ hv
      have hAnn := (ctx.hAnn _ hProdMem X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
      have hEnt := congrFun (congrFun hAnn (a1', b1')) (a2', b2')
      rw [hω_diag, partialTraceRight_localLiftB_mul_localLiftA_diag_entry] at hEnt
      simpa using hEnt
    have hCan := (G.inStrictB2L_iff _).mp hM_H
    have hEq : G.toCanon (∑ a : Qubit,
          (gBlk v a2' a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk u b2' b)ᴴ * gBlk u b1' b)) *
          gBlk v a1' a) =
        ∑ a : Qubit,
          (gBlk (G.toCanonLocal v) a2' a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk (G.toCanonLocal u) b2' b)ᴴ * gBlk (G.toCanonLocal u) b1' b)) *
          gBlk (G.toCanonLocal v) a1' a := by
      simp only [Fin.sum_univ_two, G.toCanon_add, G.toCanon_mul, G.toCanon_smul,
        G.toCanon_conjTranspose, G.gBlk_toCanonLocal]
    rwa [hEq] at hCan
  -- Normalize `hC` so `(gBlk hC 0 0)ᴴ * gBlk hC 0 0 = tiltedP cs sn ct2' st2' 0` and `(gBlk hC 0 1)ᴴ * gBlk hC 0 1 = tiltedP cs sn ct2' st2' 1`:
  have hMonoNorm : ∀ (u0p u0m : Qubit → ℂ),
      vecIP u0p u0p = 1 → vecIP u0m u0m = 1 →
      ‖u0p 0‖ ^ 2 ≠ ‖u0m 0‖ ^ 2 → u0p 0 * u0p 1 = 0 → u0m 0 * u0m 1 = 0 →
      (u0p 1 = 0 ∧ u0m 0 = 0 ∧ star (u0p 0) * u0p 0 = 1 ∧ star (u0m 1) * u0m 1 = 1) ∨
      (u0p 0 = 0 ∧ u0m 1 = 0 ∧ star (u0p 1) * u0p 1 = 1 ∧ star (u0m 0) * u0m 0 = 1) := by
    intro u0p u0m hp hm hne hmp hmm
    have hp_sum : star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1 = 1 := by
      simpa [vecIP, dotProduct, Fin.sum_univ_two] using hp
    have hm_sum : star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1 = 1 := by
      simpa [vecIP, dotProduct, Fin.sum_univ_two] using hm
    rcases mul_eq_zero.mp hmp with hp0 | hp1
    · rcases mul_eq_zero.mp hmm with hm0 | hm1
      · exfalso; apply hne; rw [hp0, hm0]
      · right; exact ⟨hp0, hm1, by simpa [hp0] using hp_sum, by simpa [hm1] using hm_sum⟩
    · rcases mul_eq_zero.mp hmm with hm0 | hm1
      · left; exact ⟨hp1, hm0, by simpa [hp1] using hp_sum, by simpa [hm0] using hm_sum⟩
      · exfalso; apply hne
        have h1 : star (u0p 0) * u0p 0 = 1 := by simpa [hp1] using hp_sum
        have h2 : star (u0m 0) * u0m 0 = 1 := by simpa [hm1] using hm_sum
        have h1R : ‖u0p 0‖ ^ 2 = 1 := by
          have : ((‖u0p 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
            push_cast; rw [← Complex.mul_conj', mul_comm]; simpa [Complex.star_def] using h1
          exact_mod_cast this
        have h2R : ‖u0m 0‖ ^ 2 = 1 := by
          have : ((‖u0m 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
            push_cast; rw [← Complex.mul_conj', mul_comm]; simpa [Complex.star_def] using h2
          exact_mod_cast this
        rw [h1R, h2R]
  -- Extract normalized `(ct2', st2') ∈ {± (ct2, st2)}` for `h`:
  have hH_grams : ∃ ct2' st2' : ℝ,
      ct2' ^ 2 + st2' ^ 2 = 1 ∧ (ct1 * st2' - st1 * ct2' = 0 → ct1 * st2 - st1 * ct2 = 0) ∧
      (gBlk hC 0 0)ᴴ * gBlk hC 0 0 = tiltedP G.cs G.sn ct2' st2' 0 ∧
      (gBlk hC 0 1)ᴴ * gBlk hC 0 1 = tiltedP G.cs G.sn ct2' st2' 1 := by
    have hW2_Pp : Fh.W * tiltedP G.cs G.sn ct2 st2 0 = tiltedP G.cs G.sn ct2 st2 0 * Fh.W := by
      have hCT := congrArg Matrix.conjTranspose hW2h_Pp
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (tiltedP_herm G.cs G.sn ct2 st2 0).eq] at hCT
      exact hCT.symm
    have hW2_Pm : Fh.W * tiltedP G.cs G.sn ct2 st2 1 = tiltedP G.cs G.sn ct2 st2 1 * Fh.W := by
      have hCT := congrArg Matrix.conjTranspose hW2h_Pm
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (tiltedP_herm G.cs G.sn ct2 st2 1).eq] at hCT
      exact hCT.symm
    have hB00 := Fh.hBlk0 0; rw [hGt2] at hB00
    have hB01 := Fh.hBlk1 0; rw [hGt2] at hB01
    have hPp2_h := (tiltedP_herm G.cs G.sn ct2 st2 0).eq
    have hPm2_h := (tiltedP_herm G.cs G.sn ct2 st2 1).eq
    have hPp2_2 := tiltedP_idem G.cs G.sn ct2 st2 G.hcs hct2 0
    have hPm2_2 := tiltedP_idem G.cs G.sn ct2 st2 G.hcs hct2 1
    rcases hMonoNorm Fh.u0p Fh.u0m Fh.hu0p Fh.hu0m hAlpha_h hu2p_m hu2m_m with
      ⟨hp1, hm0, hp0n, hm1n⟩ | ⟨hp0, hm1, hp1n, hm0n⟩
    · refine ⟨ct2, st2, hct2, id, ?_, ?_⟩
      · have h0 : gBlk hC 0 0 = Fh.u0p 0 • (Fh.V0 * tiltedP G.cs G.sn ct2 st2 0) := by
          simpa [hC, hm0, tiltedP_zero] using hB00
        rw [h0, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPp2_h, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, mul_comm (Fh.u0p 0), hp0n, one_smul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Fh.V0ᴴ Fh.V0, Fh.hV0_l, Matrix.one_mul, hPp2_2]
      · have h1 : gBlk hC 0 1 = (-star (Fh.u0m 1)) • (Fh.V0 * tiltedP G.cs G.sn ct2 st2 1 * Fh.W) := by
          simpa [hC, orthQubitVec, hp1, tiltedP_one] using hB01
        have hsn : (-star (Fh.u0m 1)) * star (-star (Fh.u0m 1)) = 1 := by
          rw [star_neg, star_star, neg_mul, mul_neg, neg_neg]; exact hm1n
        rw [h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hPm2_h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsn, one_smul]
        calc Fh.Wᴴ * (tiltedP G.cs G.sn ct2 st2 1 * Fh.V0ᴴ) * (Fh.V0 * tiltedP G.cs G.sn ct2 st2 1 * Fh.W)
            = Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 1 * (Fh.V0ᴴ * Fh.V0) * tiltedP G.cs G.sn ct2 st2 1 * Fh.W := by
              simp only [Matrix.mul_assoc]
          _ = Fh.Wᴴ * (tiltedP G.cs G.sn ct2 st2 1 * tiltedP G.cs G.sn ct2 st2 1) * Fh.W := by
              rw [Fh.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 1) * Fh.W := by rw [hPm2_2]
          _ = tiltedP G.cs G.sn ct2 st2 1 * (Fh.Wᴴ * Fh.W) := by rw [hW2h_Pm, Matrix.mul_assoc]
          _ = tiltedP G.cs G.sn ct2 st2 1 := by rw [Fh.hW_l, Matrix.mul_one]
    · refine ⟨-ct2, -st2, by linarith, fun h0 => by linarith, ?_, ?_⟩
      · have hP0 : tiltedP G.cs G.sn (-ct2) (-st2) 0 = tiltedP G.cs G.sn ct2 st2 1 := by
          ext i j; simp [tiltedP, tiltedGt]; ring
        rw [hP0]
        have h0 : gBlk hC 0 0 = Fh.u0m 0 • (Fh.V0 * tiltedP G.cs G.sn ct2 st2 1) := by
          simpa [hC, hp0, tiltedP_one] using hB00
        rw [h0, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPm2_h, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, mul_comm (Fh.u0m 0), hm0n, one_smul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Fh.V0ᴴ Fh.V0, Fh.hV0_l, Matrix.one_mul, hPm2_2]
      · have hP1 : tiltedP G.cs G.sn (-ct2) (-st2) 1 = tiltedP G.cs G.sn ct2 st2 0 := by
          ext i j; simp [tiltedP, tiltedGt]; ring
        rw [hP1]
        have h1 : gBlk hC 0 1 = (-star (Fh.u0p 1)) • (Fh.V0 * tiltedP G.cs G.sn ct2 st2 0 * Fh.W) := by
          simpa [hC, orthQubitVec, hm1, tiltedP_zero] using hB01
        have hsn : (-star (Fh.u0p 1)) * star (-star (Fh.u0p 1)) = 1 := by
          rw [star_neg, star_star, neg_mul, mul_neg, neg_neg]; exact hp1n
        rw [h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hPp2_h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsn, one_smul]
        calc Fh.Wᴴ * (tiltedP G.cs G.sn ct2 st2 0 * Fh.V0ᴴ) * (Fh.V0 * tiltedP G.cs G.sn ct2 st2 0 * Fh.W)
            = Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 0 * (Fh.V0ᴴ * Fh.V0) * tiltedP G.cs G.sn ct2 st2 0 * Fh.W := by
              simp only [Matrix.mul_assoc]
          _ = Fh.Wᴴ * (tiltedP G.cs G.sn ct2 st2 0 * tiltedP G.cs G.sn ct2 st2 0) * Fh.W := by
              rw [Fh.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Fh.Wᴴ * tiltedP G.cs G.sn ct2 st2 0) * Fh.W := by rw [hPp2_2]
          _ = tiltedP G.cs G.sn ct2 st2 0 * (Fh.Wᴴ * Fh.W) := by rw [hW2h_Pp, Matrix.mul_assoc]
          _ = tiltedP G.cs G.sn ct2 st2 0 := by rw [Fh.hW_l, Matrix.mul_one]
  obtain ⟨ct2', st2', hct2', hBack2, hH00, hH01⟩ := hH_grams
  apply hBack2
  -- Now normalize `gC` by possibly replacing `(ct1, st1)` with `(-ct1, -st1)` so `gC` has
  -- `B00 = α • (V1 * Pp1)`, `B10 = β • (V1 * Pm1)`, `B01 = (-star β) • (V1 * Pm1 * W1)`, `B11 = (star α) • (V1 * Pp1 * W1)`:
  have hMain : ∀ (ct1' st1' : ℝ) (hct1' : ct1' ^ 2 + st1' ^ 2 = 1) (hst1'_ne : st1' ≠ 0)
      (α β : ℂ) (hαn : star α * α = 1) (hβn : star β * β = 1)
      (hV1'_sym : Fg.V0 * tiltedGt G.cs G.sn ct1' st1' * Fg.V0ᴴ = tiltedGt G.cs G.sn ct1' st1' ∨
                  Fg.V0 * tiltedGt G.cs G.sn ct1' st1' * Fg.V0ᴴ = -tiltedGt G.cs G.sn ct1' st1')
      (hW1'_Pp : Fg.W * tiltedP G.cs G.sn ct1' st1' 0 = tiltedP G.cs G.sn ct1' st1' 0 * Fg.W)
      (hW1'_Pm : Fg.W * tiltedP G.cs G.sn ct1' st1' 1 = tiltedP G.cs G.sn ct1' st1' 1 * Fg.W)
      (hNoM' : ∀ μ : ℂ, tiltedP G.cs G.sn ct1' st1' 1 * Fg.W * tiltedP G.cs G.sn ct1' st1' 1 = μ • tiltedP G.cs G.sn ct1' st1' 1 → False)
      (hB00 : gBlk gC 0 0 = α • (Fg.V0 * tiltedP G.cs G.sn ct1' st1' 0))
      (hB10 : gBlk gC 1 0 = β • (Fg.V0 * tiltedP G.cs G.sn ct1' st1' 1))
      (hB01 : gBlk gC 0 1 = (-star β) • (Fg.V0 * tiltedP G.cs G.sn ct1' st1' 1 * Fg.W))
      (hB11 : gBlk gC 1 1 = (star α) • (Fg.V0 * tiltedP G.cs G.sn ct1' st1' 0 * Fg.W)),
      ct1' * st2' - st1' * ct2' = 0 := by
    intro ct1' st1' hct1' hst1'_ne α β hαn hβn hV1'_sym hW1'_Pp hW1'_Pm hNoM' hB00 hB10 hB01 hB11
    let Gt1 := tiltedGt G.cs G.sn ct1' st1'
    let Gt2 := tiltedGt G.cs G.sn ct2' st2'
    let Pp1 := tiltedP G.cs G.sn ct1' st1' 0
    let Pm1 := tiltedP G.cs G.sn ct1' st1' 1
    let V1 := Fg.V0
    let W1 := Fg.W
    have hPp1_h : Pp1ᴴ = Pp1 := (tiltedP_herm G.cs G.sn ct1' st1' 0).eq
    have hPm1_h : Pm1ᴴ = Pm1 := (tiltedP_herm G.cs G.sn ct1' st1' 1).eq
    have hPp1Pm1 : Pp1 * Pm1 = 0 := tiltedP_orth G.cs G.sn ct1' st1' G.hcs hct1' 0 1 (by decide)
    have hPm1Pp1 : Pm1 * Pp1 = 0 := tiltedP_orth G.cs G.sn ct1' st1' G.hcs hct1' 1 0 (by decide)
    have hW1h_Pp' : W1ᴴ * Pp1 = Pp1 * W1ᴴ := by
      have hCT := congrArg Matrix.conjTranspose hW1'_Pp
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp1_h] at hCT; exact hCT.symm
    have hW1h_Pm' : W1ᴴ * Pm1 = Pm1 * W1ᴴ := by
      have hCT := congrArg Matrix.conjTranspose hW1'_Pm
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPm1_h] at hCT; exact hCT.symm
    -- Middle `B`-sum at `b1' = b2' = 0`:
    have hMidB : ∀ a : Qubit,
        (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk hC 0 b)ᴴ * gBlk hC 0 b)) =
        (((w (a, 0) + w (a, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) +
        (((w (a, 0) - w (a, 1)) / 2 : ℝ) : ℂ) • Gt2 := by
      intro a
      simp only [Fin.sum_univ_two, hH00, hH01]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, tiltedP_zero, tiltedP_one,
        Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    let α0 : ℂ := (((w (0, 0) - w (0, 1)) / 2 : ℝ) : ℂ)
    let α1 : ℂ := -(((w (1, 0) - w (1, 1)) / 2 : ℝ) : ℂ)
    have hα_ne : α ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαn; exact one_ne_zero hαn.symm
    have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, mul_zero] at hβn; exact one_ne_zero hβn.symm
    -- Extract `M1 ∈ L_Hc` from `localLiftB h * localLiftA g` at `(a1' = 0, b1' = 0, a2' = 1, b2' = 0)`:
    have hM1_L : InStrictB2L Hc
        (α0 • (Pm1 * (V1ᴴ * Gt2 * V1) * Pp1) +
         α1 • (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1)) := by
      have hRaw : InStrictB2L Hc
          (∑ a : Qubit,
            (gBlk gC 1 a)ᴴ *
            (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk hC 0 b)ᴴ * gBlk hC 0 b)) *
            gBlk gC 0 a) := hTwoSiteL h g hh hg 0 0 1 0
      simp only [Fin.sum_univ_two, hMidB, hB00, hB10, hB01, hB11] at hRaw
      have hT0 : (β • (V1 * Pm1))ᴴ *
            ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
            (α • (V1 * Pp1)) =
          (star β * α) • (α0 • (Pm1 * (V1ᴴ * Gt2 * V1) * Pp1)) := by
        have hKill0 : Pm1 * V1ᴴ * (V1 * Pp1) = 0 := by
          calc Pm1 * V1ᴴ * (V1 * Pp1) = Pm1 * (V1ᴴ * V1) * Pp1 := by simp only [Matrix.mul_assoc]
            _ = Pm1 * Pp1 := by rw [Fg.hV0_l, Matrix.mul_one]
            _ = 0 := hPm1Pp1
        have hKeep0 : Pm1 * V1ᴴ * Gt2 * (V1 * Pp1) = Pm1 * (V1ᴴ * Gt2 * V1) * Pp1 := by
          simp only [Matrix.mul_assoc]
        calc (β • (V1 * Pm1))ᴴ *
              ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
              (α • (V1 * Pp1))
            = (star β * α) • (((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (Pm1 * V1ᴴ * (V1 * Pp1))) +
                α0 • (Pm1 * V1ᴴ * Gt2 * (V1 * Pp1))) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPm1_h,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                smul_add, smul_smul]
              congr 1 <;> (congr 1; ring)
          _ = (star β * α) • (α0 • (Pm1 * (V1ᴴ * Gt2 * V1) * Pp1)) := by
              rw [hKill0, hKeep0, smul_zero, zero_add]
      have hT1 : ((star α) • (V1 * Pp1 * W1))ᴴ *
            ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
            ((-star β) • (V1 * Pm1 * W1)) =
          (star β * α) • (α1 • (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1)) := by
        have hKill1 : W1ᴴ * (Pp1 * V1ᴴ) * (V1 * Pm1 * W1) = 0 := by
          calc W1ᴴ * (Pp1 * V1ᴴ) * (V1 * Pm1 * W1)
              = W1ᴴ * Pp1 * (V1ᴴ * V1) * Pm1 * W1 := by simp only [Matrix.mul_assoc]
            _ = W1ᴴ * (Pp1 * Pm1) * W1 := by rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPp1Pm1, Matrix.mul_zero, Matrix.zero_mul]
        have hKeep1 : W1ᴴ * (Pp1 * V1ᴴ) * Gt2 * (V1 * Pm1 * W1) =
            W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1 := by simp only [Matrix.mul_assoc]
        calc ((star α) • (V1 * Pp1 * W1))ᴴ *
              ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
              ((-star β) • (V1 * Pm1 * W1))
            = (star β * α) • (((-((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (W1ᴴ * (Pp1 * V1ᴴ) * (V1 * Pm1 * W1))) +
                α1 • (W1ᴴ * (Pp1 * V1ᴴ) * Gt2 * (V1 * Pm1 * W1))) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPp1_h, star_star,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                smul_add, smul_smul]
              congr 1 <;> (congr 1; push_cast; ring)
          _ = (star β * α) • (α1 • (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1)) := by
              rw [hKill1, hKeep1, smul_zero, zero_add]
      have hNeg1 : (((w (1, 0) - w (1, 1)) / 2 : ℝ) : ℂ) = -α1 := by simp [α1]
      rw [hNeg1] at hRaw
      change InStrictB2L Hc
        ((β • (V1 * Pm1))ᴴ *
          ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
          (α • (V1 * Pp1)) +
         ((star α) • (V1 * Pp1 * W1))ᴴ *
          ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
          ((-star β) • (V1 * Pm1 * W1))) at hRaw
      rw [hT0, hT1, ← smul_add] at hRaw
      have hFac : (star β * α) ≠ 0 := mul_ne_zero (star_ne_zero.mpr hβ_ne) hα_ne
      have hScaled := inStrictB2L_smul (star β * α)⁻¹ hRaw
      rwa [smul_smul, inv_mul_cancel₀ hFac, one_smul] at hScaled
    -- Extract `M2 ∈ L_Hc` from `localLiftB h * localLiftA gᴴ` at `(a1' = 0, b1' = 0, a2' = 1, b2' = 0)`:
    have hM2_L : InStrictB2L Hc
        (α0 • (V1 * Pm1 * W1 * Gt2 * Pp1 * V1ᴴ) +
         α1 • (V1 * Pp1 * W1 * Gt2 * Pm1 * V1ᴴ)) := by
      have hgAdj : localLiftA gᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
      have hRaw : InStrictB2L Hc
          (∑ a : Qubit,
            (gBlk gCᴴ 1 a)ᴴ *
            (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk hC 0 b)ᴴ * gBlk hC 0 b)) *
            gBlk gCᴴ 0 a) := by
        have h0 := hTwoSiteL h gᴴ hh hgAdj 0 0 1 0
        rwa [G.toCanonLocal_conjTranspose] at h0
      have hBlkAdj : ∀ r s : Qubit, gBlk gCᴴ r s = (gBlk gC s r)ᴴ := fun r s => by ext i j; rfl
      simp only [Fin.sum_univ_two, hMidB, hBlkAdj, Matrix.conjTranspose_conjTranspose,
        hB00, hB10, hB01, hB11] at hRaw
      have hT0 : ((-star β) • (V1 * Pm1 * W1)) *
            ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
            (α • (V1 * Pp1))ᴴ =
          (-(star β * star α)) • (α0 • (V1 * Pm1 * W1 * Gt2 * Pp1 * V1ᴴ)) := by
        have hKill : V1 * Pm1 * W1 * (Pp1 * V1ᴴ) = 0 := by
          calc V1 * Pm1 * W1 * (Pp1 * V1ᴴ) = V1 * Pm1 * (W1 * Pp1) * V1ᴴ := by simp only [Matrix.mul_assoc]
            _ = V1 * (Pm1 * Pp1) * W1 * V1ᴴ := by dsimp only [W1, Pp1]; rw [hW1'_Pp]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPm1Pp1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        have hKeep : V1 * Pm1 * W1 * Gt2 * (Pp1 * V1ᴴ) = V1 * Pm1 * W1 * Gt2 * Pp1 * V1ᴴ := by
          simp only [Matrix.mul_assoc]
        calc ((-star β) • (V1 * Pm1 * W1)) *
              ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
              (α • (V1 * Pp1))ᴴ
            = (-(star β * star α)) • (((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (V1 * Pm1 * W1 * (Pp1 * V1ᴴ))) +
                α0 • (V1 * Pm1 * W1 * Gt2 * (Pp1 * V1ᴴ))) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPp1_h,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                smul_add, smul_smul]
              congr 1 <;> (congr 1; ring)
          _ = (-(star β * star α)) • (α0 • (V1 * Pm1 * W1 * Gt2 * Pp1 * V1ᴴ)) := by
              rw [hKill, hKeep, smul_zero, zero_add]
      have hT1 : ((star α) • (V1 * Pp1 * W1)) *
            ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
            (β • (V1 * Pm1))ᴴ =
          (-(star β * star α)) • (α1 • (V1 * Pp1 * W1 * Gt2 * Pm1 * V1ᴴ)) := by
        have hKill : V1 * Pp1 * W1 * (Pm1 * V1ᴴ) = 0 := by
          calc V1 * Pp1 * W1 * (Pm1 * V1ᴴ) = V1 * Pp1 * (W1 * Pm1) * V1ᴴ := by simp only [Matrix.mul_assoc]
            _ = V1 * (Pp1 * Pm1) * W1 * V1ᴴ := by dsimp only [W1, Pm1]; rw [hW1'_Pm]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPp1Pm1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        have hKeep : V1 * Pp1 * W1 * Gt2 * (Pm1 * V1ᴴ) = V1 * Pp1 * W1 * Gt2 * Pm1 * V1ᴴ := by
          simp only [Matrix.mul_assoc]
        calc ((star α) • (V1 * Pp1 * W1)) *
              ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
              (β • (V1 * Pm1))ᴴ
            = (-(star β * star α)) • (((-((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (V1 * Pp1 * W1 * (Pm1 * V1ᴴ))) +
                α1 • (V1 * Pp1 * W1 * Gt2 * (Pm1 * V1ᴴ))) := by
              simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPm1_h,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                smul_add, smul_smul]
              congr 1 <;> (congr 1; push_cast; ring)
          _ = (-(star β * star α)) • (α1 • (V1 * Pp1 * W1 * Gt2 * Pm1 * V1ᴴ)) := by
              rw [hKill, hKeep, smul_zero, zero_add]
      have hNeg1 : (((w (1, 0) - w (1, 1)) / 2 : ℝ) : ℂ) = -α1 := by simp [α1]
      rw [hNeg1] at hRaw
      change InStrictB2L Hc
        (((-star β) • (V1 * Pm1 * W1)) *
          ((((w (0, 0) + w (0, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + α0 • Gt2) *
          (α • (V1 * Pp1))ᴴ +
         ((star α) • (V1 * Pp1 * W1)) *
          ((((w (1, 0) + w (1, 1)) / 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) + (-α1) • Gt2) *
          (β • (V1 * Pm1))ᴴ) at hRaw
      rw [hT0, hT1, ← smul_add] at hRaw
      have hFac : -(star β * star α) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hβ_ne) (star_ne_zero.mpr hα_ne))
      have hScaled := inStrictB2L_smul (-(star β * star α))⁻¹ hRaw
      rwa [smul_smul, inv_mul_cancel₀ hFac, one_smul] at hScaled
    -- Split on `α0 ≠ 0` vs `α0 = 0 ∧ α1 ≠ 0`:
    by_cases hα0 : α0 ≠ 0
    · exact weightedSignedC4_cross_tilt_lock G.cs G.sn ct1' st1' ct2' st2'
        G.hcs G.hcs_ne G.hsn_ne hct1' hst1'_ne hct2' V1 W1 Fg.hV0_l Fg.hV0_r Fg.hW_l Fg.hW_r
        hV1'_sym hW1'_Pp hW1'_Pm α0 α1 hα0 hM1_L hM2_L hNoM'
    · push_neg at hα0
      have hα1 : α1 ≠ 0 := by
        have h0R : w (0, 0) - w (0, 1) = 0 := by
          have : ((w (0, 0) - w (0, 1)) / 2 : ℝ) = 0 := by exact_mod_cast (show (((w (0, 0) - w (0, 1)) / 2 : ℝ) : ℂ) = 0 from hα0)
          linarith
        have h1R : w (1, 0) - w (1, 1) ≠ 0 := hα_or.resolve_left (not_not.mpr h0R)
        intro h10
        have : -(((w (1, 0) - w (1, 1)) / 2 : ℝ) : ℂ) = 0 := h10
        have h1R' : (w (1, 0) - w (1, 1)) / 2 = 0 := by
          have hC : (((w (1, 0) - w (1, 1)) / 2 : ℝ) : ℂ) = 0 := neg_eq_zero.mp this
          exact_mod_cast hC
        exact h1R (by linarith)
      -- When `α0 = 0, α1 ≠ 0`: `M1' := W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1 ∈ L_Hc` anticommutes with `Gt1`,
      -- so `M1' = lam • Gt1p`, forcing `Pm1 * M1' * Pp1 = 0 ⇒ lam = 0 ⇒ Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 = 0 ⇒ sδ = 0`!
      rw [hα0, zero_smul, zero_add] at hM1_L
      have hM1'_L : InStrictB2L Hc (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) := by
        have hS := inStrictB2L_smul α1⁻¹ hM1_L
        rwa [smul_smul, inv_mul_cancel₀ hα1, one_smul] at hS
      let Gt1p := tiltedGtPerp G.cs G.sn ct1' st1'
      have hGt1_sq : Gt1 * Gt1 = 1 := tiltedGt_sq G.cs G.sn ct1' st1' G.hcs hct1'
      have hGt1p_sq : Gt1p * Gt1p = 1 := tiltedGtPerp_sq G.cs G.sn ct1' st1' G.hcs hct1'
      have hGt1Pp : Gt1 * Pp1 = Pp1 := by
        simp only [Pp1, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hGt1_sq]; rw [add_comm]
      have hPm1Gt1 : Pm1 * Gt1 = -Pm1 := by
        simp only [Pm1, tiltedP_one, Gt1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hGt1_sq]
        ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
      have hAnti : (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) * Gt1 +
          Gt1 * (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) = 0 := by
        have h1 : W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1 =
            Pp1 * (W1ᴴ * V1ᴴ * Gt2 * V1 * W1) * Pm1 := by
          calc W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1
              = (W1ᴴ * Pp1) * (V1ᴴ * Gt2 * V1) * (Pm1 * W1) := by simp only [Matrix.mul_assoc]
            _ = (Pp1 * W1ᴴ) * (V1ᴴ * Gt2 * V1) * (W1 * Pm1) := by rw [hW1h_Pp', ← hW1'_Pm]
            _ = Pp1 * (W1ᴴ * V1ᴴ * Gt2 * V1 * W1) * Pm1 := by simp only [Matrix.mul_assoc]
        rw [h1]
        simp only [Matrix.mul_assoc, hPm1Gt1, ← Matrix.mul_assoc Gt1 Pp1, hGt1Pp, Matrix.mul_neg]
        abel
      obtain ⟨lam, hLam⟩ := weightedSignedC4_tilted_anticommutant_in_L G.cs G.sn ct1' st1'
        G.hcs G.hcs_ne G.hsn_ne hct1' hst1'_ne _ hM1'_L hAnti
      have hLam0 : lam = 0 := by
        have hP := congrArg (fun X => Pm1 * X * Pp1) hLam
        dsimp only at hP
        have hL0 : Pm1 * (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) * Pp1 = 0 := by
          calc Pm1 * (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) * Pp1
              = Pm1 * (Pp1 * W1ᴴ) * (V1ᴴ * Gt2 * V1) * Pm1 * W1 * Pp1 := by
                rw [← hW1h_Pp']; simp only [Matrix.mul_assoc]
            _ = (Pm1 * Pp1) * W1ᴴ * (V1ᴴ * Gt2 * V1) * Pm1 * W1 * Pp1 := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPm1Pp1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hL0, Matrix.mul_smul, Matrix.smul_mul] at hP
        have hMul := congrArg (fun X => X * Gt1p) hP
        simp only [Matrix.zero_mul, Matrix.smul_mul] at hMul
        have hGt1p_swapM : Gt1p * Pm1 = Pp1 * Gt1p := by
          have hA' : Gt1p * Gt1 = -(Gt1 * Gt1p) := eq_neg_of_add_eq_zero_right (tiltedGt_anticomm_perp G.cs G.sn ct1' st1' G.hcs)
          calc Gt1p * Pm1 = ((1 / 2 : ℝ) : ℂ) • (Gt1p - Gt1p * Gt1) := by
                simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
            _ = ((1 / 2 : ℝ) : ℂ) • (Gt1p + Gt1 * Gt1p) := by rw [hA', sub_neg_eq_add]
            _ = Pp1 * Gt1p := by simp only [Pp1, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
        have hRight : Pm1 * Gt1p * Pp1 * Gt1p = Pm1 := by
          calc Pm1 * Gt1p * Pp1 * Gt1p = Pm1 * Gt1p * (Pp1 * Gt1p) := by simp only [Matrix.mul_assoc]
            _ = Pm1 * Gt1p * (Gt1p * Pm1) := by rw [← hGt1p_swapM]
            _ = Pm1 * (Gt1p * Gt1p) * Pm1 := by simp only [Matrix.mul_assoc]
            _ = Pm1 := by rw [hGt1p_sq, Matrix.mul_one, tiltedP_idem G.cs G.sn ct1' st1' G.hcs hct1' 1]
        have hRight' : Pm1 * (Gt1p * (Pp1 * Gt1p)) = Pm1 := by simpa only [Matrix.mul_assoc] using hRight
        simp only [Matrix.mul_assoc] at hMul
        rw [hRight'] at hMul
        by_contra hlam_ne
        have hPm0 : Pm1 = 0 := by
          have := congrArg (fun X => lam⁻¹ • X) hMul.symm
          simpa [smul_smul, inv_mul_cancel₀ hlam_ne] using this
        have hTr : Matrix.trace Pm1 = 0 := by rw [hPm0, Matrix.trace_zero]
        have hTr2 : Matrix.trace Pm1 = 2 := by
          have hGt_tr : Matrix.trace (tiltedGt G.cs G.sn ct1' st1') = 0 := by
            simp [tiltedGt, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four,
              weightedSignedC4Zbip, weightedSignedC4H]
          simp only [Pm1, tiltedP_one, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
            Fintype.card_fin, hGt_tr]; norm_num
        rw [hTr2] at hTr; norm_num at hTr
      rw [hLam0, zero_smul] at hLam
      have hPpPm0 : Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 = 0 := by
        calc Pp1 * (V1ᴴ * Gt2 * V1) * Pm1
            = (W1 * W1ᴴ) * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * (W1 * W1ᴴ) := by
              rw [Fg.hW_r, Matrix.one_mul, Matrix.mul_one]
          _ = W1 * (W1ᴴ * Pp1 * (V1ᴴ * Gt2 * V1) * Pm1 * W1) * W1ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hLam, Matrix.mul_zero, Matrix.zero_mul]
      by_contra hSinNe
      let cδ : ℝ := ct1' * ct2' + st1' * st2'
      let sδ : ℝ := ct1' * st2' - st1' * ct2'
      have hsδC : (sδ : ℂ) ≠ 0 := by exact_mod_cast hSinNe
      have hGt2_decomp : Gt2 = (cδ : ℂ) • Gt1 + (sδ : ℂ) • Gt1p := by
        have hct1C : (ct1' : ℂ) ^ 2 + (st1' : ℂ) ^ 2 = 1 := by exact_mod_cast hct1'
        ext i j
        simp only [Gt2, Gt1, Gt1p, tiltedGt, tiltedGtPerp, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, cδ, sδ]
        push_cast
        linear_combination -(ct2' : ℂ) * weightedSignedC4Zbip i j * hct1C -
          (st2' : ℂ) * weightedSignedC4H G.cs G.sn i j * hct1C
      have hV1h_Gt1 : V1ᴴ * Gt1 * V1 = Gt1 ∨ V1ᴴ * Gt1 * V1 = -Gt1 := by
        rcases hV1'_sym with hP | hM
        · left; calc V1ᴴ * Gt1 * V1 = V1ᴴ * (V1 * Gt1 * V1ᴴ) * V1 := by rw [hP]
            _ = (V1ᴴ * V1) * Gt1 * (V1ᴴ * V1) := by simp only [Matrix.mul_assoc]
            _ = Gt1 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
        · right; calc V1ᴴ * Gt1 * V1 = -(V1ᴴ * (V1 * Gt1 * V1ᴴ) * V1) := by rw [hM, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
            _ = -((V1ᴴ * V1) * Gt1 * (V1ᴴ * V1)) := by simp only [Matrix.mul_assoc]
            _ = -Gt1 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
      have hKill1 : Pp1 * (V1ᴴ * Gt1 * V1) * Pm1 = 0 := by
        rcases hV1h_Gt1 with hP | hM
        · rw [hP]; calc Pp1 * Gt1 * Pm1 = Pp1 * (Gt1 * Pm1) := by rw [Matrix.mul_assoc]
            _ = -(Pp1 * Pm1) := by
              have hGPm : Gt1 * Pm1 = -Pm1 := by
                simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt1_sq]
                ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
              rw [hGPm, Matrix.mul_neg]
            _ = 0 := by rw [hPp1Pm1, neg_zero]
        · rw [hM, Matrix.mul_neg, Matrix.neg_mul]
          have hGPm : Gt1 * Pm1 = -Pm1 := by
            simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt1_sq]
            ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
          rw [Matrix.mul_assoc, hGPm, Matrix.mul_neg, hPp1Pm1, neg_zero, neg_zero]
      have hPerp0 : Pp1 * (V1ᴴ * Gt1p * V1) * Pm1 = 0 := by
        rw [hGt2_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          hKill1, smul_zero, zero_add] at hPpPm0
        have hS := congrArg (fun M => (sδ : ℂ)⁻¹ • M) hPpPm0
        dsimp only at hS
        rw [smul_smul, inv_mul_cancel₀ hsδC, one_smul, smul_zero] at hS
        exact hS
      -- `X := V1ᴴ * Gt1p * V1` is Hermitian AND anticommutes with `Gt1`, so `Pp1 * X * Pm1 = 0 ⇒ X = 0`, contradicting `X^2 = 1`!
      let X := V1ᴴ * Gt1p * V1
      have hXh : Xᴴ = X := by
        have hGph : Gt1pᴴ = Gt1p := (tiltedGtPerp_herm G.cs G.sn ct1' st1').eq
        simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGph, Matrix.mul_assoc]
      have hPerp0X : Pp1 * X * Pm1 = 0 := hPerp0
      have hPmPp0 : Pm1 * X * Pp1 = 0 := by
        have hCT := congrArg Matrix.conjTranspose hPerp0X
        simp only [Matrix.conjTranspose_mul, hPp1_h, hPm1_h, hXh, Matrix.conjTranspose_zero] at hCT
        simpa only [Matrix.mul_assoc] using hCT
      have hX_anti : X * Gt1 + Gt1 * X = 0 := by
        have hA' := tiltedGt_anticomm_perp G.cs G.sn ct1' st1' G.hcs
        have hProd1 : V1ᴴ * Gt1p * V1 * (V1ᴴ * Gt1 * V1) = V1ᴴ * (Gt1p * Gt1) * V1 := by
          calc V1ᴴ * Gt1p * V1 * (V1ᴴ * Gt1 * V1)
              = V1ᴴ * Gt1p * (V1 * V1ᴴ) * Gt1 * V1 := by simp only [Matrix.mul_assoc]
            _ = V1ᴴ * (Gt1p * Gt1) * V1 := by rw [Fg.hV0_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have hProd2 : (V1ᴴ * Gt1 * V1) * (V1ᴴ * Gt1p * V1) = V1ᴴ * (Gt1 * Gt1p) * V1 := by
          calc (V1ᴴ * Gt1 * V1) * (V1ᴴ * Gt1p * V1)
              = V1ᴴ * Gt1 * (V1 * V1ᴴ) * Gt1p * V1 := by simp only [Matrix.mul_assoc]
            _ = V1ᴴ * (Gt1 * Gt1p) * V1 := by rw [Fg.hV0_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rcases hV1h_Gt1 with hP | hM
        · calc X * Gt1 + Gt1 * X = V1ᴴ * Gt1p * V1 * (V1ᴴ * Gt1 * V1) + (V1ᴴ * Gt1 * V1) * (V1ᴴ * Gt1p * V1) := by
                rw [hP]
            _ = V1ᴴ * (Gt1p * Gt1 + Gt1 * Gt1p) * V1 := by
                rw [hProd1, hProd2, Matrix.mul_add, Matrix.add_mul]
            _ = 0 := by rw [add_comm, hA', Matrix.mul_zero, Matrix.zero_mul]
        · have hNeg : Gt1 = -(V1ᴴ * Gt1 * V1) := by rw [hM, neg_neg]
          calc X * Gt1 + Gt1 * X = -(X * (V1ᴴ * Gt1 * V1) + (V1ᴴ * Gt1 * V1) * X) := by
                conv_lhs => rw [hNeg]
                rw [Matrix.mul_neg, Matrix.neg_mul, neg_add_rev, add_comm]
            _ = -(V1ᴴ * (Gt1p * Gt1 + Gt1 * Gt1p) * V1) := by
                dsimp only [X]; rw [hProd1, hProd2, Matrix.mul_add, Matrix.add_mul]
            _ = 0 := by rw [add_comm, hA', Matrix.mul_zero, Matrix.zero_mul, neg_zero]
      have hPpXPp : Pp1 * X * Pp1 = 0 := by
        have h1 : Pp1 * (X * Gt1 + Gt1 * X) * Pp1 = 0 := by rw [hX_anti, Matrix.mul_zero, Matrix.zero_mul]
        have hGt1Pp' : Gt1 * Pp1 = Pp1 := hGt1Pp
        have hPpGt1 : Pp1 * Gt1 = Pp1 := by
          simp only [Pp1, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hGt1_sq]; rw [add_comm]
        have h2 : Pp1 * (X * Gt1 + Gt1 * X) * Pp1 = (2 : ℂ) • (Pp1 * X * Pp1) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          have ha : Pp1 * (X * Gt1) * Pp1 = Pp1 * X * Pp1 := by
            calc Pp1 * (X * Gt1) * Pp1 = Pp1 * X * (Gt1 * Pp1) := by simp only [Matrix.mul_assoc]
              _ = Pp1 * X * Pp1 := by rw [hGt1Pp']
          have hb : Pp1 * (Gt1 * X) * Pp1 = Pp1 * X * Pp1 := by
            calc Pp1 * (Gt1 * X) * Pp1 = (Pp1 * Gt1) * X * Pp1 := by simp only [Matrix.mul_assoc]
              _ = Pp1 * X * Pp1 := by rw [hPpGt1]
          rw [ha, hb, two_smul]
        rw [h2] at h1
        have hS := congrArg (fun M => ((2 : ℂ)⁻¹) • M) h1
        dsimp only at hS
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hS
        exact hS
      have hPmXPm : Pm1 * X * Pm1 = 0 := by
        have h1 : Pm1 * (X * Gt1 + Gt1 * X) * Pm1 = 0 := by rw [hX_anti, Matrix.mul_zero, Matrix.zero_mul]
        have hGt1Pm : Gt1 * Pm1 = -Pm1 := by
          simp only [Pm1, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt1_sq]
          ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
        have h2 : Pm1 * (X * Gt1 + Gt1 * X) * Pm1 = (-2 : ℂ) • (Pm1 * X * Pm1) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          have ha : Pm1 * (X * Gt1) * Pm1 = -(Pm1 * X * Pm1) := by
            calc Pm1 * (X * Gt1) * Pm1 = Pm1 * X * (Gt1 * Pm1) := by simp only [Matrix.mul_assoc]
              _ = -(Pm1 * X * Pm1) := by rw [hGt1Pm, Matrix.mul_neg]
          have hb : Pm1 * (Gt1 * X) * Pm1 = -(Pm1 * X * Pm1) := by
            calc Pm1 * (Gt1 * X) * Pm1 = (Pm1 * Gt1) * X * Pm1 := by simp only [Matrix.mul_assoc]
              _ = -(Pm1 * X * Pm1) := by rw [hPm1Gt1, Matrix.neg_mul, Matrix.neg_mul]
          rw [ha, hb]; ext i j; simp; ring
        rw [h2] at h1
        have hS := congrArg (fun M => ((-2 : ℂ)⁻¹) • M) h1
        dsimp only at hS
        rw [smul_smul, inv_mul_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0), one_smul, smul_zero] at hS
        exact hS
      have hX0 : X = 0 := by
        have hSum : Pp1 + Pm1 = 1 := tiltedP_sum G.cs G.sn ct1' st1'
        calc X = (Pp1 + Pm1) * X * (Pp1 + Pm1) := by rw [hSum, Matrix.one_mul, Matrix.mul_one]
          _ = Pp1 * X * Pp1 + Pp1 * X * Pm1 + Pm1 * X * Pp1 + Pm1 * X * Pm1 := by
              simp only [Matrix.add_mul, Matrix.mul_add]; abel
          _ = 0 := by rw [hPpXPp, hPerp0, hPmPp0, hPmXPm, add_zero, add_zero, add_zero]
      have hX2 : X * X = 1 := by
        calc X * X = V1ᴴ * Gt1p * (V1 * V1ᴴ) * Gt1p * V1 := by simp only [X, Matrix.mul_assoc]
          _ = V1ᴴ * (Gt1p * Gt1p) * V1 := by rw [Fg.hV0_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hGt1p_sq, Matrix.mul_one, Fg.hV0_l]
      rw [hX0, Matrix.zero_mul] at hX2
      have h01 := congrFun (congrFun hX2 0) 0
      simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h01
      exact zero_ne_one h01
  -- Dispatch on the two monomial orientations of `Fg.u0p / Fg.u0m`:
  have hW1_Pp : Fg.W * tiltedP G.cs G.sn ct1 st1 0 = tiltedP G.cs G.sn ct1 st1 0 * Fg.W := by
    have hCT := congrArg Matrix.conjTranspose hW1h_Pp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (tiltedP_herm G.cs G.sn ct1 st1 0).eq] at hCT; exact hCT.symm
  have hW1_Pm : Fg.W * tiltedP G.cs G.sn ct1 st1 1 = tiltedP G.cs G.sn ct1 st1 1 * Fg.W := by
    have hCT := congrArg Matrix.conjTranspose hW1h_Pm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (tiltedP_herm G.cs G.sn ct1 st1 1).eq] at hCT; exact hCT.symm
  have hB00 := Fg.hBlk0 0; rw [hGt1] at hB00
  have hB10 := Fg.hBlk0 1; rw [hGt1] at hB10
  have hB01 := Fg.hBlk1 0; rw [hGt1] at hB01
  have hB11 := Fg.hBlk1 1; rw [hGt1] at hB11
  rcases hMonoNorm Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAlpha_g hu1p_m hu1m_m with
    ⟨hp1, hm0, hp0n, hm1n⟩ | ⟨hp0, hm1, hp1n, hm0n⟩
  · exact hMain ct1 st1 hct1 hst1_ne (Fg.u0p 0) (Fg.u0m 1) hp0n hm1n hV1_sym hW1_Pp hW1_Pm hNoScalM
      (by simpa [gC, hm0, tiltedP_zero] using hB00)
      (by simpa [gC, hp1, tiltedP_one] using hB10)
      (by simpa [gC, orthQubitVec, hp1, tiltedP_one] using hB01)
      (by simpa [gC, orthQubitVec, hm0, tiltedP_zero] using hB11)
  · have hP0 : tiltedP G.cs G.sn (-ct1) (-st1) 0 = tiltedP G.cs G.sn ct1 st1 1 := by
      ext i j; simp [tiltedP, tiltedGt]; ring
    have hP1 : tiltedP G.cs G.sn (-ct1) (-st1) 1 = tiltedP G.cs G.sn ct1 st1 0 := by
      ext i j; simp [tiltedP, tiltedGt]; ring
    have hGt_neg : tiltedGt G.cs G.sn (-ct1) (-st1) = -tiltedGt G.cs G.sn ct1 st1 := by
      ext i j; simp [tiltedGt]; ring
    have hV1'_sym : Fg.V0 * tiltedGt G.cs G.sn (-ct1) (-st1) * Fg.V0ᴴ = tiltedGt G.cs G.sn (-ct1) (-st1) ∨
        Fg.V0 * tiltedGt G.cs G.sn (-ct1) (-st1) * Fg.V0ᴴ = -tiltedGt G.cs G.sn (-ct1) (-st1) := by
      rw [hGt_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      rcases hV1_sym with hP | hM
      · exact Or.inl (by rw [hP])
      · exact Or.inr (by rw [hM, neg_neg])
    have hRes := hMain (-ct1) (-st1) (by linarith) (neg_ne_zero.mpr hst1_ne) (Fg.u0m 0) (Fg.u0p 1)
      hm0n hp1n hV1'_sym (by rw [hP0]; exact hW1_Pm) (by rw [hP1]; exact hW1_Pp)
      (by rw [hP1]; exact hNoScalP)
      (by rw [hP0]; simpa [gC, hp0, tiltedP_one] using hB00)
      (by rw [hP1]; simpa [gC, hm1, tiltedP_zero] using hB10)
      (by rw [hP1]; simpa [gC, orthQubitVec, hm1, tiltedP_zero] using hB01)
      (by rw [hP0]; simpa [gC, orthQubitVec, hp0, tiltedP_one] using hB11)
    linarith

end LiteralSiteBAndCrossTiltLock

/-!
================================================================================
SECTION 3 (R3 & R2): PRODUCT-LOCAL & CLASSICAL-MEDIATOR ARBITRARY-DEPTH PPT
CLOSURES + TWO EXPLICIT SHARP ZERO-`sorry` COUNTERMODELS
================================================================================
-/

section PassiveClosuresAndSharpCountermodels

/-- A local gate `g : CMatrix (Qubit × M) (Qubit × M)` is **product-local** if it
decouples the matter qubit from the mediator: `g = U ⊗ₖ V`. -/
def IsProductLocalA {M : Type*} (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ (U : CMatrix Qubit Qubit) (V : CMatrix M M), g = U ⊗ₖ V

/-- A local gate `g : CMatrix (Qubit × M) (Qubit × M)` is **mediator-diagonal**
(classical-mediator controlled) if `g (a', m') (a, m) = if m' = m then U m a' a else 0`. -/
def IsMediatorDiag {M : Type*} [DecidableEq M] (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ (U : M → CMatrix Qubit Qubit),
    ∀ (a' a : Qubit) (m' m : M), g (a', m') (a, m) = if m' = m then U m a' a else 0

/-- Finite sums of `IsPSDProductSum` matrices remain `IsPSDProductSum`. -/
theorem isPSDProductSum_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → CMatrix Path Path) (hf : ∀ i ∈ s, IsPSDProductSum (f i)) :
    IsPSDProductSum (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isPSDProductSum_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPSDProductSum_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any `Matrix.diagonal (fun p => (w p : ℂ))` with `w ≥ 0` is `IsPSDProductSum`. -/
theorem isPSDProductSum_diagonal_nonneg (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p) :
    IsPSDProductSum (Matrix.diagonal (fun p => (w p : ℂ))) := by
  have hEq : Matrix.diagonal (fun p => (w p : ℂ)) =
      ∑ p : Path, (w p : ℂ) •
        (Matrix.diagonal (fun a : Qubit => if a = p.1 then (1 : ℂ) else 0) ⊗ₖ
         Matrix.diagonal (fun b : Qubit => if b = p.2 then (1 : ℂ) else 0)) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (a1, b1)]
    · by_cases h : (a1, b1) = (a2, b2)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        by_cases ha : a1 = a2
        · subst ha
          have hb : b1 ≠ b2 := fun hb => h (by rw [hb])
          simp [hb]
        · simp [ha]
    · intro p _ hp
      by_cases h1 : a1 = p.1
      · have h2 : b1 ≠ p.2 := fun hb => hp (Prod.ext h1.symm hb.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hEq]
  refine isPSDProductSum_finset_sum Finset.univ _ fun p _ =>
    isPSDProductSum_smul (hw p) (isPSDProductSum_single ?_ ?_)
  · exact Matrix.posSemidef_diagonal_iff.mpr fun a => by
      by_cases ha : a = p.1 <;> simp [ha]
  · exact Matrix.posSemidef_diagonal_iff.mpr fun b => by
      by_cases hb : b = p.2 <;> simp [hb]

/-- Helper: tracing out `M` from a PSD matrix on `Qubit × M` yields a PSD `Qubit × Qubit` matrix. -/
theorem partialTraceRight_qubit_posSemidef {M : Type} [Fintype M] [DecidableEq M]
    (R : CMatrix (Qubit × M) (Qubit × M)) (hR : R.PosSemidef) :
    (Matrix.of fun (b1 b2 : Qubit) => ∑ m : M, R (b1, m) (b2, m)).PosSemidef := by
  have hSum : (Matrix.of fun (b1 b2 : Qubit) => ∑ m : M, R (b1, m) (b2, m)) =
      ∑ m : M, Matrix.of fun (b1 b2 : Qubit) => R (b1, m) (b2, m) := by
    ext b1 b2; simp [Matrix.sum_apply]
  rw [hSum]
  refine Matrix.posSemidef_sum Finset.univ fun m _ => ?_
  let emb : Qubit → Qubit × M := fun b => (b, m)
  have hSub : (Matrix.of fun (b1 b2 : Qubit) => R (b1, m) (b2, m)) = R.submatrix emb emb := by
    ext b1 b2; rfl
  rw [hSub]
  exact hR.submatrix emb

/-- Helper: split a sum over `Whole M = (Qubit × Qubit) × M` cleanly without splitting `M`. -/
private theorem sum_whole_split {M : Type} [Fintype M] (f : Whole M → ℂ) :
    ∑ w : Whole M, f w = ∑ x : Qubit, ∑ y : Qubit, ∑ z : M, f ((x, y), z) := by
  rw [Fintype.sum_prod_type]
  trans ∑ p : Path, ∑ z : M, f (p, z)
  · rfl
  · rw [Fintype.sum_prod_type]

/-- **Arbitrary-Depth One-Site Product-Local `A`-Gate Separability (`oneSite_productLocalA_sep`):**
If every `.siteA g` in `word` is product-local (`g = U ⊗ₖ V`), with **ZERO** restriction on `.siteB h`
(arbitrary nonlocal `B`–mediator interactions!), then for EVERY `IsPSDProductSum ω` and EVERY
`ρM.PosSemidef`, the output `partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)`
is `IsPSDProductSum` (separable)! -/
theorem oneSite_productLocalA_sep {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdA : ∀ g, LocalLetter.siteA g ∈ word → IsProductLocalA g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hFact : ∃ (UA : CMatrix Qubit Qubit)
      (WBM : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      ∀ a' b' m' a b m,
        localCircuit word ((a', b'), m') ((a, b), m) = UA a' a * WBM (b', m') (b, m) := by
    induction word with
    | nil =>
      refine ⟨1, 1, fun a' b' m' a b m => ?_⟩
      simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hm : m' = m <;>
        simp [ha, hb, hm]
    | cons l tl ih =>
      obtain ⟨UA, WBM, htl⟩ := ih (fun g hg => hProdA g (List.mem_cons_of_mem l hg))
      cases l with
      | siteA g =>
        obtain ⟨U, V, rfl⟩ := hProdA g List.mem_cons_self
        refine ⟨UA * U, WBM * ((1 : CMatrix Qubit Qubit) ⊗ₖ V), fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        calc ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B,
              UA a' x * WBM (b', m') (y, z) * (if y = b then U x a * V z m else 0)
            = ∑ x : Qubit, ∑ z : Qubit × B, UA a' x * WBM (b', m') (b, z) * (U x a * V z m) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro y _ hy; simp [hy]
              · intro hb; exact (hb (Finset.mem_univ _)).elim
          _ = (∑ x : Qubit, UA a' x * U x a) *
              (∑ y : Qubit, ∑ z : Qubit × B, WBM (b', m') (y, z) * ((if y = b then (1 : ℂ) else 0) * V z m)) := by
              have hInner : (∑ y : Qubit, ∑ z : Qubit × B,
                  WBM (b', m') (y, z) * ((if y = b then (1 : ℂ) else 0) * V z m)) =
                  ∑ z : Qubit × B, WBM (b', m') (b, z) * V z m := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.sum_eq_single b]
                · simp
                · intro y _ hy; simp [hy]
                · intro hb; exact (hb (Finset.mem_univ _)).elim
              rw [hInner, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
      | siteB h =>
        refine ⟨UA, WBM * h, fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
        calc ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B,
              UA a' x * WBM (b', m') (y, z) * (if x = a then h (y, z) (b, m) else 0)
            = ∑ y : Qubit, ∑ z : Qubit × B, UA a' a * WBM (b', m') (y, z) * h (y, z) (b, m) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro x _ hx; simp [hx]
              · intro ha; exact (ha (Finset.mem_univ _)).elim
          _ = UA a' a * ∑ y : Qubit, ∑ z : Qubit × B, WBM (b', m') (y, z) * h (y, z) (b, m) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => by ring
  obtain ⟨UA, WBM, hW⟩ := hFact
  obtain ⟨ι, hFin, A, Bm, hA_psd, hB_psd, rfl⟩ := hω
  let W := localCircuit word
  have hOut : partialTraceRight (W * ((∑ i : ι, A i ⊗ₖ Bm i) ⊗ₖ ρM) * Wᴴ) =
      ∑ i : ι, (UA * A i * UAᴴ) ⊗ₖ
        (Matrix.of fun (b1 b2 : Qubit) =>
          ∑ m : Qubit × B, (WBM * (Bm i ⊗ₖ ρM) * WBMᴴ) (b1, m) (b2, m)) := by
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hTerm : ∀ m' : Qubit × B,
        (∑ k : Whole (Qubit × B),
          (∑ j : Whole (Qubit × B),
            W ((a1', b1'), m') j * ((∑ i : ι, A i j.1.1 k.1.1 * Bm i j.1.2 k.1.2) * ρM j.2 k.2)) *
          star (W ((a2', b2'), m') k)) =
        ∑ i : ι,
          (∑ x : Qubit, (∑ u : Qubit, UA a1' u * A i u x) * star (UA a2' x)) *
          (∑ y : Qubit, ∑ z : Qubit × B,
            (∑ v : Qubit, ∑ w : Qubit × B, WBM (b1', m') (v, w) * (Bm i v y * ρM w z)) *
            star (WBM (b2', m') (y, z))) := by
      intro m'
      rw [sum_whole_split]
      conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_whole_split]
      dsimp only [W]
      simp_rw [hW]
      have hSwap :
          (∑ i : ι,
            (∑ x : Qubit, (∑ u : Qubit, UA a1' u * A i u x) * star (UA a2' x)) *
            (∑ y : Qubit, ∑ z : Qubit × B,
              (∑ v : Qubit, ∑ w : Qubit × B, WBM (b1', m') (v, w) * (Bm i v y * ρM w z)) *
              star (WBM (b2', m') (y, z)))) =
          ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B, ∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
            ∑ i : ι,
              UA a1' u * WBM (b1', m') (v, w) * (A i u x * Bm i v y * ρM w z) *
              (star (UA a2' x) * star (WBM (b2', m') (y, z))) := by
        calc ∑ i : ι,
              (∑ x : Qubit, (∑ u : Qubit, UA a1' u * A i u x) * star (UA a2' x)) *
              (∑ y : Qubit, ∑ z : Qubit × B,
                (∑ v : Qubit, ∑ w : Qubit × B, WBM (b1', m') (v, w) * (Bm i v y * ρM w z)) *
                star (WBM (b2', m') (y, z)))
            = ∑ i : ι, ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B,
                ∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
                  UA a1' u * WBM (b1', m') (v, w) * (A i u x * Bm i v y * ρM w z) *
                  (star (UA a2' x) * star (WBM (b2', m') (y, z))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B, ∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
                ∑ i : ι,
                  UA a1' u * WBM (b1', m') (v, w) * (A i u x * Bm i v y * ρM w z) *
                  (star (UA a2' x) * star (WBM (b2', m') (y, z))) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_comm]
      rw [hSwap]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [star_mul']
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    congr 1; rw [Fintype.sum_prod_type]
  rw [hOut]
  refine isPSDProductSum_finset_sum Finset.univ _ fun i _ => isPSDProductSum_single ?_ ?_
  · exact (hA_psd i).mul_mul_conjTranspose_same UA
  · exact partialTraceRight_qubit_posSemidef _ (((hB_psd i).kronecker hρM).mul_mul_conjTranspose_same WBM)

/-- PPT corollary of `oneSite_productLocalA_sep`. -/
theorem oneSite_productLocalA_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdA : ∀ g, LocalLetter.siteA g ∈ word → IsProductLocalA g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (oneSite_productLocalA_sep ω hω word hProdA ρM hρM)

/-- `not_gie` corollary of `oneSite_productLocalA_ppt`. -/
theorem oneSite_productLocalA_not_gie {B : Type} [Fintype B] [DecidableEq B]
    (m : ConcreteSemantics.Model)
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdA : ∀ g, LocalLetter.siteA g ∈ word → IsProductLocalA g)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact oneSite_productLocalA_ppt ω hω word hProdA ρM hρM

/-- **Symmetric Site-`B` Product-Local Arbitrary-Depth Separability (`oneSite_productLocalB_sep`):**
If every `.siteB h` in `word` is product-local (`IsProductLocalA h`), with **ZERO** restriction on
`.siteA g`, then the output is unconditionally `IsPSDProductSum` and PPT! -/
theorem oneSite_productLocalB_sep {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdB : ∀ h, LocalLetter.siteB h ∈ word → IsProductLocalA h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hFact : ∃ (UB : CMatrix Qubit Qubit)
      (WAM : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      ∀ a' b' m' a b m,
        localCircuit word ((a', b'), m') ((a, b), m) = UB b' b * WAM (a', m') (a, m) := by
    induction word with
    | nil =>
      refine ⟨1, 1, fun a' b' m' a b m => ?_⟩
      simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hm : m' = m <;>
        simp [ha, hb, hm]
    | cons l tl ih =>
      obtain ⟨UB, WAM, htl⟩ := ih (fun h hh => hProdB h (List.mem_cons_of_mem l hh))
      cases l with
      | siteA g =>
        refine ⟨UB, WAM * g, fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
        calc ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B,
              UB b' y * WAM (a', m') (x, z) * (if y = b then g (x, z) (a, m) else 0)
            = ∑ x : Qubit, ∑ z : Qubit × B, UB b' b * WAM (a', m') (x, z) * g (x, z) (a, m) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_eq_single b]
              · simp
              · intro y _ hy; simp [hy]
              · intro hb; exact (hb (Finset.mem_univ _)).elim
          _ = UB b' b * ∑ x : Qubit, ∑ z : Qubit × B, WAM (a', m') (x, z) * g (x, z) (a, m) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      | siteB h =>
        obtain ⟨U, V, rfl⟩ := hProdB h List.mem_cons_self
        refine ⟨UB * U, WAM * ((1 : CMatrix Qubit Qubit) ⊗ₖ V), fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        conv_rhs => rw [Fintype.sum_prod_type]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        calc ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B,
              UB b' y * WAM (a', m') (x, z) * (if x = a then U y b * V z m else 0)
            = ∑ y : Qubit, ∑ z : Qubit × B, UB b' y * WAM (a', m') (a, z) * (U y b * V z m) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro x _ hx; simp [hx]
              · intro ha; exact (ha (Finset.mem_univ _)).elim
          _ = (∑ y : Qubit, UB b' y * U y b) *
              (∑ x : Qubit, ∑ z : Qubit × B, WAM (a', m') (x, z) * ((if x = a then (1 : ℂ) else 0) * V z m)) := by
              have hInner : (∑ x : Qubit, ∑ z : Qubit × B,
                  WAM (a', m') (x, z) * ((if x = a then (1 : ℂ) else 0) * V z m)) =
                  ∑ z : Qubit × B, WAM (a', m') (a, z) * V z m := by
                rw [Finset.sum_eq_single a]
                · simp
                · intro x _ hx; simp [hx]
                · intro ha; exact (ha (Finset.mem_univ _)).elim
              rw [hInner, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
  obtain ⟨UB, WAM, hW⟩ := hFact
  obtain ⟨ι, hFin, A, Bm, hA_psd, hB_psd, rfl⟩ := hω
  let W := localCircuit word
  have hOut : partialTraceRight (W * ((∑ i : ι, A i ⊗ₖ Bm i) ⊗ₖ ρM) * Wᴴ) =
      ∑ i : ι,
        (Matrix.of fun (a1 a2 : Qubit) =>
          ∑ m : Qubit × B, (WAM * (A i ⊗ₖ ρM) * WAMᴴ) (a1, m) (a2, m)) ⊗ₖ
        (UB * Bm i * UBᴴ) := by
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hTerm : ∀ m' : Qubit × B,
        (∑ k : Whole (Qubit × B),
          (∑ j : Whole (Qubit × B),
            W ((a1', b1'), m') j * ((∑ i : ι, A i j.1.1 k.1.1 * Bm i j.1.2 k.1.2) * ρM j.2 k.2)) *
          star (W ((a2', b2'), m') k)) =
        ∑ i : ι,
          (∑ x : Qubit, ∑ z : Qubit × B,
            (∑ u : Qubit, ∑ w : Qubit × B, WAM (a1', m') (u, w) * (A i u x * ρM w z)) *
            star (WAM (a2', m') (x, z))) *
          (∑ y : Qubit, (∑ v : Qubit, UB b1' v * Bm i v y) * star (UB b2' y)) := by
      intro m'
      rw [sum_whole_split]
      conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_whole_split]
      dsimp only [W]
      simp_rw [hW]
      have hSwap :
          (∑ i : ι,
            (∑ x : Qubit, ∑ z : Qubit × B,
              (∑ u : Qubit, ∑ w : Qubit × B, WAM (a1', m') (u, w) * (A i u x * ρM w z)) *
              star (WAM (a2', m') (x, z))) *
            (∑ y : Qubit, (∑ v : Qubit, UB b1' v * Bm i v y) * star (UB b2' y))) =
          ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B, ∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
            ∑ i : ι,
              UB b1' v * WAM (a1', m') (u, w) * (A i u x * Bm i v y * ρM w z) *
              (star (UB b2' y) * star (WAM (a2', m') (x, z))) := by
        calc ∑ i : ι,
              (∑ x : Qubit, ∑ z : Qubit × B,
                (∑ u : Qubit, ∑ w : Qubit × B, WAM (a1', m') (u, w) * (A i u x * ρM w z)) *
                star (WAM (a2', m') (x, z))) *
              (∑ y : Qubit, (∑ v : Qubit, UB b1' v * Bm i v y) * star (UB b2' y))
            = ∑ i : ι, ∑ x : Qubit, ∑ z : Qubit × B, ∑ y : Qubit,
                ∑ u : Qubit, ∑ w : Qubit × B, ∑ v : Qubit,
                  UB b1' v * WAM (a1', m') (u, w) * (A i u x * Bm i v y * ρM w z) *
                  (star (UB b2' y) * star (WAM (a2', m') (x, z))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit × B, ∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
                ∑ i : ι,
                  UB b1' v * WAM (a1', m') (u, w) * (A i u x * Bm i v y * ρM w z) *
                  (star (UB b2' y) * star (WAM (a2', m') (x, z))) := by
              conv_lhs => arg 2; ext i; arg 2; ext x; rw [Finset.sum_comm]
              conv_lhs => arg 2; ext i; arg 2; ext x; arg 2; ext y; arg 2; ext z; arg 2; ext u; rw [Finset.sum_comm]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_comm]
      rw [hSwap]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [star_mul']
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    congr 1; rw [Fintype.sum_prod_type]
  rw [hOut]
  refine isPSDProductSum_finset_sum Finset.univ _ fun i _ => isPSDProductSum_single ?_ ?_
  · exact partialTraceRight_qubit_posSemidef _ (((hA_psd i).kronecker hρM).mul_mul_conjTranspose_same WAM)
  · exact (hB_psd i).mul_mul_conjTranspose_same UB

theorem oneSite_productLocalB_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hProdB : ∀ h, LocalLetter.siteB h ∈ word → IsProductLocalA h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (oneSite_productLocalB_sep ω hω word hProdB ρM hρM)

/-- **Classical-Mediator Controlled Arbitrary-Depth Separability & PPT (`classical_mediator_controlled_sep`):**
If every `.siteA g` AND every `.siteB h` in `word` is mediator-diagonal (`IsMediatorDiag`), then
for EVERY `IsPSDProductSum ω` and EVERY `ρM.PosSemidef`, the output is `IsPSDProductSum` (hence PPT)! -/
theorem classical_mediator_controlled_sep {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hDiagA : ∀ g, LocalLetter.siteA g ∈ word → IsMediatorDiag g)
    (hDiagB : ∀ h, LocalLetter.siteB h ∈ word → IsMediatorDiag h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hFact : ∃ (UA UB : (Qubit × B) → CMatrix Qubit Qubit),
      ∀ a' b' m' a b m,
        localCircuit word ((a', b'), m') ((a, b), m) =
          if m' = m then UA m a' a * UB m b' b else 0 := by
    induction word with
    | nil =>
      refine ⟨fun _ => 1, fun _ => 1, fun a' b' m' a b m => ?_⟩
      simp only [localCircuit, Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hm : m' = m <;>
        simp [ha, hb, hm]
    | cons l tl ih =>
      obtain ⟨UA, UB, htl⟩ := ih
        (fun g hg => hDiagA g (List.mem_cons_of_mem l hg))
        (fun h hh => hDiagB h (List.mem_cons_of_mem l hh))
      cases l with
      | siteA g =>
        obtain ⟨Ug, hUg⟩ := hDiagA g List.mem_cons_self
        refine ⟨fun m => UA m * Ug m, UB, fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, hUg]
        by_cases hm : m' = m
        · subst hm
          rw [if_pos rfl]
          have hSum : ∀ x : Qubit,
              (∑ y : Qubit, ∑ z : Qubit × B,
                (if m' = z then UA z a' x * UB z b' y else 0) *
                (if y = b then (if z = m' then Ug m' x a else 0) else 0)) =
              UA m' a' x * Ug m' x a * UB m' b' b := by
            intro x
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single m']
              · simp; ring
              · intro z _ hz; simp [hz]
              · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
            · intro y _ hy; simp [hy]
            · intro hb0; exact (hb0 (Finset.mem_univ _)).elim
          simp_rw [hSum, ← Finset.sum_mul]
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
            Finset.sum_eq_zero fun z _ => ?_
          by_cases h1 : m' = z
          · subst h1; simp [hm]
          · simp [h1]
      | siteB h =>
        obtain ⟨Uh, hUh⟩ := hDiagB h List.mem_cons_self
        refine ⟨UA, fun m => UB m * Uh m, fun a' b' m' a b m => ?_⟩
        simp only [localCircuit, LocalLetter.toMatrix, Matrix.mul_apply]
        rw [sum_whole_split]
        simp_rw [htl, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hUh]
        by_cases hm : m' = m
        · subst hm
          rw [if_pos rfl]
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            have hSum : ∀ y : Qubit,
                (∑ z : Qubit × B,
                  (if m' = z then UA z a' a * UB z b' y else 0) *
                  (if z = m' then Uh m' y b else 0)) =
                UA m' a' a * (UB m' b' y * Uh m' y b) := by
              intro y
              rw [Finset.sum_eq_single m']
              · simp; ring
              · intro z _ hz; simp [hz]
              · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
            simp_rw [hSum]
            rw [← Finset.mul_sum]
          · intro x _ hx; simp [hx]
          · intro ha0; exact (ha0 (Finset.mem_univ _)).elim
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
            Finset.sum_eq_zero fun z _ => ?_
          by_cases h1 : m' = z
          · subst h1; simp [hm]
          · simp [h1]
  obtain ⟨UA, UB, hW⟩ := hFact
  obtain ⟨ι, hFin, A, Bm, hA_psd, hB_psd, rfl⟩ := hω
  let W := localCircuit word
  have hOut : partialTraceRight (W * ((∑ i : ι, A i ⊗ₖ Bm i) ⊗ₖ ρM) * Wᴴ) =
      ∑ m : Qubit × B, ((ρM m m).re : ℂ) •
        (∑ i : ι, (UA m * A i * (UA m)ᴴ) ⊗ₖ (UB m * Bm i * (UB m)ᴴ)) := by
    have hDiagReal : ∀ m : Qubit × B, ((ρM m m).re : ℂ) = ρM m m := fun m => by
      have hh : star (ρM m m) = ρM m m := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hρM.isHermitian.eq m) m
      exact Complex.conj_eq_iff_re.mp hh
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hDiagReal m, sum_whole_split]
    conv_lhs => arg 2; ext x; arg 2; ext y; arg 2; ext z; rw [sum_whole_split]
    dsimp only [W]
    simp_rw [hW]
    have hKillZ : ∀ x y : Qubit,
        (∑ z : Qubit × B,
          (∑ u : Qubit, ∑ v : Qubit, ∑ w : Qubit × B,
            (if m = w then UA w a1' u * UB w b1' v else 0) * ((∑ i : ι, A i u x * Bm i v y) * ρM w z)) *
          star (if m = z then UA z a2' x * UB z b2' y else 0)) =
        ρM m m * ∑ i : ι,
          (∑ u : Qubit, UA m a1' u * A i u x) * star (UA m a2' x) *
          ((∑ v : Qubit, UB m b1' v * Bm i v y) * star (UB m b2' y)) := by
      intro x y
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, star_mul]
        have hKillW : ∀ u v : Qubit,
            (∑ w : Qubit × B,
              (if m = w then UA w a1' u * UB w b1' v else 0) * ((∑ i : ι, A i u x * Bm i v y) * ρM w m)) =
            UA m a1' u * UB m b1' v * ((∑ i : ι, A i u x * Bm i v y) * ρM m m) := by
          intro u v
          rw [Finset.sum_eq_single m]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
        simp_rw [hKillW]
        calc (∑ u : Qubit, ∑ v : Qubit,
                UA m a1' u * UB m b1' v * ((∑ i : ι, A i u x * Bm i v y) * ρM m m)) *
              (star (UB m b2' y) * star (UA m a2' x))
            = ∑ u : Qubit, ∑ v : Qubit, ∑ i : ι,
                ρM m m * (UA m a1' u * A i u x * star (UA m a2' x)) *
                (UB m b1' v * Bm i v y * star (UB m b2' y)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ρM m m * ∑ i : ι,
                (∑ u : Qubit, UA m a1' u * A i u x) * star (UA m a2' x) *
                ((∑ v : Qubit, UB m b1' v * Bm i v y) * star (UB m b2' y)) := by
              conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm0; exact (hm0 (Finset.mem_univ _)).elim
    simp_rw [hKillZ, ← Finset.mul_sum]
    congr 1
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [hOut]
  refine isPSDProductSum_finset_sum Finset.univ _ fun m _ => ?_
  have hNonneg : 0 ≤ (ρM m m).re := by
    have h0 := hρM.2 (Finsupp.single m (1 : ℂ))
    simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at h0
    exact (RCLike.nonneg_iff.mp h0).1
  exact isPSDProductSum_smul hNonneg <|
    isPSDProductSum_finset_sum Finset.univ _ fun i _ =>
      isPSDProductSum_single ((hA_psd i).mul_mul_conjTranspose_same (UA m))
        ((hB_psd i).mul_mul_conjTranspose_same (UB m))

theorem classical_mediator_controlled_ppt {B : Type} [Fintype B] [DecidableEq B]
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hDiagA : ∀ g, LocalLetter.siteA g ∈ word → IsMediatorDiag g)
    (hDiagB : ∀ h, LocalLetter.siteB h ∈ word → IsMediatorDiag h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (classical_mediator_controlled_sep ω hω word hDiagA hDiagB ρM hρM)

theorem classical_mediator_controlled_not_gie {B : Type} [Fintype B] [DecidableEq B]
    (m : ConcreteSemantics.Model)
    (ω : CMatrix Path Path) (hω : IsPSDProductSum ω)
    (word : List (LocalLetter B))
    (hDiagA : ∀ g, LocalLetter.siteA g ∈ word → IsMediatorDiag g)
    (hDiagB : ∀ h, LocalLetter.siteB h ∈ word → IsMediatorDiag h)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ω ⊗ₖ ρM) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact classical_mediator_controlled_ppt ω hω word hDiagA hDiagB ρM hρM

/-- **Sharp Countermodel 1 (R3 Witness — `countermodel_passive_not_preservesZ_hadA`):**
Exhibits an explicit rational unitary product-local gate `g = U_rot ⊗ₖ 1_M` on ANY nonempty
mediator `M` that is unitary, satisfies `IsPassiveColSlice g 0`, satisfies `IsProductLocalA g`,
yet VIOLATES `PreservesZOnA g`! Proves `IsPassiveColSlice g 0 → PreservesZOnA g` is FALSE in general
(hence R3's true closure is `oneSite_productLocalA_ppt` / `classical_mediator_controlled_ppt`!). -/
theorem countermodel_passive_not_preservesZ_hadA {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] :
    ∃ g : CMatrix (Qubit × M) (Qubit × M),
      gᴴ * g = 1 ∧ g * gᴴ = 1 ∧ IsPassiveColSlice g 0 ∧ IsProductLocalA g ∧ ¬ PreservesZOnA g := by
  let U : CMatrix Qubit Qubit := Matrix.of fun a' a =>
    match a', a with
    | 0, 0 => ((3 / 5 : ℝ) : ℂ)
    | 0, 1 => ((4 / 5 : ℝ) : ℂ)
    | 1, 0 => ((4 / 5 : ℝ) : ℂ)
    | 1, 1 => ((-3 / 5 : ℝ) : ℂ)
  let g : CMatrix (Qubit × M) (Qubit × M) := U ⊗ₖ (1 : CMatrix M M)
  have hUh : Uᴴ = U := by
    ext a' a; fin_cases a' <;> fin_cases a <;> simp [U, Matrix.conjTranspose_apply]
  have hU2 : U * U = 1 := by
    ext a' a; fin_cases a' <;> fin_cases a <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hgh : gᴴ = g := by
    ext ⟨a', m'⟩ ⟨a, m⟩
    have hU := congrFun (congrFun hUh a') a
    simp only [g, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul', eq_comm (a := m)] at hU ⊢
    by_cases hm : m' = m <;> simp [hm, hU]
  have hg2 : g * g = 1 := by
    ext ⟨a', m'⟩ ⟨a, m⟩
    simp only [g, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    have hInner : ∀ x : Qubit,
        (∑ y : M, U a' x * (if m' = y then (1 : ℂ) else 0) * (U x a * (if y = m then (1 : ℂ) else 0))) =
        if m' = m then U a' x * U x a else 0 := by
      intro x
      rw [Finset.sum_eq_single m']
      · by_cases hm : m' = m <;> simp [hm]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hInner]
    have hU_entry := congrFun (congrFun hU2 a') a
    simp only [Matrix.mul_apply, Matrix.one_apply] at hU_entry
    by_cases hm : m' = m
    · subst hm; simp [hU_entry]
    · simp [hm]
  refine ⟨g, by rw [hgh, hg2], by rw [hgh, hg2], ?_, ⟨U, 1, rfl⟩, ?_⟩
  · intro r s m1 m2 hm
    simp only [gBlk, g, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k = m1
    · subst h1; simp [hm]
    · simp [h1]
  · rintro ⟨π, hπ⟩
    let m0 : M := Classical.arbitrary M
    have hne : (1 : Qubit) ≠ π 0 ∨ (0 : Qubit) ≠ π 0 := by
      rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h1
      · left; rw [h0]; decide
      · right; rw [h1]; decide
    rcases hne with h1 | h0
    · have hz := hπ 1 0 m0 m0 h1
      simp [g, U, Matrix.kroneckerMap_apply] at hz
    · have hz := hπ 0 0 m0 m0 h0
      simp [g, U, Matrix.kroneckerMap_apply] at hz

private def betaHc : CMatrix (Fin 4) (Fin 4) := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
private def betaV0 : CMatrix (Fin 4) (Fin 4) := blockDiag2 1 matY2
private def betaW : CMatrix (Fin 4) (Fin 4) := blockDiag2 (-matY2) (-matY2)
private def betaM_V0 : CMatrix (Fin 4) (Fin 4) :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 0, -Complex.I],
    ![0, 0, Complex.I, 0]]
private def betaM_V0Hc : CMatrix (Fin 4) (Fin 4) :=
  ![![0, 0, (3 / 5 : ℂ), (4 / 5 : ℂ)],
    ![0, 0, (-4 / 5 : ℂ), (3 / 5 : ℂ)],
    ![(-4 / 5 : ℂ) * Complex.I, (-3 / 5 : ℂ) * Complex.I, 0, 0],
    ![(3 / 5 : ℂ) * Complex.I, (-4 / 5 : ℂ) * Complex.I, 0, 0]]
private def betaM_HcV0 : CMatrix (Fin 4) (Fin 4) :=
  ![![0, 0, (4 / 5 : ℂ) * Complex.I, (-3 / 5 : ℂ) * Complex.I],
    ![0, 0, (3 / 5 : ℂ) * Complex.I, (4 / 5 : ℂ) * Complex.I],
    ![(3 / 5 : ℂ), (-4 / 5 : ℂ), 0, 0],
    ![(4 / 5 : ℂ), (3 / 5 : ℂ), 0, 0]]
private def betaM_V0W : CMatrix (Fin 4) (Fin 4) :=
  ![![0, Complex.I, 0, 0],
    ![-Complex.I, 0, 0, 0],
    ![0, 0, -1, 0],
    ![0, 0, 0, -1]]

private theorem betaV0_eq : betaV0 = betaM_V0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [betaV0, betaM_V0, blockDiag2, matY2]

private theorem betaV0_mul_Hc : betaV0 * betaHc = betaM_V0Hc := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [betaV0, betaHc, betaM_V0Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply,
      Fin.sum_univ_four]; try ring)

private theorem betaHc_mul_V0 : betaHc * betaV0 = betaM_HcV0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [betaV0, betaHc, betaM_HcV0, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply,
      Fin.sum_univ_four]; try ring)

private theorem betaV0_mul_W : betaV0 * betaW = betaM_V0W := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [betaV0, betaW, betaM_V0W, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]

private theorem betaW_comm_Hc : betaW * betaHc = betaHc * betaW := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [betaW, betaHc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply,
      Fin.sum_univ_four]; try ring)

private theorem betaV0_Hc_W : betaV0 * betaHc * betaW = -(betaHc * betaV0) := by
  rw [betaV0_mul_Hc, betaHc_mul_V0]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [betaW, betaM_V0Hc, betaM_HcV0, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four];
     try (apply Complex.ext <;> simp <;> norm_num))

private theorem betaV0_Hc_V0 : betaV0 * betaHc * betaV0 = -(betaHc * betaW) := by
  rw [betaV0_mul_Hc]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [betaV0, betaW, betaHc, betaM_V0Hc, blockDiag2, matY2, weightedSignedC4H,
      Matrix.mul_apply, Fin.sum_univ_four];
     try ring)

private theorem beta_pop_part1 (k : Fin 4) :
    ketBra (fun m => star (betaM_V0 k m)) (fun m => star (betaM_V0 k m)) +
    ketBra (fun m => star (betaM_V0W k m)) (fun m => star (betaM_V0W k m)) =
    Matrix.diagonal (fun i : Fin 4 => if (k.val < 2) = (i.val < 2) then (1 : ℂ) else 0) := by
  ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [betaM_V0, betaM_V0W, ketBra, Matrix.vecMulVec_apply]

set_option maxHeartbeats 600000 in
private theorem beta_pop_part2 (k : Fin 4) :
    ketBra (fun m => star (betaM_V0Hc k m)) (fun m => star (betaM_V0Hc k m)) +
    ketBra (fun m => star (betaM_HcV0 k m)) (fun m => star (betaM_HcV0 k m)) =
    Matrix.diagonal (fun i : Fin 4 => if (k.val < 2) = (i.val < 2) then (0 : ℂ) else 1) := by
  ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (simp [betaM_V0Hc, betaM_HcV0, ketBra, Matrix.vecMulVec_apply, map_ofNat];
     try (apply Complex.ext <;> simp <;> norm_num))

set_option maxHeartbeats 600000 in
/-- **Sharp Countermodel 2 (R2 Single-Site Subgroup Witness — `countermodel_beta_single_site_group_exists`):**
On `Hc = weightedSignedC4H (3/5) (4/5)` with equal marginal `p0 = p1 = 1/2`, exhibits an explicit
Hermitian involution `g_beta` (`g_betaᴴ = g_beta, g_beta^2 = 1`, generating the entire order-2 cyclic
unitary subgroup `{1, g_beta}`) such that:
1. `g_beta` has an `ActiveSliceForm Hc g_beta` with `F.Gtilde = Hc` and **Possibility `(β)`**
   (`‖F.u0p 0‖^2 = ‖F.u0m 0‖^2 = 9/25`),
2. `F.V0 * F.Gtilde * F.V0ᴴ ∉ InStrictB2L Hc`,
3. ALL single-site `MAT(g_beta)` AND `MAT(g_betaᴴ)` Grams lie in `InStrictB2L Hc`, AND
4. ALL single-site equal-weight `p0 = p1 = 1/2` `POP(g_beta, k)` effects lie in `InStrictB2L Hc`!
Certifies that Possibility `(β)` is genuinely sharp at the single-site subgroup level (`p0 = p1 = 1/2`). -/
theorem countermodel_beta_single_site_group_exists :
    let Hc := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
    ∃ (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (F : ActiveSliceForm Hc g),
      gᴴ = g ∧ g * g = 1 ∧
      F.Gtilde = Hc ∧
      ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2 ∧
      ¬ InStrictB2L Hc (F.V0 * F.Gtilde * F.V0ᴴ) ∧
      (∀ r s : Qubit, InStrictB2L Hc ((gBlk g r 0)ᴴ * gBlk g s 0)) ∧
      (∀ r s : Qubit, InStrictB2L Hc ((gBlk g r 1)ᴴ * gBlk g s 1)) ∧
      (∀ r s : Qubit, InStrictB2L Hc (gBlk g 0 r * (gBlk g 0 s)ᴴ)) ∧
      (∀ r s : Qubit, InStrictB2L Hc (gBlk g 1 r * (gBlk g 1 s)ᴴ)) ∧
      (∀ k : Fin 4, InStrictB2L Hc
        (((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                               ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         ((1 / 2 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                               ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) := by
  intro Hc
  let V0 : CMatrix (Fin 4) (Fin 4) := betaV0
  let W : CMatrix (Fin 4) (Fin 4) := betaW
  let B00 : CMatrix (Fin 4) (Fin 4) := ((3 / 5 : ℝ) : ℂ) • V0
  let B10 : CMatrix (Fin 4) (Fin 4) := ((4 / 5 : ℝ) : ℂ) • (V0 * Hc)
  let B01 : CMatrix (Fin 4) (Fin 4) := ((-4 / 5 : ℝ) : ℂ) • (V0 * Hc * W)
  let B11 : CMatrix (Fin 4) (Fin 4) := ((3 / 5 : ℝ) : ℂ) • (V0 * W)
  let g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) := Matrix.of fun ⟨a', i⟩ ⟨a, j⟩ =>
    match a', a with
    | 0, 0 => B00 i j
    | 1, 0 => B10 i j
    | 0, 1 => B01 i j
    | 1, 1 => B11 i j
  have hY_2 : matY2 * matY2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matY2, Matrix.mul_apply, Fin.sum_univ_two]
  have hV0_h : V0ᴴ = V0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V0, betaV0, blockDiag2, matY2, Matrix.conjTranspose_apply]
  have hV0_2 : V0 * V0 = 1 := by
    simp only [V0, betaV0, blockDiag2_mul, Matrix.one_mul, hY_2]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]
  have hW_h : Wᴴ = W := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, betaW, blockDiag2, matY2, Matrix.conjTranspose_apply]
  have hW_2 : W * W = 1 := by
    simp only [W, betaW, blockDiag2_mul, neg_mul_neg, hY_2]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]
  have hVW_comm : V0 * W = W * V0 := by
    simp only [V0, W, betaV0, betaW, blockDiag2_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul]
  have hHc_h : Hcᴴ = Hc := (weightedSignedC4H_herm (3 / 5) (4 / 5)).eq
  have hHc_2 : Hc * Hc = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
  have hV0Hc_eq : V0 * Hc = betaM_V0Hc := betaV0_mul_Hc
  have hHcV0_eq : Hc * V0 = betaM_HcV0 := betaHc_mul_V0
  have hV0W_eq : V0 * W = betaM_V0W := betaV0_mul_W
  have hWHc_comm : W * Hc = Hc * W := betaW_comm_Hc
  have hV0HcW : V0 * Hc * W = -(Hc * V0) := betaV0_Hc_W
  have hV0HcV0 : V0 * Hc * V0 = -(Hc * W) := betaV0_Hc_V0
  have hBlk00 : gBlk g 0 0 = B00 := by ext i j; rfl
  have hBlk10 : gBlk g 1 0 = B10 := by ext i j; rfl
  have hBlk01 : gBlk g 0 1 = B01 := by ext i j; rfl
  have hBlk11 : gBlk g 1 1 = B11 := by ext i j; rfl
  have hB00_h : B00ᴴ = B00 := by simp [B00, Matrix.conjTranspose_smul, hV0_h]
  have hB11_h : B11ᴴ = B11 := by simp [B11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hW_h, hVW_comm]
  have hB10_h : B10ᴴ = B01 := by
    simp only [B10, B01, hV0HcW, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hHc_h,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
    ext i j; simp; ring
  have hB01_h : B01ᴴ = B10 := by rw [← hB10_h, Matrix.conjTranspose_conjTranspose]
  have hgh : gᴴ = g := by
    ext ⟨a', i⟩ ⟨a, j⟩
    fin_cases a' <;> fin_cases a
    · simpa [g, Matrix.conjTranspose_apply] using congrFun (congrFun hB00_h i) j
    · simpa [g, Matrix.conjTranspose_apply] using congrFun (congrFun hB10_h i) j
    · simpa [g, Matrix.conjTranspose_apply] using congrFun (congrFun hB01_h i) j
    · simpa [g, Matrix.conjTranspose_apply] using congrFun (congrFun hB11_h i) j
  have hg2 : g * g = 1 := by
    have hB01_eq : B01 = ((4 / 5 : ℝ) : ℂ) • (Hc * V0) := by
      rw [← hB10_h]
      simp only [B10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hHc_h,
        Complex.star_def, Complex.conj_ofReal]
    have h00 : B00 * B00 + B01 * B10 = 1 := by
      rw [hB01_eq]
      simp only [B00, B10, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV0_2]
      have hA : Hc * V0 * (V0 * Hc) = 1 := by
        calc Hc * V0 * (V0 * Hc) = Hc * (V0 * V0) * Hc := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV0_2, Matrix.mul_one, hHc_2]
      rw [hA]; ext i j; simp; ring
    have h01 : B00 * B01 + B01 * B11 = 0 := by
      rw [hB01_eq]
      simp only [B00, B11, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hA : V0 * (Hc * V0) = -(Hc * W) := by rw [← Matrix.mul_assoc, hV0HcV0]
      have hB : Hc * V0 * (V0 * W) = Hc * W := by
        calc Hc * V0 * (V0 * W) = Hc * (V0 * V0) * W := by simp only [Matrix.mul_assoc]
          _ = Hc * W := by rw [hV0_2, Matrix.mul_one]
      rw [hA, hB]; ext i j; simp; ring
    have h10 : B10 * B00 + B11 * B10 = 0 := by
      have hCT := congrArg Matrix.conjTranspose h01
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
        hB00_h, hB11_h, hB01_h] at hCT
      exact hCT
    have h11 : B10 * B01 + B11 * B11 = 1 := by
      rw [hB01_eq]
      simp only [B10, B11, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hA : V0 * Hc * (Hc * V0) = 1 := by
        calc V0 * Hc * (Hc * V0) = V0 * (Hc * Hc) * V0 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hHc_2, Matrix.mul_one, hV0_2]
      have hB : V0 * W * (V0 * W) = 1 := by
        calc V0 * W * (V0 * W) = V0 * (W * V0) * W := by simp only [Matrix.mul_assoc]
          _ = (V0 * V0) * (W * W) := by rw [← hVW_comm]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV0_2, hW_2, Matrix.one_mul]
      rw [hA, hB]; ext i j; simp; ring
    ext ⟨a', i⟩ ⟨a, j⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]
    fin_cases a' <;> fin_cases a
    · simpa [g, Matrix.mul_apply, Matrix.add_apply] using congrFun (congrFun h00 i) j
    · simpa [g, Matrix.mul_apply, Matrix.add_apply] using congrFun (congrFun h01 i) j
    · simpa [g, Matrix.mul_apply, Matrix.add_apply] using congrFun (congrFun h10 i) j
    · simpa [g, Matrix.mul_apply, Matrix.add_apply] using congrFun (congrFun h11 i) j
  let u0p : Qubit → ℂ := ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]
  let u0m : Qubit → ℂ := ![((3 / 5 : ℝ) : ℂ), ((-4 / 5 : ℝ) : ℂ)]
  let F : ActiveSliceForm Hc g := {
    s0 := fun _ => 0
    γ0 := 1
    ρ0 := 1
    hρ0_pos := by norm_num
    hγ0_ne := by norm_num
    hAnti := by simp
    Gtilde := Hc
    hGtilde_def := by simp
    hGtilde_herm := weightedSignedC4H_herm (3 / 5) (4 / 5)
    hGtilde_sq := hHc_2
    V0 := V0
    hV0_l := by rw [hV0_h, hV0_2]
    hV0_r := by rw [hV0_h, hV0_2]
    W := W
    hW_l := by rw [hW_h, hW_2]
    hW_r := by rw [hW_h, hW_2]
    u0p := u0p
    u0m := u0m
    hu0p := by
      simp only [vecIP, u0p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal]
      push_cast; norm_num
    hu0m := by
      simp only [vecIP, u0m, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal]
      push_cast; norm_num
    hip_lt := by
      have h1 : vecIP u0p u0m = ((-7 / 25 : ℝ) : ℂ) := by
        simp only [vecIP, u0p, u0m, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.conj_ofReal]
        push_cast; norm_num
      rw [h1, Complex.norm_real]; norm_num
    hBlk0 := fun r => by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [hBlk00]; ext i j
        simp only [B00, u0p, u0m, Matrix.cons_val_zero, Matrix.mul_smul,
          Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      · rw [hBlk10]; ext i j
        simp only [B10, u0p, u0m, Matrix.cons_val_one, Matrix.mul_smul,
          Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
    hBlk1 := fun r => by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [hBlk01]; ext i j
        simp only [B01, orthQubitVec, u0p, u0m, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      · rw [hBlk11]; ext i j
        simp only [B11, orthQubitVec, u0p, u0m, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
    hQ1_in_L := by
      refine ⟨fun _ => 0, 1, ?_⟩
      rw [hW_h, hWHc_comm, Matrix.mul_assoc, hW_2, Matrix.mul_one, Matrix.diagonal_zero, zero_add, one_smul]
  }
  have hMat0 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk g r 0)ᴴ * gBlk g s 0) := by
    intro r s
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [hBlk00]
      refine ⟨fun _ => ((9 / 25 : ℝ) : ℂ), 0, ?_⟩
      simp only [B00, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hV0_h, hV0_2, zero_smul, add_zero]
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j <;> simp [h]; norm_num
    · rw [hBlk00, hBlk10]
      refine ⟨fun _ => 0, ((12 / 25 : ℝ) : ℂ), ?_⟩
      simp only [B00, B10, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hV0_h, ← Matrix.mul_assoc V0 V0, hV0_2, Matrix.one_mul, Matrix.diagonal_zero, zero_add]
      ext i j; simp; norm_num
    · rw [hBlk10, hBlk00]
      refine ⟨fun _ => 0, ((12 / 25 : ℝ) : ℂ), ?_⟩
      simp only [B00, B10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hHc_h, Matrix.mul_assoc, hV0_2, Matrix.mul_one,
        Matrix.diagonal_zero, zero_add]
      ext i j; simp; norm_num
    · rw [hBlk10]
      refine ⟨fun _ => ((16 / 25 : ℝ) : ℂ), 0, ?_⟩
      simp only [B10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hHc_h, zero_smul, add_zero]
      have h1 : Hc * V0 * (V0 * Hc) = 1 := by
        calc Hc * V0 * (V0 * Hc) = Hc * (V0 * V0) * Hc := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV0_2, Matrix.mul_one, hHc_2]
      rw [h1]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j <;> simp [h]; norm_num
  have hMat1 : ∀ r s : Qubit, InStrictB2L Hc ((gBlk g r 1)ᴴ * gBlk g s 1) := by
    intro r s
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · rw [hBlk01]
      refine ⟨fun _ => ((16 / 25 : ℝ) : ℂ), 0, ?_⟩
      have h1 : B01 = ((4 / 5 : ℝ) : ℂ) • (Hc * V0) := by
        rw [← hB10_h]
        simp only [B10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hHc_h,
          Complex.star_def, Complex.conj_ofReal]
      rw [h1]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hHc_h, zero_smul, add_zero]
      have h2 : V0 * Hc * (Hc * V0) = 1 := by
        calc V0 * Hc * (Hc * V0) = V0 * (Hc * Hc) * V0 := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hHc_2, Matrix.mul_one, hV0_2]
      rw [h2]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j <;> simp [h]; norm_num
    · rw [hBlk01, hBlk11]
      refine ⟨fun _ => 0, ((-12 / 25 : ℝ) : ℂ), ?_⟩
      simp only [B01, B11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hHc_h, hW_h, Matrix.diagonal_zero, zero_add]
      have h2 : W * (Hc * V0) * (V0 * W) = Hc := by
        calc W * (Hc * V0) * (V0 * W) = W * Hc * (V0 * V0) * W := by simp only [Matrix.mul_assoc]
          _ = Hc * (W * W) := by rw [hV0_2, Matrix.mul_one, hWHc_comm, Matrix.mul_assoc]
          _ = Hc := by rw [hW_2, Matrix.mul_one]
      rw [h2]; ext i j; simp; norm_num
    · rw [hBlk11, hBlk01]
      refine ⟨fun _ => 0, ((-12 / 25 : ℝ) : ℂ), ?_⟩
      simp only [B01, B11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hW_h, Matrix.diagonal_zero, zero_add]
      have h2 : W * V0 * (V0 * Hc * W) = Hc := by
        calc W * V0 * (V0 * Hc * W) = W * (V0 * V0) * Hc * W := by simp only [Matrix.mul_assoc]
          _ = Hc * (W * W) := by rw [hV0_2, Matrix.mul_one, hWHc_comm, Matrix.mul_assoc]
          _ = Hc := by rw [hW_2, Matrix.mul_one]
      rw [h2]; ext i j; simp; norm_num
    · rw [hBlk11]
      refine ⟨fun _ => ((9 / 25 : ℝ) : ℂ), 0, ?_⟩
      simp only [B11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hV0_h, hW_h, zero_smul, add_zero]
      have h2 : W * V0 * (V0 * W) = 1 := by
        calc W * V0 * (V0 * W) = W * (V0 * V0) * W := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hV0_2, Matrix.mul_one, hW_2]
      rw [h2]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j <;> simp [h]; norm_num
  have hAdjBlock : ∀ r s : Qubit, gBlk g r s = (gBlk g s r)ᴴ := by
    intro r s; ext i j
    have h := congrFun (congrFun hgh (r, i)) (s, j)
    simpa [gBlk, Matrix.conjTranspose_apply] using h.symm
  refine ⟨g, F, hgh, hg2, rfl, by simp [F, u0p, u0m], ?_, hMat0, hMat1, ?_, ?_, ?_⟩
  · rintro ⟨d, c, hEq⟩
    have hProd : F.V0 * F.Gtilde * F.V0ᴴ = -(Hc * W) := by
      show V0 * Hc * V0ᴴ = -(Hc * W)
      rw [hV0_h, hV0HcV0]
    rw [hProd] at hEq
    have h02 := congrFun (congrFun hEq 0) 2
    have h03 := congrFun (congrFun hEq 0) 3
    have hHcW02 : (Hc * W) 0 2 = (-4 / 5 : ℂ) * Complex.I := by
      simp [Hc, W, betaW, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have hHcW03 : (Hc * W) 0 3 = (3 / 5 : ℂ) * Complex.I := by
      simp [Hc, W, betaW, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte,
      zero_add, hHcW02, hHcW03] at h02 h03
    have hHc02 : Hc 0 2 = (3 / 5 : ℂ) := by simp [Hc, weightedSignedC4H]
    have hHc03 : Hc 0 3 = (4 / 5 : ℂ) := by simp [Hc, weightedSignedC4H]
    rw [hHc02] at h02
    rw [hHc03] at h03
    have hBad : Complex.I = 0 := by
      linear_combination (4 / 5 : ℂ) * h02 - (3 / 5 : ℂ) * h03
    exact Complex.I_ne_zero hBad
  · intro r s
    have hEq : gBlk g 0 r * (gBlk g 0 s)ᴴ = (gBlk g r 0)ᴴ * gBlk g s 0 := by
      rw [hAdjBlock 0 r, hAdjBlock 0 s, Matrix.conjTranspose_conjTranspose]
    rw [hEq]; exact hMat0 r s
  · intro r s
    have hEq : gBlk g 1 r * (gBlk g 1 s)ᴴ = (gBlk g r 1)ᴴ * gBlk g s 1 := by
      rw [hAdjBlock 1 r, hAdjBlock 1 s, Matrix.conjTranspose_conjTranspose]
    rw [hEq]; exact hMat1 r s
  · intro k
    have hB00_expl : B00 = ((3 / 5 : ℝ) : ℂ) • betaM_V0 := by dsimp only [B00, V0]; rw [betaV0_eq]
    have hB01_expl : B01 = ((4 / 5 : ℝ) : ℂ) • betaM_HcV0 := by
      rw [← hHcV0_eq, ← hB10_h]
      simp only [B10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hHc_h,
        Complex.star_def, Complex.conj_ofReal]
    have hB10_expl : B10 = ((4 / 5 : ℝ) : ℂ) • betaM_V0Hc := by dsimp only [B10]; rw [hV0Hc_eq]
    have hB11_expl : B11 = ((3 / 5 : ℝ) : ℂ) • betaM_V0W := by dsimp only [B11]; rw [hV0W_eq]
    have hPart1 := beta_pop_part1 k
    have hPart2 := beta_pop_part2 k
    refine ⟨fun i => if (k.val < 2) = (i.val < 2) then ((9 / 50 : ℝ) : ℂ) else ((16 / 50 : ℝ) : ℂ), 0, ?_⟩
    rw [hBlk00, hBlk10, hBlk01, hBlk11, hB00_expl, hB10_expl, hB01_expl, hB11_expl, zero_smul, add_zero]
    ext i j
    have hp1 := congrFun (congrFun hPart1 i) j
    have hp2 := congrFun (congrFun hPart2 i) j
    simp only [ketBra, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal] at hp1 hp2 ⊢
    by_cases hij : i = j
    · subst hij
      by_cases hlt : (k.val < 2) = (i.val < 2)
      · simp only [hlt, ↓reduceIte] at hp1 hp2 ⊢
        push_cast; linear_combination (9 / 50 : ℂ) * hp1 + (16 / 50 : ℂ) * hp2
      · simp only [hlt, ↓reduceIte] at hp1 hp2 ⊢
        push_cast; linear_combination (9 / 50 : ℂ) * hp1 + (16 / 50 : ℂ) * hp2
    · simp only [hij, ↓reduceIte] at hp1 hp2 ⊢
      push_cast; linear_combination (9 / 50 : ℂ) * hp1 + (16 / 50 : ℂ) * hp2

end PassiveClosuresAndSharpCountermodels

/-!
================================================================================
SECTION 4 (CODEX `00:17Z` FINDING-2 DOMAIN-GAP CLOSURE):
1. BIPARTITE AUTOMATIC `H^2 = ρ • 1` THEOREM (NO `H^2 = 1` ASSUMPTION NEEDED!)
2. ARBITRARY-MEDIATOR, ARBITRARY-SPECTATOR DIAGONALLY SHIFTED NON-BIPARTITE
   INVOLUTION LAWS (LAWS 1–4: `G0 = diag(d0) + γ0 • H`, `d0` ARBITRARY, `H^2 ≠ 1`!)
3. EXPLICIT RATIONAL CODEX COUNTEREXAMPLE WITNESS (`u = (1,1,1,1)/2`, `v = (1,2,3,-6)/√50`)
4. ARBITRARY-DEPTH PPT & `not_gie` CLOSURE ON SHIFTED NON-BIPARTITE `G0` + SPECTATORS!
================================================================================
-/

section CodexFinding2DomainGapClosure

/-- **Bipartite Connected Involution Forces `H^2 = ρ • 1` (`bipartite_connected_involution_forces_H_sq_scalar`):**
On ANY finite connected bipartite graph `H : CMatrix M M` (Hermitian, zero-diagonal, `Nontrivial M`),
the mere existence of ANY non-diagonal Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`)
in `InStrictB2L H` AUTOMATICALLY forces **`H * H = (ρ : ℂ) • 1`** with **`0 < ρ`**!
(Hence `H^2 = ρ • 1` is a **THEOREM**, NOT an assumption, on every connected bipartite component!) -/
theorem bipartite_connected_involution_forces_H_sq_scalar
    {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]
    (H : CMatrix M M) (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (χ : M → Bool) (hBip : ∀ i j, H i j ≠ 0 → χ i ≠ χ j)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ H * H = (ρ : ℂ) • 1 := by
  have hSym : ∀ i j, H j i = star (H i j) := fun i j => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq j) i).symm
  have hHH_odd : ∀ i j, χ i ≠ χ j → (H * H) i j = 0 := by
    intro i j hij
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : H i k = 0
    · rw [h1, zero_mul]
    · by_cases h2 : H k j = 0
      · rw [h2, mul_zero]
      · exfalso
        have c1 := hBip i k h1
        have c2 := hBip k j h2
        revert hij c1 c2
        cases χ i <;> cases χ k <;> cases χ j <;> decide
  have hSq_entry : ∀ i j,
      d0 i * d0 j * (if i = j then (1 : ℂ) else 0) +
      γ0 * (d0 i + d0 j) * H i j + γ0 ^ 2 * (H * H) i j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hG0_sq i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul] at h
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hDiag, mul_zero, add_zero, zero_add] at h ⊢
      linear_combination h
    · simp only [hij, ↓reduceIte, zero_add, mul_zero] at h ⊢
      linear_combination h
  have hAlt : ∀ i j, H i j ≠ 0 → d0 i + d0 j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (h ▸ hDiag i)
    have h1 := hSq_entry i j
    rw [if_neg hne, hHH_odd i j (hBip i j hij)] at h1
    simp only [mul_zero, add_zero, zero_add] at h1
    have h2 : γ0 * (d0 i + d0 j) = 0 := (mul_eq_zero.mp h1).resolve_right hij
    exact (mul_eq_zero.mp h2).resolve_left hγ0
  obtain ⟨m0, m1, h01⟩ := exists_pair_ne M
  have hd_sq_eq : ∀ i, (d0 i) ^ 2 = (d0 m0) ^ 2 := by
    intro i
    have hReach := hConn m0 i
    induction hReach with
    | refl => rfl
    | @tail y z _ hyz ih =>
      have hSum := hAlt y z hyz.2
      have hz : d0 z = -d0 y := eq_neg_of_add_eq_zero_right hSum
      rw [hz, neg_sq, ih]
  have hHH_off : ∀ i j, i ≠ j → (H * H) i j = 0 := by
    intro i j hij
    by_cases hc : χ i = χ j
    · have hHij : H i j = 0 := by
        by_contra hne; exact hBip i j hne hc
      have h1 := hSq_entry i j
      rw [if_neg hij, hHij] at h1
      simp only [mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hγ0)
    · exact hHH_odd i j hc
  have hHH_diag_eq : ∀ i, (H * H) i i = (H * H) m0 m0 := by
    intro i
    have h1 := hSq_entry i i
    have h2 := hSq_entry m0 m0
    simp only [↓reduceIte, mul_one, hDiag, mul_zero, add_zero] at h1 h2
    have h3 : γ0 ^ 2 * ((H * H) i i - (H * H) m0 m0) = 0 := by
      have hd := hd_sq_eq i
      linear_combination h1 - h2 - hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hγ0))
  let ρ : ℝ := ∑ k : M, ‖H m0 k‖ ^ 2
  have hHH_m0 : (H * H) m0 m0 = (ρ : ℂ) := by
    simp only [ρ, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSym m0 k, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hρ_pos : 0 < ρ := by
    have hReach := hConn m0 m1
    have hEx : ∃ k : M, H m0 k ≠ 0 := by
      cases hReach using Relation.ReflTransGen.head_induction_on with
      | refl => exact (h01 rfl).elim
      | head hStep _ => exact ⟨_, hStep.2⟩
    obtain ⟨k0, hk0⟩ := hEx
    have h1 : 0 < ‖H m0 k0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk0)
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun k => ‖H m0 k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k0))
  refine ⟨ρ, hρ_pos, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, mul_one, hHH_diag_eq i, hHH_m0]
  · rw [if_neg hij, mul_zero]; exact hHH_off i j hij

/-- **Helper (Triangle Alternating Vanishing — `nonbipartite_alt_zero_of_triangle`):**
On ANY finite graph `H : CMatrix M M`, if `inJ : M → Prop` is connected via `graphReach H` and
contains a triangle `a - b - c - a`, then ANY function `f : M → ℂ` satisfying `f i + f j = 0` on
every edge `H i j ≠ 0` vanishes identically on `inJ`! -/
theorem nonbipartite_alt_zero_of_triangle {M : Type*} [DecidableEq M]
    (H : CMatrix M M) (inJ : M → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (a b c : M) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (f : M → ℂ) (hAlt : ∀ i j, H i j ≠ 0 → f i + f j = 0) :
    ∀ x, inJ x → f x = 0 := by
  have h1 := hAlt a b hab
  have h2 := hAlt b c hbc
  have h3 := hAlt c a hca
  have hfa : f a = 0 := by
    have h2a : (2 : ℂ) * f a = 0 := by linear_combination h1 - h2 + h3
    exact (mul_eq_zero.mp h2a).resolve_left (by norm_num)
  intro x hx
  have hReach := hConnJ a x haJ hx
  clear hx
  induction hReach with
  | refl => exact hfa
  | @tail y z _ hyz ih =>
    have hSum := hAlt y z hyz.2
    rw [ih, zero_add] at hSum
    exact hSum

/-- **Law 2 (`nonbipartite_comp_anticommutant_in_L_zero` — Arbitrary `M`, Arbitrary Spectators `M \ J`,
Arbitrary Diagonal Shift `d0`, ZERO `H^2 = 1`!):**
Let `H : CMatrix M M` be zero-diagonal, supported on a connected non-bipartite component `inJ`
containing a triangle `a - b - c - a` (with arbitrary zero-edge spectators `¬ inJ m`).
Let `G0 = diag(d0) + γ0 • H` be ANY involution (`G0 * G0 = 1`) with `γ0 ≠ 0` (arbitrary `d0`,
no `H^2 = 1`!). Then `Anti(G0) ∩ InStrictB2L H = {0}` on **ALL OF `M`**! -/
theorem nonbipartite_comp_anticommutant_in_L_zero
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (inJ : M → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j)
    (a b c : M) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (X : CMatrix M M) (hX_L : InStrictB2L H X)
    (hAnti : (Matrix.diagonal d0 + γ0 • H) * X + X * (Matrix.diagonal d0 + γ0 • H) = 0) :
    X = 0 := by
  rcases hX_L with ⟨ax, β, rfl⟩
  let D0 := Matrix.diagonal d0
  let A := Matrix.diagonal ax
  have hHH_id : (γ0 ^ 2) • (H * H) = 1 - D0 * D0 - γ0 • (D0 * H + H * D0) := by
    ext i j
    have h1 := congrFun (congrFun hG0_sq i) j
    simp only [D0, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination h1
  have hElim : (2 : ℂ) • (γ0 • (D0 * A) + β • (1 - D0 * D0)) +
      (γ0 • A - β • D0) * (γ0 • H) + (γ0 • H) * (γ0 • A - β • D0) = 0 := by
    have h1 : γ0 • ((D0 + γ0 • H) * (A + β • H) + (A + β • H) * (D0 + γ0 • H)) = 0 := by
      rw [hAnti, smul_zero]
    have hD0A : A * D0 = D0 * A := by
      ext i j; by_cases h : i = j <;> simp [A, D0, Matrix.mul_diagonal, h, mul_comm]
    have h2 : γ0 • ((D0 + γ0 • H) * (A + β • H) + (A + β • H) * (D0 + γ0 • H)) =
        (2 : ℂ) • (γ0 • (D0 * A)) + (γ0 * β) • (D0 * H + H * D0) +
        (γ0 ^ 2) • (A * H + H * A) + ((2 : ℂ) * β) • ((γ0 ^ 2) • (H * H)) := by
      ext i j
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hDA := congrFun (congrFun hD0A i) j
      linear_combination γ0 * hDA
    rw [h2, hHH_id] at h1
    ext i j
    have h1ij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul] at h1ij ⊢
    linear_combination h1ij
  let f : M → ℂ := fun i => γ0 * ax i - β * d0 i
  have hAlt : ∀ i j, H i j ≠ 0 → f i + f j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (h ▸ hDiag i)
    have hE := congrFun (congrFun hElim i) j
    simp only [D0, A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      hne, ↓reduceIte, mul_zero, sub_zero, add_zero, zero_add, smul_eq_mul] at hE
    have hFactor : (f i + f j) * (γ0 * H i j) = 0 := by
      simp only [f]; linear_combination hE
    exact (mul_eq_zero.mp hFactor).resolve_right (mul_ne_zero hγ0 hij)
  have hf_zero : ∀ x, inJ x → f x = 0 :=
    nonbipartite_alt_zero_of_triangle H inJ hConnJ a b c haJ hab hbc hca f hAlt
  have hβ0 : β = 0 := by
    have hEa := congrFun (congrFun hElim a) a
    simp only [D0, A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      ↓reduceIte, hDiag a, mul_zero, sub_zero, add_zero, smul_eq_mul] at hEa
    have hfa := hf_zero a haJ
    simp only [f] at hfa
    have h2β : (2 : ℂ) * β = 0 := by linear_combination hEa - 2 * d0 a * hfa
    exact (mul_eq_zero.mp h2β).resolve_left (by norm_num)
  have hax0 : ∀ i, ax i = 0 := by
    intro i
    by_cases hi : inJ i
    · have hfi := hf_zero i hi
      simp only [f, hβ0, zero_mul, sub_zero] at hfi
      exact (mul_eq_zero.mp hfi).resolve_left hγ0
    · have hRow0 : ∀ k, H i k = 0 := fun k => by
        by_contra hne; exact hi (hSupp i k hne).1
      have hd_sq : d0 i * d0 i = 1 := by
        have h1 := congrFun (congrFun hG0_sq i) i
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.diagonal_mul_diagonal, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte, hRow0 i,
          mul_zero, smul_eq_mul] at h1
        have hHH0 : (H * H) i i = 0 := by
          simp only [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by rw [hRow0 k, zero_mul]
        rw [hHH0] at h1
        simpa using h1
      have hd_ne : d0 i ≠ 0 := fun h => by rw [h, zero_mul] at hd_sq; exact zero_ne_one hd_sq
      have hAi := congrFun (congrFun hAnti i) i
      simp only [hβ0, zero_smul, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.zero_apply, ↓reduceIte,
        hRow0 i, mul_zero, add_zero, smul_eq_mul] at hAi
      have h2d : (2 * d0 i) * ax i = 0 := by linear_combination hAi
      exact (mul_eq_zero.mp h2d).resolve_left (mul_ne_zero (by norm_num) hd_ne)
  ext i j
  by_cases h : i = j
  · subst h; simp [hβ0, hax0 i]
  · simp [hβ0, h]

/-- **Law 3 (`nonbipartite_comp_involution_unique_on_J` — Unique `± G0` on `J`, NO Continuous Tilt Family!):**
Under the same hypotheses as Law 2, ANY OTHER involution `G1 = diag(d1) + γ1 • H` (`γ1 ≠ 0`, `G1^2 = 1`)
in `InStrictB2L H` satisfies `γ1 = γ0` (with `d1 i = d0 i` for all `i ∈ J`) OR `γ1 = -γ0`
(with `d1 i = -d0 i` for all `i ∈ J`)! In particular, on `J × J`, `G1 = ± G0`! -/
theorem nonbipartite_comp_involution_unique_on_J
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (inJ : M → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (a b c : M) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 d1 : M → ℂ) (γ0 γ1 : ℂ) (hγ0 : γ0 ≠ 0) (hγ1 : γ1 ≠ 0)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hG1_sq : (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1) :
    (γ1 = γ0 ∧ ∀ i, inJ i → d1 i = d0 i) ∨
    (γ1 = -γ0 ∧ ∀ i, inJ i → d1 i = -d0 i) := by
  have hDiff : (γ0 ^ 2) • ((Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H)) -
      (γ1 ^ 2) • ((Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H)) =
      (γ0 ^ 2 - γ1 ^ 2) • (1 : CMatrix M M) := by
    rw [hG0_sq, hG1_sq, sub_smul]
  let g : M → ℂ := fun i => γ0 * d1 i - γ1 * d0 i
  have hAlt : ∀ i j, H i j ≠ 0 → g i + g j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (h ▸ hDiag i)
    have hE := congrFun (congrFun hDiff i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_mul, Matrix.mul_add,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, hne,
      ↓reduceIte, mul_zero, zero_add, smul_eq_mul] at hE
    have hFactor : (g i + g j) * (γ0 * γ1 * H i j) = 0 := by
      simp only [g]; linear_combination hE
    exact (mul_eq_zero.mp hFactor).resolve_right (mul_ne_zero (mul_ne_zero hγ0 hγ1) hij)
  have hg_zero : ∀ x, inJ x → g x = 0 :=
    nonbipartite_alt_zero_of_triangle H inJ hConnJ a b c haJ hab hbc hca g hAlt
  have hγ_sq : γ1 ^ 2 = γ0 ^ 2 := by
    have hEa := congrFun (congrFun hDiff a) a
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_mul, Matrix.mul_add,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte,
      hDiag a, mul_zero, mul_one, smul_eq_mul] at hEa
    have hga := hg_zero a haJ
    simp only [g] at hga
    have h0 : γ0 ^ 2 - γ1 ^ 2 = 0 := by
      linear_combination -hEa + (γ0 * d1 a + γ1 * d0 a) * hga
    exact (sub_eq_zero.mp h0).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hγ_sq with rfl | rfl
  · left
    refine ⟨rfl, fun i hi => ?_⟩
    have hgi := hg_zero i hi
    simp only [g] at hgi
    have h1 : γ1 * (d1 i - d0 i) = 0 := by linear_combination hgi
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hγ1)
  · right
    refine ⟨rfl, fun i hi => ?_⟩
    have hgi := hg_zero i hi
    simp only [g] at hgi
    have h1 : γ0 * (d1 i + d0 i) = 0 := by linear_combination hgi
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hγ0)

/-- **Law 1 (`nonbipartite_comp_commutant_in_L` — Commutant of `G0` in `L_H` is `span{1_J, G0_J}` on `J`):**
For ANY connected component `inJ` (even bipartite!) and ANY `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`),
every `X = diag(ax) + β • H ∈ InStrictB2L H` commuting with `G0` satisfies
`γ0 * ax i - β * d0 i = γ0 * ax a - β * d0 a` for ALL `i ∈ J`, i.e. on `J`, `X` lies in `span{1, G0}`! -/
theorem nonbipartite_comp_commutant_in_L
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (inJ : M → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (a : M) (haJ : inJ a)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (ax : M → ℂ) (β : ℂ)
    (hComm : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal ax + β • H) =
             (Matrix.diagonal ax + β • H) * (Matrix.diagonal d0 + γ0 • H)) :
    ∃ c : ℂ, ∀ i, inJ i → ax i = c + (β * γ0⁻¹) * d0 i := by
  have hEdge : ∀ i j, H i j ≠ 0 → γ0 * ax i - β * d0 i = γ0 * ax j - β * d0 j := by
    intro i j hij
    have hE := congrFun (congrFun hComm i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul] at hE
    have hDiagEq : (if i = j then d0 i * ax i else 0) = (if i = j then ax i * d0 i else 0) := by
      split_ifs <;> ring
    have hFactor : ((γ0 * ax j - β * d0 j) - (γ0 * ax i - β * d0 i)) * H i j = 0 := by
      linear_combination hE - hDiagEq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hij)).symm
  refine ⟨γ0⁻¹ * (γ0 * ax a - β * d0 a), fun i hi => ?_⟩
  have hEq : γ0 * ax i - β * d0 i = γ0 * ax a - β * d0 a := by
    have hReach := hConnJ a i haJ hi
    clear hi
    induction hReach with
    | refl => rfl
    | @tail y z _ hyz ih => exact (hEdge y z hyz.2).symm.trans ih
  calc ax i = γ0⁻¹ * ((γ0 * ax i - β * d0 i) + β * d0 i) := by
        field_simp [hγ0]; ring
    _ = γ0⁻¹ * ((γ0 * ax a - β * d0 a) + β * d0 i) := by rw [hEq]
    _ = γ0⁻¹ * (γ0 * ax a - β * d0 a) + β * γ0⁻¹ * d0 i := by ring

/-- Spectral projectors `P_±(G0) = (1 ± G0)/2` of ANY Hermitian involution `G0` on arbitrary `M`. -/
def invSectorP {M : Type*} [DecidableEq M] (G0 : CMatrix M M) : Qubit → CMatrix M M
  | 0 => ((1 / 2 : ℝ) : ℂ) • (1 + G0)
  | 1 => ((1 / 2 : ℝ) : ℂ) • (1 - G0)

theorem invSectorP_herm {M : Type*} [DecidableEq M]
    (G0 : CMatrix M M) (hHerm : G0.IsHermitian) (s : Qubit) : (invSectorP G0 s).IsHermitian := by
  fin_cases s <;>
    simp [invSectorP, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, hHerm.eq]

theorem invSectorP_idem {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hSq : G0 * G0 = 1) (s : Qubit) :
    invSectorP G0 s * invSectorP G0 s = invSectorP G0 s := by
  fin_cases s
  · simp only [invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp; ring
  · simp only [invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp; ring

theorem invSectorP_orth {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hSq : G0 * G0 = 1) (s t : Qubit) (hst : s ≠ t) :
    invSectorP G0 s * invSectorP G0 t = 0 := by
  fin_cases s <;> fin_cases t
  · exact (hst rfl).elim
  · simp only [invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp; ring
  · simp only [invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp; ring
  · exact (hst rfl).elim

theorem invSectorP_sum {M : Type*} [DecidableEq M] (G0 : CMatrix M M) :
    invSectorP G0 0 + invSectorP G0 1 = 1 := by
  ext i j; simp [invSectorP]; ring

/-- **General Active-Slice Normal Form (`ActiveSliceFormGen`):**
Works on ANY finite mediator `M` (arbitrary dimension, arbitrary spectator vertices `M \ J`) and
ANY Hermitian involution `G0` (including diagonally shifted `G0 = diag(d0) + γ0 • H` with `d0 ≠ 0`
and `H^2 ≠ 1`!). -/
structure ActiveSliceFormGen {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) where
  V0 : CMatrix M M
  hV0_l : V0ᴴ * V0 = 1
  hV0_r : V0 * V0ᴴ = 1
  W : CMatrix M M
  hW_l : Wᴴ * W = 1
  hW_r : W * Wᴴ = 1
  u0p : Qubit → ℂ
  u0m : Qubit → ℂ
  hu0p : vecIP u0p u0p = 1
  hu0m : vecIP u0m u0m = 1
  hBlk0 : ∀ r : Qubit,
    gBlk g r 0 = u0p r • (V0 * invSectorP G0 0) + u0m r • (V0 * invSectorP G0 1)
  hBlk1 : ∀ r : Qubit,
    gBlk g r 1 = orthQubitVec u0p r • (V0 * invSectorP G0 0 * W) +
                 orthQubitVec u0m r • (V0 * invSectorP G0 1 * W)

/-- **Law 4 (`nonbipartite_comp_W_comm_from_mat` — Direct 10-Line `MAT(gᴴ)` + Law 2 Proof that
`Wᴴ` Commutes with `invSectorP G0 0/1` on ALL of `M` Including Arbitrary Spectators!):** -/
theorem nonbipartite_comp_W_comm_from_mat
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (inJ : M → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j)
    (a b c : M) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hV0_sym : F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
               F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ)) :
    (F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
     invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ) ∧
    (F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
     invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ) := by
  let G0 : CMatrix M M := Matrix.diagonal d0 + γ0 • H
  let Pp : CMatrix M M := invSectorP G0 0
  let Pm : CMatrix M M := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp_2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm_2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  let δ : ℂ := F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hEq : F.u0p 1 * F.u0m 0 = F.u0p 0 * F.u0m 1 := sub_eq_zero.mp h0
    have hNormEq : ‖F.u0p 1‖ ^ 2 * ‖F.u0m 0‖ ^ 2 = ‖F.u0p 0‖ ^ 2 * ‖F.u0m 1‖ ^ 2 := by
      have := congrArg (fun z : ℂ => ‖z‖ ^ 2) hEq
      simpa [norm_mul, mul_pow] using this
    have hUp : ‖F.u0p 0‖ ^ 2 + ‖F.u0p 1‖ ^ 2 = 1 := by
      have h := congrArg Complex.re F.hu0p
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
      exact h
    have hUm : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by
      have h := congrArg Complex.re F.hu0m
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
      exact h
    exact hAlpha (by nlinarith)
  let Y := Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp
  let K := gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ
  have hK_L : InStrictB2L H K := inStrictB2L_add hRow01_L hRow11_L
  have hK_eq : K = δ • (F.V0 * Y * F.V0ᴴ) := by
    have hRow : ∀ r : Qubit,
        gBlk g r 0 * (gBlk g r 1)ᴴ =
        (F.u0p r * star (orthQubitVec F.u0p r)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
        (F.u0p r * star (orthQubitVec F.u0m r)) • (F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ) +
        (F.u0m r * star (orthQubitVec F.u0p r)) • (F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ) +
        (F.u0m r * star (orthQubitVec F.u0m r)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
      intro r
      have h0 : gBlk g r 0 = F.u0p r • (F.V0 * Pp) + F.u0m r • (F.V0 * Pm) := F.hBlk0 r
      have h1 : gBlk g r 1 = orthQubitVec F.u0p r • (F.V0 * Pp * F.W) +
          orthQubitVec F.u0m r • (F.V0 * Pm * F.W) := F.hBlk1 r
      rw [h0, h1]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [show K = gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ from rfl, hRow 0, hRow 1]
    have c1 : F.u0p 0 * star (orthQubitVec F.u0p 0) + F.u0p 1 * star (orthQubitVec F.u0p 1) = 0 := by
      simp [orthQubitVec]; ring
    have c4 : F.u0m 0 * star (orthQubitVec F.u0m 0) + F.u0m 1 * star (orthQubitVec F.u0m 1) = 0 := by
      simp [orthQubitVec]; ring
    have c2 : F.u0p 0 * star (orthQubitVec F.u0m 0) + F.u0p 1 * star (orthQubitVec F.u0m 1) = δ := by
      simp [orthQubitVec, δ]; ring
    have c3 : F.u0m 0 * star (orthQubitVec F.u0p 0) + F.u0m 1 * star (orthQubitVec F.u0p 1) = -δ := by
      simp [orthQubitVec, δ]; ring
    ext i j
    simp only [Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_sub,
      Matrix.sub_mul, smul_eq_mul]
    linear_combination
      c1 * (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) i j +
      c2 * (F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ) i j +
      c3 * (F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ) i j +
      c4 * (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) i j
  have hY_anti : G0 * Y + Y * G0 = 0 := by
    have hGPp : G0 * Pp = Pp := by
      show G0 * (((1 / 2 : ℝ) : ℂ) • (1 + G0)) = ((1 / 2 : ℝ) : ℂ) • (1 + G0)
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG0_sq, add_comm]
    have hPpG : Pp * G0 = Pp := by
      show (((1 / 2 : ℝ) : ℂ) • (1 + G0)) * G0 = ((1 / 2 : ℝ) : ℂ) • (1 + G0)
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hG0_sq, add_comm]
    have hGPm : G0 * Pm = -Pm := by
      show G0 * (((1 / 2 : ℝ) : ℂ) • (1 - G0)) = -(((1 / 2 : ℝ) : ℂ) • (1 - G0))
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hG0_sq]
      ext i j; simp; ring
    have hPmG : Pm * G0 = -Pm := by
      show (((1 / 2 : ℝ) : ℂ) • (1 - G0)) * G0 = -(((1 / 2 : ℝ) : ℂ) • (1 - G0))
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hG0_sq]
      ext i j; simp; ring
    have h1 : G0 * (Pp * F.Wᴴ * Pm) + (Pp * F.Wᴴ * Pm) * G0 = 0 := by
      calc G0 * (Pp * F.Wᴴ * Pm) + (Pp * F.Wᴴ * Pm) * G0
          = (G0 * Pp) * F.Wᴴ * Pm + Pp * F.Wᴴ * (Pm * G0) := by simp only [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pm + -(Pp * F.Wᴴ * Pm) := by rw [hGPp, hPmG, Matrix.mul_neg]
        _ = 0 := add_neg_cancel _
    have h2 : G0 * (Pm * F.Wᴴ * Pp) + (Pm * F.Wᴴ * Pp) * G0 = 0 := by
      calc G0 * (Pm * F.Wᴴ * Pp) + (Pm * F.Wᴴ * Pp) * G0
          = (G0 * Pm) * F.Wᴴ * Pp + Pm * F.Wᴴ * (Pp * G0) := by simp only [Matrix.mul_assoc]
        _ = -(Pm * F.Wᴴ * Pp) + Pm * F.Wᴴ * Pp := by rw [hGPm, hPpG, Matrix.neg_mul, Matrix.neg_mul]
        _ = 0 := neg_add_cancel _
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    have h2' := congrFun (congrFun h2 i) j
    simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1' h2' ⊢
    linear_combination h1' - h2'
  have hK_anti : G0 * K + K * G0 = 0 := by
    rw [hK_eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    suffices h : G0 * (F.V0 * Y * F.V0ᴴ) + F.V0 * Y * F.V0ᴴ * G0 = 0 by rw [h, smul_zero]
    have hProd : ∀ A0 B0 : CMatrix M M,
        (F.V0 * A0 * F.V0ᴴ) * (F.V0 * B0 * F.V0ᴴ) = F.V0 * (A0 * B0) * F.V0ᴴ := by
      intro A0 B0
      calc (F.V0 * A0 * F.V0ᴴ) * (F.V0 * B0 * F.V0ᴴ)
          = F.V0 * A0 * (F.V0ᴴ * F.V0) * B0 * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (A0 * B0) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rcases hV0_sym with hP | hM
    · have hP' : F.V0 * G0 * F.V0ᴴ = G0 := hP
      calc G0 * (F.V0 * Y * F.V0ᴴ) + F.V0 * Y * F.V0ᴴ * G0
          = (F.V0 * G0 * F.V0ᴴ) * (F.V0 * Y * F.V0ᴴ) + (F.V0 * Y * F.V0ᴴ) * (F.V0 * G0 * F.V0ᴴ) := by rw [hP']
        _ = F.V0 * (G0 * Y) * F.V0ᴴ + F.V0 * (Y * G0) * F.V0ᴴ := by rw [hProd G0 Y, hProd Y G0]
        _ = F.V0 * (G0 * Y + Y * G0) * F.V0ᴴ := by rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = 0 := by rw [hY_anti, Matrix.mul_zero, Matrix.zero_mul]
    · have hM' : F.V0 * G0 * F.V0ᴴ = -G0 := hM
      have hG0_neg : G0 = -(F.V0 * G0 * F.V0ᴴ) := by rw [hM', neg_neg]
      calc G0 * (F.V0 * Y * F.V0ᴴ) + F.V0 * Y * F.V0ᴴ * G0
          = -(F.V0 * G0 * F.V0ᴴ) * (F.V0 * Y * F.V0ᴴ) + (F.V0 * Y * F.V0ᴴ) * (-(F.V0 * G0 * F.V0ᴴ)) := by
            conv_lhs => rw [hG0_neg]
        _ = -(F.V0 * (G0 * Y) * F.V0ᴴ + F.V0 * (Y * G0) * F.V0ᴴ) := by
            rw [Matrix.neg_mul, Matrix.mul_neg, hProd G0 Y, hProd Y G0, neg_add_rev, add_comm]
        _ = -(F.V0 * (G0 * Y + Y * G0) * F.V0ᴴ) := by rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = 0 := by rw [hY_anti, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hK0 : K = 0 :=
    nonbipartite_comp_anticommutant_in_L_zero H hDiag inJ hConnJ hSupp a b c haJ hab hbc hca
      d0 γ0 hγ0 hG0_sq K hK_L hK_anti
  rw [hK_eq] at hK0
  have hY0 : Y = 0 := by
    have h1 := congrArg (fun Z => F.V0ᴴ * (δ⁻¹ • Z) * F.V0) hK0
    dsimp only at h1
    rw [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul, smul_zero, Matrix.mul_zero, Matrix.zero_mul] at h1
    calc Y = (F.V0ᴴ * F.V0) * Y * (F.V0ᴴ * F.V0) := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      _ = F.V0ᴴ * (F.V0 * Y * F.V0ᴴ) * F.V0 := by simp only [Matrix.mul_assoc]
      _ = 0 := h1
  have hPpWPm : Pp * F.Wᴴ * Pm = 0 := by
    have h1 := congrArg (fun Z => Pp * Z) hY0
    dsimp only [Y] at h1
    rw [Matrix.mul_sub, Matrix.mul_zero] at h1
    have hA : Pp * (Pp * F.Wᴴ * Pm) = Pp * F.Wᴴ * Pm := by
      calc Pp * (Pp * F.Wᴴ * Pm) = (Pp * Pp) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pm := by rw [hPp_2]
    have hB : Pp * (Pm * F.Wᴴ * Pp) = 0 := by
      calc Pp * (Pm * F.Wᴴ * Pp) = (Pp * Pm) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPpPm, Matrix.zero_mul, Matrix.zero_mul]
    rw [hA, hB, sub_zero] at h1
    exact h1
  have hPmWPp : Pm * F.Wᴴ * Pp = 0 := by
    have h1 := congrArg (fun Z => Pm * Z) hY0
    dsimp only [Y] at h1
    rw [Matrix.mul_sub, Matrix.mul_zero] at h1
    have hA : Pm * (Pp * F.Wᴴ * Pm) = 0 := by
      calc Pm * (Pp * F.Wᴴ * Pm) = (Pm * Pp) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPmPp, Matrix.zero_mul, Matrix.zero_mul]
    have hB : Pm * (Pm * F.Wᴴ * Pp) = Pm * F.Wᴴ * Pp := by
      calc Pm * (Pm * F.Wᴴ * Pp) = (Pm * Pm) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
        _ = Pm * F.Wᴴ * Pp := by rw [hPm_2]
    rw [hA, hB, zero_sub, neg_eq_zero] at h1
    exact h1
  constructor
  · calc F.Wᴴ * Pp = (Pp + Pm) * F.Wᴴ * Pp := by rw [hSumP, Matrix.one_mul]
      _ = Pp * F.Wᴴ * Pp + Pm * F.Wᴴ * Pp := by rw [Matrix.add_mul, Matrix.add_mul]
      _ = Pp * F.Wᴴ * Pp + Pp * F.Wᴴ * Pm := by rw [hPmWPp, hPpWPm]
      _ = Pp * F.Wᴴ * (Pp + Pm) := by rw [← Matrix.mul_add]
      _ = Pp * F.Wᴴ := by rw [hSumP, Matrix.mul_one]
  · calc F.Wᴴ * Pm = (Pp + Pm) * F.Wᴴ * Pm := by rw [hSumP, Matrix.one_mul]
      _ = Pp * F.Wᴴ * Pm + Pm * F.Wᴴ * Pm := by rw [Matrix.add_mul, Matrix.add_mul]
      _ = Pm * F.Wᴴ * Pp + Pm * F.Wᴴ * Pm := by rw [hPpWPm, hPmWPp]
      _ = Pm * F.Wᴴ * (Pp + Pm) := by rw [← Matrix.mul_add]
      _ = Pm * F.Wᴴ := by rw [hSumP, Matrix.mul_one]

/-- Shared entrywise monomial factorization for `ActiveSliceFormGen` on arbitrary `M`. -/
private theorem activeSliceFormGen_monomial_entry
    {M : Type} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hHerm : G0.IsHermitian) (hSq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen G0 g)
    (hV0_sym : F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0)
    (hWh_Pp : F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ)
    (hup_m : F.u0p 0 * F.u0p 1 = 0) (hum_m : F.u0m 0 * F.u0m 1 = 0) :
    ∃ (πQ : Qubit → Equiv.Perm Qubit) (σ : Qubit ≃ Qubit) (V : Qubit → Qubit → CMatrix M M),
      ∀ (a' : Qubit) (m' : M) (a : Qubit) (m : M),
        g (a', m') (a, m) =
          ∑ s : Qubit, if a' = πQ s a then (invSectorP G0 (σ s) * V a s * invSectorP G0 s) m' m else 0 := by
  let P := invSectorP G0
  have hP_h : ∀ s, (P s)ᴴ = P s := fun s => (invSectorP_herm G0 hHerm s).eq
  have hP_2 : ∀ s, P s * P s = P s := fun s => invSectorP_idem G0 hSq s
  have hW_P : ∀ s, P s * F.W = F.W * P s := by
    intro s
    have hCT := congrArg Matrix.conjTranspose (by fin_cases s; exact hWh_Pp; exact hWh_Pm : F.Wᴴ * P s = P s * F.Wᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_h s] at hCT
    exact hCT
  have hσ_ex : ∃ σ : Qubit ≃ Qubit, ∀ s : Qubit, F.V0 * P s = P (σ s) * F.V0 := by
    rcases hV0_sym with hPos | hNeg
    · refine ⟨Equiv.refl Qubit, fun s => ?_⟩
      have hComm : F.V0 * G0 = G0 * F.V0 := by
        calc F.V0 * G0 = F.V0 * G0 * (F.V0ᴴ * F.V0) := by rw [F.hV0_l, Matrix.mul_one]
          _ = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by simp only [Matrix.mul_assoc]
          _ = G0 * F.V0 := by rw [hPos]
      fin_cases s <;> (ext i j; simp [P, invSectorP, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, hComm])
    · refine ⟨Equiv.swap (0 : Qubit) 1, fun s => ?_⟩
      have hAnti : F.V0 * G0 = -(G0 * F.V0) := by
        calc F.V0 * G0 = F.V0 * G0 * (F.V0ᴴ * F.V0) := by rw [F.hV0_l, Matrix.mul_one]
          _ = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by simp only [Matrix.mul_assoc]
          _ = -(G0 * F.V0) := by rw [hNeg, Matrix.neg_mul]
      fin_cases s <;> (ext i j; simp [P, invSectorP, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, hAnti]; ring)
  obtain ⟨σ, hσ⟩ := hσ_ex
  have hMonoPerm : ∀ (u : Qubit → ℂ), u 0 * u 1 = 0 →
      ∃ (π : Equiv.Perm Qubit) (c : Qubit → ℂ),
        (∀ a', u a' = if a' = π 0 then c 0 else 0) ∧
        (∀ a', orthQubitVec u a' = if a' = π 1 then c 1 else 0) := by
    intro u hu
    rcases mul_eq_zero.mp hu with h0 | h1
    · refine ⟨Equiv.swap (0 : Qubit) 1, fun a => if a = 0 then u 1 else -star (u 1), ?_, ?_⟩
      · intro a'; fin_cases a' <;> simp [h0]
      · intro a'; fin_cases a' <;> simp [orthQubitVec, h0]
    · refine ⟨Equiv.refl Qubit, fun a => if a = 0 then u 0 else star (u 0), ?_, ?_⟩
      · intro a'; fin_cases a' <;> simp [h1]
      · intro a'; fin_cases a' <;> simp [orthQubitVec, h1]
  obtain ⟨πp, cp, hcp0, hcp1⟩ := hMonoPerm F.u0p hup_m
  obtain ⟨πm, cm, hcm0, hcm1⟩ := hMonoPerm F.u0m hum_m
  let πQ : Qubit → Equiv.Perm Qubit := fun s => if s = 0 then πp else πm
  let cS : Qubit → Qubit → ℂ := fun s a => if s = 0 then cp a else cm a
  let V : Qubit → Qubit → CMatrix M M := fun a s =>
    cS s a • (if a = 0 then F.V0 else F.V0 * F.W)
  refine ⟨πQ, σ, V, fun a' m' a m => ?_⟩
  have hProj : ∀ (a0 s : Qubit) (M0 : CMatrix M M),
      P (σ s) * (cS s a0 • (F.V0 * M0)) * P s = cS s a0 • (F.V0 * (P s * M0 * P s)) := by
    intro a0 s M0
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc P (σ s) * (F.V0 * M0) * P s = (P (σ s) * F.V0) * M0 * P s := by simp only [Matrix.mul_assoc]
      _ = (F.V0 * P s) * M0 * P s := by rw [← hσ s]
      _ = F.V0 * (P s * M0 * P s) := by simp only [Matrix.mul_assoc]
  rw [Fin.sum_univ_two]
  fin_cases a
  · dsimp only [Fin.mk_zero]
    change gBlk g a' 0 m' m = _
    rw [F.hBlk0 a', hcp0 a', hcm0 a']
    have h0 : invSectorP G0 (σ 0) * V 0 0 * invSectorP G0 0 = cp 0 • (F.V0 * invSectorP G0 0) := by
      simpa [P, V, cS, hP_2 0] using hProj 0 0 1
    have h1 : invSectorP G0 (σ 1) * V 0 1 * invSectorP G0 1 = cm 0 • (F.V0 * invSectorP G0 1) := by
      simpa [P, V, cS, hP_2 1] using hProj 0 1 1
    simp only [πQ, ↓reduceIte, Fin.one_eq_zero_iff, h0, h1,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hp : a' = πp 0 <;> by_cases hm : a' = πm 0 <;> simp [hp, hm]
  · dsimp only [Fin.mk_one]
    change gBlk g a' 1 m' m = _
    rw [F.hBlk1 a', hcp1 a', hcm1 a']
    have h0 : invSectorP G0 (σ 0) * V 1 0 * invSectorP G0 0 = cp 1 • (F.V0 * invSectorP G0 0 * F.W) := by
      have h := hProj 1 0 F.W
      rw [hW_P 0, Matrix.mul_assoc F.W, hP_2 0, ← hW_P 0, ← Matrix.mul_assoc] at h
      simpa [P, V, cS] using h
    have h1 : invSectorP G0 (σ 1) * V 1 1 * invSectorP G0 1 = cm 1 • (F.V0 * invSectorP G0 1 * F.W) := by
      have h := hProj 1 1 F.W
      rw [hW_P 1, Matrix.mul_assoc F.W, hP_2 1, ← hW_P 1, ← Matrix.mul_assoc] at h
      simpa [P, V, cS] using h
    simp only [πQ, ↓reduceIte, Fin.one_eq_zero_iff, h0, h1,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hp : a' = πp 1 <;> by_cases hm : a' = πm 1 <;> simp [hp, hm]

/-- **Helper (`activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA`):**
Converts any monomial `ActiveSliceFormGen G0 g` (with `V0 G0 V0ᴴ = ± G0` and `Wᴴ` commuting with
`invSectorP G0 0/1`) directly into `IsSectorMonomialABPerm (invSectorP G0) (localLiftA g)` on
ARBITRARY finite mediator `Qubit × B`! -/
theorem activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA
    {B : Type} [Fintype B] [DecidableEq B]
    (G0 : CMatrix (Qubit × B) (Qubit × B))
    (hHerm : G0.IsHermitian) (hSq : G0 * G0 = 1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (F : ActiveSliceFormGen G0 g)
    (hV0_sym : F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0)
    (hWh_Pp : F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ)
    (hup_m : F.u0p 0 * F.u0p 1 = 0) (hum_m : F.u0m 0 * F.u0m 1 = 0) :
    IsSectorMonomialABPerm (invSectorP G0) (localLiftA g) := by
  obtain ⟨πQ, σ, V, hE⟩ :=
    activeSliceFormGen_monomial_entry G0 hHerm hSq g F hV0_sym hWh_Pp hWh_Pm hup_m hum_m
  refine ⟨πQ, fun _ => Equiv.refl Qubit, σ, fun a _ s => V a s, fun a' b' m' a b m => ?_⟩
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
  by_cases hb : b' = b
  · subst hb
    simp only [↓reduceIte, Equiv.refl_apply, and_true]
    exact hE a' m' a m
  · simp [hb]

/-- Symmetric Site-`B` version of `activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA`. -/
theorem activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB
    {B : Type} [Fintype B] [DecidableEq B]
    (G0 : CMatrix (Qubit × B) (Qubit × B))
    (hHerm : G0.IsHermitian) (hSq : G0 * G0 = 1)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (F : ActiveSliceFormGen G0 h)
    (hV0_sym : F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0)
    (hWh_Pp : F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ)
    (hup_m : F.u0p 0 * F.u0p 1 = 0) (hum_m : F.u0m 0 * F.u0m 1 = 0) :
    IsSectorMonomialABPerm (invSectorP G0) (localLiftB h) := by
  obtain ⟨πQ, σ, V, hE⟩ :=
    activeSliceFormGen_monomial_entry G0 hHerm hSq h F hV0_sym hWh_Pp hWh_Pm hup_m hum_m
  refine ⟨fun _ => Equiv.refl Qubit, πQ, σ, fun _ b s => V b s, fun a' b' m' a b m => ?_⟩
  rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
  by_cases ha : a' = a
  · subst ha
    simp only [↓reduceIte, Equiv.refl_apply, true_and]
    exact hE b' m' b m
  · simp [ha]

/-- **Literal-`ctx` Arbitrary-Mediator, Arbitrary-Spectator Diagonally Shifted Non-Bipartite
Involution PPT & `not_gie` Closure (`ctx_nonbipartite_shifted_involution_ppt`):**
Directly closes Codex `00:17Z` Process Review Finding 2!
Works for:
- **ANY finite mediator `Qubit × B`** (arbitrary dimension `2|B| ≥ 4`, arbitrary spectator vertices `(Qubit × B) \ J`),
- **ANY diagonally shifted non-bipartite Hermitian involution `G0 = diag(d0) + γ0 • H`** (`d0` completely
  arbitrary, `H^2 ≠ 1` allowed — directly covers Codex's `u = (1,1,1,1)/2, v = (1,2,3,-6)/√50`!),
- **Literal `ctx.G` + `ctx.hAnn`** (extracting `Wᴴ` commutation with `invSectorP G0` directly via
  `localA/B_r2_typeI_adj_slice_grams_in_L` + Law 4 `nonbipartite_comp_W_comm_from_mat`, then
  lifting ALL gates via `siteA/B_all_sectorMonomial_or_all_preservesZ` into arbitrary-depth PPT!). -/
theorem ctx_nonbipartite_shifted_involution_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (inJ : (Qubit × B) → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j)
    (a b c : Qubit × B) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
         F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H)) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0)
    (hActB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
         F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H)) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let P := invSectorP G0
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  obtain ⟨_, hIndepB, hω_r2B, _, _, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  have hActA_perm : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      IsSectorMonomialABPerm P (localLiftA g) := by
    intro g hg hNotPres
    obtain ⟨F, hAlpha, hV0_sym, hup_m, hum_m⟩ := hActA g hg hNotPres
    have hAdj := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    obtain ⟨hWh_Pp, hWh_Pm⟩ :=
      nonbipartite_comp_W_comm_from_mat H hDiag inJ hConnJ hSupp a b c haJ hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq g F hAlpha hV0_sym hAdj.1 hAdj.2
    exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F
      hV0_sym hWh_Pp hWh_Pm hup_m hum_m
  have hActB_perm : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      IsSectorMonomialABPerm P (localLiftB h) := by
    intro h hh hNotPres
    obtain ⟨F, hAlpha, hV0_sym, hup_m, hum_m⟩ := hActB h hh hNotPres
    have hAdj := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern
      (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
      hIndepB hω_r2B h hh 1 0
    obtain ⟨hWh_Pp, hWh_Pm⟩ :=
      nonbipartite_comp_W_comm_from_mat H hDiag inJ hConnJ hSupp a b c haJ hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq h F hAlpha hV0_sym hAdj.1 hAdj.2
    exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F
      hV0_sym hWh_Pp hWh_Pm hup_m hum_m
  rcases siteA_all_sectorMonomial_or_all_preservesZ ctx P
      (invSectorP_herm G0 hG0_herm) (invSectorP_orth G0 hG0_sq) hActA_perm with hAllPresA | hAllMonoA
  · have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
      intro a1 a2 b1 b2 ha; rw [hω_diag, Matrix.diagonal_apply]
      have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha (congrArg Prod.fst h0)
      simp [hne]
    exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
      (fun g hg => hAllPresA g (hMem (.siteA g) hg)) ρM hρM
  · rcases siteB_all_sectorMonomial_or_all_preservesZ ctx P
        (invSectorP_herm G0 hG0_herm) (invSectorP_orth G0 hG0_sq) hActB_perm with hAllPresB | hAllMonoB
    · have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
        intro a1 a2 b1 b2 hb; rw [hω_diag, Matrix.diagonal_apply]
        have hne : (a1, b1) ≠ (a2, b2) := fun h0 => hb (congrArg Prod.snd h0)
        simp [hne]
      exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt ctx.ω.matrix ctx.ω.positive
        hωZB word (fun h hh => hAllPresB h (hMem (.siteB h) hh)) ρM hρM
    · rw [hω_diag, localCircuit_eq_reverse_prod]
      apply signedC4_all_structI_arbitrary_depth_ppt P (invSectorP_herm G0 hG0_herm)
        (invSectorP_orth G0 hG0_sq) _ _ w hw ρM hρM
      apply isSectorMonomialAB_list_prod P (invSectorP_idem G0 hG0_sq)
        (invSectorP_orth G0 hG0_sq) (invSectorP_sum G0)
      intro W hW
      rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
      have hl' : l ∈ word := List.mem_reverse.mp hl
      cases l with
      | siteA g => exact hAllMonoA g (hMem (.siteA g) hl')
      | siteB h => exact hAllMonoB h (hMem (.siteB h) hl')

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_ppt`. -/
theorem ctx_nonbipartite_shifted_involution_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
    (inJ : (Qubit × B) → Prop)
    (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j)
    (a b c : Qubit × B) (haJ : inJ a)
    (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ))
    (hActA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
         F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H)) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0)
    (hActB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
         F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H)) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_ppt ctx H hDiag inJ hConnJ hSupp a b c haJ hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA word hMem
    ρM hρM hActA hActB

/-- **Explicit Rational Verification on Codex's `00:17Z` Shifted Involution (`codex_shifted_involution_witness`):**
Constructs Codex's exact balanced `(2, 2)` Hermitian involution `G0 = 2 u u^T + 2 v v^T - I` with
`u = (1,1,1,1)/2`, `v = (1,2,3,-6)/√50` (purely rational entries `1/2 + v_i v_j / 25 - δ_{ij}`!),
and proves with zero `sorry`:
1. `G0.IsHermitian` and `G0 * G0 = 1`,
2. `d0 = diag(G0) ≠ 0`, `H = G0 - diag(d0)` is zero-diagonal with triangle `0 - 1 - 2 - 0`,
3. `(H * H) 0 1 = 58 / 125 ≠ 0` (so NO rescaling gives `H * H = ρ • 1`!), AND
4. Law 2 (`Anti(G0) ∩ L_H = {0}`) and Law 3 (unique `± G0` involution in `L_H`) hold directly on Codex's `G0`! -/
theorem codex_shifted_involution_witness :
    let v : Fin 4 → ℂ := ![1, 2, 3, -6]
    let G0 : CMatrix (Fin 4) (Fin 4) := Matrix.of fun i j =>
      (1 / 2 : ℂ) + (1 / 25 : ℂ) * v i * v j - (if i = j then 1 else 0)
    let d0 : Fin 4 → ℂ := fun i => G0 i i
    let H : CMatrix (Fin 4) (Fin 4) := Matrix.of fun i j => if i = j then 0 else G0 i j
    G0 = Matrix.diagonal d0 + (1 : ℂ) • H ∧
    G0.IsHermitian ∧ G0 * G0 = 1 ∧
    (H * H) 0 1 = (58 / 125 : ℂ) ∧
    (∀ X, InStrictB2L H X → G0 * X + X * G0 = 0 → X = 0) ∧
    (∀ (d1 : Fin 4 → ℂ) (γ1 : ℂ), γ1 ≠ 0 →
      (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1 →
      Matrix.diagonal d1 + γ1 • H = G0 ∨ Matrix.diagonal d1 + γ1 • H = -G0) := by
  intro v G0 d0 H
  have hDecomp : G0 = Matrix.diagonal d0 + (1 : ℂ) • H := by
    ext i j; by_cases h : i = j <;> simp [d0, H, h]
  have hHerm : G0.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    fin_cases i <;> fin_cases j <;> simp [G0, v, Matrix.conjTranspose_apply] <;> norm_num
  have hSq : G0 * G0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G0, v, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hHH01 : (H * H) 0 1 = (58 / 125 : ℂ) := by
    simp [H, G0, v, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  have hDiag : ∀ i, H i i = 0 := fun i => by simp [H]
  have h01 : H 0 1 ≠ 0 := by simp [H, G0, v]; norm_num
  have h12 : H 1 2 ≠ 0 := by simp [H, G0, v]; norm_num
  have h20 : H 2 0 ≠ 0 := by simp [H, G0, v]; norm_num
  have h10 : H 1 0 ≠ 0 := by simp [H, G0, v]; norm_num
  have h02 : H 0 2 ≠ 0 := by simp [H, G0, v]; norm_num
  have h03 : H 0 3 ≠ 0 := by simp [H, G0, v]; norm_num
  have h30 : H 3 0 ≠ 0 := by simp [H, G0, v]; norm_num
  have hConn : ∀ i j : Fin 4, True → True → graphReach H i j := by
    intro i j _ _
    have hTo0 : ∀ x : Fin 4, graphReach H x 0 := fun x => by
      fin_cases x
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨by decide, h10⟩
      · exact Relation.ReflTransGen.single ⟨by decide, h20⟩
      · exact Relation.ReflTransGen.single ⟨by decide, h30⟩
    have hFrom0 : ∀ y : Fin 4, graphReach H 0 y := fun y => by
      fin_cases y
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨by decide, h01⟩
      · exact Relation.ReflTransGen.single ⟨by decide, h02⟩
      · exact Relation.ReflTransGen.single ⟨by decide, h03⟩
    exact (hTo0 i).trans (hFrom0 j)
  refine ⟨hDecomp, hHerm, hSq, hHH01, ?_, ?_⟩
  · intro X hXL hAnti
    rw [hDecomp] at hSq hAnti
    exact nonbipartite_comp_anticommutant_in_L_zero H hDiag (fun _ => True) hConn
      (fun _ _ _ => ⟨trivial, trivial⟩) 0 1 2 trivial h01 h12 h20 d0 1 one_ne_zero hSq X hXL hAnti
  · intro d1 γ1 hγ1 hG1_sq
    rw [hDecomp] at hSq ⊢
    rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True) hConn
        0 1 2 trivial h01 h12 h20 d0 d1 1 γ1 one_ne_zero hγ1 hSq hG1_sq with
      ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · left; ext i j
      by_cases h : i = j
      · subst h; simp [hd i trivial]
      · simp [h]
    · right; ext i j
      by_cases h : i = j
      · subst h; simp [hd i trivial, hDiag i]
      · simp [h]

end CodexFinding2DomainGapClosure

/-!
================================================================================
SECTION 5 (MASTER UPGRADED EXPORTS — DROPPING `hV0_sym`, SHARED-TILT ASSUMPTION,
SITE-`B` `IsSectorMonomialABPerm` WRAPPER, AND EXTRA SITE-`B` `ω` HYPOTHESES!)
================================================================================
-/

section UpgradedMasterExports

/-- **Upgraded Literal-`ctx` Connected 4-Vertex `(2, 2)` Involution `r = 2` Type-I Master PPT Closure
(`ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded`):**
Strictly upgrades `ConnectedGe3.ctx_connected_4vertex_involution_r2_typeI_ppt`:
- **DROPS `hV0_sym` completely** (proved automatically by `weightedSignedC4_alpha_tilted_same_tilt_forced`!),
- **DROPS the shared-tilt `(ct, st)` assumption completely** (proved automatically by literal two-site
  `ctx_weightedSignedC4_cross_tilt_lock` + transitivity of collinearity!),
- **DROPS the site-`B` `IsSectorMonomialABPerm` wrapper completely** (derived automatically from literal
  `ctx.G` + `ctx.hAnn` via `ctx_weightedSignedC4_activeB_tilted_monomial`!),
- **DROPS any extra site-`B` `ω` assumptions** (derived automatically via `r2_typeI_diag_siteB_auto`!).
Retains ONLY the two genuinely sharp, countermodel-witnessed hypotheses (`hPassPres`, witnessed sharp
by `countermodel_passive_not_preservesZ_hadA`; and `hNoBeta`, witnessed sharp at single-site by
`countermodel_beta_single_site_group_exists`). -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hCard : Fintype.card (Qubit × B) = 4)
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hPassPresA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g)
    (hPassPresB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → PreservesZOnA h)
    (hNoBetaA : ∀ (e : Fin 4 ≃ (Qubit × B)) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceForm (H.submatrix e e)
        (g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e)
                     (Equiv.prodCongr (Equiv.refl Qubit) e)),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaA_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hNe : H ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hSq (Classical.arbitrary (Qubit × B))) (Classical.arbitrary (Qubit × B))
    simp [h0] at h1
  have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 ha; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha (congrArg Prod.fst h0)
    simp [hne]
  have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 hb; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => hb (congrArg Prod.snd h0)
    simp [hne]
  rcases connected_4vertex_involution_bipartite_or_triangle H hCard hHerm hDiag hSq hConn with
    ⟨⟨G⟩⟩ | ⟨a, b, c, hab, hbc, hca⟩
  · by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
    · exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
        (fun g hg => hPassPresA g (hMem (.siteA g) hg) (hAllPassA g (hMem (.siteA g) hg))) ρM hρM
    · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
      · exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt ctx.ω.matrix ctx.ω.positive
          hωZB word (fun h hh => hPassPresB h (hMem (.siteB h) hh) (hAllPassB h (hMem (.siteB h) hh))) ρM hρM
      · push_neg at hAllPassA hAllPassB
        obtain ⟨g0, hg0_mem, hg0_act⟩ := hAllPassA
        obtain ⟨h0, hh0_mem, hh0_act⟩ := hAllPassB
        obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, hα_or⟩ :=
          r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
        obtain ⟨ct0, st0, Fg0, hct0, hst0_ne, hGt0, hV0_sym0, hWh0_Pp, hWh0_Pm, hu0p_m, hu0m_m,
            hNoScalP0, hNoScalM0⟩ :=
          ctx_weightedSignedC4_activeA_tilted_monomial ctx H hHerm hDiag hNe G hKern B0 B1 hIndep
            hω_r2 p0 p1 hp0 hp1 hpSum hMargA g0 hg0_mem hg0_act (hNoBetaA_G G g0 hg0_mem)
        obtain ⟨ctB0, stB0, Fh0, hctB0, _, hGtB0, _, hWhB0_Pp, hWhB0_Pm, huB0p_m, huB0m_m, _, _⟩ :=
          ctx_weightedSignedC4_activeB_tilted_monomial ctx H hHerm hDiag hNe G hKern
            (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
            hIndepB hω_r2B (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hMargB
            h0 hh0_mem hh0_act (hNoBetaB G h0 hh0_mem)
        have hLock0 : ct0 * stB0 - st0 * ctB0 = 0 :=
          ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h0
            hg0_mem hh0_mem ct0 st0 ctB0 stB0 hct0 hst0_ne hctB0 Fg0 hGt0
            (hNoBetaA_G G g0 hg0_mem Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
            Fh0 hGtB0 (hNoBetaB G h0 hh0_mem Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
        have hActB_perm : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
            IsSectorMonomialABPerm (gaugeTiltedSectorP G ct0 st0) (localLiftB h) := by
          intro h hh hNotPres
          have hAct : ¬ IsPassiveColSlice h 0 := fun hPass => hNotPres (hPassPresB h hh hPass)
          obtain ⟨cth, sth, Fh, hcth, _, hGth, hV_sym, hWh_Pp, hWh_Pm, hup_m, hum_m, _, _⟩ :=
            ctx_weightedSignedC4_activeB_tilted_monomial ctx H hHerm hDiag hNe G hKern
              (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
              hIndepB hω_r2B (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hMargB
              h hh hAct (hNoBetaB G h hh)
          have hLock : ct0 * sth - st0 * cth = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h
              hg0_mem hh ct0 st0 cth sth hct0 hst0_ne hcth Fg0 hGt0
              (hNoBetaA_G G g0 hg0_mem Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
              Fh hGth (hNoBetaB G h hh Fh) hWh_Pp hWh_Pm hup_m hum_m
          have hMono_h : IsSectorMonomialABPerm (gaugeTiltedSectorP G cth sth) (localLiftB h) :=
            activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteB G cth sth hcth h Fh
              hGth hV_sym hWh_Pp hWh_Pm hup_m hum_m
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 cth sth hct0 hcth
            hLock (localLiftB h) hMono_h
        have hActA_perm : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
            IsSectorMonomialABPerm (gaugeTiltedSectorP G ct0 st0) (localLiftA g) := by
          intro g hg hNotPres
          have hAct : ¬ IsPassiveColSlice g 0 := fun hPass => hNotPres (hPassPresA g hg hPass)
          obtain ⟨ctg, stg, Fg, hctg, hstg_ne, hGtg, hV_sym, hWh_Pp, hWh_Pm, hup_m, hum_m,
              hNoScalP, hNoScalM⟩ :=
            ctx_weightedSignedC4_activeA_tilted_monomial ctx H hHerm hDiag hNe G hKern B0 B1 hIndep
              hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hg hAct (hNoBetaA_G G g hg)
          have hLock_g : ctg * stB0 - stg * ctB0 = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g h0
              hg hh0_mem ctg stg ctB0 stB0 hctg hstg_ne hctB0 Fg hGtg
              (hNoBetaA_G G g hg Fg) hV_sym hWh_Pp hWh_Pm hup_m hum_m hNoScalP hNoScalM
              Fh0 hGtB0 (hNoBetaB G h0 hh0_mem Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
          have hLock : ct0 * stg - st0 * ctg = 0 := by
            have hId : (ct0 * stg - st0 * ctg) * (ctB0 ^ 2 + stB0 ^ 2) =
                (ct0 * stB0 - st0 * ctB0) * (ctg * ctB0 + stg * stB0) -
                (ctg * stB0 - stg * ctB0) * (ct0 * ctB0 + st0 * stB0) := by ring
            rw [hctB0, mul_one, hLock0, hLock_g] at hId
            linarith
          have hMono_g : IsSectorMonomialABPerm (gaugeTiltedSectorP G ctg stg) (localLiftA g) :=
            activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA G ctg stg hctg g Fg
              hGtg hV_sym hWh_Pp hWh_Pm hup_m hum_m
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 ctg stg hct0 hctg
            hLock (localLiftA g) hMono_g
        exact ctx_weightedSignedC4_tilted_twoSite_ppt ctx H G ct0 st0 hct0 w hw hω_diag word hMem
          ρM hρM hActA_perm hActB_perm
  · exact ctx_connected_4vertex_involution_r2_typeI_ppt ctx H hCard hHerm hDiag hSq hConn hKern
      w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      (fun _ => ⟨hPassPresA, hNoBetaA⟩)
      (fun G => by
        exfalso
        have hE : ∀ x y, H x y ≠ 0 →
            weightedSignedC4H G.cs G.sn (G.e.symm x) (G.e.symm y) ≠ 0 := by
          intro x y hxy h0
          have hCT : (Matrix.diagonal G.φ)ᴴ = Matrix.diagonal (star G.φ) := by
            ext i j; by_cases h : i = j
            · subst h; simp [Matrix.conjTranspose_apply]
            · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
          have h1 := congrFun (congrFun G.hEq (G.e.symm x)) (G.e.symm y)
          rw [hCT] at h1
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
            Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul,
            h0, mul_zero] at h1
          have hφ1 : star (G.φ (G.e.symm x)) ≠ 0 := fun hz => by
            have := G.hφ (G.e.symm x); rw [hz, mul_zero] at this; exact one_ne_zero this.symm
          have hφ2 : G.φ (G.e.symm y) ≠ 0 := fun hz => by
            have := G.hφ (G.e.symm y); rw [hz, zero_mul] at this; exact one_ne_zero this.symm
          exact hxy ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hφ2)).resolve_left hφ1)
        have h1 := hE a b hab
        have h2 := hE b c hbc
        have h3 := hE c a hca
        generalize G.e.symm a = i at h1 h3
        generalize G.e.symm b = j at h1 h2
        generalize G.e.symm c = k at h2 h3
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [weightedSignedC4H] at h1 h2 h3)

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_upgraded
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hCard : Fintype.card (Qubit × B) = 4)
    (hHerm : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ))
    (hPassPresA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g)
    (hPassPresB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → PreservesZOnA h)
    (hNoBetaA : ∀ (e : Fin 4 ≃ (Qubit × B)) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceForm (H.submatrix e e)
        (g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e)
                     (Equiv.prodCongr (Equiv.refl Qubit) e)),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaA_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded ctx H hCard hHerm hDiag hSq hConn
    hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hPassPresA hPassPresB hNoBetaA hNoBetaB hNoBetaA_G

end UpgradedMasterExports

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose


