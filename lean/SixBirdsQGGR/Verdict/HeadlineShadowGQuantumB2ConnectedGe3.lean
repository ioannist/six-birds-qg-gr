import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexCore

/-! # Literal-`QuantumContext B` Connected-$|J| \ge 3$ Strict-B2 Closure Capstone

Imports `HeadlineShadowGQuantumB2FourVertexCore` (which imports `GraphDispatch` / `SignedC4` /
`FinalBridges` / `R12GraphsExt` / `R12ClockedGraphs` / `B2R3` / `Context`) and seals the entire
connected-$|J| \ge 3$ Strict-B2 vertical slice directly from a literal `ctx : QuantumContext B`
(zero `sorry`/`admit`/`axiom`, strictly standard-3 axioms `[propext, Quot.sound, Classical.choice]`):

1. **Section 3A — Weighted Signed-$C_4$ Tilted Involution, Commutant/Anticommutant & Tilted Rank-1 Sector Kills:**
   - `tiltedGt`, `tiltedGtPerp`, `tiltedP`: real-symmetric tilted involutions `ct Z_bip + st H` on
     arbitrary weighted signed-$C_4$ (`cs^2 + sn^2 = 1`, `cs ≠ 0, sn ≠ 0`).
   - `weightedSignedC4_involution_dichotomy`: EVERY Hermitian involution in `L_H` is diagonal `±1`
     or `tiltedGt cs sn ct st` (`st ≠ 0`).
   - `weightedSignedC4_tilted_commutant_in_L` & `weightedSignedC4_tilted_anticommutant_in_L`.
   - `weightedSignedC4_tilted_rank1_kills_c_ge0`, `_kills_c_le0`, `_dual_rank1_forces_rank1_diag`.
2. **Section 3B — Weighted Signed-$C_4$ Possibility `(α)` Monomial Extraction, Tilted `W`-Commutation,
   5-Line Basis-Free Cross-Tilt Lock & Arbitrary-Depth PPT:**
   - `weightedSignedC4_alpha_tilted_W_comm_and_monomial`: 5-line `Mᵀ = M` symmetry law forcing
     `W` to commute with `Gt` AND forcing monomial qubit structure (`u0p 0 * u0p 1 = u0m 0 * u0m 1 = 0`).
   - `weightedSignedC4_cross_tilt_lock`: 5-line basis-free two-site lock forcing ALL active tilted
     Structure-I gates across sites `A` and `B` to share ONE single tilt `Gt_2 = ± Gt_1`.
   - `ctx_weightedSignedC4_tilted_twoSite_ppt` & `_not_gie`: arbitrary-depth PPT for ANY shared
     tilted `WeightedSignedC4Gauge` sector family `G.tiltedSectorP ct st`.
3. **Section 4 — Unified Literal-`ctx` Connected-$|J| \ge 3$ Master Capstone (`ctx_connected_ge3_strictB2_closed`).**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ConnectedGe3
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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 3A: Weighted Signed-$C_4$ Tilted Involution, Commutant/Anticommutant & Tilted Rank-1 Sector Kills -/

section WeightedSignedC4TiltedCore

/-- Tilted Hermitian involution `Gt(ct, st) = ct • Z_bip + st • H_{cs, sn}` on weighted signed-`C_4`. -/
def tiltedGt (cs sn ct st : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  (ct : ℂ) • weightedSignedC4Zbip + (st : ℂ) • weightedSignedC4H cs sn

/-- Orthogonal anticommuting partner `Gt^⊥(ct, st) = (-st) • Z_bip + ct • H_{cs, sn}`. -/
def tiltedGtPerp (cs sn ct st : ℝ) : CMatrix (Fin 4) (Fin 4) :=
  (-(st : ℂ)) • weightedSignedC4Zbip + (ct : ℂ) • weightedSignedC4H cs sn

/-- Tilted spectral projectors `P_0 = (1/2)(1 + Gt)`, `P_1 = (1/2)(1 - Gt)`. -/
def tiltedP (cs sn ct st : ℝ) (s : Qubit) : CMatrix (Fin 4) (Fin 4) :=
  if s = 0 then ((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt cs sn ct st)
  else ((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt cs sn ct st)

theorem tiltedP_zero (cs sn ct st : ℝ) :
    tiltedP cs sn ct st 0 = ((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt cs sn ct st) := rfl

theorem tiltedP_one (cs sn ct st : ℝ) :
    tiltedP cs sn ct st 1 = ((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt cs sn ct st) := rfl

theorem weightedSignedC4Zbip_herm : weightedSignedC4Zbip.IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, Matrix.conjTranspose_apply]

theorem weightedSignedC4Zbip_sq : weightedSignedC4Zbip * weightedSignedC4Zbip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four]

theorem weightedSignedC4Zbip_anticomm_H (cs sn : ℝ) :
    weightedSignedC4Zbip * weightedSignedC4H cs sn +
    weightedSignedC4H cs sn * weightedSignedC4Zbip = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weightedSignedC4Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]

theorem weightedSignedC4H_diag_zero (cs sn : ℝ) (i : Fin 4) :
    weightedSignedC4H cs sn i i = 0 := by
  fin_cases i <;> rfl

theorem weightedSignedC4H_transpose (cs sn : ℝ) :
    (weightedSignedC4H cs sn)ᵀ = weightedSignedC4H cs sn := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H]

theorem weightedSignedC4Zbip_transpose :
    weightedSignedC4Zbipᵀ = weightedSignedC4Zbip := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4Zbip]

/-- Every matrix `M ∈ InStrictB2L (weightedSignedC4H cs sn)` is symmetric (`Mᵀ = M`)! -/
theorem inStrictB2L_weightedSignedC4_transpose (cs sn : ℝ)
    {M : CMatrix (Fin 4) (Fin 4)} (hM : InStrictB2L (weightedSignedC4H cs sn) M) :
    Mᵀ = M := by
  rcases hM with ⟨d, γ, rfl⟩
  rw [Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_smul,
    weightedSignedC4H_transpose]

theorem tiltedGt_herm (cs sn ct st : ℝ) : (tiltedGt cs sn ct st).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [tiltedGt, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    weightedSignedC4Zbip_herm.eq, (weightedSignedC4H_herm cs sn).eq, Complex.star_def,
    Complex.conj_ofReal]

theorem tiltedGt_transpose (cs sn ct st : ℝ) : (tiltedGt cs sn ct st)ᵀ = tiltedGt cs sn ct st := by
  simp only [tiltedGt, Matrix.transpose_add, Matrix.transpose_smul, weightedSignedC4Zbip_transpose,
    weightedSignedC4H_transpose]

theorem tiltedGt_sq (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hct : ct ^ 2 + st ^ 2 = 1) :
    tiltedGt cs sn ct st * tiltedGt cs sn ct st = 1 := by
  have hAnti := weightedSignedC4Zbip_anticomm_H cs sn
  have hH2 := weightedSignedC4H_sq cs sn hcs
  have hZ2 := weightedSignedC4Zbip_sq
  have hctC : (ct : ℂ) * (ct : ℂ) + (st : ℂ) * (st : ℂ) = 1 := by
    have : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast hct
    simpa [sq] using this
  calc tiltedGt cs sn ct st * tiltedGt cs sn ct st
      = ((ct : ℂ) * (ct : ℂ)) • (weightedSignedC4Zbip * weightedSignedC4Zbip) +
        ((st : ℂ) * (st : ℂ)) • (weightedSignedC4H cs sn * weightedSignedC4H cs sn) +
        ((ct : ℂ) * (st : ℂ)) • (weightedSignedC4Zbip * weightedSignedC4H cs sn +
                                 weightedSignedC4H cs sn * weightedSignedC4Zbip) := by
          simp only [tiltedGt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_add]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = ((ct : ℂ) * (ct : ℂ) + (st : ℂ) * (st : ℂ)) • (1 : CMatrix (Fin 4) (Fin 4)) := by
          rw [hZ2, hH2, hAnti, smul_zero, add_zero, ← add_smul]
    _ = 1 := by rw [hctC, one_smul]

theorem tiltedGtPerp_herm (cs sn ct st : ℝ) : (tiltedGtPerp cs sn ct st).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [tiltedGtPerp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    weightedSignedC4Zbip_herm.eq, (weightedSignedC4H_herm cs sn).eq, star_neg, Complex.star_def,
    Complex.conj_ofReal]

theorem tiltedGtPerp_sq (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hct : ct ^ 2 + st ^ 2 = 1) :
    tiltedGtPerp cs sn ct st * tiltedGtPerp cs sn ct st = 1 := by
  have h := tiltedGt_sq cs sn (-st) ct hcs (by linarith)
  simpa only [tiltedGt, tiltedGtPerp, Complex.ofReal_neg] using h

theorem tiltedGt_anticomm_perp (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) :
    tiltedGt cs sn ct st * tiltedGtPerp cs sn ct st +
    tiltedGtPerp cs sn ct st * tiltedGt cs sn ct st = 0 := by
  have hAnti := weightedSignedC4Zbip_anticomm_H cs sn
  have hH2 := weightedSignedC4H_sq cs sn hcs
  have hZ2 := weightedSignedC4Zbip_sq
  calc tiltedGt cs sn ct st * tiltedGtPerp cs sn ct st +
        tiltedGtPerp cs sn ct st * tiltedGt cs sn ct st
      = (-(2 * (ct : ℂ) * (st : ℂ))) • (weightedSignedC4Zbip * weightedSignedC4Zbip) +
        (2 * (ct : ℂ) * (st : ℂ)) • (weightedSignedC4H cs sn * weightedSignedC4H cs sn) +
        ((ct : ℂ) * (ct : ℂ) - (st : ℂ) * (st : ℂ)) •
          (weightedSignedC4Zbip * weightedSignedC4H cs sn +
           weightedSignedC4H cs sn * weightedSignedC4Zbip) := by
        simp only [tiltedGt, tiltedGtPerp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, smul_add]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    _ = 0 := by
        rw [hZ2, hH2, hAnti, smul_zero, add_zero, ← add_smul]
        ext i j; simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring

theorem tiltedP_herm (cs sn ct st : ℝ) (s : Qubit) : (tiltedP cs sn ct st s).IsHermitian := by
  rw [Matrix.IsHermitian]
  fin_cases s <;>
    simp [tiltedP, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      (tiltedGt_herm cs sn ct st).eq]

theorem tiltedP_transpose (cs sn ct st : ℝ) (s : Qubit) :
    (tiltedP cs sn ct st s)ᵀ = tiltedP cs sn ct st s := by
  fin_cases s <;>
    simp [tiltedP, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      tiltedGt_transpose]

theorem tiltedP_idem (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hct : ct ^ 2 + st ^ 2 = 1)
    (s : Qubit) :
    tiltedP cs sn ct st s * tiltedP cs sn ct st s = tiltedP cs sn ct st s := by
  have hSq := tiltedGt_sq cs sn ct st hcs hct
  fin_cases s
  · change tiltedP cs sn ct st 0 * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0
    rw [tiltedP_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  · change tiltedP cs sn ct st 1 * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1
    rw [tiltedP_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring

theorem tiltedP_orth (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hct : ct ^ 2 + st ^ 2 = 1)
    (s t : Qubit) (hst : s ≠ t) :
    tiltedP cs sn ct st s * tiltedP cs sn ct st t = 0 := by
  have hSq := tiltedGt_sq cs sn ct st hcs hct
  fin_cases s <;> fin_cases t
  · exact absurd rfl hst
  · change tiltedP cs sn ct st 0 * tiltedP cs sn ct st 1 = 0
    rw [tiltedP_zero, tiltedP_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · change tiltedP cs sn ct st 1 * tiltedP cs sn ct st 0 = 0
    rw [tiltedP_one, tiltedP_zero]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hSq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  · exact absurd rfl hst

theorem tiltedP_sum (cs sn ct st : ℝ) :
    tiltedP cs sn ct st 0 + tiltedP cs sn ct st 1 = 1 := by
  rw [tiltedP_zero, tiltedP_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast; ring

theorem tiltedGt_in_L (cs sn ct st : ℝ) :
    InStrictB2L (weightedSignedC4H cs sn) (tiltedGt cs sn ct st) := by
  refine ⟨fun i => (ct : ℂ) * (![1, 1, -1, -1] : Fin 4 → ℂ) i, (st : ℂ), ?_⟩
  ext i j
  simp only [tiltedGt, weightedSignedC4Zbip, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h]

theorem tiltedGtPerp_in_L (cs sn ct st : ℝ) :
    InStrictB2L (weightedSignedC4H cs sn) (tiltedGtPerp cs sn ct st) := by
  have h := tiltedGt_in_L cs sn (-st) ct
  simpa only [tiltedGt, tiltedGtPerp, Complex.ofReal_neg] using h

/-- **Exact Classification of EVERY Hermitian Involution in `L_{cs, sn}` (`weightedSignedC4_involution_dichotomy`):**
Every Hermitian involution `G ∈ InStrictB2L (weightedSignedC4H cs sn)` (`cs^2 + sn^2 = 1`, `cs ≠ 0`, `sn ≠ 0`)
is EITHER diagonal `±1`, OR `tiltedGt cs sn ct st` for real `(ct, st)` with `ct^2 + st^2 = 1, st ≠ 0`! -/
theorem weightedSignedC4_involution_dichotomy
    (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (G : CMatrix (Fin 4) (Fin 4))
    (hG_L : InStrictB2L (weightedSignedC4H cs sn) G)
    (hG_herm : G.IsHermitian) (hG_sq : G * G = 1) :
    (∃ s : Fin 4 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ G = Matrix.diagonal (fun i => (s i : ℂ))) ∨
    (∃ ct st : ℝ, ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧ G = tiltedGt cs sn ct st) := by
  let H := weightedSignedC4H cs sn
  rcases hG_L with ⟨d, γ, hG_eq⟩
  -- Since `G` is Hermitian and `H` is real symmetric with zero diagonal, `d i` and `γ` are real!
  have hd_real : ∀ i : Fin 4, star (d i) = d i := fun i => by
    have h := congrFun (congrFun hG_herm.eq i) i
    rw [hG_eq] at h
    simpa [H, weightedSignedC4H_diag_zero, Matrix.conjTranspose_apply] using h
  have hγ_real : star γ = γ := by
    have h := congrFun (congrFun hG_herm.eq 2) 0
    rw [hG_eq] at h
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      show (0 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, zero_add,
      smul_eq_mul, star_mul', weightedSignedC4H, Complex.star_def, Complex.conj_ofReal] at h
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    exact mul_right_cancel₀ hcsC h
  by_cases hγ0 : γ = 0
  · left
    refine ⟨fun i => (d i).re, fun i => ?_, ?_⟩
    · have hsq := congrFun (congrFun hG_sq i) i
      rw [hG_eq, hγ0, zero_smul, add_zero] at hsq
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte] at hsq
      have hre : ((d i).re : ℂ) = d i := Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hd_real i)
      have hsqR : (d i).re ^ 2 = 1 := by
        have h1 : (((d i).re ^ 2 : ℝ) : ℂ) = 1 := by push_cast; rw [sq, hre]; exact hsq
        exact_mod_cast h1
      exact sq_eq_one_iff.mp hsqR
    · rw [hG_eq, hγ0, zero_smul, add_zero]
      congr 1; ext i
      exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hd_real i)).symm
  · right
    -- Off-diagonal of `G * G = 1` on the 4 edges `(0,2), (0,3), (1,2), (1,3)` gives `d i + d j = 0`!
    have hEdgeSum : ∀ (i j : Fin 4), i ≠ j → H i j ≠ 0 → d i + d j = 0 := by
      intro i j hij hHij
      have hsq := congrFun (congrFun hG_sq i) j
      rw [hG_eq] at hsq
      have hH2 := weightedSignedC4H_sq cs sn hcs
      have hExp : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) =
          Matrix.diagonal (fun k => d k * d k) + (γ * γ) • (1 : CMatrix (Fin 4) (Fin 4)) +
          γ • (Matrix.diagonal d * H + H * Matrix.diagonal d) := by
        have hH2' : H * H = 1 := hH2
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.diagonal_mul_diagonal, hH2', smul_add]
        ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]; ring
      rw [hExp] at hsq
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        if_neg hij, smul_eq_mul, mul_zero, zero_add, Matrix.diagonal_mul, Matrix.mul_diagonal] at hsq
      have hFact : γ * (d i + d j) * H i j = 0 := by linear_combination hsq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right hHij)).resolve_left hγ0
    have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
    have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
    have h02 : d 0 + d 2 = 0 := hEdgeSum 0 2 (by decide) (by simpa [H, weightedSignedC4H] using hcsC)
    have h03 : d 0 + d 3 = 0 := hEdgeSum 0 3 (by decide) (by simpa [H, weightedSignedC4H] using hsnC)
    have h12 : d 1 + d 2 = 0 := hEdgeSum 1 2 (by decide) (by simpa [H, weightedSignedC4H] using neg_ne_zero.mpr hsnC)
    let ct : ℝ := (d 0).re
    let st : ℝ := γ.re
    have hd0 : (ct : ℂ) = d 0 := Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hd_real 0)
    have hγC : (st : ℂ) = γ := Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hγ_real)
    have hst_ne : st ≠ 0 := fun h0 => hγ0 (by rw [← hγC, h0, Complex.ofReal_zero])
    have hG_tilted : G = tiltedGt cs sn ct st := by
      rw [hG_eq]; ext i j
      simp only [tiltedGt, weightedSignedC4Zbip, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, hγC]
      fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H] <;>
        try (first | linear_combination -hd0 | linear_combination -hd0 - h02 + h12 |
                linear_combination hd0 + h02 | linear_combination hd0 + h03)
    have hct_sq : ct ^ 2 + st ^ 2 = 1 := by
      have h00 := congrFun (congrFun hG_sq 0) 0
      rw [hG_tilted] at h00
      have hcsC2 : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mul_apply,
        Fin.sum_univ_four] at h00
      have hC : ((ct ^ 2 + st ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast
        linear_combination h00 - (st : ℂ) ^ 2 * hcsC2
      exact_mod_cast hC
    exact ⟨ct, st, hct_sq, hst_ne, hG_tilted⟩

/-- **5-Line Tilted Commutant in `L_{cs, sn}` (`weightedSignedC4_tilted_commutant_in_L`):**
Every `M ∈ InStrictB2L (weightedSignedC4H cs sn)` commuting with `Gt = tiltedGt cs sn ct st` (`st ≠ 0`)
equals `α • Pp_t + β • Pm_t`! -/
theorem weightedSignedC4_tilted_commutant_in_L
    (cs sn ct st : ℝ) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0) (hst_ne : st ≠ 0)
    (M : CMatrix (Fin 4) (Fin 4))
    (hM_L : InStrictB2L (weightedSignedC4H cs sn) M)
    (hComm : M * tiltedGt cs sn ct st = tiltedGt cs sn ct st * M) :
    ∃ α β : ℂ, M = α • tiltedP cs sn ct st 0 + β • tiltedP cs sn ct st 1 := by
  let H := weightedSignedC4H cs sn
  rcases hM_L with ⟨d, γ, hM_eq⟩
  have hDiff : M * tiltedGt cs sn ct st - tiltedGt cs sn ct st * M = 0 := sub_eq_zero.mpr hComm
  have hEdge : ∀ (i j : Fin 4), (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → H i j ≠ 0 →
      (st : ℂ) * (d i - d j) - 2 * (ct : ℂ) * γ = 0 := by
    intro i j hi hj hHij
    have hE := congrFun (congrFun hDiff i) j
    rw [hM_eq] at hE
    have hAnti := weightedSignedC4Zbip_anticomm_H cs sn
    have hZ_i : weightedSignedC4Zbip i i = 1 := by rcases hi with rfl | rfl <;> rfl
    have hZ_j : weightedSignedC4Zbip j j = -1 := by rcases hj with rfl | rfl <;> rfl
    have hMul : (Matrix.diagonal d + γ • H) * tiltedGt cs sn ct st -
        tiltedGt cs sn ct st * (Matrix.diagonal d + γ • H) =
        (st : ℂ) • (Matrix.diagonal d * H - H * Matrix.diagonal d) +
        ((ct : ℂ) * γ) • (H * weightedSignedC4Zbip - weightedSignedC4Zbip * H) := by
      simp only [tiltedGt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, weightedSignedC4Zbip,
        smul_eq_mul]
      by_cases hab : a = b <;> simp [hab] <;> ring
    rw [hMul] at hE
    have hZH : (H * weightedSignedC4Zbip - weightedSignedC4Zbip * H) i j = -2 * H i j := by
      have h1 : (H * weightedSignedC4Zbip) i j = H i j * weightedSignedC4Zbip j j := by
        simp [weightedSignedC4Zbip, Matrix.mul_diagonal]
      have h2 : (weightedSignedC4Zbip * H) i j = weightedSignedC4Zbip i i * H i j := by
        simp [weightedSignedC4Zbip, Matrix.diagonal_mul]
      simp only [Matrix.sub_apply, h1, h2, hZ_i, hZ_j]; ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, hZH, Matrix.zero_apply, smul_eq_mul] at hE
    have hFact : ((st : ℂ) * (d i - d j) - 2 * (ct : ℂ) * γ) * H i j = 0 := by
      linear_combination hE
    exact (mul_eq_zero.mp hFact).resolve_right hHij
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  have hstC : (st : ℂ) ≠ 0 := by exact_mod_cast hst_ne
  have h02 := hEdge 0 2 (Or.inl rfl) (Or.inl rfl) (by simpa [H, weightedSignedC4H] using hcsC)
  have h03 := hEdge 0 3 (Or.inl rfl) (Or.inr rfl) (by simpa [H, weightedSignedC4H] using hsnC)
  have h12 := hEdge 1 2 (Or.inr rfl) (Or.inl rfl) (by simpa [H, weightedSignedC4H] using neg_ne_zero.mpr hsnC)
  have hd01 : d 0 = d 1 := by
    have h : (st : ℂ) * (d 0 - d 1) = 0 := by linear_combination h02 - h12
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hstC)
  have hd23 : d 2 = d 3 := by
    have h : (st : ℂ) * (d 3 - d 2) = 0 := by linear_combination h02 - h03
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hstC)).symm
  let cI : ℂ := (d 0 + d 2) / 2
  let cG : ℂ := γ * (st : ℂ)⁻¹
  refine ⟨cI + cG, cI - cG, ?_⟩
  rw [hM_eq, tiltedP_zero, tiltedP_one]; ext i j
  simp only [tiltedGt, weightedSignedC4Zbip,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul, cI, cG]
  have hstInv : (st : ℂ)⁻¹ * (st : ℂ) = 1 := inv_mul_cancel₀ hstC
  have hDiffD : (d 0 - d 2) / 2 = (ct : ℂ) * (γ * (st : ℂ)⁻¹) := by
    have h1 : (st : ℂ) * ((d 0 - d 2) / 2 - (ct : ℂ) * (γ * (st : ℂ)⁻¹)) = 0 := by
      linear_combination (1 / 2 : ℂ) * h02 - (ct : ℂ) * γ * hstInv
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hstC)
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H] <;>
    try (
      first
      | linear_combination hDiffD
      | linear_combination -hd01 + hDiffD
      | linear_combination -hDiffD
      | linear_combination -hd23 - hDiffD
      | linear_combination -γ * (cs : ℂ) * hstInv
      | linear_combination -γ * (sn : ℂ) * hstInv
      | linear_combination γ * (sn : ℂ) * hstInv)

/-- **8-Line Zero-Division Tilted Anticommutant in `L_{cs, sn}` (`weightedSignedC4_tilted_anticommutant_in_L`):**
Every `M ∈ InStrictB2L (weightedSignedC4H cs sn)` anticommuting with `Gt = tiltedGt cs sn ct st`
(`ct^2 + st^2 = 1`, `st ≠ 0`, NO assumption on `ct`!) equals **`λ • tiltedGtPerp cs sn ct st`**! -/
theorem weightedSignedC4_tilted_anticommutant_in_L
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (M : CMatrix (Fin 4) (Fin 4))
    (hM_L : InStrictB2L (weightedSignedC4H cs sn) M)
    (hAnti : M * tiltedGt cs sn ct st + tiltedGt cs sn ct st * M = 0) :
    ∃ lam : ℂ, M = lam • tiltedGtPerp cs sn ct st := by
  let H := weightedSignedC4H cs sn
  rcases hM_L with ⟨d, γ, hM_eq⟩
  have hH2 := weightedSignedC4H_sq cs sn hcs
  have hZAnti := weightedSignedC4Zbip_anticomm_H cs sn
  have hExp : M * tiltedGt cs sn ct st + tiltedGt cs sn ct st * M =
      (2 * (ct : ℂ)) • (Matrix.diagonal d * weightedSignedC4Zbip) +
      (2 * (st : ℂ) * γ) • (1 : CMatrix (Fin 4) (Fin 4)) +
      (st : ℂ) • (Matrix.diagonal d * H + H * Matrix.diagonal d) := by
    rw [hM_eq]
    calc (Matrix.diagonal d + γ • H) * tiltedGt cs sn ct st +
          tiltedGt cs sn ct st * (Matrix.diagonal d + γ • H)
        = (ct : ℂ) • (Matrix.diagonal d * weightedSignedC4Zbip + weightedSignedC4Zbip * Matrix.diagonal d) +
          (st : ℂ) • (Matrix.diagonal d * H + H * Matrix.diagonal d) +
          ((ct : ℂ) * γ) • (H * weightedSignedC4Zbip + weightedSignedC4Zbip * H) +
          (2 * (st : ℂ) * γ) • (H * H) := by
            simp only [tiltedGt, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_add]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = (2 * (ct : ℂ)) • (Matrix.diagonal d * weightedSignedC4Zbip) +
          (2 * (st : ℂ) * γ) • (1 : CMatrix (Fin 4) (Fin 4)) +
          (st : ℂ) • (Matrix.diagonal d * H + H * Matrix.diagonal d) := by
            have hCommDZ : weightedSignedC4Zbip * Matrix.diagonal d = Matrix.diagonal d * weightedSignedC4Zbip := by
              ext i j; simp [weightedSignedC4Zbip, Matrix.mul_diagonal]
              by_cases h : i = j <;> simp [h, mul_comm]
            have hZAnti' : H * weightedSignedC4Zbip + weightedSignedC4Zbip * H = 0 := by
              rw [add_comm]; exact hZAnti
            rw [hCommDZ, hZAnti', hH2, smul_zero, add_zero]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hExp] at hAnti
  have hEdge : ∀ (i j : Fin 4), i ≠ j → H i j ≠ 0 → d i + d j = 0 := by
    intro i j hij hHij
    have hE := congrFun (congrFun hAnti i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      weightedSignedC4Zbip, Matrix.diagonal_apply, Matrix.one_apply, if_neg hij, Matrix.zero_apply,
      smul_eq_mul, mul_zero] at hE
    have hFact : (st : ℂ) * (d i + d j) * H i j = 0 := by linear_combination hE
    have hstC : (st : ℂ) ≠ 0 := by exact_mod_cast hst_ne
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_right hHij)).resolve_left hstC
  have hcsC : (cs : ℂ) ≠ 0 := by exact_mod_cast hcs_ne
  have hsnC : (sn : ℂ) ≠ 0 := by exact_mod_cast hsn_ne
  have h02 : d 0 + d 2 = 0 := hEdge 0 2 (by decide) (by simpa [H, weightedSignedC4H] using hcsC)
  have h03 : d 0 + d 3 = 0 := hEdge 0 3 (by decide) (by simpa [H, weightedSignedC4H] using hsnC)
  have h12 : d 1 + d 2 = 0 := hEdge 1 2 (by decide) (by simpa [H, weightedSignedC4H] using neg_ne_zero.mpr hsnC)
  have hDiag0 : (ct : ℂ) * d 0 + (st : ℂ) * γ = 0 := by
    have h00 := congrFun (congrFun hAnti 0) 0
    simp [weightedSignedC4Zbip, H, weightedSignedC4H_diag_zero] at h00
    linear_combination (1 / 2 : ℂ) * h00
  have hctC : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast hct
  let lam : ℂ := -(st : ℂ) * d 0 + (ct : ℂ) * γ
  refine ⟨lam, ?_⟩
  rw [hM_eq]; ext i j
  simp only [tiltedGtPerp, weightedSignedC4Zbip, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul, lam]
  have hd0_eq : d 0 = -(st : ℂ) * (-(st : ℂ) * d 0 + (ct : ℂ) * γ) := by
    linear_combination -d 0 * hctC + (ct : ℂ) * hDiag0
  have hγ_eq : γ = (ct : ℂ) * (-(st : ℂ) * d 0 + (ct : ℂ) * γ) := by
    linear_combination -γ * hctC + (st : ℂ) * hDiag0
  fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H] <;>
    try (first
    | linear_combination hd0_eq
    | linear_combination hd0_eq - h02 + h12
    | linear_combination -hd0_eq + h02
    | linear_combination -hd0_eq + h03
    | linear_combination (cs : ℂ) * hγ_eq
    | linear_combination (sn : ℂ) * hγ_eq)

/-- Real orthogonal `4 × 2` isometric basis for `tiltedP cs sn ct st 0` (`ca^2 - sa^2 = ct, 2 ca sa = st`)! -/
def tiltedBasisP (cs sn ca sa : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => (ca : ℂ) | 1, 1 => (ca : ℂ)
    | 2, 0 => ((sa * cs : ℝ) : ℂ) | 2, 1 => ((-(sa * sn) : ℝ) : ℂ)
    | 3, 0 => ((sa * sn : ℝ) : ℂ) | 3, 1 => ((sa * cs : ℝ) : ℂ)
    | _, _ => 0

/-- Real orthogonal `4 × 2` isometric basis for `tiltedP cs sn ct st 1`! -/
def tiltedBasisM (cs sn ca sa : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => (-(sa : ℂ)) | 1, 1 => (-(sa : ℂ))
    | 2, 0 => ((ca * cs : ℝ) : ℂ) | 2, 1 => ((-(ca * sn) : ℝ) : ℂ)
    | 3, 0 => ((ca * sn : ℝ) : ℂ) | 3, 1 => ((ca * cs : ℝ) : ℂ)
    | _, _ => 0

/-- Given `(ct, st)` on `S¹` with `st ≠ 0`, construct half-angle `(ca, sa)` with
`ca^2 + sa^2 = 1`, `ca^2 - sa^2 = ct`, `2 * ca * sa = st`, `ca ≠ 0`, `sa ≠ 0`! -/
theorem exists_half_angle (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0) :
    ∃ ca sa : ℝ, ca ^ 2 + sa ^ 2 = 1 ∧ ca ^ 2 - sa ^ 2 = ct ∧ 2 * ca * sa = st ∧
      ca ≠ 0 ∧ sa ≠ 0 := by
  have hct_le1 : ct ≤ 1 := by nlinarith [sq_nonneg (ct - 1), sq_nonneg st]
  have hct_ge : -1 ≤ ct := by nlinarith [sq_nonneg (ct + 1), sq_nonneg st]
  have h1p : 0 < (1 + ct) / 2 := by
    have hgt : -1 < ct := lt_of_le_of_ne hct_ge (fun h => hst_ne (by nlinarith [h.symm]))
    linarith
  have h1m : 0 < (1 - ct) / 2 := by
    have hlt : ct < 1 := lt_of_le_of_ne hct_le1 (fun h => hst_ne (by nlinarith))
    linarith
  let ca : ℝ := Real.sqrt ((1 + ct) / 2)
  let sa0 : ℝ := Real.sqrt ((1 - ct) / 2)
  let sa : ℝ := if 0 ≤ st then sa0 else -sa0
  have hca2 : ca ^ 2 = (1 + ct) / 2 := Real.sq_sqrt h1p.le
  have hsa02 : sa0 ^ 2 = (1 - ct) / 2 := Real.sq_sqrt h1m.le
  have hsa2 : sa ^ 2 = (1 - ct) / 2 := by
    dsimp [sa]; split_ifs <;> simp [hsa02]
  have hca_ne : ca ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hsa0_pos : 0 < sa0 := Real.sqrt_pos.mpr h1m
  have hsa_ne : sa ≠ 0 := by dsimp [sa]; split_ifs <;> linarith
  have hProd : 2 * ca * sa0 = |st| := by
    have hnn : 0 ≤ 2 * ca * sa0 := by positivity
    have hsq : (2 * ca * sa0) ^ 2 = |st| ^ 2 := by
      rw [sq_abs]
      have : (2 * ca * sa0) ^ 2 = 4 * ca ^ 2 * sa0 ^ 2 := by ring
      rw [this, hca2, hsa02]; linarith
    exact (sq_eq_sq₀ hnn (abs_nonneg _)).mp hsq
  have h2cs : 2 * ca * sa = st := by
    dsimp [sa]
    split_ifs with hst
    · rw [hProd, abs_of_nonneg hst]
    · have hlt : st < 0 := not_le.mp hst
      calc 2 * ca * -sa0 = -(2 * ca * sa0) := by ring
        _ = -|st| := by rw [hProd]
        _ = st := by rw [abs_of_neg hlt, neg_neg]
  exact ⟨ca, sa, by linarith, by linarith, h2cs, hca_ne, hsa_ne⟩

theorem tiltedBasisP_mul_ct (cs sn ct st ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (h1 : ca ^ 2 + sa ^ 2 = 1) (h2 : ca ^ 2 - sa ^ 2 = ct) (h3 : 2 * ca * sa = st) :
    tiltedBasisP cs sn ca sa * (tiltedBasisP cs sn ca sa)ᴴ = tiltedP cs sn ct st 0 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have h1C : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (ca : ℂ) ^ 2 - (sa : ℂ) ^ 2 = (ct : ℂ) := by exact_mod_cast h2
  have h3C : 2 * (ca : ℂ) * (sa : ℂ) = (st : ℂ) := by exact_mod_cast h3
  rw [tiltedP_zero]; ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [tiltedBasisP, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    try (
      first
      | linear_combination (1 / 2 : ℂ) * h1C + (1 / 2 : ℂ) * h2C
      | linear_combination (1 / 2 : ℂ) * (cs : ℂ) * h3C
      | linear_combination (1 / 2 : ℂ) * (sn : ℂ) * h3C
      | linear_combination -(1 / 2 : ℂ) * (sn : ℂ) * h3C
      | linear_combination (sa : ℂ) ^ 2 * hcsC + (1 / 2 : ℂ) * h1C - (1 / 2 : ℂ) * h2C
      | ring))

theorem tiltedBasisM_mul_ct (cs sn ct st ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (h1 : ca ^ 2 + sa ^ 2 = 1) (h2 : ca ^ 2 - sa ^ 2 = ct) (h3 : 2 * ca * sa = st) :
    tiltedBasisM cs sn ca sa * (tiltedBasisM cs sn ca sa)ᴴ = tiltedP cs sn ct st 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have h1C : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (ca : ℂ) ^ 2 - (sa : ℂ) ^ 2 = (ct : ℂ) := by exact_mod_cast h2
  have h3C : 2 * (ca : ℂ) * (sa : ℂ) = (st : ℂ) := by exact_mod_cast h3
  rw [tiltedP_one]; ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [tiltedBasisM, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    try (
      first
      | linear_combination (1 / 2 : ℂ) * h1C - (1 / 2 : ℂ) * h2C
      | linear_combination (1 / 2 : ℂ) * (cs : ℂ) * h3C
      | linear_combination (1 / 2 : ℂ) * (sn : ℂ) * h3C
      | linear_combination -(1 / 2 : ℂ) * (sn : ℂ) * h3C
      | linear_combination (ca : ℂ) ^ 2 * hcsC + (1 / 2 : ℂ) * h1C + (1 / 2 : ℂ) * h2C
      | ring))

theorem tiltedBasisP_ct_mul (cs sn ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (h1 : ca ^ 2 + sa ^ 2 = 1) :
    (tiltedBasisP cs sn ca sa)ᴴ * tiltedBasisP cs sn ca sa = 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have h1C : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [tiltedBasisP, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
    try linear_combination h1C + (sa : ℂ) ^ 2 * hcsC
    try ring)

theorem tiltedBasisM_ct_mul (cs sn ca sa : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (h1 : ca ^ 2 + sa ^ 2 = 1) :
    (tiltedBasisM cs sn ca sa)ᴴ * tiltedBasisM cs sn ca sa = 1 := by
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have h1C : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [tiltedBasisM, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
    try linear_combination h1C + (ca : ℂ) ^ 2 * hcsC
    try ring)

/-- **Tilted Rank-1 Sector Kill (`c * st ≥ 0` in `tiltedP 0`):**
On `weightedSignedC4H cs sn` (`cs^2 + sn^2 = 1`, `cs ≠ 0, sn ≠ 0`) with ANY tilted `Gt = ct Z_bip + st H`
(`ct^2 + st^2 = 1, st ≠ 0`): if `D = diag(d) + c • H` (`d ≥ 0, ∑ d = 1`) has `c * st ≥ 0` and
`Pp_t * D * Pp_t = ketBra u u` (rank `≤ 1`), then `c = 0` AND `∀ i ≠ j, d i * d j = 0`! -/
theorem weightedSignedC4_tilted_rank1_kills_c_ge0
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (d : Fin 4 → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (_hd_sum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (hcst : 0 ≤ c * st)
    (u : Fin 4 → ℂ)
    (hRank1 : tiltedP cs sn ct st 0 *
      (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • weightedSignedC4H cs sn) *
      tiltedP cs sn ct st 0 = ketBra u u) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) := by
  obtain ⟨ca, sa, h1, h2, h3, hca_ne, hsa_ne⟩ := exists_half_angle ct st hct hst_ne
  let Q := tiltedBasisP cs sn ca sa
  have hQQh : Q * Qᴴ = tiltedP cs sn ct st 0 := tiltedBasisP_mul_ct cs sn ct st ca sa hcs h1 h2 h3
  have hQhQ : Qᴴ * Q = 1 := tiltedBasisP_ct_mul cs sn ca sa hcs h1
  let D := Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • weightedSignedC4H cs sn
  let M : Matrix (Fin 2) (Fin 2) ℂ := Qᴴ * D * Q
  let v : Fin 2 → ℂ := Qᴴ.mulVec u
  have hM_rank1 : M = ketBra v v := by
    have h1' : Qᴴ * (tiltedP cs sn ct st 0 * D * tiltedP cs sn ct st 0) * Q = M := by
      calc Qᴴ * (tiltedP cs sn ct st 0 * D * tiltedP cs sn ct st 0) * Q
          = (Qᴴ * Q) * Qᴴ * D * Q * (Qᴴ * Q) := by rw [← hQQh]; simp only [Matrix.mul_assoc]
        _ = M := by rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
    rw [← h1', hRank1]
    ext a b
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, v, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.conjTranspose_apply, star_star]; ring
  have hDet0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    rw [hM_rank1]; simp [ketBra, Matrix.vecMulVec_apply]; ring
  -- Exact closed form of the 4 entries of `M = Qᴴ * D * Q`!
  have hM00 : M 0 0 = ((ca ^ 2 * d 0 + sa ^ 2 * (cs ^ 2 * d 2 + sn ^ 2 * d 3) + c * st : ℝ) : ℂ) := by
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have h3C : 2 * (ca : ℂ) * (sa : ℂ) = (st : ℂ) := by exact_mod_cast h3
    simp [M, Q, D, tiltedBasisP, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (c : ℂ) * (st : ℂ) * hcsC + (c : ℂ) * ((cs : ℂ) ^ 2 + (sn : ℂ) ^ 2) * h3C
  have hM11 : M 1 1 = ((ca ^ 2 * d 1 + sa ^ 2 * (sn ^ 2 * d 2 + cs ^ 2 * d 3) + c * st : ℝ) : ℂ) := by
    have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have h3C : 2 * (ca : ℂ) * (sa : ℂ) = (st : ℂ) := by exact_mod_cast h3
    simp [M, Q, D, tiltedBasisP, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    linear_combination (c : ℂ) * (st : ℂ) * hcsC + (c : ℂ) * ((cs : ℂ) ^ 2 + (sn : ℂ) ^ 2) * h3C
  have hM01 : M 0 1 = ((sa ^ 2 * cs * sn * (d 3 - d 2) : ℝ) : ℂ) := by
    simp [M, Q, D, tiltedBasisP, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hM10 : M 1 0 = ((sa ^ 2 * cs * sn * (d 3 - d 2) : ℝ) : ℂ) := by
    simp [M, Q, D, tiltedBasisP, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [hM00, hM11, hM01, hM10] at hDet0
  have hDetR :
      (ca ^ 2 * d 0 + sa ^ 2 * (cs ^ 2 * d 2 + sn ^ 2 * d 3) + c * st) *
      (ca ^ 2 * d 1 + sa ^ 2 * (sn ^ 2 * d 2 + cs ^ 2 * d 3) + c * st) -
      (sa ^ 2 * cs * sn * (d 3 - d 2)) ^ 2 = 0 := by
    have hC : (((ca ^ 2 * d 0 + sa ^ 2 * (cs ^ 2 * d 2 + sn ^ 2 * d 3) + c * st) *
        (ca ^ 2 * d 1 + sa ^ 2 * (sn ^ 2 * d 2 + cs ^ 2 * d 3) + c * st) -
        (sa ^ 2 * cs * sn * (d 3 - d 2)) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast at hDet0 ⊢
      linear_combination hDet0
    exact_mod_cast hC
  have hIdent :
      (ca ^ 2 * d 0 + sa ^ 2 * (cs ^ 2 * d 2 + sn ^ 2 * d 3) + c * st) *
      (ca ^ 2 * d 1 + sa ^ 2 * (sn ^ 2 * d 2 + cs ^ 2 * d 3) + c * st) -
      (sa ^ 2 * cs * sn * (d 3 - d 2)) ^ 2 =
      ca ^ 4 * (d 0 * d 1) +
      sa ^ 4 * (cs ^ 2 + sn ^ 2) ^ 2 * (d 2 * d 3) +
      ca ^ 2 * sa ^ 2 * cs ^ 2 * (d 0 * d 3 + d 1 * d 2) +
      ca ^ 2 * sa ^ 2 * sn ^ 2 * (d 0 * d 2 + d 1 * d 3) +
      (c * st) * (ca ^ 2 * (d 0 + d 1) + sa ^ 2 * (cs ^ 2 + sn ^ 2) * (d 2 + d 3)) +
      (c * st) ^ 2 := by ring
  rw [hIdent, hcs, one_pow, mul_one, mul_one] at hDetR
  have hca4 : 0 < ca ^ 4 := by positivity
  have hsa4 : 0 < sa ^ 4 := by positivity
  have hcs2 : 0 < ca ^ 2 * sa ^ 2 * cs ^ 2 := by positivity
  have hsn2 : 0 < ca ^ 2 * sa ^ 2 * sn ^ 2 := by positivity
  have ht1 : 0 ≤ ca ^ 4 * (d 0 * d 1) := by have := hd_nn 0; have := hd_nn 1; positivity
  have ht2 : 0 ≤ sa ^ 4 * (d 2 * d 3) := by have := hd_nn 2; have := hd_nn 3; positivity
  have ht3 : 0 ≤ ca ^ 2 * sa ^ 2 * cs ^ 2 * (d 0 * d 3 + d 1 * d 2) := by
    have := hd_nn 0; have := hd_nn 1; have := hd_nn 2; have := hd_nn 3; positivity
  have ht4 : 0 ≤ ca ^ 2 * sa ^ 2 * sn ^ 2 * (d 0 * d 2 + d 1 * d 3) := by
    have := hd_nn 0; have := hd_nn 1; have := hd_nn 2; have := hd_nn 3; positivity
  have ht5 : 0 ≤ (c * st) * (ca ^ 2 * (d 0 + d 1) + sa ^ 2 * (d 2 + d 3)) := by
    have := hd_nn 0; have := hd_nn 1; have := hd_nn 2; have := hd_nn 3; positivity
  have ht6 : 0 ≤ (c * st) ^ 2 := sq_nonneg _
  have hcst0 : c * st = 0 := sq_eq_zero_iff.mp (by linarith)
  have hc0 : c = 0 := (mul_eq_zero.mp hcst0).resolve_right hst_ne
  have hd01 : d 0 * d 1 = 0 := (mul_eq_zero.mp (by linarith : ca ^ 4 * (d 0 * d 1) = 0)).resolve_left hca4.ne'
  have hd23 : d 2 * d 3 = 0 := (mul_eq_zero.mp (by linarith : sa ^ 4 * (d 2 * d 3) = 0)).resolve_left hsa4.ne'
  have hd03_12 : d 0 * d 3 + d 1 * d 2 = 0 :=
    (mul_eq_zero.mp (by linarith : ca ^ 2 * sa ^ 2 * cs ^ 2 * (d 0 * d 3 + d 1 * d 2) = 0)).resolve_left hcs2.ne'
  have hd02_13 : d 0 * d 2 + d 1 * d 3 = 0 :=
    (mul_eq_zero.mp (by linarith : ca ^ 2 * sa ^ 2 * sn ^ 2 * (d 0 * d 2 + d 1 * d 3) = 0)).resolve_left hsn2.ne'
  have hnn03 : 0 ≤ d 0 * d 3 := mul_nonneg (hd_nn 0) (hd_nn 3)
  have hnn12 : 0 ≤ d 1 * d 2 := mul_nonneg (hd_nn 1) (hd_nn 2)
  have hnn02 : 0 ≤ d 0 * d 2 := mul_nonneg (hd_nn 0) (hd_nn 2)
  have hnn13 : 0 ≤ d 1 * d 3 := mul_nonneg (hd_nn 1) (hd_nn 3)
  have hd03 : d 0 * d 3 = 0 := by linarith
  have hd12 : d 1 * d 2 = 0 := by linarith
  have hd02 : d 0 * d 2 = 0 := by linarith
  have hd13 : d 1 * d 3 = 0 := by linarith
  refine ⟨hc0, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact hd01
    | exact hd02
    | exact hd03
    | exact hd12
    | exact hd13
    | exact hd23
    | (rw [mul_comm]; first | exact hd01 | exact hd02 | exact hd03 | exact hd12 | exact hd13 | exact hd23)

/-- **Tilted Rank-1 Sector Kill (`c * st ≤ 0` in `tiltedP 1`):**
Symmetrically, `Pm_t * D * Pm_t = ketBra z z` with `c * st ≤ 0` forces `c = 0 ∧ ∀ i ≠ j, d i * d j = 0`! -/
theorem weightedSignedC4_tilted_rank1_kills_c_le0
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (d : Fin 4 → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (hd_sum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (hcst : c * st ≤ 0)
    (z : Fin 4 → ℂ)
    (hRank1 : tiltedP cs sn ct st 1 *
      (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • weightedSignedC4H cs sn) *
      tiltedP cs sn ct st 1 = ketBra z z) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) := by
  have hP1 : tiltedP cs sn ct st 1 = tiltedP cs sn (-ct) (-st) 0 := by
    rw [tiltedP_one, tiltedP_zero]; ext i j
    simp only [tiltedGt, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Complex.ofReal_neg, smul_eq_mul]
    ring
  rw [hP1] at hRank1
  exact weightedSignedC4_tilted_rank1_kills_c_ge0 cs sn (-ct) (-st) hcs hcs_ne hsn_ne
    (by linarith) (neg_ne_zero.mpr hst_ne) d hd_nn hd_sum c (by linarith) z hRank1

/-- **Tilted Dual Rank-1 Kill (arbitrary sign of `c`):** -/
theorem weightedSignedC4_tilted_dual_rank1_forces_rank1_diag
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (d : Fin 4 → ℝ) (hd_nn : ∀ i, 0 ≤ d i) (hd_sum : ∑ i : Fin 4, d i = 1)
    (c : ℝ) (u z : Fin 4 → ℂ)
    (hRank1P : tiltedP cs sn ct st 0 *
      (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • weightedSignedC4H cs sn) *
      tiltedP cs sn ct st 0 = ketBra u u)
    (hRank1M : tiltedP cs sn ct st 1 *
      (Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • weightedSignedC4H cs sn) *
      tiltedP cs sn ct st 1 = ketBra z z) :
    c = 0 ∧ (∀ i j : Fin 4, i ≠ j → d i * d j = 0) := by
  rcases le_total 0 (c * st) with hge | hle
  · exact weightedSignedC4_tilted_rank1_kills_c_ge0 cs sn ct st hcs hcs_ne hsn_ne hct hst_ne
      d hd_nn hd_sum c hge u hRank1P
  · exact weightedSignedC4_tilted_rank1_kills_c_le0 cs sn ct st hcs hcs_ne hsn_ne hct hst_ne
      d hd_nn hd_sum c hle z hRank1M

end WeightedSignedC4TiltedCore

/-! ### Section 3B: Weighted Signed-$C_4$ Tilted `Mᵀ = M` Symmetry Law, Basis-Free Cross-Tilt Lock & Arbitrary-Depth PPT -/

section WeightedSignedC4CrossTiltAndPPT

/-- **5-Line `Mᵀ = M` Symmetry Law + Monomial Extraction for Tilted Structure I on Weighted Signed-`C_4`:**
On `H = weightedSignedC4H cs sn` (`cs^2 + sn^2 = 1`, `cs ≠ 0, sn ≠ 0`), for ANY `F : ActiveSliceForm H g`
with `F.Gtilde = tiltedGt cs sn ct st` (`ct^2 + st^2 = 1, st ≠ 0`), `‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`,
`V0 * Gt * V0ᴴ = Gt' = tiltedGt cs sn ct' st'` (`ct'^2 + st'^2 = 1, st' ≠ 0`), row Grams `B00 B01ᴴ, B10 B11ᴴ ∈ L_H`,
and `POP(g)`:
1. **`F.Wᴴ` commutes with `Gt`** (`F.Wᴴ * Pp = Pp * F.Wᴴ ∧ F.Wᴴ * Pm = Pm * F.Wᴴ`), AND
2. **`g` is qubit-monomial** (`F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0`)! -/
theorem weightedSignedC4_alpha_tilted_W_comm_and_monomial
    (cs sn ct st ct' st' : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (hct' : ct' ^ 2 + st' ^ 2 = 1) (hst'_ne : st' ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct st)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hV0 : F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = tiltedGt cs sn ct' st')
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    (F.Wᴴ * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0 * F.Wᴴ) ∧
    (F.Wᴴ * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1 * F.Wᴴ) ∧
    F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
  let H := weightedSignedC4H cs sn
  let Gt := tiltedGt cs sn ct st
  let Gt' := tiltedGt cs sn ct' st'
  let Gt'p := tiltedGtPerp cs sn ct' st'
  let Pp := tiltedP cs sn ct st 0
  let Pm := tiltedP cs sn ct st 1
  let Pp' := tiltedP cs sn ct' st' 0
  let Pm' := tiltedP cs sn ct' st' 1
  have hHerm : H.IsHermitian := weightedSignedC4H_herm cs sn
  have hDiag : ∀ i, H i i = 0 := weightedSignedC4H_diag_zero cs sn
  have hSq : H * H = 1 := weightedSignedC4H_sq cs sn hcs
  have hConn : IsConnectedGraph H := by
    have hE02 : H 0 2 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast hcs_ne : (cs : ℂ) ≠ 0)
    have hE03 : H 0 3 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast hsn_ne : (sn : ℂ) ≠ 0)
    have hE12 : H 1 2 ≠ 0 := by simpa [H, weightedSignedC4H] using (by exact_mod_cast neg_ne_zero.mpr hsn_ne : -(sn : ℂ) ≠ 0)
    have hStep : ∀ u v : Fin 4, u ≠ v → H u v ≠ 0 → graphReach H u v := fun u v huv hne =>
      Relation.ReflTransGen.single ⟨huv, hne⟩
    have hR02 : graphReach H 0 2 := hStep 0 2 (by decide) hE02
    have hR03 : graphReach H 0 3 := hStep 0 3 (by decide) hE03
    have hR21 : graphReach H 2 1 := hStep 2 1 (by decide) (by
      have := congrFun (congrFun hHerm.eq 2) 1
      rw [← this]; simpa [Matrix.conjTranspose_apply] using hE12)
    have hR01 : graphReach H 0 1 := hR02.trans hR21
    have hAllFrom0 : ∀ v : Fin 4, graphReach H 0 v := fun v => by
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact hR01
      · exact hR02
      · exact hR03
    intro u v
    exact ((graphReach_equiv H hHerm).symm (hAllFrom0 u)).trans (hAllFrom0 v)
  have hPp_h : Ppᴴ = Pp := (tiltedP_herm cs sn ct st 0).eq
  have hPm_h : Pmᴴ = Pm := (tiltedP_herm cs sn ct st 1).eq
  have hPp2 : Pp * Pp = Pp := tiltedP_idem cs sn ct st hcs hct 0
  have hPm2 : Pm * Pm = Pm := tiltedP_idem cs sn ct st hcs hct 1
  have hPpPm : Pp * Pm = 0 := tiltedP_orth cs sn ct st hcs hct 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := tiltedP_orth cs sn ct st hcs hct 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := tiltedP_sum cs sn ct st
  have hPp'_2 : Pp' * Pp' = Pp' := tiltedP_idem cs sn ct' st' hcs hct' 0
  have hPm'_2 : Pm' * Pm' = Pm' := tiltedP_idem cs sn ct' st' hcs hct' 1
  have hPp'Pm' : Pp' * Pm' = 0 := tiltedP_orth cs sn ct' st' hcs hct' 0 1 (by decide)
  have hPm'Pp' : Pm' * Pp' = 0 := tiltedP_orth cs sn ct' st' hcs hct' 1 0 (by decide)
  have hPp'_T : Pp'ᵀ = Pp' := tiltedP_transpose cs sn ct' st' 0
  have hPm'_T : Pm'ᵀ = Pm' := tiltedP_transpose cs sn ct' st' 1
  have hVPp : F.V0 * Pp * F.V0ᴴ = Pp' := by
    calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * Gt * F.V0ᴴ) := by
          simp only [Pp, tiltedP_zero, Gt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_one]
      _ = Pp' := by rw [F.hV0_r, hV0]; rfl
  have hVPm : F.V0 * Pm * F.V0ᴴ = Pm' := by
    calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * Gt * F.V0ᴴ) := by
          simp only [Pm, tiltedP_one, Gt, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = Pm' := by rw [F.hV0_r, hV0]; rfl
  -- Step 1: Magic sum `K := V0 (Pp Wᴴ Pm - Pm Wᴴ Pp) V0ᴴ ∈ L_H` anticommutes with `Gt'`, so `K = lam • Gt'^⊥`!
  obtain ⟨_, hRow01, hSum⟩ := activeSliceForm_row_grams F
  rw [hGt] at hRow01 hSum
  have hDetNe : F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1 ≠ 0 :=
    qubit_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m F.hip_lt
  let K : CMatrix (Fin 4) (Fin 4) := F.V0 * (Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp) * F.V0ᴴ
  have hK_L : InStrictB2L H K := by
    have hS_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) :=
      inStrictB2L_add hRow01_L hRow11_L
    have hK_eq : K = (F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1)⁻¹ •
        (gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
      rw [hSum, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]; rfl
    rw [hK_eq]; exact inStrictB2L_smul _ hS_L
  have hGt'Pp' : Gt' * Pp' = Pp' := by
    have hSq' := tiltedGt_sq cs sn ct' st' hcs hct'
    simp only [Pp', tiltedP_zero, Gt', Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hSq']
    rw [add_comm]
  have hPp'Gt' : Pp' * Gt' = Pp' := by
    have hSq' := tiltedGt_sq cs sn ct' st' hcs hct'
    simp only [Pp', tiltedP_zero, Gt', Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hSq']
    rw [add_comm]
  have hGt'Pm' : Gt' * Pm' = -Pm' := by
    have hSq' := tiltedGt_sq cs sn ct' st' hcs hct'
    simp only [Pm', tiltedP_one, Gt', Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hSq']
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hPm'Gt' : Pm' * Gt' = -Pm' := by
    have hSq' := tiltedGt_sq cs sn ct' st' hcs hct'
    simp only [Pm', tiltedP_one, Gt', Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hSq']
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hK_split : K = Pp' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pm' - Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp' := by
    have h1 : F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ = Pp' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pm' := by
      rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    have h2 : F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ = Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp' := by
      rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  have hK_anti : K * Gt' + Gt' * K = 0 := by
    rw [hK_split]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hPm'Gt', hPp'Gt',
      ← Matrix.mul_assoc Gt' Pp', hGt'Pp', ← Matrix.mul_assoc Gt' Pm', hGt'Pm',
      Matrix.mul_neg, Matrix.neg_mul]
    abel
  obtain ⟨lam, hK_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L cs sn ct' st' hcs hcs_ne hsn_ne
    hct' hst'_ne K hK_L hK_anti
  -- Step 2: 5-line `Mᵀ = M` symmetry law on `M := B00 * B01ᴴ ∈ L_H` forces `lam = 0`!
  have hLam0 : lam = 0 := by
    let M : CMatrix (Fin 4) (Fin 4) := gBlk g 0 0 * (gBlk g 0 1)ᴴ
    have hM_T : Mᵀ = M := inStrictB2L_weightedSignedC4_transpose cs sn hRow01_L
    have hPMP_T : (Pp' * M * Pm')ᵀ = Pm' * M * Pp' := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hPm'_T, hM_T, hPp'_T, ← Matrix.mul_assoc]
    have hK_PM : Pp' * K * Pm' = F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ := by
      rw [hK_split]
      have h1 : F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ = Pp' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pm' := by
        rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
            ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      rw [h1]
      simp only [Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc Pp' Pp', hPp'_2,
        ← Matrix.mul_assoc Pp' Pm', hPp'Pm', Matrix.zero_mul, sub_zero]
      simp only [← Matrix.mul_assoc, hPm'_2]
    have hK_MP : Pm' * K * Pp' = -(F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ) := by
      rw [hK_split]
      have h2 : F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ = Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp' := by
        rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
            ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      rw [h2]
      have hKill : Pm' * (Pp' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pm') * Pp' = 0 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm' Pp', hPm'Pp', Matrix.zero_mul]
      have hKeep : Pm' * (Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp') * Pp' =
          Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp' := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm' Pm', hPm'_2]
        simp only [← Matrix.mul_assoc, hPp'_2]
      rw [Matrix.mul_sub, Matrix.sub_mul, hKill, hKeep, zero_sub]
    have hM_PM : Pp' * M * Pm' = (-(F.u0p 0 * F.u0m 1) * lam) • (Pp' * Gt'p * Pm') := by
      have h1 : Pp' * M * Pm' = (-(F.u0p 0 * F.u0m 1)) • (F.V0 * (Pp * F.Wᴴ * Pm) * F.V0ᴴ) := by
        change Pp' * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * Pm' = _
        rw [hRow01]
        have hLift : ∀ X : CMatrix (Fin 4) (Fin 4),
            Pp' * (F.V0 * X * F.V0ᴴ) * Pm' = F.V0 * (Pp * X * Pm) * F.V0ᴴ := fun X => by
          rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
              ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        rw [hLift]
        have hSub : Pp * (-(F.u0p 0 * F.u0p 1) • (Pp * F.Wᴴ * Pp) +
            -(F.u0p 0 * F.u0m 1) • (Pp * F.Wᴴ * Pm) +
            -(F.u0m 0 * F.u0p 1) • (Pm * F.Wᴴ * Pp) +
            -(F.u0m 0 * F.u0m 1) • (Pm * F.Wᴴ * Pm)) * Pm =
            -(F.u0p 0 * F.u0m 1) • (Pp * F.Wᴴ * Pm) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul,
            smul_zero, add_zero]
          simp only [← Matrix.mul_assoc, hPm2, Matrix.mul_zero, smul_zero, zero_add]
        simpa only [Pp, Pm, tiltedP_zero, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul] using
          congrArg (fun Y => F.V0 * Y * F.V0ᴴ) hSub
      rw [h1, ← hK_PM, hK_lam, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hM_MP : Pm' * M * Pp' = ((F.u0m 0 * F.u0p 1) * lam) • (Pm' * Gt'p * Pp') := by
      have h1 : Pm' * M * Pp' = (-(F.u0m 0 * F.u0p 1)) • (F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ) := by
        change Pm' * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * Pp' = _
        rw [hRow01]
        have hLift : ∀ X : CMatrix (Fin 4) (Fin 4),
            Pm' * (F.V0 * X * F.V0ᴴ) * Pp' = F.V0 * (Pm * X * Pp) * F.V0ᴴ := fun X => by
          rw [← hVPp, ← hVPm]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
              ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        rw [hLift]
        have hSub : Pm * (-(F.u0p 0 * F.u0p 1) • (Pp * F.Wᴴ * Pp) +
            -(F.u0p 0 * F.u0m 1) • (Pp * F.Wᴴ * Pm) +
            -(F.u0m 0 * F.u0p 1) • (Pm * F.Wᴴ * Pp) +
            -(F.u0m 0 * F.u0m 1) • (Pm * F.Wᴴ * Pm)) * Pp =
            -(F.u0m 0 * F.u0p 1) • (Pm * F.Wᴴ * Pp) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Pm Pm, hPm2, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul,
            smul_zero, add_zero, zero_add]
          simp only [← Matrix.mul_assoc, hPp2, Matrix.mul_zero, smul_zero, add_zero]
        simpa only [Pp, Pm, tiltedP_zero, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul] using
          congrArg (fun Y => F.V0 * Y * F.V0ᴴ) hSub
      have hNeg : F.V0 * (Pm * F.Wᴴ * Pp) * F.V0ᴴ = -(Pm' * K * Pp') := by
        rw [hK_MP, neg_neg]
      rw [h1, hNeg, hK_lam, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul]
      ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hGt'p_T : Gt'pᵀ = Gt'p := by
      simp only [Gt'p, tiltedGtPerp, Matrix.transpose_add, Matrix.transpose_smul,
        weightedSignedC4Zbip_transpose, weightedSignedC4H_transpose]
    have hT_eq : (-(F.u0p 0 * F.u0m 1) * lam) • (Pm' * Gt'p * Pp') =
        ((F.u0m 0 * F.u0p 1) * lam) • (Pm' * Gt'p * Pp') := by
      have h := hPMP_T
      rw [hM_PM, hM_MP, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        hPm'_T, hGt'p_T, hPp'_T] at h
      simpa only [Matrix.mul_assoc] using h
    -- Note `Pm' * Gt'p * Pp' ≠ 0` since `Tr((Pm' Gt'p Pp')ᴴ (Pm' Gt'p Pp')) = Tr(Pp') = 2 ≠ 0`!
    have hBlock_ne : Pm' * Gt'p * Pp' ≠ 0 := by
      intro h0
      have hSwap : Gt'p * Pp' = Pm' * Gt'p := by
        have hAnti' := tiltedGt_anticomm_perp cs sn ct' st' hcs
        have h1 : Gt'p * Gt' = -(Gt' * Gt'p) := eq_neg_of_add_eq_zero_right hAnti'
        calc Gt'p * Pp' = ((1 / 2 : ℝ) : ℂ) • (Gt'p + Gt'p * Gt') := by
              simp only [Pp', tiltedP_zero, Gt', Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
          _ = ((1 / 2 : ℝ) : ℂ) • (Gt'p - Gt' * Gt'p) := by rw [h1, ← sub_eq_add_neg]
          _ = Pm' * Gt'p := by
              simp only [Pm', tiltedP_one, Gt', Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      have hSq' : Gt'p * Gt'p = 1 := tiltedGtPerp_sq cs sn ct' st' hcs hct'
      have hPp'0 : Pp' = 0 := by
        calc Pp' = (Gt'p * Gt'p) * Pp' := by rw [hSq', Matrix.one_mul]
          _ = Gt'p * (Gt'p * Pp') := by rw [Matrix.mul_assoc]
          _ = Gt'p * (Pm' * Gt'p * Pp') := by
                have h2 : Gt'p * Pp' = Pm' * Gt'p * Pp' := by
                  calc Gt'p * Pp' = Gt'p * (Pp' * Pp') := by rw [hPp'_2]
                    _ = (Gt'p * Pp') * Pp' := by rw [Matrix.mul_assoc]
                    _ = Pm' * Gt'p * Pp' := by rw [hSwap]
                rw [h2]
          _ = 0 := by rw [h0, Matrix.mul_zero]
      have hTr : Matrix.trace Pp' = 2 := by
        simp [Pp', tiltedP_zero, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H,
          Matrix.trace, Fin.sum_univ_four]
        ring
      rw [hPp'0, Matrix.trace_zero] at hTr
      exact (by norm_num : (0 : ℂ) ≠ 2) hTr
    have hCoeffEq : -(F.u0p 0 * F.u0m 1) * lam = (F.u0m 0 * F.u0p 1) * lam := by
      have hSub : (-(F.u0p 0 * F.u0m 1) * lam - (F.u0m 0 * F.u0p 1) * lam) • (Pm' * Gt'p * Pp') = 0 := by
        rw [sub_smul, hT_eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hSub).resolve_right hBlock_ne)
    -- Norm squared of `u0p 0 * u0m 1` ≠ norm squared of `u0m 0 * u0p 1` by `hAlpha`!
    have hNormNe : ‖F.u0p 0 * F.u0m 1‖ ^ 2 ≠ ‖F.u0m 0 * F.u0p 1‖ ^ 2 := by
      have huR : ∀ u : Qubit → ℂ, vecIP u u = 1 → ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := fun u hu => by
        have h := congrArg Complex.re hu
        simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at h
        have hr : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rwa [hr, hr] at h
      have hpR := huR F.u0p F.hu0p
      have hmR := huR F.u0m F.hu0m
      intro hEq
      simp only [norm_mul, mul_pow] at hEq
      have hp1 : ‖F.u0p 1‖ ^ 2 = 1 - ‖F.u0p 0‖ ^ 2 := by linarith
      have hm1 : ‖F.u0m 1‖ ^ 2 = 1 - ‖F.u0m 0‖ ^ 2 := by linarith
      rw [hp1, hm1] at hEq
      exact hAlpha (by linarith)
    by_contra hLamNe
    have hSum0 : (F.u0p 0 * F.u0m 1 + F.u0m 0 * F.u0p 1) * lam = 0 := by
      linear_combination -hCoeffEq
    have hSum0' : F.u0p 0 * F.u0m 1 = -(F.u0m 0 * F.u0p 1) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hSum0).resolve_right hLamNe)
    exact hNormNe (by rw [hSum0', norm_neg])
  -- Hence `K = 0`, so `F.Wᴴ` commutes with `Pp` and `Pm`!
  have hK0 : K = 0 := by rw [hK_lam, hLam0, zero_smul]
  have hDiff0 : Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp = 0 := by
    calc Pp * F.Wᴴ * Pm - Pm * F.Wᴴ * Pp
        = F.V0ᴴ * K * F.V0 := by
          simp only [K, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      _ = 0 := by rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
  have hPpWPm : Pp * F.Wᴴ * Pm = 0 := by
    have h := congrArg (fun X => Pp * X * Pm) hDiff0
    simp only [Matrix.mul_sub, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pp Pm, hPpPm,
      sub_zero] at h
    simpa only [← Matrix.mul_assoc, hPm2] using h
  have hPmWPp : Pm * F.Wᴴ * Pp = 0 := by
    have h := congrArg (fun X => Pm * X * Pp) hDiff0
    dsimp only at h
    have hKill : Pm * (Pp * F.Wᴴ * Pm) * Pp = 0 := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul]
    have hKeep : Pm * (Pm * F.Wᴴ * Pp) * Pp = Pm * F.Wᴴ * Pp := by
      calc Pm * (Pm * F.Wᴴ * Pp) * Pp
          = (Pm * Pm) * F.Wᴴ * (Pp * Pp) := by simp only [Matrix.mul_assoc]
        _ = Pm * F.Wᴴ * Pp := by rw [hPm2, hPp2]
    rw [Matrix.mul_sub, Matrix.sub_mul, hKill, hKeep, zero_sub, Matrix.mul_zero, Matrix.zero_mul,
      neg_eq_zero] at h
    exact h
  have hW_comm_Pp : F.Wᴴ * Pp = Pp * F.Wᴴ := by
    calc F.Wᴴ * Pp = (Pp + Pm) * F.Wᴴ * Pp := by rw [hSumP, Matrix.one_mul]
      _ = Pp * F.Wᴴ * Pp + Pm * F.Wᴴ * Pp := by simp only [Matrix.add_mul]
      _ = Pp * F.Wᴴ * Pp := by rw [hPmWPp, add_zero]
      _ = Pp * F.Wᴴ * Pp + Pp * F.Wᴴ * Pm := by rw [hPpWPm, add_zero]
      _ = Pp * F.Wᴴ * (Pp + Pm) := by rw [← Matrix.mul_add]
      _ = Pp * F.Wᴴ := by rw [hSumP, Matrix.mul_one]
  have hW_comm_Pm : F.Wᴴ * Pm = Pm * F.Wᴴ := by
    calc F.Wᴴ * Pm = (Pp + Pm) * F.Wᴴ * Pm := by rw [hSumP, Matrix.one_mul]
      _ = Pp * F.Wᴴ * Pm + Pm * F.Wᴴ * Pm := by simp only [Matrix.add_mul]
      _ = Pm * F.Wᴴ * Pm := by rw [hPpWPm, zero_add]
      _ = Pm * F.Wᴴ * Pp + Pm * F.Wᴴ * Pm := by rw [hPmWPp, zero_add]
      _ = Pm * F.Wᴴ * (Pp + Pm) := by rw [← Matrix.mul_add]
      _ = Pm * F.Wᴴ := by rw [hSumP, Matrix.mul_one]
  -- Step 3: `B00 B01ᴴ` commutes with `Gt'`, so tilted `hNoScalP`/`hNoScalM` force `u0p 0 * u0p 1 = u0m 0 * u0m 1 = 0`!
  have hRow01_simp : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
      (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
    have hRow01' : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
        F.V0 * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
                (-(F.u0p 0 * F.u0m 1)) • (Pp * F.Wᴴ * Pm) +
                (-(F.u0m 0 * F.u0p 1)) • (Pm * F.Wᴴ * Pp) +
                (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * F.V0ᴴ := hRow01
    rw [hRow01', hPpWPm, hPmWPp, smul_zero, smul_zero, add_zero, add_zero]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hRow01_comm : gBlk g 0 0 * (gBlk g 0 1)ᴴ * Gt' = Gt' * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
    have h1 : F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ = Pp' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pp' := by
      rw [← hVPp]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    have h2 : F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ = Pm' * (F.V0 * F.Wᴴ * F.V0ᴴ) * Pm' := by
      rw [← hVPm]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    rw [hRow01_simp, h1, h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      hPp'Gt', hPm'Gt', ← Matrix.mul_assoc Gt' Pp', hGt'Pp', ← Matrix.mul_assoc Gt' Pm', hGt'Pm',
      Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨αR, βR, hRow01_scal⟩ :=
    weightedSignedC4_tilted_commutant_in_L cs sn ct' st' hcs_ne hsn_ne hst'_ne _ hRow01_L hRow01_comm
  have hRow_conj : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
      (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) = αR • Pp + βR • Pm := by
    have hC0 := congrArg (fun X => F.V0ᴴ * X * F.V0) (hRow01_simp.symm.trans hRow01_scal)
    have hUnitMid : ∀ X : CMatrix (Fin 4) (Fin 4), F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = X := fun X => by
      calc F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0
          = (F.V0ᴴ * F.V0) * X * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    have hPp_back : F.V0ᴴ * Pp' * F.V0 = Pp := by rw [← hVPp]; exact hUnitMid Pp
    have hPm_back : F.V0ᴴ * Pm' * F.V0 = Pm := by rw [← hVPm]; exact hUnitMid Pm
    have hL : F.V0ᴴ * ((-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
        (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ)) * F.V0 =
        (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUnitMid]
    have hR : F.V0ᴴ * (αR • Pp' + βR • Pm') * F.V0 = αR • Pp + βR • Pm := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPp_back, hPm_back]
    rw [← hL, ← hR]; exact hC0
  -- Tilted `hNoScalP` and `hNoScalM` via `weightedSignedC4_tilted_rank1_kills_c_ge0` / `le0`!
  obtain ⟨dR, cR, hdR_nn, hdR_sum, hcR_sum, hDk_eq⟩ :=
    activeSliceForm_pop_real_coeffs hHerm hDiag hSq hUnit_r F p0 p1 hp0 hp1 hpSum hPop
  have hTrPp : Matrix.trace Pp = 2 := by
    simp [Pp, tiltedP_zero, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H,
      Matrix.trace, Fin.sum_univ_four]
    ring
  have hTrPm : Matrix.trace Pm = 2 := by
    simp [Pm, tiltedP_one, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H,
      Matrix.trace, Fin.sum_univ_four]
    ring
  have hMulKB : ∀ (Q : CMatrix (Fin 4) (Fin 4)) (_hQ : Qᴴ = Q) (x y : Fin 4 → ℂ),
      Q * ketBra x y * Q = ketBra (Q.mulVec x) (Q.mulVec y) := by
    intro Q hQ x y; ext i j
    simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
      dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hkb0l : ∀ v : Fin 4 → ℂ, ketBra (0 : Fin 4 → ℂ) v = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hkb0r : ∀ v : Fin 4 → ℂ, ketBra v (0 : Fin 4 → ℂ) = 0 := fun v => by
    ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hNoScalP : ∀ μ : ℂ, Pp * F.Wᴴ * Pp = μ • Pp → False := by
    intro μ hμ
    have hExGe0 : ∃ k : Fin 4, 0 ≤ cR k * st := by
      by_contra hNeg; push_neg at hNeg
      have hSumNeg : ∑ k : Fin 4, cR k * st < 0 := Finset.sum_neg (fun k _ => hNeg k) (by simp)
      rw [← Finset.sum_mul, hcR_sum, zero_mul] at hSumNeg
      linarith
    obtain ⟨k, hck⟩ := hExGe0
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let u : Fin 4 → ℂ := Pp.mulVec w
    have hWu : F.Wᴴ.mulVec u = μ • u := by
      have hWPP : F.Wᴴ * Pp = Pp * F.Wᴴ * Pp := by
        calc F.Wᴴ * Pp = F.Wᴴ * (Pp * Pp) := by rw [hPp2]
          _ = (F.Wᴴ * Pp) * Pp := by rw [Matrix.mul_assoc]
          _ = Pp * F.Wᴴ * Pp := by rw [hW_comm_Pp]
      calc F.Wᴴ.mulVec u = (F.Wᴴ * Pp).mulVec w := by simp [u, Matrix.mulVec_mulVec]
        _ = (Pp * F.Wᴴ * Pp).mulVec w := by rw [hWPP]
        _ = (μ • Pp).mulVec w := by rw [hμ]
        _ = μ • u := by simp [u, Matrix.smul_mulVec]
    have hμ_norm : star μ * μ = 1 := by
      have hW_id : (Pp * F.Wᴴ * Pp)ᴴ * (Pp * F.Wᴴ * Pp) = Pp := by
        have hAdj : (Pp * F.Wᴴ * Pp)ᴴ = Pp * F.W * Pp := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pp * F.W * Pp) * (Pp * F.Wᴴ * Pp)
            = Pp * F.W * (Pp * Pp) * F.Wᴴ * Pp := by simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (Pp * F.Wᴴ) * Pp := by rw [hPp2]; simp only [Matrix.mul_assoc]
          _ = Pp * F.W * (F.Wᴴ * Pp) * Pp := by rw [← hW_comm_Pp]
          _ = Pp * (F.W * F.Wᴴ) * (Pp * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hW_r, Matrix.mul_one, hPp2, hPp2]
      rw [hμ, Matrix.conjTranspose_smul, hPp_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPp2] at hW_id
      have hTr := congrArg Matrix.trace hW_id
      rw [Matrix.trace_smul, hTrPp, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pp * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pp = ketBra u u := by
      rw [← hDk_eq k, hS0_eq, hS1_eq]
      change Pp * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pp = ketBra u u
      have hPu : Pp.mulVec (Pp.mulVec w) = u := by simp [u, Matrix.mulVec_mulVec, hPp2]
      have hPz : Pp.mulVec (Pm.mulVec w) = 0 := by simp [Matrix.mulVec_mulVec, hPpPm]
      have hPWz : Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = 0 := by
        calc Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = (Pp * F.Wᴴ * Pm).mulVec w := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPpWPm, Matrix.zero_mulVec]
      have hPWu : Pp.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = μ • u := by
        change Pp.mulVec (F.Wᴴ.mulVec u) = μ • u
        rw [hWu, Matrix.mulVec_smul]; simp [u, Matrix.mulVec_mulVec, hPp2]
      have hkb_smul : ketBra (μ • u) (μ • u) = ketBra u u := by
        ext i j
        simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
        calc μ * u i * (star μ * star (u j)) = (star μ * μ) * (u i * star (u j)) := by ring
          _ = u i * star (u j) := by rw [hμ_norm, one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pp hPp_h,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, hkb_smul, smul_zero, add_zero]
      rw [← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    obtain ⟨hc0, hdProd⟩ := weightedSignedC4_tilted_rank1_kills_c_ge0 cs sn ct st hcs hcs_ne hsn_ne
      hct hst_ne (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck u hRank1
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_diag
  have hNoScalM : ∀ μ : ℂ, Pm * F.Wᴴ * Pm = μ • Pm → False := by
    intro μ hμ
    have hExLe0 : ∃ k : Fin 4, cR k * st ≤ 0 := by
      by_contra hPos; push_neg at hPos
      have hSumPos : 0 < ∑ k : Fin 4, cR k * st := Finset.sum_pos (fun k _ => hPos k) (by simp)
      rw [← Finset.sum_mul, hcR_sum, zero_mul] at hSumPos
      linarith
    obtain ⟨k, hck⟩ := hExLe0
    obtain ⟨hS0_eq, hS1_eq, _⟩ := activeSliceForm_pop_slices F k
    rw [hGt] at hS0_eq hS1_eq
    let w : Fin 4 → ℂ := fun m => star (F.V0 k m)
    let z : Fin 4 → ℂ := Pm.mulVec w
    have hWz : F.Wᴴ.mulVec z = μ • z := by
      have hWMM : F.Wᴴ * Pm = Pm * F.Wᴴ * Pm := by
        calc F.Wᴴ * Pm = F.Wᴴ * (Pm * Pm) := by rw [hPm2]
          _ = (F.Wᴴ * Pm) * Pm := by rw [Matrix.mul_assoc]
          _ = Pm * F.Wᴴ * Pm := by rw [hW_comm_Pm]
      calc F.Wᴴ.mulVec z = (F.Wᴴ * Pm).mulVec w := by simp [z, Matrix.mulVec_mulVec]
        _ = (Pm * F.Wᴴ * Pm).mulVec w := by rw [hWMM]
        _ = (μ • Pm).mulVec w := by rw [hμ]
        _ = μ • z := by simp [z, Matrix.smul_mulVec]
    have hμ_norm : star μ * μ = 1 := by
      have hW_id : (Pm * F.Wᴴ * Pm)ᴴ * (Pm * F.Wᴴ * Pm) = Pm := by
        have hAdj : (Pm * F.Wᴴ * Pm)ᴴ = Pm * F.W * Pm := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPm_h,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (Pm * F.W * Pm) * (Pm * F.Wᴴ * Pm)
            = Pm * F.W * (Pm * Pm) * F.Wᴴ * Pm := by simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (Pm * F.Wᴴ) * Pm := by rw [hPm2]; simp only [Matrix.mul_assoc]
          _ = Pm * F.W * (F.Wᴴ * Pm) * Pm := by rw [← hW_comm_Pm]
          _ = Pm * (F.W * F.Wᴴ) * (Pm * Pm) := by simp only [Matrix.mul_assoc]
          _ = Pm := by rw [F.hW_r, Matrix.mul_one, hPm2, hPm2]
      rw [hμ, Matrix.conjTranspose_smul, hPm_h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPm2] at hW_id
      have hTr := congrArg Matrix.trace hW_id
      rw [Matrix.trace_smul, hTrPm, smul_eq_mul] at hTr
      linear_combination hTr / 2
    have hRank1 : Pm * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * Pm = ketBra z z := by
      rw [← hDk_eq k, hS0_eq, hS1_eq]
      change Pm * ((p0 : ℂ) • (ketBra (Pp.mulVec w) (Pp.mulVec w) + ketBra (Pm.mulVec w) (Pm.mulVec w) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec w) (Pm.mulVec w) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec w) (Pp.mulVec w)) +
        (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec w)) (F.Wᴴ.mulVec (Pm.mulVec w)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec w)) (F.Wᴴ.mulVec (Pp.mulVec w)))) * Pm = ketBra z z
      have hPz : Pm.mulVec (Pm.mulVec w) = z := by simp [z, Matrix.mulVec_mulVec, hPm2]
      have hPu : Pm.mulVec (Pp.mulVec w) = 0 := by simp [Matrix.mulVec_mulVec, hPmPp]
      have hPWu : Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = 0 := by
        calc Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec w)) = (Pm * F.Wᴴ * Pp).mulVec w := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hPmWPp, Matrix.zero_mulVec]
      have hPWz : Pm.mulVec (F.Wᴴ.mulVec (Pm.mulVec w)) = μ • z := by
        change Pm.mulVec (F.Wᴴ.mulVec z) = μ • z
        rw [hWz, Matrix.mulVec_smul]; simp [z, Matrix.mulVec_mulVec, hPm2]
      have hkb_smul : ketBra (μ • z) (μ • z) = ketBra z z := by
        ext i j
        simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
        calc μ * z i * (star μ * star (z j)) = (star μ * μ) * (z i * star (z j)) := by ring
          _ = z i * star (z j) := by rw [hμ_norm, one_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMulKB Pm hPm_h,
        hPu, hPz, hPWu, hPWz, hkb0l, hkb0r, hkb_smul, smul_zero, add_zero, zero_add]
      rw [← add_smul]
      have hSumC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      rw [hSumC, one_smul]
    obtain ⟨hc0, hdProd⟩ := weightedSignedC4_tilted_rank1_kills_c_le0 cs sn ct st hcs hcs_ne hsn_ne
      hct hst_ne (dR k) (hdR_nn k) (hdR_sum k) (cR k) hck z hRank1
    have hDk_diag := hDk_eq k
    rw [hc0, Complex.ofReal_zero, zero_smul, add_zero] at hDk_diag
    exact active_slice_not_rank1_diag_pop H (by simp) hDiag hConn g F p0 p1 hp0 hp1 hpSum k
      (dR k) (hdR_nn k) (hdR_sum k) hdProd hDk_diag
  have hu0p_prod : F.u0p 0 * F.u0p 1 = 0 := by
    by_contra hne
    have hP_proj := congrArg (fun X => Pp * X * Pp) hRow_conj
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul,
      smul_zero, add_zero] at hP_proj
    have hScal : Pp * F.Wᴴ * Pp = ((-(F.u0p 0 * F.u0p 1))⁻¹ * αR) • Pp := by
      have h1 := congrArg (fun X => (-(F.u0p 0 * F.u0p 1))⁻¹ • X) hP_proj
      simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] at h1
      simpa only [Matrix.mul_assoc] using h1
    exact hNoScalP _ hScal
  have hu0m_prod : F.u0m 0 * F.u0m 1 = 0 := by
    by_contra hne
    have hM_proj := congrArg (fun X => Pm * X * Pm) hRow_conj
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pm Pm, hPm2, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul,
      smul_zero, zero_add] at hM_proj
    have hScal : Pm * F.Wᴴ * Pm = ((-(F.u0m 0 * F.u0m 1))⁻¹ * βR) • Pm := by
      have h1 := congrArg (fun X => (-(F.u0m 0 * F.u0m 1))⁻¹ • X) hM_proj
      simp only [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hne), one_smul] at h1
      simpa only [Matrix.mul_assoc] using h1
    exact hNoScalM _ hScal
  exact ⟨hW_comm_Pp, hW_comm_Pm, hu0p_prod, hu0m_prod⟩

/-- **5-Line Basis-Free Cross-Tilt Lock on Weighted Signed-`C_4` (`weightedSignedC4_cross_tilt_lock`):**
Suppose `g` (site `A`) is tilted `Struct I` with tilt `Gt_1 = tiltedGt cs sn ct_1 st_1` (`V1 Gt_1 V1ᴴ = ± Gt_1`,
`W1` commutes with `Gt_1`), and `h` (site `B`) has tilt `Gt_2 = tiltedGt cs sn ct_2 st_2`.
If `α ≠ 0` and the two-site `MAT(h_B * g_A)` and `MAT(h_B * g_Aᴴ)` cross-blocks
1. `M_1 := α • (Pm_1 * (V1ᴴ * Gt_2 * V1) * Pp_1 + Pp_1 * (V1ᴴ * Gt_2 * V1) * Pm_1) ∈ L_H`
   (Wait: more generally, `M_1 := α0 • (Pm_1 * (V1ᴴ * Gt_2 * V1) * Pp_1) + α1 • (W1ᴴ * Pp_1 * (V1ᴴ * Gt_2 * V1) * Pm_1 * W1) ∈ L_H`,
   OR its adjoint `M_1'`), AND
2. `M_2 := α0 • (V1 * Pm_1 * W1 * Gt_2 * Pp_1 * V1ᴴ) + α1 • (V1 * Pp_1 * W1 * Gt_2 * Pm_1 * V1ᴴ) ∈ L_H`,
AND `Pm_1 * W1 * Pm_1` is NOT a scalar multiple of `Pm_1` (already guaranteed by `POP(g)`!),
then **`ct_1 * st_2 - st_1 * ct_2 = 0`** (`Gt_2 = ± Gt_1`, locking BOTH sites to ONE single tilt!)! -/
theorem weightedSignedC4_cross_tilt_lock
    (cs sn ct1 st1 ct2 st2 : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct1 : ct1 ^ 2 + st1 ^ 2 = 1) (hst1_ne : st1 ≠ 0)
    (_hct2 : ct2 ^ 2 + st2 ^ 2 = 1)
    (V1 W1 : CMatrix (Fin 4) (Fin 4))
    (hV1_l : V1ᴴ * V1 = 1) (hV1_r : V1 * V1ᴴ = 1)
    (_hW1_l : W1ᴴ * W1 = 1) (_hW1_r : W1 * W1ᴴ = 1)
    (hV1_sym : V1 * tiltedGt cs sn ct1 st1 * V1ᴴ = tiltedGt cs sn ct1 st1 ∨
               V1 * tiltedGt cs sn ct1 st1 * V1ᴴ = -tiltedGt cs sn ct1 st1)
    (hW1_comm_Pp : W1 * tiltedP cs sn ct1 st1 0 = tiltedP cs sn ct1 st1 0 * W1)
    (hW1_comm_Pm : W1 * tiltedP cs sn ct1 st1 1 = tiltedP cs sn ct1 st1 1 * W1)
    (α0 α1 : ℂ) (hα0 : α0 ≠ 0)
    (hM1_L : InStrictB2L (weightedSignedC4H cs sn)
      (α0 • (tiltedP cs sn ct1 st1 1 * (V1ᴴ * tiltedGt cs sn ct2 st2 * V1) * tiltedP cs sn ct1 st1 0) +
       α1 • (W1ᴴ * tiltedP cs sn ct1 st1 0 * (V1ᴴ * tiltedGt cs sn ct2 st2 * V1) * tiltedP cs sn ct1 st1 1 * W1)))
    (hM2_L : InStrictB2L (weightedSignedC4H cs sn)
      (α0 • (V1 * tiltedP cs sn ct1 st1 1 * W1 * tiltedGt cs sn ct2 st2 * tiltedP cs sn ct1 st1 0 * V1ᴴ) +
       α1 • (V1 * tiltedP cs sn ct1 st1 0 * W1 * tiltedGt cs sn ct2 st2 * tiltedP cs sn ct1 st1 1 * V1ᴴ)))
    (hNoScalM : ∀ μ : ℂ,
      tiltedP cs sn ct1 st1 1 * W1 * tiltedP cs sn ct1 st1 1 = μ • tiltedP cs sn ct1 st1 1 → False) :
    ct1 * st2 - st1 * ct2 = 0 := by
  by_contra hSinNe
  let H := weightedSignedC4H cs sn
  let Gt1 := tiltedGt cs sn ct1 st1
  let Gt1p := tiltedGtPerp cs sn ct1 st1
  let Gt2 := tiltedGt cs sn ct2 st2
  let Pp := tiltedP cs sn ct1 st1 0
  let Pm := tiltedP cs sn ct1 st1 1
  have hPp2 : Pp * Pp = Pp := tiltedP_idem cs sn ct1 st1 hcs hct1 0
  have hPm2 : Pm * Pm = Pm := tiltedP_idem cs sn ct1 st1 hcs hct1 1
  have hPpPm : Pp * Pm = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := tiltedP_orth cs sn ct1 st1 hcs hct1 1 0 (by decide)
  have hPp_h : Ppᴴ = Pp := (tiltedP_herm cs sn ct1 st1 0).eq
  have hPm_h : Pmᴴ = Pm := (tiltedP_herm cs sn ct1 st1 1).eq
  have hGt1p_h : Gt1pᴴ = Gt1p := (tiltedGtPerp_herm cs sn ct1 st1).eq
  have hGt1p_sq : Gt1p * Gt1p = 1 := tiltedGtPerp_sq cs sn ct1 st1 hcs hct1
  have hGt1_sq : Gt1 * Gt1 = 1 := tiltedGt_sq cs sn ct1 st1 hcs hct1
  have hGt1Pp : Gt1 * Pp = Pp := by
    simp only [Pp, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hGt1_sq]
    rw [add_comm]
  have hPpGt1 : Pp * Gt1 = Pp := by
    simp only [Pp, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hGt1_sq]
    rw [add_comm]
  have hGt1Pm : Gt1 * Pm = -Pm := by
    simp only [Pm, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hGt1_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hPmGt1 : Pm * Gt1 = -Pm := by
    simp only [Pm, tiltedP_one, Gt1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hGt1_sq]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
  -- Orthogonal decomposition `Gt2 = cosδ • Gt1 + sinδ • Gt1^⊥` (`cosδ = ct1 ct2 + st1 st2`, `sinδ = ct1 st2 - st1 ct2`)!
  let cδ : ℝ := ct1 * ct2 + st1 * st2
  let sδ : ℝ := ct1 * st2 - st1 * ct2
  have hsδC : (sδ : ℂ) ≠ 0 := by exact_mod_cast hSinNe
  have hGt2_decomp : Gt2 = (cδ : ℂ) • Gt1 + (sδ : ℂ) • Gt1p := by
    have hct1C : (ct1 : ℂ) ^ 2 + (st1 : ℂ) ^ 2 = 1 := by exact_mod_cast hct1
    ext i j
    simp only [Gt2, Gt1, Gt1p, tiltedGt, tiltedGtPerp, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, cδ, sδ]
    push_cast
    linear_combination -(ct2 : ℂ) * weightedSignedC4Zbip i j * hct1C -
      (st2 : ℂ) * weightedSignedC4H cs sn i j * hct1C
  -- `W1ᴴ` commutes with `Pp` and `Pm`:
  have hW1h_comm_Pp : W1ᴴ * Pp = Pp * W1ᴴ := by
    have h := congrArg Matrix.conjTranspose hW1_comm_Pp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPp_h] at h
    exact h.symm
  have hW1h_comm_Pm : W1ᴴ * Pm = Pm * W1ᴴ := by
    have h := congrArg Matrix.conjTranspose hW1_comm_Pm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPm_h] at h
    exact h.symm
  -- `V1` either preserves or swaps `(Pp, Pm)`:
  have hV1P_cases : (V1 * Pp * V1ᴴ = Pp ∧ V1 * Pm * V1ᴴ = Pm) ∨
      (V1 * Pp * V1ᴴ = Pm ∧ V1 * Pm * V1ᴴ = Pp) := by
    rcases hV1_sym with hP | hM
    · left; constructor
      · calc V1 * Pp * V1ᴴ = ((1 / 2 : ℝ) : ℂ) • (V1 * V1ᴴ + V1 * Gt1 * V1ᴴ) := by
              simp only [Pp, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one]
          _ = Pp := by rw [hV1_r, hP]; rfl
      · calc V1 * Pm * V1ᴴ = ((1 / 2 : ℝ) : ℂ) • (V1 * V1ᴴ - V1 * Gt1 * V1ᴴ) := by
              simp only [Pm, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          _ = Pm := by rw [hV1_r, hP]; rfl
    · right; constructor
      · calc V1 * Pp * V1ᴴ = ((1 / 2 : ℝ) : ℂ) • (V1 * V1ᴴ + V1 * Gt1 * V1ᴴ) := by
              simp only [Pp, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one]
          _ = Pm := by rw [hV1_r, hM, ← sub_eq_add_neg]; rfl
      · calc V1 * Pm * V1ᴴ = ((1 / 2 : ℝ) : ℂ) • (V1 * V1ᴴ - V1 * Gt1 * V1ᴴ) := by
              simp only [Pm, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          _ = Pp := by rw [hV1_r, hM, sub_neg_eq_add]; rfl
  have hV1h_Gt1_V1 : V1ᴴ * Gt1 * V1 = Gt1 ∨ V1ᴴ * Gt1 * V1 = -Gt1 := by
    rcases hV1_sym with hP | hM
    · left
      calc V1ᴴ * Gt1 * V1 = V1ᴴ * (V1 * Gt1 * V1ᴴ) * V1 := by rw [hP]
        _ = (V1ᴴ * V1) * Gt1 * (V1ᴴ * V1) := by simp only [Matrix.mul_assoc]
        _ = Gt1 := by rw [hV1_l, Matrix.one_mul, Matrix.mul_one]
    · right
      calc V1ᴴ * Gt1 * V1 = -(V1ᴴ * (V1 * Gt1 * V1ᴴ) * V1) := by rw [hM, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = -((V1ᴴ * V1) * Gt1 * (V1ᴴ * V1)) := by simp only [Matrix.mul_assoc]
        _ = -Gt1 := by rw [hV1_l, Matrix.one_mul, Matrix.mul_one]
  -- Step 1: `M1 ∈ L_H` anticommutes with `Gt1` ⇒ `M1 = lam1 • Gt1^⊥` ⇒ `Pm (V1ᴴ Gt1^⊥ V1) Pp = c1 • Pm Gt1^⊥ Pp`!
  let M1 := α0 • (Pm * (V1ᴴ * Gt2 * V1) * Pp) + α1 • (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1)
  have hM1_anti : M1 * Gt1 + Gt1 * M1 = 0 := by
    have hT1 : (Pm * (V1ᴴ * Gt2 * V1) * Pp) * Gt1 + Gt1 * (Pm * (V1ᴴ * Gt2 * V1) * Pp) = 0 := by
      simp only [Matrix.mul_assoc, hPpGt1, ← Matrix.mul_assoc Gt1 Pm, hGt1Pm, Matrix.neg_mul]
      abel
    have hT2 : (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) * Gt1 +
        Gt1 * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) = 0 := by
      have h1 : W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1 =
          Pp * (W1ᴴ * (V1ᴴ * Gt2 * V1) * W1) * Pm := by
        calc W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1
            = (Pp * W1ᴴ) * (V1ᴴ * Gt2 * V1) * (Pm * W1) := by rw [hW1h_comm_Pp]; simp only [Matrix.mul_assoc]
          _ = (Pp * W1ᴴ) * (V1ᴴ * Gt2 * V1) * (W1 * Pm) := by rw [hW1_comm_Pm]
          _ = Pp * (W1ᴴ * (V1ᴴ * Gt2 * V1) * W1) * Pm := by simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mul_assoc, hPmGt1, ← Matrix.mul_assoc Gt1 Pp, hGt1Pp, Matrix.mul_neg]
      abel
    simp only [M1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    calc α0 • (Pm * (V1ᴴ * Gt2 * V1) * Pp * Gt1) +
          α1 • (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1 * Gt1) +
          (α0 • (Gt1 * (Pm * (V1ᴴ * Gt2 * V1) * Pp)) +
           α1 • (Gt1 * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1)))
        = α0 • ((Pm * (V1ᴴ * Gt2 * V1) * Pp) * Gt1 + Gt1 * (Pm * (V1ᴴ * Gt2 * V1) * Pp)) +
          α1 • ((W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) * Gt1 +
                Gt1 * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1)) := by
            simp only [smul_add]; abel
      _ = 0 := by rw [hT1, hT2, smul_zero, smul_zero, add_zero]
  obtain ⟨lam1, hM1_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L cs sn ct1 st1 hcs hcs_ne hsn_ne
    hct1 hst1_ne M1 hM1_L hM1_anti
  -- Project `Pm * M1 * Pp`:
  have hProj1 : (α0 * (sδ : ℂ)) • (Pm * (V1ᴴ * Gt1p * V1) * Pp) = lam1 • (Pm * Gt1p * Pp) := by
    have h1 := congrArg (fun X => Pm * X * Pp) hM1_lam
    have hT20 : Pm * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) * Pp = 0 := by
      calc Pm * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) * Pp
          = (Pm * Pp) * W1ᴴ * (V1ᴴ * Gt2 * V1) * Pm * W1 * Pp := by
              rw [hW1h_comm_Pp]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPmPp, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hT1_Gt1 : Pm * (V1ᴴ * Gt1 * V1) * Pp = 0 := by
      rcases hV1h_Gt1_V1 with hP | hM
      · rw [hP, Matrix.mul_assoc, hGt1Pp, hPmPp]
      · rw [hM, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hGt1Pp, hPmPp, neg_zero]
    have hT1_eq : Pm * (V1ᴴ * Gt2 * V1) * Pp = (sδ : ℂ) • (Pm * (V1ᴴ * Gt1p * V1) * Pp) := by
      rw [hGt2_decomp]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hT1_Gt1,
        smul_zero, zero_add]
    have hLHS : Pm * M1 * Pp = (α0 * (sδ : ℂ)) • (Pm * (V1ᴴ * Gt1p * V1) * Pp) := by
      have hKeep1 : Pm * (Pm * (V1ᴴ * Gt2 * V1) * Pp) * Pp = Pm * (V1ᴴ * Gt2 * V1) * Pp := by
        calc Pm * (Pm * (V1ᴴ * Gt2 * V1) * Pp) * Pp
            = (Pm * Pm) * (V1ᴴ * Gt2 * V1) * (Pp * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pm * (V1ᴴ * Gt2 * V1) * Pp := by rw [hPm2, hPp2]
      calc Pm * M1 * Pp
          = α0 • (Pm * (Pm * (V1ᴴ * Gt2 * V1) * Pp) * Pp) +
            α1 • (Pm * (W1ᴴ * Pp * (V1ᴴ * Gt2 * V1) * Pm * W1) * Pp) := by
              simp only [M1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = α0 • (Pm * (V1ᴴ * Gt2 * V1) * Pp) := by rw [hKeep1, hT20, smul_zero, add_zero]
        _ = (α0 * (sδ : ℂ)) • (Pm * (V1ᴴ * Gt1p * V1) * Pp) := by rw [hT1_eq, smul_smul]
    calc (α0 * (sδ : ℂ)) • (Pm * (V1ᴴ * Gt1p * V1) * Pp)
        = Pm * M1 * Pp := hLHS.symm
      _ = Pm * (lam1 • Gt1p) * Pp := h1
      _ = lam1 • (Pm * Gt1p * Pp) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  let c1 : ℂ := (α0 * (sδ : ℂ))⁻¹ * lam1
  have hαs_ne : α0 * (sδ : ℂ) ≠ 0 := mul_ne_zero hα0 hsδC
  have hSwap0 : Pm * (V1ᴴ * Gt1p * V1) * Pp = c1 • (Pm * Gt1p * Pp) := by
    have h := congrArg (fun X => (α0 * (sδ : ℂ))⁻¹ • X) hProj1
    simpa only [c1, smul_smul, inv_mul_cancel₀ hαs_ne, one_smul] using h
  have hGt1p_swapP : Gt1p * Pp = Pm * Gt1p := by
    have hAnti' := tiltedGt_anticomm_perp cs sn ct1 st1 hcs
    have h1 : Gt1p * Gt1 = -(Gt1 * Gt1p) := eq_neg_of_add_eq_zero_right hAnti'
    calc Gt1p * Pp = ((1 / 2 : ℝ) : ℂ) • (Gt1p + Gt1p * Gt1) := by
          simp only [Pp, tiltedP_zero, Gt1, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (Gt1p - Gt1 * Gt1p) := by rw [h1, ← sub_eq_add_neg]
      _ = Pm * Gt1p := by
          simp only [Pm, tiltedP_one, Gt1, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  have hGt1p_swapM : Gt1p * Pm = Pp * Gt1p := by
    have hAnti' := tiltedGt_anticomm_perp cs sn ct1 st1 hcs
    have h1 : Gt1p * Gt1 = -(Gt1 * Gt1p) := eq_neg_of_add_eq_zero_right hAnti'
    calc Gt1p * Pm = ((1 / 2 : ℝ) : ℂ) • (Gt1p - Gt1p * Gt1) := by
          simp only [Pm, tiltedP_one, Gt1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]
      _ = ((1 / 2 : ℝ) : ℂ) • (Gt1p + Gt1 * Gt1p) := by rw [h1, sub_neg_eq_add]
      _ = Pp * Gt1p := by
          simp only [Pp, tiltedP_zero, Gt1, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
  -- Step 2: `M2 ∈ L_H` anticommutes with `Gt1` ⇒ `M2 = lam2 • Gt1p`.
  -- Project `Pm * (V1ᴴ * M2 * V1) * Pp`, substitute `hSwap0`, right-multiply by `Gt1p` ⇒ `Pm * W1 * Pm = scalar • Pm`!
  let M2 := α0 • (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ) + α1 • (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ)
  have hM2_anti : M2 * Gt1 + Gt1 * M2 = 0 := by
    have hLiftAnti : ∀ (P Q X : CMatrix (Fin 4) (Fin 4)),
        ((P = Pp ∧ Q = Pm) ∨ (P = Pm ∧ Q = Pp)) →
        (P * X * Q) * Gt1 + Gt1 * (P * X * Q) = 0 := by
      intro P Q X hPQ
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Matrix.mul_assoc, hPmGt1, ← Matrix.mul_assoc Gt1 Pp, hGt1Pp, Matrix.mul_neg]
        abel
      · simp only [Matrix.mul_assoc, hPpGt1, ← Matrix.mul_assoc Gt1 Pm, hGt1Pm, Matrix.neg_mul]
        abel
    have hT1_eq : V1 * Pm * W1 * Gt2 * Pp * V1ᴴ =
        (V1 * Pm * V1ᴴ) * (V1 * W1 * Gt2 * V1ᴴ) * (V1 * Pp * V1ᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V1ᴴ V1, hV1_l, Matrix.one_mul,
          ← Matrix.mul_assoc V1ᴴ V1, hV1_l, Matrix.one_mul]
    have hT2_eq : V1 * Pp * W1 * Gt2 * Pm * V1ᴴ =
        (V1 * Pp * V1ᴴ) * (V1 * W1 * Gt2 * V1ᴴ) * (V1 * Pm * V1ᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V1ᴴ V1, hV1_l, Matrix.one_mul,
          ← Matrix.mul_assoc V1ᴴ V1, hV1_l, Matrix.one_mul]
    have hT1 : (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ) * Gt1 +
        Gt1 * (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ) = 0 := by
      rw [hT1_eq]
      apply hLiftAnti
      rcases hV1P_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    have hT2 : (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ) * Gt1 +
        Gt1 * (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ) = 0 := by
      rw [hT2_eq]
      apply hLiftAnti
      rcases hV1P_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    simp only [M2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    calc α0 • (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ * Gt1) +
          α1 • (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ * Gt1) +
          (α0 • (Gt1 * (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ)) +
           α1 • (Gt1 * (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ)))
        = α0 • ((V1 * Pm * W1 * Gt2 * Pp * V1ᴴ) * Gt1 + Gt1 * (V1 * Pm * W1 * Gt2 * Pp * V1ᴴ)) +
          α1 • ((V1 * Pp * W1 * Gt2 * Pm * V1ᴴ) * Gt1 + Gt1 * (V1 * Pp * W1 * Gt2 * Pm * V1ᴴ)) := by
            simp only [smul_add]; abel
      _ = 0 := by rw [hT1, hT2, smul_zero, smul_zero, add_zero]
  obtain ⟨lam2, hM2_lam⟩ := weightedSignedC4_tilted_anticommutant_in_L cs sn ct1 st1 hcs hcs_ne hsn_ne
    hct1 hst1_ne M2 hM2_L hM2_anti
  have hProj2 : (α0 * (sδ : ℂ)) • (Pm * W1 * Pm * (Pm * Gt1p * Pp)) =
      (lam2 * c1) • (Pm * Gt1p * Pp) := by
    have hConj := congrArg (fun X => Pm * (V1ᴴ * X * V1) * Pp) hM2_lam
    have hUnitMid : ∀ X : CMatrix (Fin 4) (Fin 4), V1ᴴ * (V1 * X * V1ᴴ) * V1 = X := fun X => by
      calc V1ᴴ * (V1 * X * V1ᴴ) * V1 = (V1ᴴ * V1) * X * (V1ᴴ * V1) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV1_l, Matrix.one_mul, Matrix.mul_one]
    have hM2_conj : V1ᴴ * M2 * V1 = α0 • (Pm * W1 * Gt2 * Pp) + α1 • (Pp * W1 * Gt2 * Pm) := by
      have h1 : V1 * Pm * W1 * Gt2 * Pp * V1ᴴ = V1 * (Pm * W1 * Gt2 * Pp) * V1ᴴ := by
        simp only [Matrix.mul_assoc]
      have h2 : V1 * Pp * W1 * Gt2 * Pm * V1ᴴ = V1 * (Pp * W1 * Gt2 * Pm) * V1ᴴ := by
        simp only [Matrix.mul_assoc]
      simp only [M2, h1, h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hUnitMid]
    have hLHS1 : Pm * (V1ᴴ * M2 * V1) * Pp = α0 • (Pm * W1 * Gt2 * Pp) := by
      rw [hM2_conj]
      have hKill : Pm * (Pp * W1 * Gt2 * Pm) * Pp = 0 := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul]
      have hKeep : Pm * (Pm * W1 * Gt2 * Pp) * Pp = Pm * W1 * Gt2 * Pp := by
        calc Pm * (Pm * W1 * Gt2 * Pp) * Pp
            = (Pm * Pm) * W1 * Gt2 * (Pp * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pm * W1 * Gt2 * Pp := by rw [hPm2, hPp2]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hKill, hKeep,
        smul_zero, add_zero]
    have hGt2_term : Pm * W1 * Gt2 * Pp = (sδ : ℂ) • (Pm * W1 * Pm * (Pm * Gt1p * Pp)) := by
      rw [hGt2_decomp]
      have hZero : Pm * W1 * Gt1 * Pp = 0 := by
        calc Pm * W1 * Gt1 * Pp = Pm * W1 * (Gt1 * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pm * (W1 * Pp) := by rw [hGt1Pp, Matrix.mul_assoc]
          _ = Pm * (Pp * W1) := by rw [hW1_comm_Pp]
          _ = (Pm * Pp) * W1 := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPmPp, Matrix.zero_mul]
      have hKeep : Pm * W1 * Gt1p * Pp = Pm * W1 * Pm * (Pm * Gt1p * Pp) := by
        calc Pm * W1 * Gt1p * Pp = Pm * W1 * (Gt1p * Pp) := by simp only [Matrix.mul_assoc]
          _ = Pm * W1 * (Pm * Gt1p * Pp) := by
                have hA : Gt1p * Pp = Pm * Gt1p * Pp := by
                  calc Gt1p * Pp = Gt1p * (Pp * Pp) := by rw [hPp2]
                    _ = (Gt1p * Pp) * Pp := by rw [Matrix.mul_assoc]
                    _ = Pm * Gt1p * Pp := by rw [hGt1p_swapP]
                rw [hA]
          _ = Pm * W1 * (Pm * Pm * Gt1p * Pp) := by rw [hPm2]
          _ = Pm * W1 * Pm * (Pm * Gt1p * Pp) := by simp only [Matrix.mul_assoc]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZero, hKeep,
        smul_zero, zero_add]
    have hRHS : Pm * (V1ᴴ * (lam2 • Gt1p) * V1) * Pp = (lam2 * c1) • (Pm * Gt1p * Pp) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hSwap0, smul_smul]
    calc (α0 * (sδ : ℂ)) • (Pm * W1 * Pm * (Pm * Gt1p * Pp))
        = Pm * (V1ᴴ * M2 * V1) * Pp := by rw [hLHS1, hGt2_term, smul_smul]
      _ = Pm * (V1ᴴ * (lam2 • Gt1p) * V1) * Pp := hConj
      _ = (lam2 * c1) • (Pm * Gt1p * Pp) := hRHS
  have hRightGt : (Pm * Gt1p * Pp) * Gt1p = Pm := by
    calc (Pm * Gt1p * Pp) * Gt1p = Pm * Gt1p * (Pp * Gt1p) := by simp only [Matrix.mul_assoc]
      _ = Pm * Gt1p * (Gt1p * Pm) := by rw [← hGt1p_swapM]
      _ = Pm * (Gt1p * Gt1p) * Pm := by simp only [Matrix.mul_assoc]
      _ = Pm := by rw [hGt1p_sq, Matrix.mul_one, hPm2]
  have hFinal := congrArg (fun X => X * Gt1p) hProj2
  simp only [Matrix.smul_mul, Matrix.mul_assoc] at hFinal
  have hLHS2 : (Pm * W1 * Pm * (Pm * Gt1p * Pp)) * Gt1p = Pm * W1 * Pm := by
    calc (Pm * W1 * Pm * (Pm * Gt1p * Pp)) * Gt1p
        = (Pm * W1 * Pm) * ((Pm * Gt1p * Pp) * Gt1p) := by simp only [Matrix.mul_assoc]
      _ = (Pm * W1 * Pm) * Pm := by rw [hRightGt]
      _ = Pm * W1 * (Pm * Pm) := by simp only [Matrix.mul_assoc]
      _ = Pm * W1 * Pm := by rw [hPm2]
  have hFinal' : (α0 * (sδ : ℂ)) • (Pm * W1 * Pm) = (lam2 * c1) • Pm := by
    have hL : (α0 * (sδ : ℂ)) • (Pm * (W1 * (Pm * (Pm * (Gt1p * (Pp * Gt1p)))))) =
        (α0 * (sδ : ℂ)) • (Pm * W1 * Pm) := by
      have : Pm * (W1 * (Pm * (Pm * (Gt1p * (Pp * Gt1p))))) =
          (Pm * W1 * Pm * (Pm * Gt1p * Pp)) * Gt1p := by simp only [Matrix.mul_assoc]
      rw [this, hLHS2]
    have hR : (lam2 * c1) • (Pm * (Gt1p * (Pp * Gt1p))) = (lam2 * c1) • Pm := by
      have : Pm * (Gt1p * (Pp * Gt1p)) = (Pm * Gt1p * Pp) * Gt1p := by simp only [Matrix.mul_assoc]
      rw [this, hRightGt]
    rwa [hL, hR] at hFinal
  have hScal : Pm * W1 * Pm = ((α0 * (sδ : ℂ))⁻¹ * (lam2 * c1)) • Pm := by
    have h := congrArg (fun X => (α0 * (sδ : ℂ))⁻¹ • X) hFinal'
    simpa only [smul_smul, inv_mul_cancel₀ hαs_ne, one_smul] using h
  exact hNoScalM _ hScal

/-- Inverse gauge transport from canonical `Fin 4` back to `M` for `G : WeightedSignedC4Gauge M H`. -/
def gaugeFromCanon {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix (Fin 4) (Fin 4)) : CMatrix M M :=
  (Matrix.diagonal G.φ * A * (Matrix.diagonal G.φ)ᴴ).submatrix G.e.symm G.e.symm

/-- Tilted sector projector family `gaugeTiltedSectorP G ct st : Qubit → CMatrix M M`
obtained by transporting `tiltedP G.cs G.sn ct st` back through `G`. -/
def gaugeTiltedSectorP {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (ct st : ℝ) (s : Qubit) : CMatrix M M :=
  gaugeFromCanon G (tiltedP G.cs G.sn ct st s)

theorem gaugeFromCanon_mul {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A B : CMatrix (Fin 4) (Fin 4)) :
    gaugeFromCanon G (A * B) = gaugeFromCanon G A * gaugeFromCanon G B := by
  simp only [gaugeFromCanon, Matrix.submatrix_mul_equiv]
  congr 1
  calc Matrix.diagonal G.φ * (A * B) * (Matrix.diagonal G.φ)ᴴ
      = Matrix.diagonal G.φ * A * ((Matrix.diagonal G.φ)ᴴ * Matrix.diagonal G.φ) *
          B * (Matrix.diagonal G.φ)ᴴ := by
        rw [G.diag_unitary_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal G.φ * A * (Matrix.diagonal G.φ)ᴴ *
          (Matrix.diagonal G.φ * B * (Matrix.diagonal G.φ)ᴴ) := by simp only [Matrix.mul_assoc]

theorem gaugeFromCanon_add {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A B : CMatrix (Fin 4) (Fin 4)) :
    gaugeFromCanon G (A + B) = gaugeFromCanon G A + gaugeFromCanon G B := by
  ext m1 m2
  simp only [gaugeFromCanon, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.mul_add, Matrix.add_mul]

theorem gaugeFromCanon_smul {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (c : ℂ) (A : CMatrix (Fin 4) (Fin 4)) :
    gaugeFromCanon G (c • A) = c • gaugeFromCanon G A := by
  ext m1 m2
  simp only [gaugeFromCanon, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.mul_smul, Matrix.smul_mul]

theorem gaugeFromCanon_toCanon {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (A : CMatrix M M) :
    gaugeFromCanon G (G.toCanon A) = A := by
  ext m1 m2
  simp only [gaugeFromCanon, Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.diagonal_mul]
  have hct : (Matrix.diagonal G.φ)ᴴ = Matrix.diagonal (fun i => star (G.φ i)) := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hct, Matrix.mul_diagonal, G.toCanon_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  calc G.φ (G.e.symm m1) * (star (G.φ (G.e.symm m1)) * A m1 m2 * G.φ (G.e.symm m2) *
        star (G.φ (G.e.symm m2)))
      = (G.φ (G.e.symm m1) * star (G.φ (G.e.symm m1))) * A m1 m2 *
        (G.φ (G.e.symm m2) * star (G.φ (G.e.symm m2))) := by ring
    _ = A m1 m2 := by rw [G.hφ, G.hφ, one_mul, mul_one]

theorem gaugeTiltedSectorP_herm {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (ct st : ℝ) (s : Qubit) :
    (gaugeTiltedSectorP G ct st s).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [gaugeTiltedSectorP, gaugeFromCanon,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (tiltedP_herm G.cs G.sn ct st s).eq, Matrix.mul_assoc]

theorem gaugeTiltedSectorP_idem {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (s : Qubit) :
    gaugeTiltedSectorP G ct st s * gaugeTiltedSectorP G ct st s = gaugeTiltedSectorP G ct st s := by
  rw [gaugeTiltedSectorP, ← gaugeFromCanon_mul, tiltedP_idem G.cs G.sn ct st G.hcs hct s]

theorem gaugeTiltedSectorP_orth {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1)
    (s t : Qubit) (hst : s ≠ t) :
    gaugeTiltedSectorP G ct st s * gaugeTiltedSectorP G ct st t = 0 := by
  rw [gaugeTiltedSectorP, gaugeTiltedSectorP, ← gaugeFromCanon_mul,
    tiltedP_orth G.cs G.sn ct st G.hcs hct s t hst]
  simp [gaugeFromCanon]

theorem gaugeTiltedSectorP_sum {M : Type*} [Fintype M] [DecidableEq M] {H : CMatrix M M}
    (G : WeightedSignedC4Gauge M H) (ct st : ℝ) :
    gaugeTiltedSectorP G ct st 0 + gaugeTiltedSectorP G ct st 1 = 1 := by
  rw [gaugeTiltedSectorP, gaugeTiltedSectorP, ← gaugeFromCanon_add,
    tiltedP_sum G.cs G.sn ct st]
  have h1 : Matrix.diagonal G.φ * (1 : CMatrix (Fin 4) (Fin 4)) * (Matrix.diagonal G.φ)ᴴ = 1 := by
    rw [Matrix.mul_one, G.diag_unitary_right]
  ext m1 m2
  simp only [gaugeFromCanon, Matrix.submatrix_apply, h1, Matrix.one_apply, Equiv.symm_apply_eq,
    Equiv.apply_symm_apply]

/-- **Direct Conversion of Tilted Monomial `ActiveSliceForm` into `IsSectorMonomialABPerm` (Site `A`):**
Eliminates pre-packaged `IsSectorMonomialABPerm` wrappers in favor of literal `ActiveSliceForm` +
`weightedSignedC4_alpha_tilted_W_comm_and_monomial`! -/
theorem activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA
    {B : Type} [Fintype B] [DecidableEq B]
    {H : CMatrix (Qubit × B) (Qubit × B)}
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g))
    (hGt : F.Gtilde = tiltedGt G.cs G.sn ct st)
    (hV0_sym : F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
               F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st)
    (hW_comm_Pp : F.Wᴴ * tiltedP G.cs G.sn ct st 0 = tiltedP G.cs G.sn ct st 0 * F.Wᴴ)
    (hW_comm_Pm : F.Wᴴ * tiltedP G.cs G.sn ct st 1 = tiltedP G.cs G.sn ct st 1 * F.Wᴴ)
    (hu0p : F.u0p 0 * F.u0p 1 = 0) (hu0m : F.u0m 0 * F.u0m 1 = 0) :
    IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftA g) := by
  let Pp := tiltedP G.cs G.sn ct st 0
  let Pm := tiltedP G.cs G.sn ct st 1
  -- Extract qubit permutation and phases for a monomial unit vector `u` (`u 0 * u 1 = 0`):
  have hMonoQubit : ∀ (u : Qubit → ℂ), u 0 * u 1 = 0 →
      ∃ (π : Equiv.Perm Qubit) (φ : Qubit → ℂ),
        (∀ r : Qubit, u r = if r = π 0 then φ 0 else 0) ∧
        (∀ r : Qubit, orthQubitVec u r = if r = π 1 then φ 1 else 0) := by
    intro u hu
    rcases mul_eq_zero.mp hu with h0 | h1
    · refine ⟨Equiv.swap 0 1, ![u 1, -star (u 1)], ?_, ?_⟩
      · intro r; fin_cases r <;> simp [h0]
      · intro r; fin_cases r <;> simp [orthQubitVec, h0]
    · refine ⟨Equiv.refl Qubit, ![u 0, star (u 0)], ?_, ?_⟩
      · intro r; fin_cases r <;> simp [h1]
      · intro r; fin_cases r <;> simp [orthQubitVec, h1]
  obtain ⟨π0, φ0, h0p, h1p⟩ := hMonoQubit F.u0p hu0p
  obtain ⟨π1, φ1, h0m, h1m⟩ := hMonoQubit F.u0m hu0m
  -- Sector permutation `σ : Qubit ≃ Qubit` from `hV0_sym`:
  have hSigma : ∃ σ : Qubit ≃ Qubit,
      (∀ s : Qubit, F.V0 * tiltedP G.cs G.sn ct st s =
        tiltedP G.cs G.sn ct st (σ s) * F.V0 * tiltedP G.cs G.sn ct st s) := by
    rcases hV0_sym with hP | hM
    · refine ⟨Equiv.refl Qubit, fun s => ?_⟩
      have hConj : F.V0 * tiltedP G.cs G.sn ct st s * F.V0ᴴ = tiltedP G.cs G.sn ct st s := by
        fin_cases s
        · calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ) := by
                simp only [Pp, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                  Matrix.add_mul, Matrix.mul_one]
            _ = Pp := by rw [F.hV0_r, hP]; rfl
        · calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ) := by
                simp only [Pm, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            _ = Pm := by rw [F.hV0_r, hP]; rfl
      calc F.V0 * tiltedP G.cs G.sn ct st s
          = (F.V0 * tiltedP G.cs G.sn ct st s * F.V0ᴴ) * F.V0 * tiltedP G.cs G.sn ct st s := by
            simp only [Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [← Matrix.mul_assoc F.V0, Matrix.mul_assoc,
              tiltedP_idem G.cs G.sn ct st G.hcs hct s]
        _ = tiltedP G.cs G.sn ct st s * F.V0 * tiltedP G.cs G.sn ct st s := by rw [hConj]
    · refine ⟨Equiv.swap 0 1, fun s => ?_⟩
      have hConj : F.V0 * tiltedP G.cs G.sn ct st s * F.V0ᴴ =
          tiltedP G.cs G.sn ct st (Equiv.swap 0 1 s) := by
        fin_cases s
        · calc F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ + F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ) := by
                simp only [Pp, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                  Matrix.add_mul, Matrix.mul_one]
            _ = Pm := by rw [F.hV0_r, hM, ← sub_eq_add_neg]; rfl
        · calc F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (F.V0 * F.V0ᴴ - F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ) := by
                simp only [Pm, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            _ = Pp := by rw [F.hV0_r, hM, sub_neg_eq_add]; rfl
      calc F.V0 * tiltedP G.cs G.sn ct st s
          = (F.V0 * tiltedP G.cs G.sn ct st s * F.V0ᴴ) * F.V0 * tiltedP G.cs G.sn ct st s := by
            simp only [Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [← Matrix.mul_assoc F.V0, Matrix.mul_assoc,
              tiltedP_idem G.cs G.sn ct st G.hcs hct s]
        _ = tiltedP G.cs G.sn ct st (Equiv.swap 0 1 s) * F.V0 * tiltedP G.cs G.sn ct st s := by
            rw [hConj]
  obtain ⟨σ, hσ⟩ := hSigma
  let πA : Qubit → Equiv.Perm Qubit := fun s => if s = 0 then π0 else π1
  let πB : Qubit → Equiv.Perm Qubit := fun _ => Equiv.refl Qubit
  let φ : Qubit → Qubit → ℂ := fun s a => if s = 0 then φ0 a else φ1 a
  let V : Qubit → Qubit → Qubit → CMatrix (Qubit × B) (Qubit × B) := fun a _ s =>
    gaugeFromCanon G (φ s a • (F.V0 * (if a = 0 then 1 else F.W)))
  refine ⟨πA, πB, σ, V, fun a' b' m' a b m => ?_⟩
  rw [localLiftA_apply]
  by_cases hb : b' = b
  · subst hb
    simp only [↓reduceIte, πB, Equiv.refl_apply, and_true]
    -- Rewrite `g (a', m') (a, m) = gBlk g a' a m' m = gaugeFromCanon G (gBlk (G.toCanonLocal g) a' a) m' m`!
    have hgBlk_back : g (a', m') (a, m) = gaugeFromCanon G (gBlk (G.toCanonLocal g) a' a) m' m := by
      rw [G.gBlk_toCanonLocal, gaugeFromCanon_toCanon]; rfl
    rw [hgBlk_back]
    have hWcomm : ∀ s : Qubit,
        F.V0 * tiltedP G.cs G.sn ct st s * (if a = 0 then 1 else F.W) =
        tiltedP G.cs G.sn ct st (σ s) * (F.V0 * (if a = 0 then 1 else F.W)) *
          tiltedP G.cs G.sn ct st s := by
      intro s
      by_cases ha : a = 0
      · subst ha; simp only [↓reduceIte, Matrix.mul_one]; exact hσ s
      · simp only [ha, ↓reduceIte]
        have hWs : F.W * tiltedP G.cs G.sn ct st s = tiltedP G.cs G.sn ct st s * F.W := by
          have hWhs : F.Wᴴ * tiltedP G.cs G.sn ct st s = tiltedP G.cs G.sn ct st s * F.Wᴴ := by
            fin_cases s
            · exact hW_comm_Pp
            · exact hW_comm_Pm
          have hCT := congrArg Matrix.conjTranspose hWhs
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            (tiltedP_herm G.cs G.sn ct st s).eq] at hCT
          exact hCT.symm
        calc F.V0 * tiltedP G.cs G.sn ct st s * F.W
            = F.V0 * (tiltedP G.cs G.sn ct st s * tiltedP G.cs G.sn ct st s) * F.W := by
              rw [tiltedP_idem G.cs G.sn ct st G.hcs hct s]
          _ = (F.V0 * tiltedP G.cs G.sn ct st s) * (tiltedP G.cs G.sn ct st s * F.W) := by
              simp only [Matrix.mul_assoc]
          _ = (tiltedP G.cs G.sn ct st (σ s) * F.V0 * tiltedP G.cs G.sn ct st s) *
                (F.W * tiltedP G.cs G.sn ct st s) := by rw [← hσ s, ← hWs]
          _ = tiltedP G.cs G.sn ct st (σ s) * F.V0 * (tiltedP G.cs G.sn ct st s * F.W) *
                tiltedP G.cs G.sn ct st s := by simp only [Matrix.mul_assoc]
          _ = tiltedP G.cs G.sn ct st (σ s) * F.V0 * (F.W * tiltedP G.cs G.sn ct st s) *
                tiltedP G.cs G.sn ct st s := by rw [← hWs]
          _ = tiltedP G.cs G.sn ct st (σ s) * (F.V0 * F.W) * tiltedP G.cs G.sn ct st s := by
              simp only [Matrix.mul_assoc, tiltedP_idem G.cs G.sn ct st G.hcs hct s]
    have hTerm : ∀ s : Qubit,
        (if a' = πA s a then
            (gaugeTiltedSectorP G ct st (σ s) * V a b' s * gaugeTiltedSectorP G ct st s) m' m else 0) =
        gaugeFromCanon G ((if a' = πA s a then φ s a else 0) •
          (F.V0 * tiltedP G.cs G.sn ct st s * (if a = 0 then 1 else F.W))) m' m := by
      intro s
      by_cases hcond : a' = πA s a
      · rw [if_pos hcond, if_pos hcond]
        simp only [gaugeTiltedSectorP, V, ← gaugeFromCanon_mul, Matrix.mul_smul,
          Matrix.smul_mul, hWcomm s]
      · rw [if_neg hcond, if_neg hcond, zero_smul]
        simp [gaugeFromCanon]
    simp only [Fin.sum_univ_two, hTerm 0, hTerm 1, one_mul]
    rw [← Matrix.add_apply, ← gaugeFromCanon_add]
    congr 1
    fin_cases a
    · change gBlk (G.toCanonLocal g) a' 0 =
        (if a' = πA 0 0 then φ 0 0 else 0) • (F.V0 * tiltedP G.cs G.sn ct st 0 * 1) +
        (if a' = πA 1 0 then φ 1 0 else 0) • (F.V0 * tiltedP G.cs G.sn ct st 1 * 1)
      have h0 := F.hBlk0 a'
      rw [hGt] at h0
      rw [h0]
      simp only [πA, φ, ↓reduceIte, one_ne_zero, Matrix.mul_one, h0p a', h0m a']
      rfl
    · change gBlk (G.toCanonLocal g) a' 1 =
        (if a' = πA 0 1 then φ 0 1 else 0) • (F.V0 * tiltedP G.cs G.sn ct st 0 * F.W) +
        (if a' = πA 1 1 then φ 1 1 else 0) • (F.V0 * tiltedP G.cs G.sn ct st 1 * F.W)
      have h1 := F.hBlk1 a'
      rw [hGt] at h1
      rw [h1]
      simp only [πA, φ, ↓reduceIte, one_ne_zero, h1p a', h1m a']
      rfl
  · simp [hb, πB]

/-- Symmetric Site-`B` conversion of tilted monomial `ActiveSliceForm` into `IsSectorMonomialABPerm`. -/
theorem activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteB
    {B : Type} [Fintype B] [DecidableEq B]
    {H : CMatrix (Qubit × B) (Qubit × B)}
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h))
    (hGt : F.Gtilde = tiltedGt G.cs G.sn ct st)
    (hV0_sym : F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
               F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st)
    (hW_comm_Pp : F.Wᴴ * tiltedP G.cs G.sn ct st 0 = tiltedP G.cs G.sn ct st 0 * F.Wᴴ)
    (hW_comm_Pm : F.Wᴴ * tiltedP G.cs G.sn ct st 1 = tiltedP G.cs G.sn ct st 1 * F.Wᴴ)
    (hu0p : F.u0p 0 * F.u0p 1 = 0) (hu0m : F.u0m 0 * F.u0m 1 = 0) :
    IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftB h) := by
  obtain ⟨πA, πB, σ, V, hA⟩ := activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA
    G ct st hct h F hGt hV0_sym hW_comm_Pp hW_comm_Pm hu0p hu0m
  refine ⟨πB, πA, σ, fun a b s => V b a s, fun a' b' m' a b m => ?_⟩
  have h1 := hA b' a' m' b a m
  rw [localLiftA_apply] at h1
  rw [localLiftB_apply, h1]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hc : a' = πB s a ∧ b' = πA s b
  · rw [if_pos ⟨hc.2, hc.1⟩, if_pos hc]
  · have hc' : ¬ (b' = πA s b ∧ a' = πB s a) := fun h0 => hc ⟨h0.2, h0.1⟩
    rw [if_neg hc', if_neg hc]

/-- **LITERAL `(ctx, word, hMem, ρM, hρM)` TILTED WEIGHTED SIGNED-`C_4` ARBITRARY-DEPTH PPT CLOSURE:**
Extends `ctx_weightedSignedC4_twoSite_ppt` from untitled `H` (`ct = 0, st = 1`) to **ANY** shared
tilted involution `Gt = ct Z_bip + st H` (`ct^2 + st^2 = 1`) on ANY weighted signed-`C_4`! -/
theorem ctx_weightedSignedC4_tilted_twoSite_ppt
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hActiveA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftA g))
    (hActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftB h)) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let P := gaugeTiltedSectorP G ct st
  have hHerm : ∀ s, (P s).IsHermitian := gaugeTiltedSectorP_herm G ct st
  have hIdem : ∀ s, P s * P s = P s := gaugeTiltedSectorP_idem G ct st hct
  have hOrth : ∀ s t, s ≠ t → P s * P t = 0 := gaugeTiltedSectorP_orth G ct st hct
  have hSum : P 0 + P 1 = 1 := gaugeTiltedSectorP_sum G ct st
  have hA := siteA_all_sectorMonomial_or_all_preservesZ ctx P hHerm hOrth hActiveA
  have hB := siteB_all_sectorMonomial_or_all_preservesZ ctx P hHerm hOrth hActiveB
  rcases hA with hAllPresA | hAllMonoA
  · have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
      intro a1 a2 b1 b2 ha
      rw [hω, Matrix.diagonal_apply]
      have hne : (a1, b1) ≠ (a2, b2) := fun h => ha (congrArg Prod.fst h)
      simp [hne]
    exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
      (fun g hg => hAllPresA g (hMem (.siteA g) hg)) ρM hρM
  · rcases hB with hAllPresB | hAllMonoB
    · have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
        intro a1 a2 b1 b2 hb
        rw [hω, Matrix.diagonal_apply]
        have hne : (a1, b1) ≠ (a2, b2) := fun h => hb (congrArg Prod.snd h)
        simp [hne]
      exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt
        ctx.ω.matrix ctx.ω.positive hωZB word
        (fun h hh => hAllPresB h (hMem (.siteB h) hh)) ρM hρM
    · have hEvery : ∀ W ∈ word.reverse.map LocalLetter.toMatrix,
          IsSectorMonomialAB P W := by
        intro W hW
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hW
        have hl' : l ∈ word := List.mem_reverse.mp hl
        cases l with
        | siteA g => exact hAllMonoA g (hMem (.siteA g) hl')
        | siteB h => exact hAllMonoB h (hMem (.siteB h) hl')
      have hProdMono : IsSectorMonomialAB P (localCircuit word) := by
        rw [localCircuit_eq_reverse_prod]
        exact isSectorMonomialAB_list_prod P hIdem hOrth hSum _ hEvery
      rw [hω]
      exact signedC4_all_structI_arbitrary_depth_ppt P hHerm hOrth
        (localCircuit word) hProdMono w hw ρM hρM

/-- Direct `not_gie` return of `ctx_weightedSignedC4_tilted_twoSite_ppt`. -/
theorem ctx_weightedSignedC4_tilted_twoSite_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (G : WeightedSignedC4Gauge (Qubit × B) H)
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ))
    (hActiveA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftA g))
    (hActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftB h)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_weightedSignedC4_tilted_twoSite_ppt ctx H G ct st hct w hw hω word hMem ρM hρM hActiveA hActiveB

end WeightedSignedC4CrossTiltAndPPT

/-! ### Section 4: Literal-`ctx` Connected 4-Vertex `(2, 2)` & Connected-$|J| \ge 3$ End-to-End Capstone -/

section ConnectedGe3MasterCapstone

/-- **Literal-`ctx` Non-Bipartite 4-Vertex `(2, 2)` Possibility `(α)` Elimination:**
Directly from literal `ctx : QuantumContext B` with `r = 2` Type-I `ω` (`B0, B1` linearly
independent, positive diagonal `A`-marginal `p0, p1 > 0, p0 + p1 = 1`) and ANY connected
4-vertex zero-diagonal Hermitian involution `H` containing a triangle `a - b - c - a`:
EVERY active local `A`-gate `g` in `ctx.G` (`¬ IsPassiveColSlice g 0`) CANNOT satisfy
Possibility `(α)` (`‖F.u0p 0‖^2 ≠ ‖F.u0m 0‖^2`)! Zero wrapper hypotheses — pulls `ActiveSliceForm`,
`MAT(g)`, `MAT(gᴴ)`, `MAT(g^2)`, and `POP(g)` directly from literal `ctx.G` + `ctx.hAnn`! -/
theorem ctx_nonbipartite_4vertex_r2_typeI_no_alpha_active
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hHerm : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (e : Fin 4 ≃ (Qubit × B))
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceForm (H.submatrix e e)
      (g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e)
                   (Equiv.prodCongr (Equiv.refl Qubit) e)))
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    False := by
  have hNe : H ≠ 0 := by intro h0; exact hab (by simp [h0])
  let He : CMatrix (Fin 4) (Fin 4) := H.submatrix e e
  let pe : (Qubit × Fin 4) ≃ (Qubit × (Qubit × B)) := Equiv.prodCongr (Equiv.refl Qubit) e
  let ge : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) := g.submatrix pe pe
  have hHe_herm : He.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    simpa [He, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hHerm.eq (e i)) (e j)
  have hHe_diag : ∀ i, He i i = 0 := fun i => hDiag (e i)
  have hHe_sq : He * He = 1 := by
    have h1 : He * He = (H * H).submatrix e e := Matrix.submatrix_mul_equiv H H e e e
    rw [h1, hSq]; ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hHe_conn : IsConnectedGraph He := by
    intro i j
    have hR := hConn (e i) (e j)
    have hLift : ∀ x y : Qubit × B, graphReach H x y → graphReach He (e.symm x) (e.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        refine ih.trans (Relation.ReflTransGen.single ⟨?_, ?_⟩)
        · exact fun h0 => hyz.1 (e.symm.injective h0)
        · simpa [He, Matrix.submatrix_apply, Equiv.apply_symm_apply] using hyz.2
    simpa [Equiv.symm_apply_apply] using hLift (e i) (e j) hR
  have hg_unit_l : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hg_unit_r : g * gᴴ = 1 := mul_eq_one_comm.mp hg_unit_l
  have hge_unit_r : ge * geᴴ = 1 := by
    have h1 : geᴴ = gᴴ.submatrix pe pe := by ext i j; rfl
    rw [h1, Matrix.submatrix_mul_equiv g gᴴ pe pe pe, hg_unit_r]
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hSubL : ∀ A : CMatrix (Qubit × B) (Qubit × B),
      InStrictB2L H A → InStrictB2L He (A.submatrix e e) := by
    rintro A ⟨d, c, rfl⟩
    refine ⟨fun i => d (e i), c, ?_⟩
    ext i j
    simp only [He, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Equiv.apply_eq_iff_eq]
  have hgBlk_sub : ∀ (u : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (r s : Qubit),
      gBlk (u.submatrix pe pe) r s = (gBlk u r s).submatrix e e := fun u r s => by
    ext i j; rfl
  -- Extract `hRow00_L, hRow01_L, hRow11_L` from `localA_r2_typeI_adj_slice_grams_in_L`:
  have hRow00_L : InStrictB2L He (gBlk ge 0 0 * (gBlk ge 0 0)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω g hg 0 0).1
    have hEq : gBlk ge 0 0 * (gBlk ge 0 0)ᴴ = (gBlk g 0 0 * (gBlk g 0 0)ᴴ).submatrix e e := by
      rw [hgBlk_sub g 0 0, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [hEq]; exact hSubL _ h
  have hRow01_L : InStrictB2L He (gBlk ge 0 0 * (gBlk ge 0 1)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω g hg 1 0).1
    have hEq : gBlk ge 0 0 * (gBlk ge 0 1)ᴴ = (gBlk g 0 0 * (gBlk g 0 1)ᴴ).submatrix e e := by
      rw [hgBlk_sub g 0 0, hgBlk_sub g 0 1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [hEq]; exact hSubL _ h
  have hRow11_L : InStrictB2L He (gBlk ge 1 0 * (gBlk ge 1 1)ᴴ) := by
    have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω g hg 1 0).2
    have hEq : gBlk ge 1 0 * (gBlk ge 1 1)ᴴ = (gBlk g 1 0 * (gBlk g 1 1)ᴴ).submatrix e e := by
      rw [hgBlk_sub g 1 0, hgBlk_sub g 1 1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [hEq]; exact hSubL _ h
  -- Extract `hMatG2` from `localA_r2_typeI_slice_grams_in_L` applied to `g * g`:
  have hg2 : localLiftA (g * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
  have hMatG2 : InStrictB2L He ((gBlk (ge * ge) 0 0)ᴴ * gBlk (ge * ge) 0 0) := by
    have h := (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω (g * g) hg2 0 0).1
    have hge2 : ge * ge = (g * g).submatrix pe pe := Matrix.submatrix_mul_equiv g g pe pe pe
    have hEq : (gBlk (ge * ge) 0 0)ᴴ * gBlk (ge * ge) 0 0 =
        ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0).submatrix e e := by
      rw [hge2, hgBlk_sub (g * g) 0 0, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [hEq]; exact hSubL _ h
  -- Extract `hPop` from `localA_mixed_diagA_pop_in_L_real`:
  have hPop : ∀ k : Fin 4,
      InStrictB2L He
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk ge 0 0 k m)) (fun m => star (gBlk ge 0 0 k m)) +
                     ketBra (fun m => star (gBlk ge 1 0 k m)) (fun m => star (gBlk ge 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk ge 0 1 k m)) (fun m => star (gBlk ge 0 1 k m)) +
                     ketBra (fun m => star (gBlk ge 1 1 k m)) (fun m => star (gBlk ge 1 1 k m)))) := by
    intro k
    obtain ⟨hPopEq, dM, cM, hDM⟩ :=
      localA_mixed_diagA_pop_in_L_real ctx H hHerm hDiag hNe hKern p0 p1 hMarg g hg (e k)
    have hL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA g) (e k)) :=
      ⟨fun i => (dM i : ℂ), (cM : ℂ), hDM⟩
    have hSub := hSubL _ hL
    have hEq : (compressedEffect ctx.ω.matrix (localLiftA g) (e k)).submatrix e e =
        (p0 : ℂ) • (ketBra (fun m => star (gBlk ge 0 0 k m)) (fun m => star (gBlk ge 0 0 k m)) +
                    ketBra (fun m => star (gBlk ge 1 0 k m)) (fun m => star (gBlk ge 1 0 k m))) +
        (p1 : ℂ) • (ketBra (fun m => star (gBlk ge 0 1 k m)) (fun m => star (gBlk ge 0 1 k m)) +
                    ketBra (fun m => star (gBlk ge 1 1 k m)) (fun m => star (gBlk ge 1 1 k m))) := by
      rw [hPopEq]; ext i j
      simp [ge, pe, gBlk, ketBra, Matrix.vecMulVec_apply, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply]
    rwa [hEq] at hSub
  exact nonbipartite_4vertex_alpha_active_false He hHe_herm hHe_diag hHe_sq hHe_conn ge hge_unit_r
    (e.symm a) (e.symm b) (e.symm c)
    (by simpa [He, Matrix.submatrix_apply, Equiv.apply_symm_apply] using hab)
    (by simpa [He, Matrix.submatrix_apply, Equiv.apply_symm_apply] using hbc)
    (by simpa [He, Matrix.submatrix_apply, Equiv.apply_symm_apply] using hca)
    F hAlpha hRow00_L hRow01_L hRow11_L hMatG2 p0 p1 hp0 hp1 hpSum hPop

/-- **Literal-`ctx` Connected 4-Vertex `(2, 2)` Involution `r = 2` Type-I Master Dichotomy & PPT Closure:**
For ANY literal `ctx : QuantumContext B` with `Fintype.card (Qubit × B) = 4`, connected zero-diagonal
Hermitian involution `H` (`Hᴴ = H, H^2 = 1`), diagonal `r = 2` Type-I `ω = diag(w)` with linearly
independent `B0, B1` and positive diagonal `A`-marginal `(p0, p1)`:
splits constructively via `connected_4vertex_involution_bipartite_or_triangle` into:
1. **Bipartite Weighted Signed-`C_4` Branch:** Constructs `G : WeightedSignedC4Gauge (Qubit × B) H`;
   for any shared tilt `(ct, st)` (`ct^2 + st^2 = 1, st ≠ 0`) under which active gates satisfy
   Possibility `(α)` with same-tilt `V0 * Gt * V0ᴴ = ± Gt` (and passive gates satisfy `PreservesZOnA`),
   invokes `weightedSignedC4_alpha_tilted_W_comm_and_monomial` + `activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm`
   + `ctx_weightedSignedC4_tilted_twoSite_ppt` directly from literal `ctx.G` + `ctx.hAnn` to prove
   arbitrary-depth PPT + `not_gie`!
2. **Non-Bipartite 4-Vertex `(2, 2)` Branch (with explicit triangle `a - b - c - a`):**
   Directly from literal `ctx.G` + `ctx.hAnn`, proves NO Possibility `(α)` active gate exists
   (`ctx_nonbipartite_4vertex_r2_typeI_no_alpha_active`), so under the narrow residual hypotheses
   (no Possibility `(β)` active gate + passive gates satisfy `PreservesZOnA`), every local `A`-gate
   satisfies `PreservesZOnA`, giving arbitrary-depth PPT + `not_gie` via `oneSite_Z_invariance_ppt`! -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt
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
    -- Honest narrow residual hypotheses (explicit, zero hidden assumptions):
    -- (1) On non-bipartite 4-vertex: passive `A`-gates satisfy `PreservesZOnA`, and no Possibility `(β)` active `A`-gate.
    (hNonBipRes : (∃ a b c : Qubit × B, H a b ≠ 0 ∧ H b c ≠ 0 ∧ H c a ≠ 0) →
      (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g) ∧
      (∀ (e : Fin 4 ≃ (Qubit × B)) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        localLiftA g ∈ ctx.G →
        ∀ F : ActiveSliceForm (H.submatrix e e)
          (g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e)
                       (Equiv.prodCongr (Equiv.refl Qubit) e)),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2))
    -- (2) On bipartite weighted signed-`C_4`: shared tilt `(ct, st)` (`st ≠ 0`) with same-tilt active gates
    --     (eliminating shifted-tilt `sin δ ≠ 0` and Possibility `(β)`), and passive gates satisfy `PreservesZOnA`.
    (hBipRes : ∀ G : WeightedSignedC4Gauge (Qubit × B) H,
      ∃ (ct st : ℝ), ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧
        (∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
          ∃ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
            F.Gtilde = tiltedGt G.cs G.sn ct st ∧
            ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
            (F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
             F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st)) ∧
        (∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
          IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftB h))) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hNe : H ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hSq (Classical.arbitrary (Qubit × B))) (Classical.arbitrary (Qubit × B))
    simp [h0] at h1
  rcases connected_4vertex_involution_bipartite_or_triangle H hCard hHerm hDiag hSq hConn with
    ⟨⟨G⟩⟩ | ⟨a, b, c, hab, hbc, hca⟩
  · -- Branch 1: Bipartite Weighted Signed-`C_4`!
    obtain ⟨ct, st, hct, hst_ne, hActA_form, hActB_perm⟩ := hBipRes G
    have hActA_perm : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
        IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftA g) := by
      intro g hg hNotPres
      obtain ⟨F, hGt, hAlpha, hV0_sym⟩ := hActA_form g hg hNotPres
      have hg_unit_l : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
      have hg_unit_r : g * gᴴ = 1 := mul_eq_one_comm.mp hg_unit_l
      have hgC_unit_r : G.toCanonLocal g * (G.toCanonLocal g)ᴴ = 1 := by
        rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hg_unit_r]
        ext ⟨a', i'⟩ ⟨a, i⟩
        simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq]
        by_cases h1 : a' = a ∧ i' = i
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, mul_one]
          calc star (G.φ i') * G.φ i' = G.φ i' * star (G.φ i') := mul_comm _ _
            _ = 1 := G.hφ i'
        · have h1' : ¬ (a' = a ∧ G.e i' = G.e i) := fun h0 => h1 ⟨h0.1, G.e.injective h0.2⟩
          rw [if_neg h1', if_neg h1]; ring
      have hInL_can : ∀ A : CMatrix (Qubit × B) (Qubit × B),
          InStrictB2L H A → InStrictB2L (weightedSignedC4H G.cs G.sn) (G.toCanon A) := by
        intro A hA
        exact (G.inStrictB2L_iff A).mp hA
      have hRow01_L : InStrictB2L (weightedSignedC4H G.cs G.sn)
          (gBlk (G.toCanonLocal g) 0 0 * (gBlk (G.toCanonLocal g) 0 1)ᴴ) := by
        have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).1
        have hEq : gBlk (G.toCanonLocal g) 0 0 * (gBlk (G.toCanonLocal g) 0 1)ᴴ =
            G.toCanon (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
          rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
        rw [hEq]; exact hInL_can _ h
      have hRow11_L : InStrictB2L (weightedSignedC4H G.cs G.sn)
          (gBlk (G.toCanonLocal g) 1 0 * (gBlk (G.toCanonLocal g) 1 1)ᴴ) := by
        have h := (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
        have hEq : gBlk (G.toCanonLocal g) 1 0 * (gBlk (G.toCanonLocal g) 1 1)ᴴ =
            G.toCanon (gBlk g 1 0 * (gBlk g 1 1)ᴴ) := by
          rw [G.toCanon_mul, G.toCanon_conjTranspose, G.gBlk_toCanonLocal, G.gBlk_toCanonLocal]
        rw [hEq]; exact hInL_can _ h
      have hPopC : ∀ k : Fin 4,
          InStrictB2L (weightedSignedC4H G.cs G.sn)
            ((p0 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal g) 0 0 k m))
                                (fun m => star (gBlk (G.toCanonLocal g) 0 0 k m)) +
                         ketBra (fun m => star (gBlk (G.toCanonLocal g) 1 0 k m))
                                (fun m => star (gBlk (G.toCanonLocal g) 1 0 k m))) +
             (p1 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal g) 0 1 k m))
                                (fun m => star (gBlk (G.toCanonLocal g) 0 1 k m)) +
                         ketBra (fun m => star (gBlk (G.toCanonLocal g) 1 1 k m))
                                (fun m => star (gBlk (G.toCanonLocal g) 1 1 k m)))) := by
        intro k
        obtain ⟨hPopEq, dM, cM, hDM⟩ :=
          localA_mixed_diagA_pop_in_L_real ctx H hHerm hDiag hNe hKern p0 p1 hMargA g hg (G.e k)
        have hL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA g) (G.e k)) :=
          ⟨fun i => (dM i : ℂ), (cM : ℂ), hDM⟩
        have hCan := hInL_can _ hL
        have hKB : ∀ a' a : Qubit,
            G.toCanon (ketBra (fun m => star (gBlk g a' a (G.e k) m))
                              (fun m => star (gBlk g a' a (G.e k) m))) =
            ketBra (fun i => star (gBlk (G.toCanonLocal g) a' a k i))
                   (fun i => star (gBlk (G.toCanonLocal g) a' a k i)) := by
          intro a' a; ext i j
          rw [G.toCanon_apply]
          simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
            Pi.star_apply, star_star, star_mul']
          linear_combination -(star (G.φ i) * star (g (a', G.e k) (a, G.e i)) *
            g (a', G.e k) (a, G.e j) * G.φ j) * G.hφ k
        have hEq : G.toCanon (compressedEffect ctx.ω.matrix (localLiftA g) (G.e k)) =
            (p0 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal g) 0 0 k m))
                               (fun m => star (gBlk (G.toCanonLocal g) 0 0 k m)) +
                        ketBra (fun m => star (gBlk (G.toCanonLocal g) 1 0 k m))
                               (fun m => star (gBlk (G.toCanonLocal g) 1 0 k m))) +
            (p1 : ℂ) • (ketBra (fun m => star (gBlk (G.toCanonLocal g) 0 1 k m))
                               (fun m => star (gBlk (G.toCanonLocal g) 0 1 k m)) +
                        ketBra (fun m => star (gBlk (G.toCanonLocal g) 1 1 k m))
                               (fun m => star (gBlk (G.toCanonLocal g) 1 1 k m))) := by
          rw [hPopEq, G.toCanon_add, G.toCanon_smul, G.toCanon_smul, G.toCanon_add, G.toCanon_add,
            hKB 0 0, hKB 1 0, hKB 0 1, hKB 1 1]
        rwa [hEq] at hCan
      have hW_and_mono :
          (F.Wᴴ * tiltedP G.cs G.sn ct st 0 = tiltedP G.cs G.sn ct st 0 * F.Wᴴ) ∧
          (F.Wᴴ * tiltedP G.cs G.sn ct st 1 = tiltedP G.cs G.sn ct st 1 * F.Wᴴ) ∧
          F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
        rcases hV0_sym with hPos | hNeg
        · exact weightedSignedC4_alpha_tilted_W_comm_and_monomial G.cs G.sn ct st ct st
            G.hcs G.hcs_ne G.hsn_ne hct hst_ne hct hst_ne (G.toCanonLocal g) hgC_unit_r F hGt
            hAlpha hPos hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPopC
        · have hNeg' : F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn (-ct) (-st) := by
            rw [hNeg]; ext i j
            simp [tiltedGt, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply]; ring
          exact weightedSignedC4_alpha_tilted_W_comm_and_monomial G.cs G.sn ct st (-ct) (-st)
            G.hcs G.hcs_ne G.hsn_ne hct hst_ne (by linarith) (neg_ne_zero.mpr hst_ne)
            (G.toCanonLocal g) hgC_unit_r F hGt hAlpha hNeg' hRow01_L hRow11_L p0 p1 hp0 hp1 hpSum hPopC
      exact activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA G ct st hct g F hGt
        hV0_sym hW_and_mono.1 hW_and_mono.2.1 hW_and_mono.2.2.1 hW_and_mono.2.2.2
    exact ctx_weightedSignedC4_tilted_twoSite_ppt ctx H G ct st hct w hw hω_diag word hMem
      ρM hρM hActA_perm hActB_perm
  · -- Branch 2: Non-Bipartite 4-Vertex `(2, 2)` Involution (triangle `a - b - c - a`)!
    obtain ⟨hPassPres, hNoBeta⟩ := hNonBipRes ⟨a, b, c, hab, hbc, hca⟩
    let e : Fin 4 ≃ (Qubit × B) := (Fintype.equivFinOfCardEq hCard).symm
    have hAllPresA : ∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g := by
      intro g hg
      by_cases hPass : IsPassiveColSlice g 0
      · exact hPassPres g hg hPass
      · exfalso
        have hg_unit_l : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hg_unit_r : g * gᴴ = 1 := mul_eq_one_comm.mp hg_unit_l
        have hG0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0) := fun r s =>
          (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).1
        have hG1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1) := fun r s =>
          (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).2
        -- Transport `g` to `Fin 4` via `e` and invoke `active_slice_normal_form` + `ctx_nonbipartite_4vertex_r2_typeI_no_alpha_active`!
        let He : CMatrix (Fin 4) (Fin 4) := H.submatrix e e
        let pe : (Qubit × Fin 4) ≃ (Qubit × (Qubit × B)) := Equiv.prodCongr (Equiv.refl Qubit) e
        let ge : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) := g.submatrix pe pe
        have hHe_herm : He.IsHermitian := by
          rw [Matrix.IsHermitian]; ext i j
          simpa [He, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using
            congrFun (congrFun hHerm.eq (e i)) (e j)
        have hHe_diag : ∀ i, He i i = 0 := fun i => hDiag (e i)
        have hHe_ne : He ≠ 0 := by
          intro h0
          have := congrFun (congrFun h0 (e.symm a)) (e.symm b)
          simp [He, Matrix.submatrix_apply, Equiv.apply_symm_apply, hab] at this
        have hHe_sq : He * He = 1 := by
          have h1 : He * He = (H * H).submatrix e e := Matrix.submatrix_mul_equiv H H e e e
          rw [h1, hSq]; ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
        have hHe_conn : IsConnectedGraph He := by
          intro i j
          have hLift : ∀ x y : Qubit × B, graphReach H x y → graphReach He (e.symm x) (e.symm y) := by
            intro x y hxy
            induction hxy with
            | refl => exact Relation.ReflTransGen.refl
            | @tail y z _ hyz ih =>
              refine ih.trans (Relation.ReflTransGen.single ⟨?_, ?_⟩)
              · exact fun h0 => hyz.1 (e.symm.injective h0)
              · simpa [He, Matrix.submatrix_apply, Equiv.apply_symm_apply] using hyz.2
          simpa [Equiv.symm_apply_apply] using hLift (e i) (e j) (hConn (e i) (e j))
        have hge_l : geᴴ * ge = 1 := by
          have h1 : geᴴ = gᴴ.submatrix pe pe := by ext i j; rfl
          rw [h1, Matrix.submatrix_mul_equiv gᴴ g pe pe pe, hg_unit_l]
          ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]
        have hge_r : ge * geᴴ = 1 := mul_eq_one_comm.mp hge_l
        have hSubL : ∀ A : CMatrix (Qubit × B) (Qubit × B),
            InStrictB2L H A → InStrictB2L He (A.submatrix e e) := by
          rintro A ⟨d, c, rfl⟩
          refine ⟨fun i => d (e i), c, ?_⟩
          ext i j
          simp only [He, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
            Matrix.smul_apply, smul_eq_mul, Equiv.apply_eq_iff_eq]
        have hGe0 : ∀ r s : Qubit, InStrictB2L He ((gBlk ge r 0)ᴴ * gBlk ge s 0) := by
          intro r s
          have hEq : (gBlk ge r 0)ᴴ * gBlk ge s 0 = ((gBlk g r 0)ᴴ * gBlk g s 0).submatrix e e := by
            have h1 : gBlk ge r 0 = (gBlk g r 0).submatrix e e := by ext i j; rfl
            have h2 : gBlk ge s 0 = (gBlk g s 0).submatrix e e := by ext i j; rfl
            rw [h1, h2, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
          rw [hEq]; exact hSubL _ (hG0 r s)
        have hGe1 : ∀ r s : Qubit, InStrictB2L He ((gBlk ge r 1)ᴴ * gBlk ge s 1) := by
          intro r s
          have hEq : (gBlk ge r 1)ᴴ * gBlk ge s 1 = ((gBlk g r 1)ᴴ * gBlk g s 1).submatrix e e := by
            have h1 : gBlk ge r 1 = (gBlk g r 1).submatrix e e := by ext i j; rfl
            have h2 : gBlk ge s 1 = (gBlk g s 1).submatrix e e := by ext i j; rfl
            rw [h1, h2, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
          rw [hEq]; exact hSubL _ (hG1 r s)
        have hAct0_e : ¬ IsPassiveColSlice ge 0 := by
          intro hPe; apply hPass
          intro r s m1 m2 hm
          have hEq : ((gBlk ge r 0)ᴴ * gBlk ge s 0) (e.symm m1) (e.symm m2) =
              ((gBlk g r 0)ᴴ * gBlk g s 0) m1 m2 := by
            have h1 : (gBlk ge r 0)ᴴ * gBlk ge s 0 = ((gBlk g r 0)ᴴ * gBlk g s 0).submatrix e e := by
              have hr : gBlk ge r 0 = (gBlk g r 0).submatrix e e := by ext i j; rfl
              have hs : gBlk ge s 0 = (gBlk g s 0).submatrix e e := by ext i j; rfl
              rw [hr, hs, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
            rw [h1]; simp [Matrix.submatrix_apply, Equiv.apply_symm_apply]
          rw [← hEq]
          exact hPe r s (e.symm m1) (e.symm m2) (fun h0 => hm (e.symm.injective h0))
        obtain ⟨F⟩ := active_slice_normal_form He hHe_herm hHe_diag hHe_ne hHe_sq hHe_conn
          ge hge_l hge_r hGe0 hGe1 hAct0_e
        exact ctx_nonbipartite_4vertex_r2_typeI_no_alpha_active ctx H hHerm hDiag hSq hConn e
          a b c hab hbc hca hKern B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hg F
          (hNoBeta e g hg F)
    have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
      intro a1 a2 b1 b2 ha
      rw [hω_diag, Matrix.diagonal_apply]
      have hne : (a1, b1) ≠ (a2, b2) := fun h => ha (congrArg Prod.fst h)
      simp [hne]
    exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
      (fun g hg => hAllPresA g (hMem (.siteA g) hg)) ρM hρM

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie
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
    (hNonBipRes : (∃ a b c : Qubit × B, H a b ≠ 0 ∧ H b c ≠ 0 ∧ H c a ≠ 0) →
      (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g) ∧
      (∀ (e : Fin 4 ≃ (Qubit × B)) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        localLiftA g ∈ ctx.G →
        ∀ F : ActiveSliceForm (H.submatrix e e)
          (g.submatrix (Equiv.prodCongr (Equiv.refl Qubit) e)
                       (Equiv.prodCongr (Equiv.refl Qubit) e)),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2))
    (hBipRes : ∀ G : WeightedSignedC4Gauge (Qubit × B) H,
      ∃ (ct st : ℝ), ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧
        (∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
          ∃ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
            F.Gtilde = tiltedGt G.cs G.sn ct st ∧
            ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
            (F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = tiltedGt G.cs G.sn ct st ∨
             F.V0 * tiltedGt G.cs G.sn ct st * F.V0ᴴ = -tiltedGt G.cs G.sn ct st)) ∧
        (∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
          IsSectorMonomialABPerm (gaugeTiltedSectorP G ct st) (localLiftB h))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_connected_4vertex_involution_r2_typeI_ppt ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hNonBipRes hBipRes

end ConnectedGe3MasterCapstone

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ConnectedGe3
