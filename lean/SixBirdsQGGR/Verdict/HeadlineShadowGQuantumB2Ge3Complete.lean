/-
Six Birds QG–GR: Strict-B2 Connected `|J| ≥ 3` Micro-Boundary Sweep & Complete Masters
(`HeadlineShadowGQuantumB2Ge3Complete.lean`)

Final micro-boundary sweep building strictly on top of
`HeadlineShadowGQuantumB2Ge3Unconditional.lean` (keeping all 11 prior lane modules 100%
byte-identical):

1. **Section 1 — Unconditional Passive + Active Closure Discharges (Priority 3(a)):**
   - `isSectorMonomialABPerm_of_adj_siteA` & `_siteB`: if `gᴴ` is active on col 0, `g` is
     IMMEDIATELY `IsSectorMonomialABPerm P` (ZERO `HasActiveSixWordClosure` needed!).
   - `passive_const_norm_ne_half_mul_active_isActive_nonbipartite`: on ANY connected non-bipartite
     `H` (triangle `a - b - c - a`) and ANY shifted Hermitian involution `G0 = diag(d0) + γ0 • H`,
     for ANY unitary passive `g` with constant col-0 norm `(gBlk g 0 0)ᴴ * gBlk g 0 0 = c0 • 1`
     (`c0 ≠ 1/2`, ZERO assumption on `Wp` and ZERO `L_H`!) and ANY active `(α)` gate `g0`,
     `¬ IsPassiveColSlice (g * g0) 0` (hence `HasActiveSixWordClosure g g0` UNCONDITIONALLY!).
   - `passive_const_norm_c_half_mul_active_comm_G0`: even at `c0 = 1/2`, `IsPassiveColSlice (g * g0) 0`
     forces `M = (1/2) • 1` and `F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 1) * F0.V0` to commute with `G0`!
   - `passive_const_norm_ne_half_mul_active_isActive_zeroDiag`: 12-line universal kill for ALL
     `c0 ≠ 1/2` on ANY zero-diagonal Hermitian involution `G0` (covering untitled bipartite
     `weightedSignedC4H cs sn` AND untitled 4-vertex triangles with ZERO connectivity needed!).
   - `passive_mul_active_left_edge_sum_one`: for ARBITRARY (non-constant!) passive `g`
     (`gBlk g 0 0 = V * diag(u0)`, `gBlk g 1 0 = V * diag(u1)`) and ANY active `(α)` `g0`
     (`F0.Wᴴ` commuting with `Pp, Pm`), `IsPassiveColSlice (g0 * g) 0` forces
     `‖u0 i‖^2 + ‖u0 j‖^2 = 1` on EVERY off-diagonal edge `(Vᴴ * G0 * V) i j ≠ 0`!
   - `passive_twoSite_activeA_const_col0_norm_siteB`: site-`B` mirror of
     `passive_twoSite_activeB_const_col0_norm` directly from `ctx.hAnn`.

2. **Section 2 — Universal `(β)` Unitary Factorization & Automatic `gᴴ` Bootstrap for `hExistsSymW`
   (Priority 1):**
   - `nonbipartite_shifted_unitary_in_L_dichotomy`: on connected non-bipartite `H` and shifted
     involution `G0 = diag(d0) + γ0 • H`, EVERY unitary `Y ∈ InStrictB2L H` is EITHER purely
     diagonal `diag(δ)` OR `α • G0 + z • 1` (commuting with `G0`, `Yᴴ * G0 * Y = G0`)!
   - `nonbipartite_shifted_herm_involution_in_L_dichotomy`: 5-line corollary classifying every
     Hermitian involution `Y ∈ InStrictB2L H` as diagonal OR `±G0`.
   - `beta_adj_grams_unitary_scaled`: for EVERY active `(β)` gate `g`, the row-0/row-1 off-diagonal
     Grams `B00 * B01ᴴ` and `B10 * B11ᴴ` are scaled unitaries (`(c0 * (1 - c0)) • 1`)!
   - `nonbipartite_shifted_beta_adj_nondiag_supplies_symW`: if ANY active `(β)` gate `g` has BOTH
     `B00 * B01ᴴ` and `B10 * B11ᴴ` non-diagonal, then `gᴴ ∈ ctx.G` AUTOMATICALLY supplies
     `F' : ActiveSliceFormGen G0 gᴴ` with `F'.Wᴴ * G0 * F'.W = ±G0` — discharging `hExistsSymW`
     from `gᴴ` itself!

3. **Section 3 — Bipartite Weighted Signed-`C_4` Orthogonal-Pair Dichotomy & Arbitrary-`(V0, W)`
   Diagonal-`V0` `(β)` Elimination (Priority 2):**
   - `phasedTiltedGt` + Hermiticity & involution proofs for `z0 ∈ ℂ×`.
   - `bipartite_c4_orth_pair_in_L_dichotomy` & `bipartite_c4_orth_pair_phased_eigen`: exact
     classification of every orthogonal pair `A, B ∈ InStrictB2L (weightedSignedC4H cs sn)` with
     `Aᴴ * B = 0` (`A = 0 ∨ B = 0 ∨ (both diagonal) ∨ (rank-2 phased-tilted pair with z0 * z1 = 1)`).
   - `bipartite_c4_eigenvector_ketbra_not_in_L`: NO nonzero eigenvector `v` of tilted
     `Gt = tiltedGt cs sn ct st` (`st ≠ 0`) has `ketBra v v ∈ InStrictB2L (weightedSignedC4H cs sn)`.
   - `bipartite_c4_beta_diag_V0_nonantipodal_false`: kills arbitrary-`W` diagonal-`V0` active `(β)`
     gates on `weightedSignedC4H cs sn` (`cs^2 + sn^2 = 1, cs ≠ 0, sn ≠ 0`) for every tilted `Gt`
     (`st ≠ 0`) whenever `s ≠ ±Zbip` OR non-antipodal (`u0p 0 * u0m 1 + u0p 1 * u0m 0 ≠ 0`).

4. **Section 4 — Upgraded `v5` / `v6` Zero-Wrapper Masters:**
   - `ctx_nonbipartite_shifted_involution_literal_sep_v5` / `_ppt_v5` / `_not_gie_v5`
   - `ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v5`
   - `ctx_connected_4vertex_involution_r2_typeI_sep_v6` / `_ppt_v6` / `_not_gie_v6`

STRICT DISCIPLINE: zero `sorry`, zero `admit`, zero new `axiom`s, strictly std-3 axioms
`[propext, Quot.sound, Classical.choice]`.
-/

import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Unconditional

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete

open FrozenCarrier Semantics
open SixBirdsQGGR.Verdict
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
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Unconditional
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private theorem inStrictB2L_sub_c {M : Type*} [Fintype M] [DecidableEq M]
    {H X Y : CMatrix M M} (hX : InStrictB2L H X) (hY : InStrictB2L H Y) :
    InStrictB2L H (X - Y) := by
  have h1 := inStrictB2L_add hX (inStrictB2L_smul (-1 : ℂ) hY)
  have hEq : X + (-1 : ℂ) • Y = X - Y := by ext i j; simp [sub_eq_add_neg]
  rwa [hEq] at h1

private theorem diag_conjTranspose_c {M : Type*} [DecidableEq M] (d : M → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

private theorem matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (h : Matrix.trace (A * Aᴴ) = 0) : A = 0 := by
  have hRe := congrArg Complex.re h
  have hSum : (Matrix.trace (A * Aᴴ)).re = ∑ i : M, ∑ j : M, ‖A i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hSum, Complex.zero_re] at hRe
  ext i j
  have hRow : ∑ k : M, ‖A i k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _).mp hRe i (Finset.mem_univ i)
  have hEnt : ‖A i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp hRow j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hEnt)

private theorem matrix_eq_zero_of_conjTranspose_mul_eq_zero {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (h : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hjj := congrArg Complex.re (congrFun (congrFun h j) j)
  have hSum : ((Aᴴ * A) j j).re = ∑ k : M, ‖A k j‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hSum, Matrix.zero_apply, Complex.zero_re] at hjj
  have hTerm : ‖A i j‖ ^ 2 = 0 := by
    have hNonneg : ∀ k ∈ (Finset.univ : Finset M), (0 : ℝ) ≤ ‖A k j‖ ^ 2 := fun _ _ => sq_nonneg _
    exact (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hjj i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hTerm)

private theorem matrix_mul_conjTranspose_eq_smul_one_of_left {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (c : ℝ) (h : Aᴴ * A = (c : ℂ) • (1 : CMatrix M M)) :
    A * Aᴴ = (c : ℂ) • (1 : CMatrix M M) := by
  by_cases hc : c = 0
  · subst hc
    rw [Complex.ofReal_zero, zero_smul] at h ⊢
    have hA0 : A = 0 := matrix_eq_zero_of_conjTranspose_mul_eq_zero A h
    rw [hA0, Matrix.zero_mul]
  · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hL : ((c : ℂ)⁻¹ • Aᴴ) * A = 1 := by
      rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hcC, one_smul]
    have hR : A * ((c : ℂ)⁻¹ • Aᴴ) = 1 := mul_eq_one_comm.mp hL
    calc A * Aᴴ = (c : ℂ) • (A * ((c : ℂ)⁻¹ • Aᴴ)) := by
          rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcC, one_smul]
      _ = (c : ℂ) • 1 := by rw [hR]

private theorem matrix_conjTranspose_mul_eq_smul_one_of_right {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (c : ℝ) (h : A * Aᴴ = (c : ℂ) • (1 : CMatrix M M)) :
    Aᴴ * A = (c : ℂ) • (1 : CMatrix M M) := by
  have h' : (Aᴴ)ᴴ * Aᴴ = (c : ℂ) • (1 : CMatrix M M) := by rwa [Matrix.conjTranspose_conjTranspose]
  simpa [Matrix.conjTranspose_conjTranspose] using
    matrix_mul_conjTranspose_eq_smul_one_of_left Aᴴ c h'

private theorem unitary_const_col0_block_grams {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (c0 : ℝ) (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M)) :
    gBlk g 0 0 * (gBlk g 0 0)ᴴ = (c0 : ℂ) • 1 ∧
    gBlk g 0 1 * (gBlk g 0 1)ᴴ = ((1 - c0 : ℝ) : ℂ) • 1 ∧
    (gBlk g 0 1)ᴴ * gBlk g 0 1 = ((1 - c0 : ℝ) : ℂ) • 1 ∧
    (gBlk g 1 0)ᴴ * gBlk g 1 0 = ((1 - c0 : ℝ) : ℂ) • 1 ∧
    gBlk g 1 0 * (gBlk g 1 0)ᴴ = ((1 - c0 : ℝ) : ℂ) • 1 ∧
    gBlk g 1 1 * (gBlk g 1 1)ᴴ = (c0 : ℂ) • 1 ∧
    (gBlk g 1 1)ᴴ * gBlk g 1 1 = (c0 : ℂ) • 1 := by
  have hRow0 : gBlk g 0 0 * (gBlk g 0 0)ᴴ + gBlk g 0 1 * (gBlk g 0 1)ᴴ = 1 := by
    ext i j
    have h1 := congrFun (congrFun hgr (0, i)) (0, j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Prod.mk.injEq, true_and] at h1
    simpa [gBlk, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  have hRow1 : gBlk g 1 0 * (gBlk g 1 0)ᴴ + gBlk g 1 1 * (gBlk g 1 1)ᴴ = 1 := by
    ext i j
    have h1 := congrFun (congrFun hgr (1, i)) (1, j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, Prod.mk.injEq, true_and] at h1
    simpa [gBlk, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  have hCol0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  have hA_r : gBlk g 0 0 * (gBlk g 0 0)ᴴ = (c0 : ℂ) • 1 :=
    matrix_mul_conjTranspose_eq_smul_one_of_left (gBlk g 0 0) c0 h00
  have hB_r : gBlk g 0 1 * (gBlk g 0 1)ᴴ = ((1 - c0 : ℝ) : ℂ) • 1 := by
    rw [hA_r] at hRow0
    ext i j
    have h1 := congrFun (congrFun hRow0 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one] at h1 ⊢
    linear_combination h1
  have hB_l : (gBlk g 0 1)ᴴ * gBlk g 0 1 = ((1 - c0 : ℝ) : ℂ) • 1 :=
    matrix_conjTranspose_mul_eq_smul_one_of_right (gBlk g 0 1) (1 - c0) hB_r
  have hC_l : (gBlk g 1 0)ᴴ * gBlk g 1 0 = ((1 - c0 : ℝ) : ℂ) • 1 := by
    rw [h00] at hCol0
    ext i j
    have h1 := congrFun (congrFun hCol0 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one] at h1 ⊢
    linear_combination h1
  have hC_r : gBlk g 1 0 * (gBlk g 1 0)ᴴ = ((1 - c0 : ℝ) : ℂ) • 1 :=
    matrix_mul_conjTranspose_eq_smul_one_of_left (gBlk g 1 0) (1 - c0) hC_l
  have hD_r : gBlk g 1 1 * (gBlk g 1 1)ᴴ = (c0 : ℂ) • 1 := by
    rw [hC_r] at hRow1
    ext i j
    have h1 := congrFun (congrFun hRow1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one] at h1 ⊢
    linear_combination h1
  have hD_l : (gBlk g 1 1)ᴴ * gBlk g 1 1 = (c0 : ℂ) • 1 :=
    matrix_conjTranspose_mul_eq_smul_one_of_right (gBlk g 1 1) c0 hD_r
  exact ⟨hA_r, hB_r, hB_l, hC_l, hC_r, hD_r, hD_l⟩

/-! ### Section 1: Unconditional Passive + Active Closure Discharges (Priority 3(a)) -/

/-- **Automatic `gᴴ`-Active Discharge on Site `A` (`isSectorMonomialABPerm_of_adj_siteA`):**
If `localLiftA gᴴ` is `IsSectorMonomialABPerm P` (for example whenever `¬ IsPassiveColSlice gᴴ 0`!),
then `localLiftA g` is IMMEDIATELY `IsSectorMonomialABPerm P` — ZERO `HasActiveSixWordClosure`
needed! -/
theorem isSectorMonomialABPerm_of_adj_siteA {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (hHerm : ∀ s, (P s).IsHermitian)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hAdj : IsSectorMonomialABPerm P (localLiftA gᴴ)) :
    IsSectorMonomialABPerm P (localLiftA g) := by
  have h := isSectorMonomialABPerm_conjTranspose P hHerm hAdj
  rwa [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h

/-- **Automatic `hᴴ`-Active Discharge on Site `B` (`isSectorMonomialABPerm_of_adj_siteB`):**
Exact site-`B` mirror of `isSectorMonomialABPerm_of_adj_siteA`. -/
theorem isSectorMonomialABPerm_of_adj_siteB {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (hHerm : ∀ s, (P s).IsHermitian)
    (h : CMatrix (Qubit × M) (Qubit × M))
    (hAdj : IsSectorMonomialABPerm P (localLiftB hᴴ)) :
    IsSectorMonomialABPerm P (localLiftB h) := by
  have h' := isSectorMonomialABPerm_conjTranspose P hHerm hAdj
  rwa [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h'

/-- Helper: `gBlk (g * g0) 0 0 = gBlk g 0 0 * gBlk g0 0 0 + gBlk g 0 1 * gBlk g0 1 0`. -/
private theorem gBlk_mul_00 {M : Type*} [Fintype M] [DecidableEq M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M)) :
    gBlk (g * g0) 0 0 = gBlk g 0 0 * gBlk g0 0 0 + gBlk g 0 1 * gBlk g0 1 0 := by
  ext i j
  simp only [gBlk, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Helper: for active `(α)` unit vectors `u0p, u0m` (`‖vecIP u0p u0m‖ < 1`), their zero coordinates
must be OPPOSITE (`(u0p 0 = 0 ∧ u0m 1 = 0 ∧ |u0p 1|^2 = 1 ∧ |u0m 0|^2 = 1)` OR
`(u0p 1 = 0 ∧ u0m 0 = 0 ∧ |u0p 0|^2 = 1 ∧ |u0m 1|^2 = 1)`). -/
private theorem alpha_coords_opposite_zero (u0p u0m : Qubit → ℂ)
    (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1)
    (hAct0 : ‖vecIP u0p u0m‖ < 1)
    (hAlphaP : u0p 0 * u0p 1 = 0) (hAlphaM : u0m 0 * u0m 1 = 0) :
    (u0p 0 = 0 ∧ u0m 1 = 0 ∧ star (u0p 1) * u0p 1 = 1 ∧ star (u0m 0) * u0m 0 = 1) ∨
    (u0p 1 = 0 ∧ u0m 0 = 0 ∧ star (u0p 0) * u0p 0 = 1 ∧ star (u0m 1) * u0m 1 = 1) := by
  have hpSum : star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two] using hu0p
  have hmSum : star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two] using hu0m
  have hUnitNorm : ∀ z : ℂ, star z * z = 1 → ‖z‖ = 1 := fun z hz => by
    have h1 := congrArg Complex.re hz
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at h1
    nlinarith [norm_nonneg z]
  rcases mul_eq_zero.mp hAlphaP with hp0 | hp1 <;> rcases mul_eq_zero.mp hAlphaM with hm0 | hm1
  · exfalso
    rw [hp0, star_zero, zero_mul, zero_add] at hpSum
    rw [hm0, star_zero, zero_mul, zero_add] at hmSum
    have hIP : vecIP u0p u0m = star (u0p 1) * u0m 1 := by simp [vecIP, Fin.sum_univ_two, hp0, hm0]
    rw [hIP, norm_mul, norm_star, hUnitNorm _ hpSum, hUnitNorm _ hmSum, mul_one] at hAct0
    exact lt_irrefl 1 hAct0
  · rw [hp0, star_zero, zero_mul, zero_add] at hpSum
    rw [hm1, star_zero, zero_mul, add_zero] at hmSum
    exact Or.inl ⟨hp0, hm1, hpSum, hmSum⟩
  · rw [hp1, star_zero, zero_mul, add_zero] at hpSum
    rw [hm0, star_zero, zero_mul, zero_add] at hmSum
    exact Or.inr ⟨hp1, hm0, hpSum, hmSum⟩
  · exfalso
    rw [hp1, star_zero, zero_mul, add_zero] at hpSum
    rw [hm1, star_zero, zero_mul, add_zero] at hmSum
    have hIP : vecIP u0p u0m = star (u0p 0) * u0m 0 := by simp [vecIP, Fin.sum_univ_two, hp1, hm1]
    rw [hIP, norm_mul, norm_star, hUnitNorm _ hpSum, hUnitNorm _ hmSum, mul_one] at hAct0
    exact lt_irrefl 1 hAct0

/-- Core algebraic identity: for ANY unitary `g` with constant col-0 norm
`(gBlk g 0 0)ᴴ * gBlk g 0 0 = c0 • 1` and ANY active `(α)` gate `g0` (`F0 : ActiveSliceFormGen G0 g0`
with `F0.u0p 0 * F0.u0p 1 = 0 ∧ F0.u0m 0 * F0.u0m 1 = 0` and `‖vecIP F0.u0p F0.u0m‖ < 1`),
letting `M := (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0`, there is `c' ∈ {c0, 1 - c0}` such that:
- `Pp * M * Pp = c' • Pp`,
- `Pm * M * Pm = (1 - c') • Pm`, and
- `(1/2) • (G0 * M + M * G0) = (c' - 1/2) • 1 + (1/2) • G0`! -/
theorem passive_const_norm_mul_alpha_sector_projections {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (c0 : ℝ) (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M))
    (g0 : CMatrix (Qubit × M) (Qubit × M)) (F0 : ActiveSliceFormGen G0 g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0) :
    let Pp := invSectorP G0 0
    let Pm := invSectorP G0 1
    let Mat := (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0
    ∃ c' : ℝ, (c' = c0 ∨ c' = 1 - c0) ∧
      Pp * Mat * Pp = (c' : ℂ) • Pp ∧
      Pm * Mat * Pm = ((1 - c' : ℝ) : ℂ) • Pm ∧
      ((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0) =
        ((c' - 1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + ((1 / 2 : ℝ) : ℂ) • G0 := by
  intro Pp Pm Mat
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  obtain ⟨_, _, hB01_l, _, _, _, _⟩ := unitary_const_col0_block_grams g hgl hgr c0 h00
  have hFinish : ∀ c' : ℝ, (c' = c0 ∨ c' = 1 - c0) →
      Pp * Mat * Pp = (c' : ℂ) • Pp → Pm * Mat * Pm = ((1 - c' : ℝ) : ℂ) • Pm →
      ∃ c'' : ℝ, (c'' = c0 ∨ c'' = 1 - c0) ∧
        Pp * Mat * Pp = (c'' : ℂ) • Pp ∧
        Pm * Mat * Pm = ((1 - c'' : ℝ) : ℂ) • Pm ∧
        ((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0) =
          ((c'' - 1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + ((1 / 2 : ℝ) : ℂ) • G0 := by
    intro c' hc' hP hM
    refine ⟨c', hc', hP, hM, ?_⟩
    have hLHS : Pp * Mat * Pp - Pm * Mat * Pm = ((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0) := by
      simp only [Pp, Pm, invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hRHS : (c' : ℂ) • Pp - ((1 - c' : ℝ) : ℂ) • Pm =
        ((c' - 1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + ((1 / 2 : ℝ) : ℂ) • G0 := by
      simp only [Pp, Pm, invSectorP]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [← hLHS, hP, hM, hRHS]
  rcases alpha_coords_opposite_zero F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAlphaP hAlphaM with
    ⟨hp0, hm1, hpSum, hmSum⟩ | ⟨hp1, hm0, hpSum, hmSum⟩
  · have hX : gBlk (g * g0) 0 0 =
        F0.u0m 0 • (gBlk g 0 0 * F0.V0 * Pm) + F0.u0p 1 • (gBlk g 0 1 * F0.V0 * Pp) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk0 1, hp0, hm1, zero_smul, zero_smul, zero_add, add_zero]
      simp only [Matrix.mul_smul, Matrix.mul_assoc, Pp, Pm]
    have hXPp : gBlk (g * g0) 0 0 * Pp = F0.u0p 1 • (gBlk g 0 1 * F0.V0 * Pp) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPmPp, hPp2, Matrix.mul_zero, smul_zero, zero_add]
    have hXPm : gBlk (g * g0) 0 0 * Pm = F0.u0m 0 • (gBlk g 0 0 * F0.V0 * Pm) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPpPm, hPm2, Matrix.mul_zero, smul_zero, add_zero]
    apply hFinish (1 - c0) (Or.inr rfl)
    · calc Pp * Mat * Pp = (gBlk (g * g0) 0 0 * Pp)ᴴ * (gBlk (g * g0) 0 0 * Pp) := by
            simp only [Mat, Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        _ = (star (F0.u0p 1) * F0.u0p 1) • (Pp * F0.V0ᴴ * ((gBlk g 0 1)ᴴ * gBlk g 0 1) * F0.V0 * Pp) := by
            rw [hXPp, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        _ = ((1 - c0 : ℝ) : ℂ) • Pp := by
            rw [hpSum, one_smul, hB01_l, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc Pp F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.mul_one, hPp2]
    · calc Pm * Mat * Pm = (gBlk (g * g0) 0 0 * Pm)ᴴ * (gBlk (g * g0) 0 0 * Pm) := by
            simp only [Mat, Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        _ = (star (F0.u0m 0) * F0.u0m 0) • (Pm * F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 0) * F0.V0 * Pm) := by
            rw [hXPm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        _ = ((1 - (1 - c0) : ℝ) : ℂ) • Pm := by
            rw [hmSum, one_smul, h00, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc Pm F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.mul_one, hPm2]
            congr 1; push_cast; ring
  · have hX : gBlk (g * g0) 0 0 =
        F0.u0p 0 • (gBlk g 0 0 * F0.V0 * Pp) + F0.u0m 1 • (gBlk g 0 1 * F0.V0 * Pm) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk0 1, hp1, hm0, zero_smul, zero_smul, zero_add, add_zero]
      simp only [Matrix.mul_smul, Matrix.mul_assoc, Pp, Pm]
    have hXPp : gBlk (g * g0) 0 0 * Pp = F0.u0p 0 • (gBlk g 0 0 * F0.V0 * Pp) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPmPp, hPp2, Matrix.mul_zero, smul_zero, add_zero]
    have hXPm : gBlk (g * g0) 0 0 * Pm = F0.u0m 1 • (gBlk g 0 1 * F0.V0 * Pm) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPpPm, hPm2, Matrix.mul_zero, smul_zero, zero_add]
    apply hFinish c0 (Or.inl rfl)
    · calc Pp * Mat * Pp = (gBlk (g * g0) 0 0 * Pp)ᴴ * (gBlk (g * g0) 0 0 * Pp) := by
            simp only [Mat, Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        _ = (star (F0.u0p 0) * F0.u0p 0) • (Pp * F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 0) * F0.V0 * Pp) := by
            rw [hXPp, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
        _ = (c0 : ℂ) • Pp := by
            rw [hpSum, one_smul, h00, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc Pp F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.mul_one, hPp2]
    · calc Pm * Mat * Pm = (gBlk (g * g0) 0 0 * Pm)ᴴ * (gBlk (g * g0) 0 0 * Pm) := by
            simp only [Mat, Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        _ = (star (F0.u0m 1) * F0.u0m 1) • (Pm * F0.V0ᴴ * ((gBlk g 0 1)ᴴ * gBlk g 0 1) * F0.V0 * Pm) := by
            rw [hXPm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
        _ = ((1 - c0 : ℝ) : ℂ) • Pm := by
            rw [hmSum, one_smul, hB01_l, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc Pm F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.mul_one, hPm2]

/-- **Unconditional `c0 ≠ 1/2` Passive + Active Closure on Connected Non-Bipartite `G0`
(`passive_const_norm_ne_half_mul_active_isActive_nonbipartite`):**
On ANY finite connected non-bipartite `H` (triangle `a - b - c - a`) and ANY shifted Hermitian
involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`):
for ANY unitary `g` with constant col-0 norm `(gBlk g 0 0)ᴴ * gBlk g 0 0 = c0 • 1` (`c0 ≠ 1/2`)
and ANY active `(α)` gate `g0` (`F0 : ActiveSliceFormGen G0 g0`, ZERO assumption on `Wp` and
ZERO `L_H`!): **`¬ IsPassiveColSlice (g * g0) 0`** (hence `HasActiveSixWordClosure g g0`!)! -/
theorem passive_const_norm_ne_half_mul_active_isActive_nonbipartite {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (c0 : ℝ) (hc0_ne : c0 ≠ 1 / 2)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M))
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0) :
    ¬ IsPassiveColSlice (g * g0) 0 := by
  intro hPass
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0
  let Mat := (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0
  obtain ⟨c', hc', hPpM, _, hAnti⟩ :=
    passive_const_norm_mul_alpha_sector_projections G0 hG0_herm hG0_sq g hgl hgr c0 h00 g0 F0
      hAct0 hAlphaP hAlphaM
  have hc'_ne : c' ≠ 1 / 2 := by
    rcases hc' with rfl | rfl
    · exact hc0_ne
    · intro h; exact hc0_ne (by linarith)
  let dm : M → ℂ := fun i => Mat i i
  have hMat_diag : Mat = Matrix.diagonal dm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dm]
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact hPass 0 0 i j hij
  -- Edge sum `dm u + dm v = 1` on every edge `H u v ≠ 0`:
  have hEdgeSum : ∀ u v : M, H u v ≠ 0 → dm u + dm v = 1 := by
    intro u v huv
    have hne : u ≠ v := fun h => huv (by rw [h]; exact hDiag v)
    have hE := congrFun (congrFun hAnti u) v
    change (((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0)) u v = _ at hE
    rw [hMat_diag] at hE
    simp only [G0, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne, smul_eq_mul, zero_add, mul_zero] at hE
    have h2 : (γ0 / 2) * (dm u + dm v - 1) * H u v = 0 := by
      push_cast at hE; linear_combination hE
    have h3 : (γ0 / 2) * (dm u + dm v - 1) = 0 := (mul_eq_zero.mp h2).resolve_right huv
    have h4 : dm u + dm v - 1 = 0 := (mul_eq_zero.mp h3).resolve_left (div_ne_zero hγ0 (by norm_num))
    exact sub_eq_zero.mp h4
  have hda : dm a = (1 / 2 : ℂ) := by
    have h1 := hEdgeSum a b hab
    have h2 := hEdgeSum b c hbc
    have h3 := hEdgeSum c a hca
    have h2a : (2 : ℂ) * dm a = 1 := by linear_combination h1 - h2 + h3
    linear_combination (1 / 2 : ℂ) * h2a
  have hdm_all : ∀ i : M, dm i = (1 / 2 : ℂ) := by
    intro i
    have hr := hConn a i
    induction hr with
    | refl => exact hda
    | @tail u v _ hE ih =>
      have hSum := hEdgeSum u v hE.2
      linear_combination hSum - ih
  have hMat_half : Mat = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [hMat_diag]; ext i j
    by_cases h : i = j
    · subst h; simp [hdm_all i]
    · simp [h]
  change Pp * Mat * Pp = (c' : ℂ) • Pp at hPpM
  rw [hMat_half, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    invSectorP_idem G0 hG0_sq 0] at hPpM
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hPp_ab : Pp a b ≠ 0 := by
    simp only [Pp, invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hab_ne,
      Matrix.diagonal_apply_ne _ hab_ne, smul_eq_mul, zero_add]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hγ0 hab)
  have hE := congrFun (congrFun hPpM a) b
  change ((1 / 2 : ℝ) : ℂ) * Pp a b = (c' : ℂ) * Pp a b at hE
  have hDiff : (((1 / 2 : ℝ) - c' : ℝ) : ℂ) * Pp a b = 0 := by
    rw [Complex.ofReal_sub]; linear_combination hE
  have hEq0 : ((1 / 2 - c' : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hDiff).resolve_right hPp_ab
  exact hc'_ne (by linarith [Complex.ofReal_eq_zero.mp hEq0])

/-- Immediate `HasActiveSixWordClosure` corollary of
`passive_const_norm_ne_half_mul_active_isActive_nonbipartite`. -/
theorem passive_const_norm_ne_half_hasActiveSixWordClosure_nonbipartite
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (c0 : ℝ) (hc0_ne : c0 ≠ 1 / 2)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M))
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0) :
    HasActiveSixWordClosure g g0 :=
  Or.inl (passive_const_norm_ne_half_mul_active_isActive_nonbipartite H hDiag hConn a b c hab hbc
    hca d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr c0 hc0_ne h00 g0 F0 hAct0 hAlphaP hAlphaM)

/-- **Universal Zero-Diagonal `c0 ≠ 1/2` Passive + Active Kill
(`passive_const_norm_ne_half_mul_active_isActive_zeroDiag`):**
For ANY nonempty mediator `M` and ANY zero-diagonal Hermitian involution `G0` (`∀ i, G0 i i = 0` —
covering untilted bipartite `weightedSignedC4H cs sn` AND untitled 4-vertex triangles with ZERO
connectivity or triangle assumption!), ANY unitary `g` with constant col-0 norm `c0 ≠ 1/2` and ANY
active `(α)` gate `g0` satisfy **`¬ IsPassiveColSlice (g * g0) 0`** (3-line diagonal evaluation)! -/
theorem passive_const_norm_ne_half_mul_active_isActive_zeroDiag
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (hG0_diag : ∀ i, G0 i i = 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (c0 : ℝ) (hc0_ne : c0 ≠ 1 / 2)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M))
    (g0 : CMatrix (Qubit × M) (Qubit × M)) (F0 : ActiveSliceFormGen G0 g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0) :
    ¬ IsPassiveColSlice (g * g0) 0 := by
  intro hPass
  let Mat := (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0
  obtain ⟨c', hc', _, _, hAnti⟩ :=
    passive_const_norm_mul_alpha_sector_projections G0 hG0_herm hG0_sq g hgl hgr c0 h00 g0 F0
      hAct0 hAlphaP hAlphaM
  have hc'_ne : c' ≠ 1 / 2 := by
    rcases hc' with rfl | rfl
    · exact hc0_ne
    · intro h; exact hc0_ne (by linarith)
  let dm : M → ℂ := fun i => Mat i i
  have hMat_diag : Mat = Matrix.diagonal dm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dm]
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact hPass 0 0 i j hij
  let i0 : M := Classical.arbitrary M
  have hE := congrFun (congrFun hAnti i0) i0
  change (((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0)) i0 i0 = _ at hE
  rw [hMat_diag] at hE
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.one_apply_eq, hG0_diag i0, smul_eq_mul, zero_mul, mul_zero, add_zero, mul_one] at hE
  exact hc'_ne (by linarith [Complex.ofReal_eq_zero.mp hE.symm])

/-- **Bonus `c0 = 1/2` Structural Commutation Law (`passive_const_norm_c_half_mul_active_comm_G0`):**
Even at the razor-thin `c0 = 1/2` boundary on connected non-bipartite `G0`, if `g * g0` is passive
on col 0 (`IsPassiveColSlice (g * g0) 0`), then `M = (1/2) • 1` AND `F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 1) * F0.V0`
**COMMUTES WITH `G0`** (annihilated by both `Pp * · * Pm` and `Pm * · * Pp`)! -/
theorem passive_const_norm_c_half_mul_active_comm_G0 {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M))
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0)
    (hPass : IsPassiveColSlice (g * g0) 0) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    let Z := F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 1) * F0.V0
    (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 ∧
    Z * G0 = G0 * Z := by
  intro G0 Z
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  let Mat := (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  obtain ⟨c', _, _, _, hAnti⟩ :=
    passive_const_norm_mul_alpha_sector_projections G0 hG0_herm hG0_sq g hgl hgr (1 / 2) h00 g0 F0
      hAct0 hAlphaP hAlphaM
  let dm : M → ℂ := fun i => Mat i i
  have hMat_diag : Mat = Matrix.diagonal dm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [dm]
    · simp only [Matrix.diagonal_apply_ne _ hij]; exact hPass 0 0 i j hij
  have hEdgeSum : ∀ u v : M, H u v ≠ 0 → dm u + dm v = 1 := by
    intro u v huv
    have hne : u ≠ v := fun h => huv (by rw [h]; exact hDiag v)
    have hE := congrFun (congrFun hAnti u) v
    change (((1 / 2 : ℝ) : ℂ) • (G0 * Mat + Mat * G0)) u v = _ at hE
    rw [hMat_diag] at hE
    simp only [G0, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne, smul_eq_mul, zero_add, mul_zero] at hE
    have h2 : (γ0 / 2) * (dm u + dm v - 1) * H u v = 0 := by
      push_cast at hE; linear_combination hE
    have h3 : (γ0 / 2) * (dm u + dm v - 1) = 0 := (mul_eq_zero.mp h2).resolve_right huv
    have h4 : dm u + dm v - 1 = 0 := (mul_eq_zero.mp h3).resolve_left (div_ne_zero hγ0 (by norm_num))
    exact sub_eq_zero.mp h4
  have hda : dm a = (1 / 2 : ℂ) := by
    have h1 := hEdgeSum a b hab; have h2 := hEdgeSum b c hbc; have h3 := hEdgeSum c a hca
    have h2a : (2 : ℂ) * dm a = 1 := by linear_combination h1 - h2 + h3
    linear_combination (1 / 2 : ℂ) * h2a
  have hdm_all : ∀ i : M, dm i = (1 / 2 : ℂ) := by
    intro i; have hr := hConn a i
    induction hr with
    | refl => exact hda
    | @tail u v _ hE ih => linear_combination hEdgeSum u v hE.2 - ih
  have hMat_half : Mat = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [hMat_diag]; ext i j
    by_cases h : i = j
    · subst h; simp [hdm_all i]
    · simp [h]
  refine ⟨hMat_half, ?_⟩
  -- Hence `Pp * Mat * Pm = 0` AND `Pm * Mat * Pp = 0`, forcing `Pp * Z * Pm = 0 ∧ Pm * Z * Pp = 0`!
  have hPpMatPm : Pp * Mat * Pm = 0 := by
    rw [hMat_half, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPpPm, smul_zero]
  have hPmMatPp : Pm * Mat * Pp = 0 := by
    rw [hMat_half, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPmPp, smul_zero]
  have hCommOfOff : Pp * Z * Pm = 0 → Pm * Z * Pp = 0 → Z * G0 = G0 * Z := by
    intro h1 h2
    have hSub : Pp - Pm = G0 := invSectorP_sub_eq G0
    have hAdd : Pp + Pm = 1 := invSectorP_sum G0
    calc Z * G0 = (Pp + Pm) * Z * (Pp - Pm) := by rw [hAdd, Matrix.one_mul, hSub]
      _ = Pp * Z * Pp - Pm * Z * Pm := by
          simp only [Matrix.add_mul, Matrix.mul_sub, h1, h2]; abel
      _ = (Pp - Pm) * Z * (Pp + Pm) := by
          simp only [Matrix.sub_mul, Matrix.mul_add, h1, h2]; abel
      _ = G0 * Z := by rw [hSub, hAdd, Matrix.mul_one]
  rcases alpha_coords_opposite_zero F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAlphaP hAlphaM with
    ⟨hp0, hm1, hpSum, hmSum⟩ | ⟨hp1, hm0, hpSum, hmSum⟩
  · have hp1_ne : F0.u0p 1 ≠ 0 := fun h => by rw [h, mul_zero] at hpSum; norm_num at hpSum
    have hm0_ne : F0.u0m 0 ≠ 0 := fun h => by rw [h, mul_zero] at hmSum; norm_num at hmSum
    have hX : gBlk (g * g0) 0 0 =
        F0.u0m 0 • (gBlk g 0 0 * F0.V0 * Pm) + F0.u0p 1 • (gBlk g 0 1 * F0.V0 * Pp) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk0 1, hp0, hm1, zero_smul, zero_smul, zero_add, add_zero]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]; rfl
    have hXPp : gBlk (g * g0) 0 0 * Pp = F0.u0p 1 • (gBlk g 0 1 * F0.V0 * Pp) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPmPp, hPp2, Matrix.mul_zero, smul_zero, zero_add]
    have hXPm : gBlk (g * g0) 0 0 * Pm = F0.u0m 0 • (gBlk g 0 0 * F0.V0 * Pm) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPpPm, hPm2, Matrix.mul_zero, smul_zero, add_zero]
    have hPmZPp : Pm * Z * Pp = 0 := by
      have h1 : Pm * Mat * Pp = (star (F0.u0m 0) * F0.u0p 1) • (Pm * Z * Pp) := by
        calc Pm * Mat * Pp = (gBlk (g * g0) 0 0 * Pm)ᴴ * (gBlk (g * g0) 0 0 * Pp) := by
              simp only [Mat, Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
          _ = (star (F0.u0m 0) * F0.u0p 1) • (Pm * Z * Pp) := by
              rw [hXPm, hXPp, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              simp only [Z, Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [hPmMatPp] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (star_ne_zero.mpr hm0_ne) hp1_ne)
    have hPpZPm : Pp * Z * Pm = 0 := by
      have hZZ : Zᴴ * Z = ((1 / 4 : ℝ) : ℂ) • 1 := by
        obtain ⟨_, _, hB01_l, _, _, _, _⟩ := unitary_const_col0_block_grams g hgl hgr (1 / 2) h00
        have h00_r := matrix_mul_conjTranspose_eq_smul_one_of_left (gBlk g 0 0) (1 / 2) h00
        simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F0.V0 F0.V0ᴴ, F0.hV0_r, Matrix.one_mul,
          ← Matrix.mul_assoc (gBlk g 0 0) (gBlk g 0 0)ᴴ, h00_r, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (gBlk g 0 1)ᴴ (gBlk g 0 1), hB01_l,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, F0.hV0_l]
        congr 1; push_cast; ring
      have hZZr : Z * Zᴴ = ((1 / 4 : ℝ) : ℂ) • 1 :=
        matrix_mul_conjTranspose_eq_smul_one_of_left Z (1 / 4) hZZ
      have hZPp : Z * Pp = Pp * Z * Pp := by
        have hAdd : Pp + Pm = 1 := invSectorP_sum G0
        calc Z * Pp = (Pp + Pm) * Z * Pp := by rw [hAdd, Matrix.one_mul]
          _ = Pp * Z * Pp + Pm * Z * Pp := by rw [Matrix.add_mul, Matrix.add_mul]
          _ = Pp * Z * Pp := by rw [hPmZPp, add_zero]
      have hTrEq : Matrix.trace ((Pp * Z * Pm) * (Pp * Z * Pm)ᴴ) = 0 := by
        have hSplit : (Pp * Z * Pp) * (Pp * Z * Pp)ᴴ + (Pp * Z * Pm) * (Pp * Z * Pm)ᴴ =
            ((1 / 4 : ℝ) : ℂ) • Pp := by
          have hAdd : Pp + Pm = 1 := invSectorP_sum G0
          calc (Pp * Z * Pp) * (Pp * Z * Pp)ᴴ + (Pp * Z * Pm) * (Pp * Z * Pm)ᴴ
              = Pp * Z * (Pp * Pp) * Zᴴ * Pp + Pp * Z * (Pm * Pm) * Zᴴ * Pp := by
                  simp only [Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
            _ = Pp * Z * (Pp + Pm) * Zᴴ * Pp := by
                  rw [hPp2, hPm2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            _ = Pp * (Z * Zᴴ) * Pp := by rw [hAdd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = ((1 / 4 : ℝ) : ℂ) • Pp := by rw [hZZr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPp2]
        have hT1 : Matrix.trace ((Pp * Z * Pp) * (Pp * Z * Pp)ᴴ) =
            Matrix.trace (((1 / 4 : ℝ) : ℂ) • Pp) := by
          rw [← hZPp, Matrix.trace_mul_comm]
          calc Matrix.trace ((Z * Pp)ᴴ * (Z * Pp)) = Matrix.trace (Pp * (Zᴴ * Z) * Pp) := by
                simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
            _ = Matrix.trace (((1 / 4 : ℝ) : ℂ) • Pp) := by
                rw [hZZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPp2]
        have hT2 := congrArg Matrix.trace hSplit
        rw [Matrix.trace_add, hT1] at hT2
        linear_combination hT2
      exact matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero (Pp * Z * Pm) hTrEq
    exact hCommOfOff hPpZPm hPmZPp
  · have hp0_ne : F0.u0p 0 ≠ 0 := fun h => by rw [h, mul_zero] at hpSum; norm_num at hpSum
    have hm1_ne : F0.u0m 1 ≠ 0 := fun h => by rw [h, mul_zero] at hmSum; norm_num at hmSum
    have hX : gBlk (g * g0) 0 0 =
        F0.u0p 0 • (gBlk g 0 0 * F0.V0 * Pp) + F0.u0m 1 • (gBlk g 0 1 * F0.V0 * Pm) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk0 1, hp1, hm0, zero_smul, zero_smul, zero_add, add_zero]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]; rfl
    have hXPp : gBlk (g * g0) 0 0 * Pp = F0.u0p 0 • (gBlk g 0 0 * F0.V0 * Pp) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPmPp, hPp2, Matrix.mul_zero, smul_zero, add_zero]
    have hXPm : gBlk (g * g0) 0 0 * Pm = F0.u0m 1 • (gBlk g 0 1 * F0.V0 * Pm) := by
      rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hPpPm, hPm2, Matrix.mul_zero, smul_zero, zero_add]
    have hPpZPm : Pp * Z * Pm = 0 := by
      have h1 : Pp * Mat * Pm = (star (F0.u0p 0) * F0.u0m 1) • (Pp * Z * Pm) := by
        calc Pp * Mat * Pm = (gBlk (g * g0) 0 0 * Pp)ᴴ * (gBlk (g * g0) 0 0 * Pm) := by
              simp only [Mat, Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
          _ = (star (F0.u0p 0) * F0.u0m 1) • (Pp * Z * Pm) := by
              rw [hXPp, hXPm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              simp only [Z, Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [hPpMatPm] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (star_ne_zero.mpr hp0_ne) hm1_ne)
    have hZZ : Zᴴ * Z = ((1 / 4 : ℝ) : ℂ) • 1 := by
      obtain ⟨_, _, hB01_l, _, _, _, _⟩ := unitary_const_col0_block_grams g hgl hgr (1 / 2) h00
      have h00_r := matrix_mul_conjTranspose_eq_smul_one_of_left (gBlk g 0 0) (1 / 2) h00
      simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F0.V0 F0.V0ᴴ, F0.hV0_r, Matrix.one_mul,
        ← Matrix.mul_assoc (gBlk g 0 0) (gBlk g 0 0)ᴴ, h00_r, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (gBlk g 0 1)ᴴ (gBlk g 0 1), hB01_l,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, F0.hV0_l]
      congr 1; push_cast; ring
    have hZZr : Z * Zᴴ = ((1 / 4 : ℝ) : ℂ) • 1 :=
      matrix_mul_conjTranspose_eq_smul_one_of_left Z (1 / 4) hZZ
    have hZPm : Z * Pm = Pm * Z * Pm := by
      have hAdd : Pp + Pm = 1 := invSectorP_sum G0
      calc Z * Pm = (Pp + Pm) * Z * Pm := by rw [hAdd, Matrix.one_mul]
        _ = Pp * Z * Pm + Pm * Z * Pm := by rw [Matrix.add_mul, Matrix.add_mul]
        _ = Pm * Z * Pm := by rw [hPpZPm, zero_add]
    have hPmZPp : Pm * Z * Pp = 0 := by
      have hTrEq : Matrix.trace ((Pm * Z * Pp) * (Pm * Z * Pp)ᴴ) = 0 := by
        have hSplit : (Pm * Z * Pm) * (Pm * Z * Pm)ᴴ + (Pm * Z * Pp) * (Pm * Z * Pp)ᴴ =
            ((1 / 4 : ℝ) : ℂ) • Pm := by
          have hAdd : Pp + Pm = 1 := invSectorP_sum G0
          calc (Pm * Z * Pm) * (Pm * Z * Pm)ᴴ + (Pm * Z * Pp) * (Pm * Z * Pp)ᴴ
              = Pm * Z * (Pm * Pm) * Zᴴ * Pm + Pm * Z * (Pp * Pp) * Zᴴ * Pm := by
                  simp only [Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
            _ = Pm * Z * (Pm + Pp) * Zᴴ * Pm := by
                  rw [hPm2, hPp2, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
            _ = Pm * (Z * Zᴴ) * Pm := by
                  rw [add_comm Pm Pp, hAdd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = ((1 / 4 : ℝ) : ℂ) • Pm := by rw [hZZr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPm2]
        have hT1 : Matrix.trace ((Pm * Z * Pm) * (Pm * Z * Pm)ᴴ) =
            Matrix.trace (((1 / 4 : ℝ) : ℂ) • Pm) := by
          rw [← hZPm, Matrix.trace_mul_comm]
          calc Matrix.trace ((Z * Pm)ᴴ * (Z * Pm)) = Matrix.trace (Pm * (Zᴴ * Z) * Pm) := by
                simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
            _ = Matrix.trace (((1 / 4 : ℝ) : ℂ) • Pm) := by
                rw [hZZ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPm2]
        have hT2 := congrArg Matrix.trace hSplit
        rw [Matrix.trace_add, hT1] at hT2
        linear_combination hT2
      exact matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero (Pm * Z * Pp) hTrEq
    exact hCommOfOff hPpZPm hPmZPp

/-- **Arbitrary Non-Constant Passive Edge-Sum-One Rigidity Law
(`passive_mul_active_left_edge_sum_one`):**
For ANY unitary passive `g` (`gBlk g 0 0 = V * diag(u0)`, `gBlk g 1 0 = V * diag(u1)`,
`‖u0 m‖^2 + ‖u1 m‖^2 = 1`, ARBITRARY non-constant `‖u0 m‖^2`!) and ANY active `(α)` gate `g0`
(`F0.Wᴴ` commuting with `Pp, Pm`, ARBITRARY `F0.V0, F0.W`!):
if `IsPassiveColSlice (g0 * g) 0`, then on EVERY off-diagonal nonzero entry `(Vᴴ * G0 * V) i j ≠ 0`
(`i ≠ j`), **`‖u0 i‖^2 + ‖u0 j‖^2 = 1`**!
(Hence whenever `Vᴴ * G0 * V` is connected and non-bipartite, `‖u0 m‖^2 = 1/2` identically!) -/
theorem passive_mul_active_left_edge_sum_one {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (V : CMatrix M M) (hVl : Vᴴ * V = 1) (u0 u1 : M → ℂ)
    (hg00 : gBlk g 0 0 = V * Matrix.diagonal u0)
    (hg10 : gBlk g 1 0 = V * Matrix.diagonal u1)
    (huNorm : ∀ m : M, ‖u0 m‖ ^ 2 + ‖u1 m‖ ^ 2 = 1)
    (g0 : CMatrix (Qubit × M) (Qubit × M)) (F0 : ActiveSliceFormGen G0 g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAlphaP : F0.u0p 0 * F0.u0p 1 = 0) (hAlphaM : F0.u0m 0 * F0.u0m 1 = 0)
    (hWh_Pp : F0.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F0.Wᴴ)
    (hWh_Pm : F0.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F0.Wᴴ)
    (hPass : IsPassiveColSlice (g0 * g) 0) :
    ∀ i j : M, i ≠ j → (Vᴴ * G0 * V) i j ≠ 0 → ‖u0 i‖ ^ 2 + ‖u0 j‖ ^ 2 = 1 := by
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hAddP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hWPp : F0.Wᴴ * Pp * F0.W = Pp := by
    rw [hWh_Pp, Matrix.mul_assoc, F0.hW_l, Matrix.mul_one]
  have hWPm : F0.Wᴴ * Pm * F0.W = Pm := by
    rw [hWh_Pm, Matrix.mul_assoc, F0.hW_l, Matrix.mul_one]
  have hNormSq : ∀ u : Qubit → ℂ, vecIP u u = 1 → star (u 0) * u 0 + star (u 1) * u 1 = 1 :=
    fun u hu => by simpa [vecIP, Fin.sum_univ_two] using hu
  have hpSum := hNormSq F0.u0p F0.hu0p
  have hmSum := hNormSq F0.u0m F0.hu0m
  have hEqToSumOne : ∀ i j : M, star (u0 i) * u0 j = star (u1 i) * u1 j →
      ‖u0 i‖ ^ 2 + ‖u0 j‖ ^ 2 = 1 := by
    intro i j hEq
    have hN := congrArg (fun z : ℂ => ‖z‖ ^ 2) hEq
    simp only [norm_mul, norm_star, mul_pow] at hN
    have hi := huNorm i; have hj := huNorm j
    nlinarith
  have hCore : ∀ (a b : ℂ) (P1 P2 : CMatrix M M),
      star a * a = 1 → star b * b = 1 →
      P1ᴴ = P1 → P2ᴴ = P2 → P1 * P1 = P1 → P2 * P2 = P2 → P1 * P2 = 0 → P2 * P1 = 0 →
      F0.Wᴴ * P2 * F0.W = P2 →
      P1 + P2 = 1 → (P1 - P2 = G0 ∨ P1 - P2 = -G0) →
      gBlk (g0 * g) 0 0 =
        a • (F0.V0 * P1 * V * Matrix.diagonal u0) +
        b • (F0.V0 * P2 * F0.W * V * Matrix.diagonal u1) →
      ∀ i j : M, i ≠ j → (Vᴴ * G0 * V) i j ≠ 0 → ‖u0 i‖ ^ 2 + ‖u0 j‖ ^ 2 = 1 := by
    intro a b P1 P2 ha hb hP1h hP2h hP12 hP22 h12 h21 hWP2 hPsum hDiff hX i j hij hQij
    have hMat' : (gBlk (g0 * g) 0 0)ᴴ * gBlk (g0 * g) 0 0 =
        (Matrix.diagonal u0)ᴴ * (Vᴴ * P1 * V) * Matrix.diagonal u0 +
        (Matrix.diagonal u1)ᴴ * (Vᴴ * P2 * V) * Matrix.diagonal u1 := by
      rw [hX, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      have hT11 : (a • (F0.V0 * P1 * V * Matrix.diagonal u0))ᴴ *
          (a • (F0.V0 * P1 * V * Matrix.diagonal u0)) =
          (Matrix.diagonal u0)ᴴ * (Vᴴ * P1 * V) * Matrix.diagonal u0 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha, one_smul]
        simp only [Matrix.conjTranspose_mul, hP1h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc P1 P1, hP12]
      have hT22 : (b • (F0.V0 * P2 * F0.W * V * Matrix.diagonal u1))ᴴ *
          (b • (F0.V0 * P2 * F0.W * V * Matrix.diagonal u1)) =
          (Matrix.diagonal u1)ᴴ * (Vᴴ * P2 * V) * Matrix.diagonal u1 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hb, one_smul]
        simp only [Matrix.conjTranspose_mul, hP2h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc P2 P2, hP22, ← Matrix.mul_assoc F0.Wᴴ P2,
          ← Matrix.mul_assoc (F0.Wᴴ * P2) F0.W, hWP2]
      have hT12 : (a • (F0.V0 * P1 * V * Matrix.diagonal u0))ᴴ *
          (b • (F0.V0 * P2 * F0.W * V * Matrix.diagonal u1)) = 0 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.conjTranspose_mul, hP1h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc P1 P2, h12, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
          smul_zero]
      have hT21 : (b • (F0.V0 * P2 * F0.W * V * Matrix.diagonal u1))ᴴ *
          (a • (F0.V0 * P1 * V * Matrix.diagonal u0)) = 0 := by
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.conjTranspose_mul, hP2h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F0.V0ᴴ F0.V0, F0.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc P2 P1, h21, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero,
          Matrix.mul_zero, smul_zero]
      rw [hT11, hT22, hT12, hT21, add_zero, zero_add]
    have h0 := hPass 0 0 i j hij
    rw [hMat', diag_conjTranspose_c, diag_conjTranspose_c] at h0
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
    have hSumOff : (Vᴴ * P1 * V) i j + (Vᴴ * P2 * V) i j = 0 := by
      have h1 : Vᴴ * P1 * V + Vᴴ * P2 * V = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hPsum, Matrix.mul_one, hVl]
      have h2 := congrFun (congrFun h1 i) j
      simpa [Matrix.add_apply, Matrix.one_apply_ne hij] using h2
    have hDiffNe : (Vᴴ * P1 * V) i j - (Vᴴ * P2 * V) i j ≠ 0 := by
      have h1 : Vᴴ * P1 * V - Vᴴ * P2 * V = Vᴴ * (P1 - P2) * V := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have h2 := congrFun (congrFun h1 i) j
      rw [Matrix.sub_apply] at h2
      rw [h2]
      rcases hDiff with hD | hD
      · rwa [hD]
      · rw [hD, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]; exact neg_ne_zero.mpr hQij
    have hP1ij_ne : (Vᴴ * P1 * V) i j ≠ 0 := by
      intro hZ
      have hZ2 : (Vᴴ * P2 * V) i j = 0 := by linear_combination hSumOff - hZ
      exact hDiffNe (by rw [hZ, hZ2, sub_zero])
    have hP2_eq : (Vᴴ * P2 * V) i j = -((Vᴴ * P1 * V) i j) := by linear_combination hSumOff
    rw [hP2_eq] at h0
    have hFac : (star (u0 i) * u0 j - star (u1 i) * u1 j) * (Vᴴ * P1 * V) i j = 0 := by
      linear_combination h0
    have hDiff0 : star (u0 i) * u0 j - star (u1 i) * u1 j = 0 :=
      (mul_eq_zero.mp hFac).resolve_right hP1ij_ne
    exact hEqToSumOne i j (sub_eq_zero.mp hDiff0)
  rcases alpha_coords_opposite_zero F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAlphaP hAlphaM with
    ⟨hp0, hm1, hpSum, hmSum⟩ | ⟨hp1, hm0, hpSum, hmSum⟩
  · have hX : gBlk (g0 * g) 0 0 =
        F0.u0m 0 • (F0.V0 * Pm * V * Matrix.diagonal u0) +
        (-star (F0.u0p 1)) • (F0.V0 * Pp * F0.W * V * Matrix.diagonal u1) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk1 0, hg00, hg10]
      simp only [orthQubitVec, Matrix.cons_val_zero, hp0, hm1, zero_smul, star_zero, neg_zero,
        zero_add, add_zero, Matrix.smul_mul, Matrix.mul_assoc, Pp, Pm]
    have hb : star (-star (F0.u0p 1)) * (-star (F0.u0p 1)) = 1 := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg]; rw [mul_comm]; exact hpSum
    exact hCore (F0.u0m 0) (-star (F0.u0p 1)) Pm Pp hmSum hb hPm_h hPp_h hPm2 hPp2 hPmPp hPpPm
      hWPp (by rw [add_comm, hAddP]) (Or.inr (by rw [← hSubP]; abel)) hX
  · have hX : gBlk (g0 * g) 0 0 =
        F0.u0p 0 • (F0.V0 * Pp * V * Matrix.diagonal u0) +
        (-star (F0.u0m 1)) • (F0.V0 * Pm * F0.W * V * Matrix.diagonal u1) := by
      rw [gBlk_mul_00, F0.hBlk0 0, F0.hBlk1 0, hg00, hg10]
      simp only [orthQubitVec, Matrix.cons_val_zero, hp1, hm0, zero_smul, star_zero, neg_zero,
        zero_add, add_zero, Matrix.smul_mul, Matrix.mul_assoc, Pp, Pm]
    have hb : star (-star (F0.u0m 1)) * (-star (F0.u0m 1)) = 1 := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg]; rw [mul_comm]; exact hmSum
    exact hCore (F0.u0p 0) (-star (F0.u0m 1)) Pp Pm hpSum hb hPp_h hPm_h hPp2 hPm2 hPpPm hPmPp
      hWPm hAddP (Or.inl hSubP) hX

/-- **Site-`B` Mirror of Universal Two-Site Passive Rigidity Law
(`passive_twoSite_activeA_const_col0_norm_siteB`):**
Exact site-`B` mirror of `passive_twoSite_activeB_const_col0_norm` (`Ge3Master`):
given a passive site-`B` gate `h` (`localLiftB h ∈ ctx.G`) with diagonal row-0 Grams `d0, d1` and
an active sector-swap site-`A` gate `g0 = [[Pp, sG • Pm], [Pm, Pp]]` (`sG = ±1`, `localLiftA g0 ∈ ctx.G`)
for ANY Hermitian involution `G0 = diag(δ0) + γ0 • H`, literal two-site `ctx.hAnn (localLiftB h * localLiftA g0)`
forces `(w(0,0) - sG * w(1,0)) * d0 i + (w(0,1) - sG * w(1,1)) * d1 i` to be CONSTANT across every
connected component `inJ` of `H`! -/
theorem passive_twoSite_activeA_const_col0_norm_siteB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (δ0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal δ0 + γ0 • H).IsHermitian)
    (_hG0_sq : (Matrix.diagonal δ0 + γ0 • H) * (Matrix.diagonal δ0 + γ0 • H) = 1)
    (h g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) (hg0 : localLiftA g0 ∈ ctx.G)
    (d0 d1 : (Qubit × B) → ℝ)
    (hh00 : (gBlk h 0 0)ᴴ * gBlk h 0 0 = Matrix.diagonal (fun m => (d0 m : ℂ)))
    (hh01 : (gBlk h 0 1)ᴴ * gBlk h 0 1 = Matrix.diagonal (fun m => (d1 m : ℂ)))
    (sG : ℝ) (_hsG : sG = 1 ∨ sG = -1)
    (hg00 : gBlk g0 0 0 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 0)
    (hg10 : gBlk g0 1 0 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 1)
    (hg01 : gBlk g0 0 1 = (sG : ℂ) • invSectorP (Matrix.diagonal δ0 + γ0 • H) 1)
    (hg11 : gBlk g0 1 1 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 0)
    (inJ : (Qubit × B) → Prop) (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j) :
    ∀ i j, inJ i → inJ j →
      (w (0, 0) - sG * w (1, 0)) * d0 i + (w (0, 1) - sG * w (1, 1)) * d1 i =
      (w (0, 0) - sG * w (1, 0)) * d0 j + (w (0, 1) - sG * w (1, 1)) * d1 j := by
  let G0 := Matrix.diagonal δ0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  let dEff : (Qubit × B) → ℝ := fun m =>
    (w (0, 0) - sG * w (1, 0)) * d0 m + (w (0, 1) - sG * w (1, 1)) * d1 m
  by_cases hH0 : H = 0
  · intro i j hi hj
    have hij : i = j := by
      have hr := hConnJ i j hi hj
      induction hr with
      | refl => rfl
      | @tail u v _ hE _ => exact absurd hE.2 (by rw [hH0]; simp)
    rw [hij]
  · let M0 : CMatrix (Qubit × B) (Qubit × B) :=
      (w (0, 0) : ℂ) • ((gBlk h 0 0)ᴴ * gBlk h 0 0) + (w (0, 1) : ℂ) • ((gBlk h 0 1)ᴴ * gBlk h 0 1)
    let M1 : CMatrix (Qubit × B) (Qubit × B) :=
      (w (1, 0) : ℂ) • ((gBlk h 0 0)ᴴ * gBlk h 0 0) + (w (1, 1) : ℂ) • ((gBlk h 0 1)ᴴ * gBlk h 0 1)
    let Mat : CMatrix (Qubit × B) (Qubit × B) := Pm * M0 * Pp + (sG : ℂ) • (Pp * M1 * Pm)
    have hML : InStrictB2L H Mat := by
      apply mem_L_complex_of_ann_kern H hDiag hH0
      intro X hXd hTrH
      have hProd : localLiftB h * localLiftA g0 ∈ ctx.G := ctx.hG_mul _ hh _ hg0
      have hAnn := (ctx.hAnn _ hProd X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
      have hE := congrFun (congrFun hAnn (0, 0)) (1, 0)
      rw [hω_diag, partialTraceRight_localLiftB_mul_localLiftA_diag_entry w h g0 X 0 0 1 0] at hE
      have hEqM : (∑ a : Qubit,
          (gBlk g0 1 a)ᴴ * (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h 0 b)ᴴ * gBlk h 0 b)) *
          gBlk g0 0 a) = Mat := by
        simp only [Fin.sum_univ_two, hg00, hg10, hg01, hg11]
        change Pmᴴ * M0 * Pp + Ppᴴ * M1 * ((sG : ℂ) • Pm) = Mat
        rw [hPp_h, hPm_h, Matrix.mul_smul]
      rwa [hEqM] at hE
    have hMH_L : InStrictB2L H Matᴴ := by
      rcases hML with ⟨dd, α, hEq⟩
      refine ⟨fun i => star (dd i), star α, ?_⟩
      rw [hEq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq, diag_conjTranspose_c]
    have hSkew_L : InStrictB2L H (Mat - Matᴴ) := inStrictB2L_sub_c hML hMH_L
    have hDeff_eq : M0 - (sG : ℂ) • M1 = Matrix.diagonal (fun m => (dEff m : ℂ)) := by
      simp only [M0, M1, hh00, hh01]
      ext i j; by_cases h' : i = j
      · subst h'; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul, dEff]; push_cast; ring
      · simp [h']
    have hDiagRealH : ∀ f : (Qubit × B) → ℝ,
        (Matrix.diagonal (fun m => (f m : ℂ)))ᴴ = Matrix.diagonal (fun m => (f m : ℂ)) := fun f => by
      rw [diag_conjTranspose_c]; ext i j; by_cases h' : i = j <;> simp [h']
    have hM0_h : M0ᴴ = M0 := by
      simp only [M0, hh00, hh01, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hDiagRealH]
    have hM1_h : M1ᴴ = M1 := by
      simp only [M1, hh00, hh01, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hDiagRealH]
    let Deff : CMatrix (Qubit × B) (Qubit × B) := Matrix.diagonal (fun m => (dEff m : ℂ))
    have hComm_eq : Mat - Matᴴ = (1 / 2 : ℂ) • (Deff * G0 - G0 * Deff) := by
      have hMH : Matᴴ = Pp * M0 * Pm + (sG : ℂ) • (Pm * M1 * Pp) := by
        simp only [Mat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, hM0_h, hM1_h, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
      have hSub : Mat - Matᴴ = Pm * Deff * Pp - Pp * Deff * Pm := by
        dsimp only [Deff]; rw [hMH, ← hDeff_eq]
        simp only [Mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hAlg : Pm * Deff * Pp - Pp * Deff * Pm = (1 / 2 : ℂ) • (Deff * G0 - G0 * Deff) := by
        simp only [Pp, Pm, invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      exact hSub.trans hAlg
    rcases hSkew_L with ⟨δs, cS, hSkew_eq⟩
    have hEdge_eq : ∀ p q : Qubit × B, H p q ≠ 0 → dEff p = dEff q := by
      intro p q hpq
      have hpq_ne : p ≠ q := fun h' => hpq (by rw [h']; exact hDiag q)
      have hγ0_real : star γ0 = γ0 := by
        have h1 := congrFun (congrFun hG0_herm.eq p) q
        have hHpq : star (H q p) = H p q := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq p) q
        simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq_ne,
          Matrix.diagonal_apply_ne _ (Ne.symm hpq_ne), Matrix.smul_apply, smul_eq_mul, zero_add,
          star_mul', hHpq] at h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1)).resolve_right hpq)
      have hcS_imag : star cS = -cS := by
        have hSk : (Mat - Matᴴ)ᴴ = -(Mat - Matᴴ) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
        have h1 := congrFun (congrFun hSk p) q
        rw [hSkew_eq] at h1
        have hHpq : star (H q p) = H p q := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq p) q
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hpq_ne, Matrix.diagonal_apply_ne _ (Ne.symm hpq_ne),
          Matrix.smul_apply, smul_eq_mul, zero_add, star_mul', hHpq] at h1
        have h3 : star cS + cS = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_right hpq
        linear_combination h3
      have hEval : cS = (γ0 / 2) * ((dEff p - dEff q : ℝ) : ℂ) := by
        have h1 := congrFun (congrFun (hComm_eq.symm.trans hSkew_eq) p) q
        simp only [Deff, G0, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hpq_ne,
          smul_eq_mul, zero_add] at h1
        have h2 : (cS - (γ0 / 2) * ((dEff p - dEff q : ℝ) : ℂ)) * H p q = 0 := by
          push_cast; linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpq)
      have hcS_real : star cS = cS := by rw [hEval, star_mul', star_div₀, hγ0_real]; simp
      have hcS0 : cS = 0 := by
        have h2 : (2 : ℂ) * cS = 0 := by linear_combination hcS_imag - hcS_real
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hEval] at hcS0
      have hDiff0 : ((dEff p - dEff q : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hcS0).resolve_left (div_ne_zero hγ0 (by norm_num))
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hDiff0)
    have hReach_eq : ∀ i j, graphReach H i j → dEff i = dEff j := by
      intro i j hr
      induction hr with
      | refl => rfl
      | @tail u v _ hE ih => exact ih.trans (hEdge_eq u v hE.2)
    exact fun i j hi hj => hReach_eq i j (hConnJ i j hi hj)

/-! ### Section 2: Universal `(β)` Unitary Factorization & Automatic `gᴴ` Bootstrap for `hExistsSymW` (Priority 1) -/

/-- **Unitary-in-`L_H` Dichotomy on Connected Non-Bipartite Shifted Involution
(`nonbipartite_shifted_unitary_in_L_dichotomy`):**
On ANY connected zero-diagonal Hermitian `H` with a triangle `a - b - c - a` and ANY shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`):
EVERY unitary `Y ∈ InStrictB2L H` (`Yᴴ * Y = 1`, `Y = diag(δ) + c • H`) satisfies EITHER:
1. `c = 0` (`Y = Matrix.diagonal δ` is purely diagonal, with `∀ i, ‖δ i‖ = 1`), OR
2. `c ≠ 0` AND `∃ z : ℂ, Y = (c / γ0) • G0 + z • 1` (in particular **`Y * G0 = G0 * Y`** and
   **`Yᴴ * G0 * Y = G0`**)! -/
theorem nonbipartite_shifted_unitary_in_L_dichotomy {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (_hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (Y : CMatrix M M) (hYl : Yᴴ * Y = 1) (δ : M → ℂ) (cY : ℂ)
    (hY : Y = Matrix.diagonal δ + cY • H) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    (cY = 0 ∧ Y = Matrix.diagonal δ) ∨
    (cY ≠ 0 ∧ ∃ z : ℂ, Y = (cY / γ0) • G0 + z • 1 ∧ Y * G0 = G0 * Y ∧ Yᴴ * G0 * Y = G0) := by
  intro G0
  by_cases hcY : cY = 0
  · exact Or.inl ⟨hcY, by rw [hY, hcY, zero_smul, add_zero]⟩
  · right
    refine ⟨hcY, ?_⟩
    let α : ℂ := cY / γ0
    have hα : α ≠ 0 := div_ne_zero hcY hγ0
    let e : M → ℂ := fun i => δ i - α * d0 i
    have hY_G0 : Y = Matrix.diagonal e + α • G0 := by
      rw [hY]; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          smul_eq_mul, hDiag i, mul_zero, add_zero, G0, e]; ring
      · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, smul_eq_mul,
          zero_add, G0, α]
        field_simp [hγ0]
    have hYH_Y : Yᴴ * Y =
        Matrix.diagonal (fun i => star (e i) * e i) + (star α * α) • (1 : CMatrix M M) +
        α • (Matrix.diagonal (fun i => star (e i)) * G0) +
        star α • (G0 * Matrix.diagonal e) := by
      rw [hY_G0, Matrix.conjTranspose_add, diag_conjTranspose_c, Matrix.conjTranspose_smul,
        hG0_herm.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG0_sq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    -- Off-diagonal edge equation `star (w u) + w v = 0` for `w u := star α * e u`:
    let w : M → ℂ := fun u => star α * e u
    have hEdge : ∀ u v : M, H u v ≠ 0 → star (w u) + w v = 0 := by
      intro u v huv
      have hne : u ≠ v := fun h => huv (by rw [h]; exact hDiag v)
      have h1 := congrFun (congrFun (hYH_Y.symm.trans hYl) u) v
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
        Matrix.one_apply_ne hne, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, mul_zero,
        zero_add, G0] at h1
      have hFac : (star (w u) + w v) * (γ0 * H u v) = 0 := by
        simp only [w, star_mul', star_star]; linear_combination h1
      exact (mul_eq_zero.mp hFac).resolve_right (mul_ne_zero hγ0 huv)
    have hwa_imag : star (w a) = -w a := by
      have h1 := hEdge a b hab
      have h2 := hEdge b c hbc
      have h3 := hEdge c a hca
      have hwb : w b = -star (w a) := by linear_combination h1
      have hwc : w c = w a := by
        have hwb_s : star (w b) = -w a := by
          have := congrArg star hwb
          simpa only [star_neg, star_star] using this
        linear_combination h2 - hwb_s
      rw [hwc] at h3
      linear_combination h3
    have hw_const : ∀ i : M, w i = w a := by
      intro i
      have hr := hConn a i
      induction hr with
      | refl => rfl
      | @tail u v _ hE ih =>
        have h1 := hEdge u v hE.2
        rw [ih, hwa_imag] at h1
        linear_combination h1
    let z : ℂ := (star α)⁻¹ * w a
    have he_const : ∀ i : M, e i = z := fun i => by
      have h1 : star α * e i = w a := hw_const i
      calc e i = (star α)⁻¹ * (star α * e i) := by
            rw [← mul_assoc, inv_mul_cancel₀ (star_ne_zero.mpr hα), one_mul]
        _ = z := by rw [h1]
    have hY_eq : Y = (cY / γ0) • G0 + z • 1 := by
      rw [hY_G0]; ext i j
      by_cases h : i = j
      · subst h; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, he_const i, α]; ring
      · simp [h, α]
    have hComm : Y * G0 = G0 * Y := by
      rw [hY_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
    have hConj : Yᴴ * G0 * Y = G0 := by
      rw [Matrix.mul_assoc, ← hComm, ← Matrix.mul_assoc, hYl, Matrix.one_mul]
    exact ⟨z, hY_eq, hComm, hConj⟩

/-- **Hermitian-Involution-in-`L_H` Dichotomy (`nonbipartite_shifted_herm_involution_in_L_dichotomy`):**
5-line corollary of `nonbipartite_shifted_unitary_in_L_dichotomy`: every Hermitian involution
`Y ∈ InStrictB2L H` (`Yᴴ = Y`, `Y * Y = 1`) on connected non-bipartite `G0 = diag(d0) + γ0 • H`
is EITHER purely diagonal OR `±G0`! -/
theorem nonbipartite_shifted_herm_involution_in_L_dichotomy {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (Y : CMatrix M M) (hY_herm : Y.IsHermitian) (hY_sq : Y * Y = 1)
    (hY_L : InStrictB2L H Y) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    (∃ δ : M → ℂ, Y = Matrix.diagonal δ) ∨
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Y = (σ : ℂ) • G0) := by
  intro G0
  rcases hY_L with ⟨δ, cY, hY⟩
  have hYl : Yᴴ * Y = 1 := by rw [hY_herm.eq, hY_sq]
  rcases nonbipartite_shifted_unitary_in_L_dichotomy H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq Y hYl δ cY hY with ⟨_, hDiagY⟩ | ⟨hcY, z, hY_eq, _, _⟩
  · exact Or.inl ⟨δ, hDiagY⟩
  · right
    let α : ℂ := cY / γ0
    have hα : α ≠ 0 := div_ne_zero hcY hγ0
    have hSq : ((α * α + z * z) • (1 : CMatrix M M) + (2 * α * z) • G0) = 1 := by
      have hY_eq' : Y = α • G0 + z • (1 : CMatrix M M) := hY_eq
      have h1 : Y * Y = (α * α + z * z) • (1 : CMatrix M M) + (2 * α * z) • G0 := by
        rw [hY_eq']
        have hGG : G0 * G0 = 1 := hG0_sq
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          hGG, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
        ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
      rw [← h1, hY_sq]
    have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
    have hE := congrFun (congrFun hSq a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab_ne, smul_eq_mul,
      mul_zero, zero_add, G0, Matrix.diagonal_apply_ne _ hab_ne] at hE
    have h2az : 2 * α * z = 0 := (mul_eq_zero.mp hE).resolve_right (mul_ne_zero hγ0 hab)
    have hz0 : z = 0 := (mul_eq_zero.mp h2az).resolve_left (mul_ne_zero (by norm_num) hα)
    rw [hz0, mul_zero, add_zero, mul_zero, zero_smul, add_zero] at hSq
    have hα2 : α * α = 1 := by
      have h1 := congrFun (congrFun hSq a) a
      simpa using h1
    have hα_sq : α ^ 2 = 1 := by rw [sq]; exact hα2
    rcases sq_eq_one_iff.mp hα_sq with h1 | hm1
    · refine ⟨1, Or.inl rfl, ?_⟩
      have h1' : cY / γ0 = 1 := h1
      rw [hY_eq, hz0, zero_smul, add_zero, h1', Complex.ofReal_one]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hm1' : cY / γ0 = -1 := hm1
      rw [hY_eq, hz0, zero_smul, add_zero, hm1', Complex.ofReal_neg, Complex.ofReal_one]

/-- **Universal `(β)` Scaled-Unitary Row-Gram Factorization (`beta_adj_grams_unitary_scaled`):**
For EVERY active `(β)` gate `g` (`F : ActiveSliceFormGen G0 g`, `‖vecIP F.u0p F.u0m‖ < 1`,
`c0 := ‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`), BOTH off-diagonal row Grams `B00 * B01ᴴ` and `B10 * B11ᴴ`
are scaled unitaries with positive scale factor `c0 * (1 - c0) > 0`! -/
theorem beta_adj_grams_unitary_scaled {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen G0 g) (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2) :
    let c0 : ℝ := ‖F.u0p 0‖ ^ 2
    0 < c0 * (1 - c0) ∧
    (gBlk g 0 0 * (gBlk g 0 1)ᴴ)ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) =
      ((c0 * (1 - c0) : ℝ) : ℂ) • (1 : CMatrix M M) ∧
    (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ * (gBlk g 1 0 * (gBlk g 1 1)ᴴ) =
      ((c0 * (1 - c0) : ℝ) : ℂ) • (1 : CMatrix M M) := by
  intro c0
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  obtain ⟨hup0, hup1, _, _⟩ := activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hAct hBeta
  have hc0_pos : 0 < c0 := sq_pos_of_pos (norm_pos_iff.mpr hup0)
  have h1mc0_pos : 0 < 1 - c0 := by
    have h1 := congrArg Complex.re F.hu0p
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1
    have h2 : 0 < ‖F.u0p 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hup1)
    linarith
  have h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M) := by
    have hBlk00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    rw [hBlk00]
    have hsp : star (F.u0p 0) * F.u0p 0 = (c0 : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hsm : star (F.u0m 0) * F.u0m 0 = (c0 : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← hBeta]
    have hT : ∀ P1 P2 : CMatrix M M, P1ᴴ = P1 →
        (F.V0 * P1)ᴴ * (F.V0 * P2) = P1 * P2 := fun P1 P2 h1 => by
      rw [Matrix.conjTranspose_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc F.V0ᴴ F.V0,
        F.hV0_l, Matrix.one_mul]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hT Pp Pp hPp_h, hT Pp Pm hPp_h,
      hT Pm Pp hPm_h, hT Pm Pm hPm_h, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [mul_comm (F.u0p 0), mul_comm (F.u0m 0), hsp, hsm, ← smul_add, invSectorP_sum G0]
  obtain ⟨_, hB01_r, _, hB10_l, _, hB11_r, _⟩ := unitary_const_col0_block_grams g hgl hgr c0 h00
  refine ⟨mul_pos hc0_pos h1mc0_pos, ?_, ?_⟩
  · calc (gBlk g 0 0 * (gBlk g 0 1)ᴴ)ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ)
        = gBlk g 0 1 * ((gBlk g 0 0)ᴴ * gBlk g 0 0) * (gBlk g 0 1)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (c0 : ℂ) • (gBlk g 0 1 * (gBlk g 0 1)ᴴ) := by
            rw [h00, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((c0 * (1 - c0) : ℝ) : ℂ) • 1 := by
            rw [hB01_r, smul_smul, Complex.ofReal_mul]
  · calc (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ * (gBlk g 1 0 * (gBlk g 1 1)ᴴ)
        = gBlk g 1 1 * ((gBlk g 1 0)ᴴ * gBlk g 1 0) * (gBlk g 1 1)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((1 - c0 : ℝ) : ℂ) • (gBlk g 1 1 * (gBlk g 1 1)ᴴ) := by
            rw [hB10_l, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((c0 * (1 - c0) : ℝ) : ℂ) • 1 := by
            rw [hB11_r, smul_smul, mul_comm, Complex.ofReal_mul]

/-- **Automatic `gᴴ` Bootstrap for `hExistsSymW` (`nonbipartite_shifted_adj_nondiag_supplies_symW`):**
On connected non-bipartite `H` and shifted Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`):
if ANY unitary gate `g` satisfies `InStrictB2L H` on all col-0 and col-1 Grams of `gᴴ` (automatic
for every `localLiftA g ∈ ctx.G` or `localLiftB g ∈ ctx.G` via `ctx.hG_adj`!), AND BOTH row-0 and
row-1 off-diagonal Grams `gBlk g 0 0 * (gBlk g 0 1)ᴴ` and `gBlk g 1 0 * (gBlk g 1 1)ᴴ` are
NON-DIAGONAL, then **`gᴴ` is AUTOMATICALLY active on col 0 AND satisfies
`∃ F' : ActiveSliceFormGen G0 gᴴ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F'.Wᴴ * G0 * F'.W = σ • G0`**!!
This shrinks `hExistsSymW` so it is ONLY ever needed if EVERY active gate on BOTH sites has
`Wᴴ G0 W = diag(sW)` AND at least one of its two off-diagonal row Grams is diagonal! -/
theorem nonbipartite_shifted_adj_nondiag_supplies_symW {M : Type*} [Fintype M] [DecidableEq M]
    [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hAdjGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk gᴴ r 0)ᴴ * gBlk gᴴ s 0))
    (hAdjGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk gᴴ r 1)ᴴ * gBlk gᴴ s 1))
    (hU01_nd : ∃ i j : M, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0)
    (hU11_nd : ∃ i j : M, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ¬ IsPassiveColSlice gᴴ 0 ∧
    ∃ F' : ActiveSliceFormGen G0 gᴴ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      F'.Wᴴ * G0 * F'.W = (σ : ℂ) • G0 := by
  intro G0
  have hAdjBlk : ∀ r s : Qubit, gBlk gᴴ r s = (gBlk g s r)ᴴ := fun r s => by
    ext i j; simp [gBlk, Matrix.conjTranspose_apply]
  have hActAdj : ¬ IsPassiveColSlice gᴴ 0 := by
    intro hPass
    rcases hU01_nd with ⟨i, j, hij, hne⟩
    have h0 := hPass 0 1 i j hij
    rw [hAdjBlk 0 0, hAdjBlk 1 0, Matrix.conjTranspose_conjTranspose] at h0
    exact hne h0
  refine ⟨hActAdj, ?_⟩
  have hgl' : (gᴴ)ᴴ * gᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hgr' : gᴴ * (gᴴ)ᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  obtain ⟨F', _, hW_L⟩ :=
    nonbipartite_shifted_active_slice_normal_form H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq gᴴ hgl' hgr' hAdjGram0 hAdjGram1 hActAdj
  have hY_herm : (F'.Wᴴ * G0 * F'.W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG0_herm.eq, Matrix.mul_assoc]
  have hY_sq : (F'.Wᴴ * G0 * F'.W) * (F'.Wᴴ * G0 * F'.W) = 1 := by
    calc (F'.Wᴴ * G0 * F'.W) * (F'.Wᴴ * G0 * F'.W)
        = F'.Wᴴ * G0 * (F'.W * F'.Wᴴ) * G0 * F'.W := by simp only [Matrix.mul_assoc]
      _ = F'.Wᴴ * (G0 * G0) * F'.W := by rw [F'.hW_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hG0_sq, Matrix.mul_one, F'.hW_l]
  rcases nonbipartite_shifted_herm_involution_in_L_dichotomy H hH hDiag hConn a b c hab hbc hca
      d0 γ0 hγ0 hG0_herm hG0_sq (F'.Wᴴ * G0 * F'.W) hY_herm hY_sq hW_L with ⟨δ, hW_diag⟩ | ⟨σ, hσ, hW_sym⟩
  · -- Contradiction: if `F'.Wᴴ * G0 * F'.W = diag(δ)`, then `(gBlk gᴴ 0 1)ᴴ * gBlk gᴴ 1 1 = B10 * B11ᴴ` is diagonal!
    exfalso
    let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
    have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
    have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
    have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
    have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
    have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
    have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
    have hCol1 : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
        (-(F'.u0p 1 * star (F'.u0p 0))) • (F'.Wᴴ * Pp * F'.W) +
        (-(F'.u0m 1 * star (F'.u0m 0))) • (F'.Wᴴ * Pm * F'.W) := by
      have hEq1 : gBlk g 1 0 * (gBlk g 1 1)ᴴ = (gBlk gᴴ 0 1)ᴴ * gBlk gᴴ 1 1 := by
        rw [hAdjBlk 0 1, hAdjBlk 1 1, Matrix.conjTranspose_conjTranspose]
      have hB01' : gBlk gᴴ 0 1 =
          (-star (F'.u0p 1)) • (F'.V0 * Pp * F'.W) + (-star (F'.u0m 1)) • (F'.V0 * Pm * F'.W) := by
        simpa [orthQubitVec] using F'.hBlk1 0
      have hB11' : gBlk gᴴ 1 1 =
          (star (F'.u0p 0)) • (F'.V0 * Pp * F'.W) + (star (F'.u0m 0)) • (F'.V0 * Pm * F'.W) := by
        simpa [orthQubitVec] using F'.hBlk1 1
      have hT : ∀ P1 P2 : CMatrix M M, P1ᴴ = P1 →
          (F'.V0 * P1 * F'.W)ᴴ * (F'.V0 * P2 * F'.W) = F'.Wᴴ * (P1 * P2) * F'.W := fun P1 P2 h1 => by
        simp only [Matrix.conjTranspose_mul, h1, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F'.V0ᴴ F'.V0, F'.hV0_l, Matrix.one_mul]
      rw [hEq1, hB01', hB11']
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_neg, star_star,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hT Pp Pp hPp_h, hT Pp Pm hPp_h, hT Pm Pp hPm_h, hT Pm Pm hPm_h,
        hPp2, hPm2, hPpPm, hPmPp, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
      congr 1 <;> (congr 1; ring)
    have hWPp_diag : ∀ i j : M, i ≠ j → (F'.Wᴴ * Pp * F'.W) i j = 0 := by
      intro i j hij
      have h1 : F'.Wᴴ * Pp * F'.W = ((1 / 2 : ℝ) : ℂ) • (1 + Matrix.diagonal δ) := by
        rw [← hW_diag]
        simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, F'.hW_l]
      rw [h1]; simp [hij]
    have hWPm_diag : ∀ i j : M, i ≠ j → (F'.Wᴴ * Pm * F'.W) i j = 0 := by
      intro i j hij
      have h1 : F'.Wᴴ * Pm * F'.W = ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.diagonal δ) := by
        rw [← hW_diag]
        simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, F'.hW_l]
      rw [h1]; simp [hij]
    rcases hU11_nd with ⟨i, j, hij, hne⟩
    rw [hCol1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hWPp_diag i j hij,
      hWPm_diag i j hij, smul_zero, smul_zero, add_zero] at hne
    exact hne rfl
  · exact ⟨F', σ, hσ, hW_sym⟩

/-! ### Section 3: Bipartite Weighted Signed-`C_4` Orthogonal-Pair Dichotomy & Arbitrary-`(V0, W)` Diagonal-`V0` `(β)` Elimination (Priority 2) -/

/-- Exact rank-2 phased-tilted Hermitian involution `G_ph(cs, sn, z0)` on `Fin 4`
for `cs^2 + sn^2 = 1` and `z0 ∈ ℂ×` (`r2 = ‖z0‖^2`):
- top-left `P_0` block: `((r2 - 1)/(r2 + 1)) • I_2`,
- bottom-right `P_1` block: `-((r2 - 1)/(r2 + 1)) • I_2`,
- top-right `P_0 → P_1` block: `(2 * star z0 / (r2 + 1)) • (P_0 H_c P_1)`,
- bottom-left `P_1 → P_0` block: `(2 * z0 / (r2 + 1)) • (P_1 H_c P_0)`. -/
def phasedTiltedGt (cs sn : ℝ) (z0 : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  let r2 : ℝ := ‖z0‖ ^ 2
  let d : ℂ := (((r2 - 1) / (r2 + 1) : ℝ) : ℂ)
  let c : ℂ := ((2 / (r2 + 1) : ℝ) : ℂ)
  let Hc := weightedSignedC4H cs sn
  Matrix.of fun i j =>
    if i = j then (if i = 0 ∨ i = 1 then d else -d)
    else if (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) then c * star z0 * Hc i j
    else if (i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1) then c * z0 * Hc i j
    else 0

/-- `phasedTiltedGt cs sn z0` is Hermitian for all `cs, sn : ℝ` and `z0 : ℂ`. -/
theorem phasedTiltedGt_herm (cs sn : ℝ) (z0 : ℂ) :
    (phasedTiltedGt cs sn z0).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phasedTiltedGt, weightedSignedC4H, Matrix.conjTranspose_apply]

private def bipP0 : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![1, 1, 0, 0]
private def bipP1 : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![0, 0, 1, 1]

private theorem bipP0_mul_bipP0 : bipP0 * bipP0 = bipP0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bipP0, Matrix.mul_apply, Fin.sum_univ_four]

private theorem bipP1_mul_bipP1 : bipP1 * bipP1 = bipP1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bipP1, Matrix.mul_apply, Fin.sum_univ_four]

private theorem bipP0_mul_bipP1 : bipP0 * bipP1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bipP0, bipP1, Matrix.mul_apply, Fin.sum_univ_four]

private theorem bipP1_mul_bipP0 : bipP1 * bipP0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bipP0, bipP1, Matrix.mul_apply, Fin.sum_univ_four]

private theorem bip_diag_split (x y : ℂ) :
    Matrix.diagonal (fun i : Fin 4 => if i = 0 ∨ i = 1 then x else y) = x • bipP0 + y • bipP1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bipP0, bipP1]

private theorem bip_Hc_split (cs sn : ℝ) :
    weightedSignedC4H cs sn =
      bipP0 * weightedSignedC4H cs sn * bipP1 + bipP1 * weightedSignedC4H cs sn * bipP0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bipP0, bipP1, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]

/-- Helper block decomposition of `phasedTiltedGt` in terms of `bipP0, bipP1, Hc`. -/
private theorem phasedTiltedGt_block_eq (cs sn : ℝ) (z0 : ℂ) :
    phasedTiltedGt cs sn z0 =
      ((((‖z0‖ ^ 2 - 1) / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)) • bipP0 +
      (-(((‖z0‖ ^ 2 - 1) / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)) • bipP1 +
      (((2 / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ) * star z0) • (bipP0 * weightedSignedC4H cs sn * bipP1) +
      (((2 / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ) * z0) • (bipP1 * weightedSignedC4H cs sn * bipP0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phasedTiltedGt, bipP0, bipP1, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]

/-- Fast generic 2×2 block product rule on `Fin 4` for `bipP0, bipP1, Hc`. -/
private theorem bip_block_mul_formula (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (a0 a1 a01 a10 b0 b1 b01 b10 : ℂ) :
    let Hc := weightedSignedC4H cs sn
    (a0 • bipP0 + a1 • bipP1 + a01 • (bipP0 * Hc * bipP1) + a10 • (bipP1 * Hc * bipP0)) *
    (b0 • bipP0 + b1 • bipP1 + b01 • (bipP0 * Hc * bipP1) + b10 • (bipP1 * Hc * bipP0)) =
      (a0 * b0 + a01 * b10) • bipP0 + (a1 * b1 + a10 * b01) • bipP1 +
      (a0 * b01 + a01 * b1) • (bipP0 * Hc * bipP1) +
      (a1 * b10 + a10 * b0) • (bipP1 * Hc * bipP0) := by
  intro Hc
  let H01 := bipP0 * Hc * bipP1
  let H10 := bipP1 * Hc * bipP0
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq cs sn hcs
  have hHc_split : Hc = bipP0 * Hc * bipP1 + bipP1 * Hc * bipP0 := bip_Hc_split cs sn
  have hP0Hc : bipP0 * Hc = H01 := by
    change bipP0 * Hc = bipP0 * Hc * bipP1
    conv_lhs => rw [hHc_split]
    rw [Matrix.mul_add]
    simp only [← Matrix.mul_assoc, bipP0_mul_bipP0, bipP0_mul_bipP1, Matrix.zero_mul, add_zero]
  have hHcP0 : Hc * bipP0 = H10 := by
    change Hc * bipP0 = bipP1 * Hc * bipP0
    conv_lhs => rw [hHc_split]
    rw [Matrix.add_mul]
    simp only [Matrix.mul_assoc, bipP0_mul_bipP0, bipP1_mul_bipP0, Matrix.mul_zero, zero_add]
  have hP1Hc : bipP1 * Hc = H10 := by
    change bipP1 * Hc = bipP1 * Hc * bipP0
    conv_lhs => rw [hHc_split]
    rw [Matrix.mul_add]
    simp only [← Matrix.mul_assoc, bipP1_mul_bipP1, bipP1_mul_bipP0, Matrix.zero_mul, zero_add]
  have hHcP1 : Hc * bipP1 = H01 := by
    change Hc * bipP1 = bipP0 * Hc * bipP1
    conv_lhs => rw [hHc_split]
    rw [Matrix.add_mul]
    simp only [Matrix.mul_assoc, bipP1_mul_bipP1, bipP0_mul_bipP1, Matrix.mul_zero, add_zero]
  have h0_01 : bipP0 * H01 = H01 := by
    simp only [H01, ← Matrix.mul_assoc, bipP0_mul_bipP0]
  have h0_10 : bipP0 * H10 = 0 := by
    simp only [H10, ← Matrix.mul_assoc, bipP0_mul_bipP1, Matrix.zero_mul]
  have h1_01 : bipP1 * H01 = 0 := by
    simp only [H01, ← Matrix.mul_assoc, bipP1_mul_bipP0, Matrix.zero_mul]
  have h1_10 : bipP1 * H10 = H10 := by
    simp only [H10, ← Matrix.mul_assoc, bipP1_mul_bipP1]
  have h01_0 : H01 * bipP0 = 0 := by
    simp only [H01, Matrix.mul_assoc, bipP1_mul_bipP0, Matrix.mul_zero]
  have h01_1 : H01 * bipP1 = H01 := by
    simp only [H01, Matrix.mul_assoc, bipP1_mul_bipP1]
  have h10_0 : H10 * bipP0 = H10 := by
    simp only [H10, Matrix.mul_assoc, bipP0_mul_bipP0]
  have h10_1 : H10 * bipP1 = 0 := by
    simp only [H10, Matrix.mul_assoc, bipP0_mul_bipP1, Matrix.mul_zero]
  have h01_01 : H01 * H01 = 0 := by
    calc H01 * H01 = bipP0 * Hc * (bipP1 * bipP0) * (Hc * bipP1) := by simp only [H01, Matrix.mul_assoc]
      _ = 0 := by rw [bipP1_mul_bipP0]; simp
  have h10_10 : H10 * H10 = 0 := by
    calc H10 * H10 = bipP1 * Hc * (bipP0 * bipP1) * (Hc * bipP0) := by simp only [H10, Matrix.mul_assoc]
      _ = 0 := by rw [bipP0_mul_bipP1]; simp
  have h01_10 : H01 * H10 = bipP0 := by
    rw [← hP0Hc, ← hHcP0]
    calc (bipP0 * Hc) * (Hc * bipP0) = bipP0 * (Hc * Hc) * bipP0 := by simp only [Matrix.mul_assoc]
      _ = bipP0 * 1 * bipP0 := by rw [hHc_sq]
      _ = bipP0 := by rw [Matrix.mul_one, bipP0_mul_bipP0]
  have h10_01 : H10 * H01 = bipP1 := by
    rw [← hP1Hc, ← hHcP1]
    calc (bipP1 * Hc) * (Hc * bipP1) = bipP1 * (Hc * Hc) * bipP1 := by simp only [Matrix.mul_assoc]
      _ = bipP1 * 1 * bipP1 := by rw [hHc_sq]
      _ = bipP1 := by rw [Matrix.mul_one, bipP1_mul_bipP1]
  change (a0 • bipP0 + a1 • bipP1 + a01 • H01 + a10 • H10) *
      (b0 • bipP0 + b1 • bipP1 + b01 • H01 + b10 • H10) =
    (a0 * b0 + a01 * b10) • bipP0 + (a1 * b1 + a10 * b01) • bipP1 +
    (a0 * b01 + a01 * b1) • H01 + (a1 * b10 + a10 * b0) • H10
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    bipP0_mul_bipP0, bipP1_mul_bipP1, bipP0_mul_bipP1, bipP1_mul_bipP0,
    h0_01, h0_10, h1_01, h1_10, h01_0, h01_1, h10_0, h10_1,
    h01_01, h10_10, h01_10, h10_01, smul_zero, add_zero, zero_add]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- `phasedTiltedGt cs sn z0` is an involution (`G_ph^2 = 1`) whenever `cs^2 + sn^2 = 1`. -/
theorem phasedTiltedGt_sq (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (z0 : ℂ) :
    phasedTiltedGt cs sn z0 * phasedTiltedGt cs sn z0 = 1 := by
  let d : ℂ := (((‖z0‖ ^ 2 - 1) / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)
  let c : ℂ := ((2 / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)
  have hPsum : bipP0 + bipP1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bipP0, bipP1]
  have hCoeff : d * d + (c * star z0) * (c * z0) = 1 := by
    have hr2_pos : (0 : ℝ) < ‖z0‖ ^ 2 + 1 := by positivity
    have hr2_ne : ((‖z0‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
    have hz_mul : star z0 * z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h1 : (c * star z0) * (c * z0) = c * c * ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hz_mul]; ring
    rw [h1]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
  rw [phasedTiltedGt_block_eq]
  change (d • bipP0 + (-d) • bipP1 + (c * star z0) • (bipP0 * weightedSignedC4H cs sn * bipP1) +
      (c * z0) • (bipP1 * weightedSignedC4H cs sn * bipP0)) *
    (d • bipP0 + (-d) • bipP1 + (c * star z0) • (bipP0 * weightedSignedC4H cs sn * bipP1) +
      (c * z0) • (bipP1 * weightedSignedC4H cs sn * bipP0)) = 1
  rw [bip_block_mul_formula cs sn hcs]
  have h1 : d * d + c * star z0 * (c * z0) = 1 := hCoeff
  have h2 : (-d) * (-d) + c * z0 * (c * star z0) = 1 := by linear_combination hCoeff
  have h3 : d * (c * star z0) + c * star z0 * (-d) = 0 := by ring
  have h4 : (-d) * (c * z0) + c * z0 * d = 0 := by ring
  rw [h1, h2, h3, h4, one_smul, one_smul, zero_smul, zero_smul, add_zero, add_zero, hPsum]

/-- **Bipartite Weighted Signed-`C_4` Orthogonal-Pair Dichotomy
(`bipartite_c4_orth_pair_in_L_dichotomy`):**
For ANY `(cs, sn) ∈ S¹` (`cs ≠ 0, sn ≠ 0`) and `Hc := weightedSignedC4H cs sn`, if
`A, B ∈ InStrictB2L Hc` satisfy `Aᴴ * B = 0`, then ONE of four exhaustive alternatives holds:
1. `A = 0`;
2. `B = 0`;
3. BOTH `A` and `B` are purely diagonal (`∃ dA, A = diag dA` and `∃ dB, B = diag dB`);
4. `A` and `B` are an exact rank-2 phased-tilted orthogonal pair:
   there exist `cA, cB, z0, z1 : ℂ` with `cA ≠ 0`, `cB ≠ 0`, `z0 * z1 = 1` such that
   `A = cA • (Hc + diag(star z0, star z0, star z1, star z1))`,
   `B = cB • (Hc + diag(-z1, -z1, -z0, -z0))`, AND
   **`phasedTiltedGt cs sn z0 * A = A`** AND **`phasedTiltedGt cs sn z0 * B = -B`**!! -/
theorem bipartite_c4_orth_pair_in_L_dichotomy
    (cs sn : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs0 : cs ≠ 0) (hsn0 : sn ≠ 0)
    (A B : CMatrix (Fin 4) (Fin 4))
    (hAL : InStrictB2L (weightedSignedC4H cs sn) A)
    (hBL : InStrictB2L (weightedSignedC4H cs sn) B)
    (hOrth : Aᴴ * B = 0) :
    let Hc := weightedSignedC4H cs sn
    A = 0 ∨ B = 0 ∨
    ((∃ dA : Fin 4 → ℂ, A = Matrix.diagonal dA) ∧ (∃ dB : Fin 4 → ℂ, B = Matrix.diagonal dB)) ∨
    (∃ cA cB z0 z1 : ℂ, cA ≠ 0 ∧ cB ≠ 0 ∧ z0 * z1 = 1 ∧
      A = Matrix.diagonal (fun i => cA * if i = 0 ∨ i = 1 then star z0 else star z1) + cA • Hc ∧
      B = Matrix.diagonal (fun i => cB * if i = 0 ∨ i = 1 then -z1 else -z0) + cB • Hc ∧
      phasedTiltedGt cs sn z0 * A = A ∧
      phasedTiltedGt cs sn z0 * B = -B) := by
  intro Hc
  have hHc_h : Hcᴴ = Hc := (weightedSignedC4H_herm cs sn).eq
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq cs sn hcs
  have hcsC : (cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs0
  have hsnC : (sn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn0
  rcases hAL with ⟨dA, cA, hA⟩
  rcases hBL with ⟨dB, cB, hB⟩
  have hProd : Matrix.diagonal (fun i => star (dA i) * dB i) + (star cA * cB) • (1 : CMatrix (Fin 4) (Fin 4)) +
      cB • (Matrix.diagonal (fun i => star (dA i)) * Hc) +
      star cA • (Hc * Matrix.diagonal dB) = 0 := by
    have h1 : Aᴴ * B =
        Matrix.diagonal (fun i => star (dA i) * dB i) + (star cA * cB) • (1 : CMatrix (Fin 4) (Fin 4)) +
        cB • (Matrix.diagonal (fun i => star (dA i)) * Hc) +
        star cA • (Hc * Matrix.diagonal dB) := by
      rw [hA, hB, Matrix.conjTranspose_add, diag_conjTranspose_c, Matrix.conjTranspose_smul, hHc_h,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hHc_sq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← h1, hOrth]
  have hEdge : ∀ u v : Fin 4, u ≠ v → Hc u v ≠ 0 →
      cB * star (dA u) + star cA * dB v = 0 := by
    intro u v huv hHuv
    have h1 := congrFun (congrFun hProd u) v
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, Matrix.smul_apply,
      Matrix.one_apply_ne huv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply,
      smul_eq_mul, mul_zero, zero_add] at h1
    have h2 : (cB * star (dA u) + star cA * dB v) * Hc u v = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_right hHuv
  have hH02 : Hc 0 2 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hcsC
  have hH03 : Hc 0 3 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hsnC
  have hH12 : Hc 1 2 ≠ 0 := by simpa [Hc, weightedSignedC4H] using neg_ne_zero.mpr hsnC
  have hH20 : Hc 2 0 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hcsC
  have hH21 : Hc 2 1 ≠ 0 := by simpa [Hc, weightedSignedC4H] using neg_ne_zero.mpr hsnC
  have hH30 : Hc 3 0 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hsnC
  by_cases hcA : cA = 0
  · by_cases hcB : cB = 0
    · exact Or.inr (Or.inr (Or.inl ⟨⟨dA, by rw [hA, hcA, zero_smul, add_zero]⟩,
        ⟨dB, by rw [hB, hcB, zero_smul, add_zero]⟩⟩))
    · left
      have hdA0 : ∀ u : Fin 4, dA u = 0 := by
        intro u
        have hEq : cB * star (dA u) = 0 := by
          fin_cases u
          · simpa [hcA] using hEdge 0 2 (by decide) hH02
          · simpa [hcA] using hEdge 1 2 (by decide) hH12
          · simpa [hcA] using hEdge 2 0 (by decide) hH20
          · simpa [hcA] using hEdge 3 0 (by decide) hH30
        exact star_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left hcB)
      rw [hA, hcA, zero_smul, add_zero]; ext i j
      by_cases h : i = j
      · subst h; simp [hdA0 i]
      · simp [h]
  · by_cases hcB : cB = 0
    · right; left
      have hdB0 : ∀ v : Fin 4, dB v = 0 := by
        intro v
        have hEq : star cA * dB v = 0 := by
          fin_cases v
          · simpa [hcB] using hEdge 2 0 (by decide) hH20
          · simpa [hcB] using hEdge 2 1 (by decide) hH21
          · simpa [hcB] using hEdge 0 2 (by decide) hH02
          · simpa [hcB] using hEdge 0 3 (by decide) hH03
        exact (mul_eq_zero.mp hEq).resolve_left (star_ne_zero.mpr hcA)
      rw [hB, hcB, zero_smul, add_zero]; ext i j
      by_cases h : i = j
      · subst h; simp [hdB0 i]
      · simp [h]
    · right; right; right
      let a : Fin 4 → ℂ := fun u => dA u / cA
      let b : Fin 4 → ℂ := fun v => dB v / cB
      have hEdge' : ∀ u v : Fin 4, u ≠ v → Hc u v ≠ 0 → star (a u) + b v = 0 := by
        intro u v huv hHuv
        have h1 := hEdge u v huv hHuv
        have h2 : star (dA u) / star cA + dB v / cB = 0 := by
          have hscA : star cA ≠ 0 := star_ne_zero.mpr hcA
          field_simp [hscA, hcB]; linear_combination h1
        simpa [a, b, map_div₀] using h2
      have ha01 : a 0 = a 1 := by
        have h1 := hEdge' 0 2 (by decide) hH02
        have h2 := hEdge' 1 2 (by decide) hH12
        have h3 : star (a 0) = star (a 1) := by linear_combination h1 - h2
        exact star_injective h3
      have ha23 : a 2 = a 3 := by
        have h1 := hEdge' 2 0 (by decide) hH20
        have h2 := hEdge' 3 0 (by decide) hH30
        have h3 : star (a 2) = star (a 3) := by linear_combination h1 - h2
        exact star_injective h3
      let z0 : ℂ := star (a 0)
      let z1 : ℂ := star (a 2)
      have hb0 : b 0 = -z1 := by have h := hEdge' 2 0 (by decide) hH20; linear_combination h
      have hb1 : b 1 = -z1 := by have h := hEdge' 2 1 (by decide) hH21; linear_combination h
      have hb2 : b 2 = -z0 := by have h := hEdge' 0 2 (by decide) hH02; linear_combination h
      have hb3 : b 3 = -z0 := by have h := hEdge' 0 3 (by decide) hH03; linear_combination h
      have hz01 : z0 * z1 = 1 := by
        have h00 := congrFun (congrFun hProd 0) 0
        have hHc00 : Hc 0 0 = 0 := weightedSignedC4H_diag_zero cs sn 0
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          Matrix.one_apply_eq, Matrix.diagonal_mul, Matrix.mul_diagonal, hHc00, Matrix.zero_apply,
          smul_eq_mul, mul_one, mul_zero, add_zero] at h00
        have hdiv : star (a 0) * b 0 + 1 = 0 := by
          have hscA : star cA ≠ 0 := star_ne_zero.mpr hcA
          have h1 : (star (dA 0) / star cA) * (dB 0 / cB) + 1 = 0 := by
            field_simp [hscA, hcB]; linear_combination h00
          simpa [a, b, map_div₀] using h1
        rw [hb0] at hdiv
        linear_combination -hdiv
      have hA_eq : A = Matrix.diagonal (fun i => cA * if i = 0 ∨ i = 1 then star z0 else star z1) + cA • Hc := by
        rw [hA]; congr 1; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq]
          have hd : dA i = cA * a i := by simp [a, mul_div_cancel₀ _ hcA]
          rw [hd]; fin_cases i <;> simp [z0, z1, ha01, ha23]
        · simp [h]
      have hB_eq : B = Matrix.diagonal (fun i => cB * if i = 0 ∨ i = 1 then -z1 else -z0) + cB • Hc := by
        rw [hB]; congr 1; ext i j
        by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq]
          have hd : dB i = cB * b i := by simp [b, mul_div_cancel₀ _ hcB]
          rw [hd]; fin_cases i <;> simp [hb0, hb1, hb2, hb3]
        · simp [h]
      have hr2_pos : (0 : ℝ) < ‖z0‖ ^ 2 + 1 := by positivity
      have hr2_ne : ((‖z0‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr2_pos)
      have hz_mul : star z0 * z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hz_star01 : star z0 * star z1 = 1 := by
        have h := congrArg star hz01
        rw [star_mul', star_one] at h
        exact h
      let d : ℂ := (((‖z0‖ ^ 2 - 1) / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)
      let c : ℂ := ((2 / (‖z0‖ ^ 2 + 1) : ℝ) : ℂ)
      have hHc_split : Hc = bipP0 * Hc * bipP1 + bipP1 * Hc * bipP0 := bip_Hc_split cs sn
      have hBlockMul : ∀ (x0 x1 : ℂ),
          phasedTiltedGt cs sn z0 * (x0 • bipP0 + x1 • bipP1 + (1 : ℂ) • (bipP0 * Hc * bipP1) + (1 : ℂ) • (bipP1 * Hc * bipP0)) =
            (d * x0 + c * star z0) • bipP0 + (-d * x1 + c * z0) • bipP1 +
            (d + c * star z0 * x1) • (bipP0 * Hc * bipP1) + (-d + c * z0 * x0) • (bipP1 * Hc * bipP0) := by
        intro x0 x1
        rw [phasedTiltedGt_block_eq]
        change (d • bipP0 + (-d) • bipP1 + (c * star z0) • (bipP0 * Hc * bipP1) + (c * z0) • (bipP1 * Hc * bipP0)) *
          (x0 • bipP0 + x1 • bipP1 + (1 : ℂ) • (bipP0 * Hc * bipP1) + (1 : ℂ) • (bipP1 * Hc * bipP0)) = _
        rw [bip_block_mul_formula cs sn hcs]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hA_blk : A = cA • (star z0 • bipP0 + star z1 • bipP1 + (1 : ℂ) • (bipP0 * Hc * bipP1) + (1 : ℂ) • (bipP1 * Hc * bipP0)) := by
        rw [hA_eq]
        have hD : Matrix.diagonal (fun i : Fin 4 => cA * if i = 0 ∨ i = 1 then star z0 else star z1) =
            cA • Matrix.diagonal (fun i : Fin 4 => if i = 0 ∨ i = 1 then star z0 else star z1) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hD, bip_diag_split]
        conv_lhs => rw [hHc_split]
        simp only [one_smul, smul_add, add_assoc]
      have hB_blk : B = cB • ((-z1) • bipP0 + (-z0) • bipP1 + (1 : ℂ) • (bipP0 * Hc * bipP1) + (1 : ℂ) • (bipP1 * Hc * bipP0)) := by
        rw [hB_eq]
        have hD : Matrix.diagonal (fun i : Fin 4 => cB * if i = 0 ∨ i = 1 then -z1 else -z0) =
            cB • Matrix.diagonal (fun i : Fin 4 => if i = 0 ∨ i = 1 then -z1 else -z0) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hD, bip_diag_split]
        conv_lhs => rw [hHc_split]
        simp only [one_smul, smul_add, add_assoc]
      have hEigA : phasedTiltedGt cs sn z0 * A = A := by
        rw [hA_blk, Matrix.mul_smul, hBlockMul (star z0) (star z1)]
        congr 1
        have h1 : d * star z0 + c * star z0 = star z0 := by
          dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h2 : -d * star z1 + c * z0 = star z1 := by
          have hz_eq : z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) * star z1 := by
            calc z0 = z0 * (star z0 * star z1) := by rw [hz_star01, mul_one]
              _ = (star z0 * z0) * star z1 := by ring
              _ = ((‖z0‖ ^ 2 : ℝ) : ℂ) * star z1 := by rw [hz_mul]
          rw [hz_eq]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h3 : d + c * star z0 * star z1 = 1 := by
          rw [mul_assoc, hz_star01, mul_one]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h4 : -d + c * z0 * star z0 = 1 := by
          have hz_m' : z0 * star z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm]; exact hz_mul
          rw [mul_assoc, hz_m']; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        rw [h1, h2, h3, h4]
      have hEigB : phasedTiltedGt cs sn z0 * B = -B := by
        rw [hB_blk, Matrix.mul_smul, hBlockMul (-z1) (-z0)]
        rw [← smul_neg]; congr 1
        have h1 : d * (-z1) + c * star z0 = z1 := by
          have hz_eq : star z0 = ((‖z0‖ ^ 2 : ℝ) : ℂ) * z1 := by
            calc star z0 = star z0 * (z0 * z1) := by rw [hz01, mul_one]
              _ = (star z0 * z0) * z1 := by ring
              _ = ((‖z0‖ ^ 2 : ℝ) : ℂ) * z1 := by rw [hz_mul]
          rw [hz_eq]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h2 : -d * (-z0) + c * z0 = z0 := by
          dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h3 : d + c * star z0 * (-z0) = -1 := by
          have hmul : star z0 * (-z0) = -((‖z0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_neg, hz_mul]
          rw [mul_assoc, hmul]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        have h4 : -d + c * z0 * (-z1) = -1 := by
          have hmul : z0 * (-z1) = -1 := by rw [mul_neg, hz01]
          rw [mul_assoc, hmul]; dsimp only [d, c]; push_cast; field_simp [hr2_ne]; ring
        rw [h1, h2, h3, h4]
        ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
      exact ⟨cA, cB, z0, z1, hcA, hcB, hz01, hA_eq, hB_eq, hEigA, hEigB⟩

/-- **12-Line Support Kill for Tilted Signed-`C_4` Eigenvectors
(`bipartite_c4_eigenvector_ketbra_not_in_L`):**
On `Hc = weightedSignedC4H cs sn` (`cs^2 + sn^2 = 1`, `cs ≠ 0, sn ≠ 0`) with ANY tilted involution
`Gt = tiltedGt cs sn ct st` (`ct^2 + st^2 = 1`, `st ≠ 0`):
NO nonzero eigenvector `v : Fin 4 → ℂ` of `Gt` (`Gt.mulVec v = (σ : ℂ) • v`, `σ = ±1`) satisfies
`InStrictB2L Hc (ketBra v v)`! -/
theorem bipartite_c4_eigenvector_ketbra_not_in_L
    (cs sn ct st : ℝ) (_hcs : cs ^ 2 + sn ^ 2 = 1) (hcs0 : cs ≠ 0) (hsn0 : sn ≠ 0)
    (_hct : ct ^ 2 + st ^ 2 = 1) (hst0 : st ≠ 0)
    (v : Fin 4 → ℂ) (hv_ne : v ≠ 0)
    (σ : ℝ) (_hσ : σ = 1 ∨ σ = -1)
    (hEig : (tiltedGt cs sn ct st).mulVec v = (σ : ℂ) • v)
    (hL : InStrictB2L (weightedSignedC4H cs sn) (ketBra v v)) :
    False := by
  have hcsC : (cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs0
  have hsnC : (sn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn0
  have hstC : (st : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst0
  rcases hL with ⟨d, c, hEq⟩
  have h01 : v 0 * star (v 1) = 0 := by
    have h := congrFun (congrFun hEq 0) 1
    simpa [ketBra, Matrix.vecMulVec_apply, weightedSignedC4H] using h
  have h23 : v 2 * star (v 3) = 0 := by
    have h := congrFun (congrFun hEq 2) 3
    simpa [ketBra, Matrix.vecMulVec_apply, weightedSignedC4H] using h
  have hE0 : (ct : ℂ) * v 0 + (st : ℂ) * (cs : ℂ) * v 2 + (st : ℂ) * (sn : ℂ) * v 3 = (σ : ℂ) * v 0 := by
    have h := congrFun hEig 0
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h
    linear_combination h
  have hE1 : (ct : ℂ) * v 1 - (st : ℂ) * (sn : ℂ) * v 2 + (st : ℂ) * (cs : ℂ) * v 3 = (σ : ℂ) * v 1 := by
    have h := congrFun hEig 1
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h
    linear_combination h
  have hE2 : (st : ℂ) * (cs : ℂ) * v 0 - (st : ℂ) * (sn : ℂ) * v 1 - (ct : ℂ) * v 2 = (σ : ℂ) * v 2 := by
    have h := congrFun hEig 2
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h
    linear_combination h
  have hE3 : (st : ℂ) * (sn : ℂ) * v 0 + (st : ℂ) * (cs : ℂ) * v 1 - (ct : ℂ) * v 3 = (σ : ℂ) * v 3 := by
    have h := congrFun hEig 3
    simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] at h
    linear_combination h
  have hAllZero : v 0 = 0 → v 1 = 0 → v 2 = 0 → v 3 = 0 → False := fun h0 h1 h2 h3 =>
    hv_ne (funext fun i => by fin_cases i <;> assumption)
  have hstcs : (st : ℂ) * (cs : ℂ) ≠ 0 := mul_ne_zero hstC hcsC
  have hstsn : (st : ℂ) * (sn : ℂ) ≠ 0 := mul_ne_zero hstC hsnC
  rcases mul_eq_zero.mp h01 with hv0 | hv1s <;> rcases mul_eq_zero.mp h23 with hv2 | hv3s
  · have hv1 : v 1 = 0 := by
      rw [hv0, hv2] at hE2
      exact (mul_eq_zero.mp (by linear_combination -hE2 : ((st : ℂ) * (sn : ℂ)) * v 1 = 0)).resolve_left hstsn
    have hv3 : v 3 = 0 := by
      rw [hv0, hv2] at hE0
      exact (mul_eq_zero.mp (by linear_combination hE0 : ((st : ℂ) * (sn : ℂ)) * v 3 = 0)).resolve_left hstsn
    exact hAllZero hv0 hv1 hv2 hv3
  · have hv3 : v 3 = 0 := star_eq_zero.mp hv3s
    have hv1 : v 1 = 0 := by
      rw [hv0, hv3] at hE3
      exact (mul_eq_zero.mp (by linear_combination hE3 : ((st : ℂ) * (cs : ℂ)) * v 1 = 0)).resolve_left hstcs
    have hv2 : v 2 = 0 := by
      rw [hv0, hv3] at hE0
      exact (mul_eq_zero.mp (by linear_combination hE0 : ((st : ℂ) * (cs : ℂ)) * v 2 = 0)).resolve_left hstcs
    exact hAllZero hv0 hv1 hv2 hv3
  · have hv1 : v 1 = 0 := star_eq_zero.mp hv1s
    have hv0 : v 0 = 0 := by
      rw [hv1, hv2] at hE2
      exact (mul_eq_zero.mp (by linear_combination hE2 : ((st : ℂ) * (cs : ℂ)) * v 0 = 0)).resolve_left hstcs
    have hv3 : v 3 = 0 := by
      rw [hv1, hv2] at hE1
      exact (mul_eq_zero.mp (by linear_combination hE1 : ((st : ℂ) * (cs : ℂ)) * v 3 = 0)).resolve_left hstcs
    exact hAllZero hv0 hv1 hv2 hv3
  · have hv1 : v 1 = 0 := star_eq_zero.mp hv1s
    have hv3 : v 3 = 0 := star_eq_zero.mp hv3s
    have hv0 : v 0 = 0 := by
      rw [hv1, hv3] at hE3
      exact (mul_eq_zero.mp (by linear_combination hE3 : ((st : ℂ) * (sn : ℂ)) * v 0 = 0)).resolve_left hstsn
    have hv2 : v 2 = 0 := by
      rw [hv1, hv3] at hE1
      exact (mul_eq_zero.mp (by linear_combination -hE1 : ((st : ℂ) * (sn : ℂ)) * v 2 = 0)).resolve_left hstsn
    exact hAllZero hv0 hv1 hv2 hv3

set_option maxHeartbeats 600000 in
/-- **Arbitrary-`W` Diagonal-`V0` `(β)` Kill on Bipartite Weighted Signed-`C_4`
(`bipartite_c4_beta_diag_V0_nonantipodal_false`):**
Exact bipartite analogue of `nonbipartite_shifted_beta_diag_V0_false`:
on `Hc = weightedSignedC4H cs sn` (`cs^2 + sn^2 = 1`, `cs ≠ 0, sn ≠ 0`) with ANY tilted involution
`Gt = tiltedGt cs sn ct st` (`ct^2 + st^2 = 1`, `st ≠ 0`), NO active `(β)` gate `g`
(`F : ActiveSliceFormGen Gt g`, `‖vecIP F.u0p F.u0m‖ < 1`, `‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`)
satisfying `hRow01_L`, `hRow11_L`, and `hPop` can have `F.V0 * Gt * F.V0ᴴ = Matrix.diagonal s`
whenever EITHER `s` is not `±Zbip` (`¬ (s 0 = s 1 ∧ s 2 = s 3 ∧ s 0 = -s 2)`) OR `g` is
non-antipodal (`F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0`)! -/
theorem bipartite_c4_beta_diag_V0_nonantipodal_false
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs0 : cs ≠ 0) (hsn0 : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst0 : st ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4))
    (F : ActiveSliceFormGen (tiltedGt cs sn ct st) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (s : Fin 4 → ℂ) (hV0_diag : F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = Matrix.diagonal s)
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hGuard : ¬ (s 0 = s 1 ∧ s 2 = s 3 ∧ s 0 = -s 2) ∨
      F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0) :
    False := by
  let Hc := weightedSignedC4H cs sn
  let Gt := tiltedGt cs sn ct st
  let Pp := invSectorP Gt 0; let Pm := invSectorP Gt 1
  have hGt_herm : Gt.IsHermitian := tiltedGt_herm cs sn ct st
  have hGt_sq : Gt * Gt = 1 := tiltedGt_sq cs sn ct st hcs hct
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm Gt hGt_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm Gt hGt_herm 1).eq
  have hcsC : (cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcs0
  have hsnC : (sn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsn0
  obtain ⟨hup0, hup1, _, _⟩ := activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hAct hBeta
  have hs_pm : ∀ i : Fin 4, s i = 1 ∨ s i = -1 := by
    have hsq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
      rw [← hV0_diag]
      calc (F.V0 * Gt * F.V0ᴴ) * (F.V0 * Gt * F.V0ᴴ)
          = F.V0 * Gt * (F.V0ᴴ * F.V0) * Gt * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (Gt * Gt) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hGt_sq, Matrix.mul_one, F.hV0_r]
    intro i
    have hi := congrFun (congrFun hsq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
    exact sq_eq_one_iff.mp (by rw [sq]; exact hi)
  have hTrGt : Matrix.trace Gt = 0 := by
    simp [Gt, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_four]
  have hTrS : s 0 + s 1 + s 2 + s 3 = 0 := by
    have h1 : Matrix.trace (Matrix.diagonal s) = Matrix.trace Gt := by
      rw [← hV0_diag, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    rw [hTrGt] at h1
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, add_assoc] using h1
  let Dp : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => if s i = 1 then (1 : ℂ) else 0)
  let Dm : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1)
  have hDp_eq : F.V0 * Pp * F.V0ᴴ = Dp := by
    have h1 : F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 + Matrix.diagonal s) := by
      rw [← hV0_diag]
      calc F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gt)) * F.V0ᴴ
          = ((1 / 2 : ℝ) : ℂ) • (F.V0 * (1 + Gt) * F.V0ᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + F.V0 * Gt * F.V0ᴴ) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, F.hV0_r]
    rw [h1]; ext i j
    by_cases h : i = j
    · subst h; rcases hs_pm i with hs | hs <;> simp [Dp, hs] <;> norm_num
    · simp [Dp, h]
  have hDm_eq : F.V0 * Pm * F.V0ᴴ = Dm := by
    have h1 : F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.diagonal s) := by
      rw [← hV0_diag]
      calc F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gt)) * F.V0ᴴ
          = ((1 / 2 : ℝ) : ℂ) • (F.V0 * (1 - Gt) * F.V0ᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - F.V0 * Gt * F.V0ᴴ) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.hV0_r]
    rw [h1]; ext i j
    by_cases h : i = j
    · subst h; rcases hs_pm i with hs | hs <;> (simp [Dm, hs]; try norm_num)
    · simp [Dm, h]
  have hDp_h : Dpᴴ = Dp := by
    rw [diag_conjTranspose_c]; ext i j; by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [Dp, hs]
    · simp [Dp, h]
  have hDm_h : Dmᴴ = Dm := by
    rw [diag_conjTranspose_c]; ext i j; by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [Dm, hs]
    · simp [Dm, h]
  have hDpV0 : Dp * F.V0 = F.V0 * Pp := by
    rw [← hDp_eq, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
  have hDmV0 : Dm * F.V0 = F.V0 * Pm := by
    rw [← hDm_eq, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
  have hDiagMulDiag : ∀ (d1 d2 : Fin 4 → ℂ) (X : CMatrix (Fin 4) (Fin 4)) (i j : Fin 4),
      (Matrix.diagonal d1 * X * Matrix.diagonal d2) i j = d1 i * X i j * d2 j :=
    fun d1 d2 X i j => by simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  let K : CMatrix (Fin 4) (Fin 4) := F.V0 * F.Wᴴ * F.V0ᴴ
  have hT : ∀ (P1 P2 D1 D2 : CMatrix (Fin 4) (Fin 4)), D1 * F.V0 = F.V0 * P1 → D2 * F.V0 = F.V0 * P2 →
      D1ᴴ = D1 → D2ᴴ = D2 → P1ᴴ = P1 → P2ᴴ = P2 →
      (F.V0 * P1) * (F.Wᴴ * (P2 * F.V0ᴴ)) = D1 * K * D2 := by
    intro P1 P2 D1 D2 h1 h2 hD1 hD2 hP1 hP2
    have h2' : P2 * F.V0ᴴ = F.V0ᴴ * D2 := by
      have := congrArg Matrix.conjTranspose h2
      simpa [Matrix.conjTranspose_mul, hD2, hP2] using this.symm
    rw [← h1, h2']; simp only [K, Matrix.mul_assoc]
  have hB01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (Dp * K * Dp) + (-(F.u0m 0 * F.u0m 1)) • (Dm * K * Dm) +
      (-(F.u0p 0 * F.u0m 1)) • (Dp * K * Dm) + (-(F.u0m 0 * F.u0p 1)) • (Dm * K * Dp) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 0
    rw [h00, h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hT Pp Pp Dp Dp hDpV0 hDpV0 hDp_h hDp_h hPp_h hPp_h,
        hT Pm Pm Dm Dm hDmV0 hDmV0 hDm_h hDm_h hPm_h hPm_h,
        hT Pp Pm Dp Dm hDpV0 hDmV0 hDp_h hDm_h hPp_h hPm_h,
        hT Pm Pp Dm Dp hDmV0 hDpV0 hDm_h hDp_h hPm_h hPp_h]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hB11 : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
      (F.u0p 0 * F.u0p 1) • (Dp * K * Dp) + (F.u0m 0 * F.u0m 1) • (Dm * K * Dm) +
      (F.u0p 1 * F.u0m 0) • (Dp * K * Dm) + (F.u0m 1 * F.u0p 0) • (Dm * K * Dp) := by
    have h10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
    have h11 : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 1
    rw [h10, h11]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hT Pp Pp Dp Dp hDpV0 hDpV0 hDp_h hDp_h hPp_h hPp_h,
        hT Pm Pm Dm Dm hDmV0 hDmV0 hDm_h hDm_h hPm_h hPm_h,
        hT Pp Pm Dp Dm hDpV0 hDmV0 hDp_h hDm_h hPp_h hPm_h,
        hT Pm Pp Dm Dp hDmV0 hDpV0 hDm_h hDp_h hPm_h hPp_h]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let δ : ℂ := F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1
  have hδ_ne : δ ≠ 0 := lagrange_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m hAct
  have hDiff_L : InStrictB2L Hc (Dp * K * Dm - Dm * K * Dp) := by
    have hAdd := inStrictB2L_add hRow01_L hRow11_L
    have hEq : gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
        δ • (Dp * K * Dm - Dm * K * Dp) := by
      rw [hB01, hB11]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]; ring
    rw [hEq] at hAdd
    have hSc := inStrictB2L_smul δ⁻¹ hAdd
    rwa [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul] at hSc
  -- Deduce `Dp * K * Dm = 0 ∧ Dm * K * Dp = 0` under `hGuard`!
  have hH02 : Hc 0 2 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hcsC
  have hH03 : Hc 0 3 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hsnC
  have hH12 : Hc 1 2 ≠ 0 := by simpa [Hc, weightedSignedC4H] using neg_ne_zero.mpr hsnC
  have hH13 : Hc 1 3 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hcsC
  have hH20 : Hc 2 0 ≠ 0 := by simpa [Hc, weightedSignedC4H] using hcsC
  have hOffK0 : Dp * K * Dm = 0 ∧ Dm * K * Dp = 0 := by
    rcases hDiff_L with ⟨dd, α, hEq⟩
    have hα0 : α = 0 := by
      have hSame : ∀ x y : Fin 4, x ≠ y → Hc x y ≠ 0 → (s x = 1 ↔ s y = 1) → α = 0 := by
        intro x y hxy hHxy hS
        have h1 := congrFun (congrFun hEq x) y
        simp only [Matrix.sub_apply, Dp, Dm, hDiagMulDiag, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul, hxy, ↓reduceIte, zero_add] at h1
        have hZero : (if s x = 1 then (1 : ℂ) else 0) * K x y * (if s y = 1 then 0 else 1) -
            (if s x = 1 then 0 else 1) * K x y * (if s y = 1 then 1 else 0) = 0 := by
          by_cases hsx : s x = 1
          · have hsy : s y = 1 := hS.mp hsx; simp [hsx, hsy]
          · have hsy : s y ≠ 1 := fun h => hsx (hS.mpr h); simp [hsx, hsy]
        rw [hZero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hHxy
      by_cases hZb : s 0 = s 1 ∧ s 2 = s 3 ∧ s 0 = -s 2
      · -- `s = ±Zbip`, so `hGuard` gives `u0p 0 * u0m 1 + u0p 1 * u0m 0 ≠ 0`!
        have hNonAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 ≠ 0 := hGuard.resolve_left (not_not.mpr hZb)
        rcases hRow01_L with ⟨d1, c1, hR01⟩
        have h02_diff := congrFun (congrFun hEq 0) 2
        have h20_diff := congrFun (congrFun hEq 2) 0
        have h02_r01 := congrFun (congrFun hR01 0) 2
        have h20_r01 := congrFun (congrFun hR01 2) 0
        rw [hB01] at h02_r01 h20_r01
        rcases hs_pm 0 with hs0 | hs0
        · have hs2 : s 2 = -1 := by have h02 := hZb.2.2; rw [hs0] at h02; linear_combination h02
          have hs2_ne : s 2 ≠ 1 := by rw [hs2]; norm_num
          simp only [Matrix.sub_apply, Dp, Dm, hDiagMulDiag, hs0, hs2_ne, ↓reduceIte,
            Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.isValue, Fin.reduceEq, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
            zero_add] at h02_diff h20_diff h02_r01 h20_r01
          have hK02 : K 0 2 = α * Hc 0 2 := h02_diff
          have hK20 : K 2 0 = -(α * Hc 2 0) := by linear_combination -h20_diff
          have hHc20_eq : Hc 2 0 = Hc 0 2 := by simp [Hc, weightedSignedC4H]
          rw [hK02] at h02_r01; rw [hK20, hHc20_eq] at h20_r01
          have hEq1 : (-(F.u0p 0 * F.u0m 1) * α - c1) * Hc 0 2 = 0 := by
            simp only [Hc] at h02_r01 ⊢; linear_combination h02_r01
          have hEq2 : ((F.u0m 0 * F.u0p 1) * α - c1) * Hc 0 2 = 0 := by
            have hHc20' : weightedSignedC4H cs sn 2 0 = weightedSignedC4H cs sn 0 2 := hHc20_eq
            simp only [Hc] at h20_r01 ⊢; rw [hHc20'] at h20_r01; linear_combination h20_r01
          have h1' : -(F.u0p 0 * F.u0m 1) * α = c1 := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_right hH02)
          have h2' : (F.u0m 0 * F.u0p 1) * α = c1 := sub_eq_zero.mp ((mul_eq_zero.mp hEq2).resolve_right hH02)
          have hProd0 : (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0) * α = 0 := by linear_combination h2' - h1'
          exact (mul_eq_zero.mp hProd0).resolve_left hNonAnti
        · have hs0_ne : s 0 ≠ 1 := by rw [hs0]; norm_num
          have hs2 : s 2 = 1 := by have h02 := hZb.2.2; rw [hs0] at h02; linear_combination h02
          simp only [Matrix.sub_apply, Dp, Dm, hDiagMulDiag, hs0_ne, hs2, ↓reduceIte,
            Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
            Fin.isValue, Fin.reduceEq, one_mul, mul_one, zero_mul, mul_zero, sub_zero, zero_sub,
            zero_add] at h02_diff h20_diff h02_r01 h20_r01
          have hK02 : K 0 2 = -(α * Hc 0 2) := by linear_combination -h02_diff
          have hK20 : K 2 0 = α * Hc 2 0 := h20_diff
          have hHc20_eq : Hc 2 0 = Hc 0 2 := by simp [Hc, weightedSignedC4H]
          rw [hK02] at h02_r01; rw [hK20, hHc20_eq] at h20_r01
          have hEq1 : ((F.u0m 0 * F.u0p 1) * α - c1) * Hc 0 2 = 0 := by
            simp only [Hc] at h02_r01 ⊢; linear_combination h02_r01
          have hEq2 : (-(F.u0p 0 * F.u0m 1) * α - c1) * Hc 0 2 = 0 := by
            have hHc20' : weightedSignedC4H cs sn 2 0 = weightedSignedC4H cs sn 0 2 := hHc20_eq
            simp only [Hc] at h20_r01 ⊢; rw [hHc20'] at h20_r01; linear_combination h20_r01
          have h1' : (F.u0m 0 * F.u0p 1) * α = c1 := sub_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_right hH02)
          have h2' : -(F.u0p 0 * F.u0m 1) * α = c1 := sub_eq_zero.mp ((mul_eq_zero.mp hEq2).resolve_right hH02)
          have hProd0 : (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0) * α = 0 := by linear_combination h1' - h2'
          exact (mul_eq_zero.mp hProd0).resolve_left hNonAnti
      · -- Not `±Zbip`: some edge `(0,2), (0,3), (1,2), (1,3)` has equal signs!
        by_cases h02 : s 0 = 1 ↔ s 2 = 1
        · exact hSame 0 2 (by decide) hH02 h02
        by_cases h03 : s 0 = 1 ↔ s 3 = 1
        · exact hSame 0 3 (by decide) hH03 h03
        by_cases h12 : s 1 = 1 ↔ s 2 = 1
        · exact hSame 1 2 (by decide) hH12 h12
        by_cases h13 : s 1 = 1 ↔ s 3 = 1
        · exact hSame 1 3 (by decide) hH13 h13
        exfalso; apply hZb
        rcases hs_pm 0 with h0 | h0 <;> rcases hs_pm 1 with h1 | h1 <;>
          rcases hs_pm 2 with h2 | h2 <;> rcases hs_pm 3 with h3 | h3 <;>
          simp only [h0, h1, h2, h3] at h02 h03 h12 h13 ⊢ <;>
          (first | (norm_num at h02; done) | (norm_num at h03; done) |
            (norm_num at h12; done) | (norm_num at h13; done) | norm_num)
    rw [hα0, zero_smul, add_zero] at hEq
    constructor <;> (ext i j; have h1 := congrFun (congrFun hEq i) j)
    · simp only [Matrix.sub_apply, Dp, Dm, hDiagMulDiag, Matrix.diagonal_apply, Matrix.zero_apply] at h1 ⊢
      by_cases hij : i = j
      · subst hij; by_cases hs : s i = 1 <;> simp [hs]
      · simp only [hij, ↓reduceIte] at h1
        by_cases hsi : s i = 1 <;> by_cases hsj : s j = 1 <;> simp [hsi, hsj] at h1 ⊢; exact h1
    · simp only [Matrix.sub_apply, Dp, Dm, hDiagMulDiag, Matrix.diagonal_apply, Matrix.zero_apply] at h1 ⊢
      by_cases hij : i = j
      · subst hij; by_cases hs : s i = 1 <;> simp [hs]
      · simp only [hij, ↓reduceIte] at h1
        by_cases hsi : s i = 1 <;> by_cases hsj : s j = 1 <;> simp [hsi, hsj] at h1 ⊢; exact h1
  -- Since `s 0 + s 1 + s 2 + s 3 = 0` and `s i = ±1`, there is `k` with `s k = 1` AND a cross-edge!
  have hB01_diag : ∀ i j : Fin 4, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0 := by
    rcases hRow01_L with ⟨dd, α, hEq⟩
    have hCross : ∃ u v : Fin 4, u ≠ v ∧ Hc u v ≠ 0 ∧ (s u = 1 ↔ s v ≠ 1) := by
      by_cases h02 : s 0 = 1 ↔ s 2 ≠ 1
      · exact ⟨0, 2, by decide, hH02, h02⟩
      by_cases h03 : s 0 = 1 ↔ s 3 ≠ 1
      · exact ⟨0, 3, by decide, hH03, h03⟩
      by_cases h12 : s 1 = 1 ↔ s 2 ≠ 1
      · exact ⟨1, 2, by decide, hH12, h12⟩
      by_cases h13 : s 1 = 1 ↔ s 3 ≠ 1
      · exact ⟨1, 3, by decide, hH13, h13⟩
      exfalso
      rcases hs_pm 0 with h0 | h0 <;> rcases hs_pm 1 with h1 | h1 <;>
        rcases hs_pm 2 with h2 | h2 <;> rcases hs_pm 3 with h3 | h3 <;>
        simp only [h0, h1, h2, h3] at h02 h03 h12 h13 hTrS <;>
        (first | (norm_num at h02; done) | (norm_num at h03; done) |
          (norm_num at h12; done) | (norm_num at h13; done) | norm_num at hTrS)
    obtain ⟨u, v, huv, hHuv, hCr⟩ := hCross
    have hBuv0 : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) u v = 0 := by
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag]
      by_cases hsu : s u = 1
      · have hsv : s v ≠ 1 := hCr.mp hsu; simp [hsu, hsv]
      · have hsv : s v = 1 := not_not.mp (mt hCr.mpr hsu); simp [hsu, hsv]
    have hEqUV := congrFun (congrFun hEq u) v
    rw [hBuv0] at hEqUV
    simp only [Matrix.add_apply, Matrix.diagonal_apply, huv, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, zero_add] at hEqUV
    have hα0 : α = 0 := (mul_eq_zero.mp hEqUV.symm).resolve_right hHuv
    intro i j hij
    have hEqIJ := congrFun (congrFun hEq i) j
    simp [hα0, hij] at hEqIJ; exact hEqIJ
  -- Pick `k : Fin 4` with `s k = 1`: then `K` is diagonal on row/col `k` and `POP(g, k) = ketBra v_k v_k ∈ L_{Hc}`!
  have hExistsPlus : ∃ k : Fin 4, s k = 1 := by
    rcases hs_pm 0 with h0 | h0; · exact ⟨0, h0⟩
    rcases hs_pm 1 with h1 | h1; · exact ⟨1, h1⟩
    rcases hs_pm 2 with h2 | h2; · exact ⟨2, h2⟩
    rcases hs_pm 3 with h3 | h3; · exact ⟨3, h3⟩
    rw [h0, h1, h2, h3] at hTrS; norm_num at hTrS
  obtain ⟨k, hsk⟩ := hExistsPlus
  have hK_row_zero : ∀ j : Fin 4, j ≠ k → K k j = 0 := by
    intro j hjk
    by_cases hsj : s j = 1
    · have h0 := hB01_diag k j hjk.symm
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
        hsk, hsj, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (mul_ne_zero hup0 hup1))
    · have h0 := congrFun (congrFun hOffK0.1 k) j
      simpa [Dp, Dm, hDiagMulDiag, hsk, hsj] using h0
  have hK_col_zero : ∀ j : Fin 4, j ≠ k → K j k = 0 := by
    intro j hjk
    by_cases hsj : s j = 1
    · have h0 := hB01_diag j k hjk
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
        hsk, hsj, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (mul_ne_zero hup0 hup1))
    · have h0 := congrFun (congrFun hOffK0.2 j) k
      simpa [Dp, Dm, hDiagMulDiag, hsk, hsj] using h0
  have hV0Pp : ∀ m : Fin 4, (F.V0 * Pp) k m = F.V0 k m := fun m => by
    have := congrFun (congrFun hDpV0 k) m; simpa [Dp, Matrix.diagonal_mul, hsk] using this.symm
  have hV0Pm : ∀ m : Fin 4, (F.V0 * Pm) k m = 0 := fun m => by
    have := congrFun (congrFun hDmV0 k) m; simpa [Dm, Matrix.diagonal_mul, hsk] using this.symm
  have hV0PpW : ∀ m : Fin 4, (F.V0 * Pp * F.W) k m = star (K k k) * F.V0 k m := by
    intro m
    have hKW : Kᴴ * F.V0 = F.V0 * F.W := by
      simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        F.hV0_l, Matrix.mul_one]
    have h1 : (F.V0 * Pp * F.W) k m = (Kᴴ * F.V0) k m := by
      have hEq : F.V0 * Pp * F.W = Dp * (F.V0 * F.W) := by rw [← hDpV0, Matrix.mul_assoc]
      rw [hEq, ← hKW, Matrix.diagonal_mul]; simp [hsk]
    rw [h1, Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [Matrix.conjTranspose_apply]
    · intro j _ hjk; simp [Matrix.conjTranspose_apply, hK_col_zero j hjk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hV0PmW : ∀ m : Fin 4, (F.V0 * Pm * F.W) k m = 0 := by
    intro m
    have hEq : F.V0 * Pm * F.W = Dm * (F.V0 * F.W) := by rw [← hDmV0, Matrix.mul_assoc]
    rw [hEq, Matrix.diagonal_mul]; simp [hsk]
  have hKkk_norm : star (K k k) * K k k = 1 := by
    have hKr : K * Kᴴ = 1 := by
      simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul,
        ← Matrix.mul_assoc F.Wᴴ F.W, F.hW_l, Matrix.one_mul, F.hV0_r]
    have h1 := congrFun (congrFun hKr k) k
    rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
    · simpa [Matrix.conjTranspose_apply, mul_comm] using h1
    · intro j _ hjk; simp [hK_row_zero j hjk]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hUp1 : F.u0p 0 * star (F.u0p 0) + F.u0p 1 * star (F.u0p 1) = 1 := by
    have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two] at h; linear_combination h
  let v : Fin 4 → ℂ := fun m => star (F.V0 k m)
  have hRank1 : InStrictB2L Hc (ketBra v v) := by
    have hPop_eq :
        (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                    ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
        (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                    ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
        ketBra v v := by
      have hg00 : ∀ m, gBlk g 0 0 k m = F.u0p 0 * F.V0 k m := fun m => by
        have h : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0Pp, hV0Pm, mul_zero,
          add_zero] at hm; exact hm
      have hg10 : ∀ m, gBlk g 1 0 k m = F.u0p 1 * F.V0 k m := fun m => by
        have h : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0Pp, hV0Pm, mul_zero,
          add_zero] at hm; exact hm
      have hg01 : ∀ m, gBlk g 0 1 k m = (-star (F.u0p 1)) * (star (K k k) * F.V0 k m) := fun m => by
        have h : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using F.hBlk1 0
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0PpW, hV0PmW, mul_zero,
          add_zero] at hm; exact hm
      have hg11 : ∀ m, gBlk g 1 1 k m = star (F.u0p 0) * (star (K k k) * F.V0 k m) := fun m => by
        have h : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using F.hBlk1 1
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0PpW, hV0PmW, mul_zero,
          add_zero] at hm; exact hm
      ext i j
      simp only [ketBra, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, hg00, hg10, hg01, hg11, star_mul', star_neg, star_star, v]
      have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      linear_combination
        (star (F.V0 k i) * F.V0 k j * (p0 : ℂ)) * hUp1 +
        (star (F.V0 k i) * F.V0 k j * (p1 : ℂ) * (star (K k k) * K k k)) * hUp1 +
        (star (F.V0 k i) * F.V0 k j * (p1 : ℂ)) * hKkk_norm +
        (star (F.V0 k i) * F.V0 k j) * hpC
    rw [← hPop_eq]; exact hPop k
  -- `v` is a unit `+1`-eigenvector of `Gt` (`F.V0 * Gt = diag(s) * F.V0`, take row `k` conjugate):
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun F.hV0_r k) k
    have hZero : (F.V0 * F.V0ᴴ) k k = 0 := by
      rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro m _
      have hm : star (F.V0 k m) = 0 := congrFun h0 m
      simp [Matrix.conjTranspose_apply, hm]
    rw [hZero] at h1; norm_num at h1
  have hv_eig : Gt.mulVec v = (1 : ℂ) • v := by
    have hGtV0 : F.V0 * Gt = Matrix.diagonal s * F.V0 := by
      calc F.V0 * Gt = F.V0 * Gt * (F.V0ᴴ * F.V0) := by rw [F.hV0_l, Matrix.mul_one]
        _ = (F.V0 * Gt * F.V0ᴴ) * F.V0 := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal s * F.V0 := by rw [hV0_diag]
    ext i
    have h1 := congrArg star (congrFun (congrFun hGtV0 k) i)
    rw [Matrix.diagonal_mul, hsk, one_mul, Matrix.mul_apply, star_sum] at h1
    simp only [star_mul'] at h1
    have h2 : (Gt.mulVec v) i = ∑ x : Fin 4, star (F.V0 k x) * star (Gt x i) := by
      simp only [Matrix.mulVec, dotProduct, v]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hHix : star (Gt x i) = Gt i x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hGt_herm.eq i) x
      rw [hHix, mul_comm]
    rw [h2, h1]; simp [v]
  exact bipartite_c4_eigenvector_ketbra_not_in_L cs sn ct st hcs hcs0 hsn0 hct hst0 v hv_ne 1
    (Or.inl rfl) hv_eig hRank1

/-! ### Section 4: Upgraded `v5` / `v6` Zero-Wrapper Masters -/

/-- Weakened existential bootstrap condition for shifted non-bipartite `G0`:
holds automatically if an active gate `g` EITHER has `F.Wᴴ * G0 * F.W = ±G0` directly OR has BOTH
row-0 and row-1 off-diagonal Grams non-diagonal (in which case `gᴴ ∈ ctx.G` supplies `±G0`!). -/
def HasSymWOrAdjNonDiag {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  (∃ F : ActiveSliceFormGen G0 g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) ∨
  ((∃ i j : M, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
   (∃ i j : M, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0))

set_option maxHeartbeats 1400000 in
/-- **Complete Micro-Boundary-Swept Shifted Non-Bipartite Master Separability `v5`
(`ctx_nonbipartite_shifted_involution_literal_sep_v5`):**
Upgrades `ctx_nonbipartite_shifted_involution_literal_sep_v4` on TWO independent micro-boundaries:
1. **Shrunk `hSixWordA` / `hSixWordB` (Priority 3(a)):**
   AUTOMATICALLY discharges EVERY passive gate `g` that is:
   - `gᴴ`-active (`¬ IsPassiveColSlice gᴴ 0`) via `isSectorMonomialABPerm_of_adj_siteA`/`B`, OR
   - `IsProductLocalA g` via `productLocalA_hasActiveSixWordClosure`, OR
   - `PreservesZOnA g` via `preservesZOnA_hasActiveSixWordClosure`, OR
   - constant col-0 norm `(gBlk g 0 0)ᴴ * gBlk g 0 0 = c0 • 1` with `c0 ≠ 1/2` via
     `passive_const_norm_ne_half_hasActiveSixWordClosure_nonbipartite` (ZERO `Wp`, ZERO `L_H`!)!
   Thus `hSixWordA`/`B` is ONLY ever invoked on the razor-thin passive corner
   `IsPassiveColSlice g 0 ∧ IsPassiveColSlice gᴴ 0 ∧ ¬ PreservesZOnA g ∧ ¬ IsProductLocalA g ∧
    ¬ (∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = c0 • 1)`!
2. **Shrunk `hExistsSymW` via `gᴴ` Bootstrap (Priority 1):**
   Upgraded to `HasSymWOrAdjNonDiag G0`: AUTOMATICALLY discharges `hExistsSymW` via `gᴴ ∈ ctx.G`
   (`nonbipartite_shifted_adj_nondiag_supplies_symW`) whenever ANY active gate on either site has
   both off-diagonal row Grams non-diagonal! -/
theorem ctx_nonbipartite_shifted_involution_literal_sep_v5
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    -- Shrunk passive closure guards: ONLY invoked when BOTH `g` and `gᴴ` are passive, NOT product,
    -- NOT `PreservesZOnA`, and NOT constant col-0 norm `c0 ≠ 1/2`!
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure h h0)
    -- Shrunk existential bootstrap trigger: `Wᴴ G0 W = ±G0` OR both row off-diag Grams non-diagonal!
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) h))
    -- Measure-zero antipodal-only guards (VACUOUS whenever `q0 ≠ q1` resp. `p0 ≠ p1`!):
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 →
        ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 →
        (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 →
        ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 →
        (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        False) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let P := invSectorP G0
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
  · exact oneSitePassiveSepClosureA_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassA hAllPassA)
  · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
    · exact oneSitePassiveSepClosureB_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassB hAllPassB)
    · push_neg at hAllPassA hAllPassB
      obtain ⟨g0, hg0_mem, hg0_act⟩ := hAllPassA
      obtain ⟨h0, hh0_mem, hh0_act⟩ := hAllPassB
      obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
        r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
      -- Convert `HasSymWOrAdjNonDiag` into a concrete `Wᴴ G0 W = ±G0` witness (via `gᴴ` if needed)!
      have hSymTrigger :
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
            ∃ F : ActiveSliceFormGen G0 g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) ∨
          (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
            ∃ F : ActiveSliceFormGen G0 h, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) := by
        rcases hExistsSymW ⟨g0, hg0_mem, hg0_act⟩ ⟨h0, hh0_mem, hh0_act⟩ with
          ⟨g, hg, hg_act, hSym | ⟨hU01, hU11⟩⟩ | ⟨h, hh, hh_act, hSym | ⟨hU01, hU11⟩⟩
        · exact Or.inl ⟨g, hg, hg_act, hSym⟩
        · have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
          have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
          have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
            rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
            exact ctx.hG_adj _ hg
          have hG0A : ∀ r s : Qubit, InStrictB2L H ((gBlk gᴴ r 0)ᴴ * gBlk gᴴ s 0) := fun r s =>
            (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 gᴴ hgH_mem s r).1
          have hG1A : ∀ r s : Qubit, InStrictB2L H ((gBlk gᴴ r 1)ᴴ * gBlk gᴴ s 1) := fun r s =>
            (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 gᴴ hgH_mem s r).2
          obtain ⟨hActAdj, F', σ, hσ, hW'⟩ :=
            nonbipartite_shifted_adj_nondiag_supplies_symW H hH hDiag hConn a b c hab hbc hca
              d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr hG0A hG1A hU01 hU11
          exact Or.inl ⟨gᴴ, hgH_mem, hActAdj, F', σ, hσ, hW'⟩
        · exact Or.inr ⟨h, hh, hh_act, hSym⟩
        · have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
          have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
          have hhH_mem : localLiftB hᴴ ∈ ctx.G := by
            rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
            exact ctx.hG_adj _ hh
          let A0B := Matrix.diagonal fun a => (w (a, 0) : ℂ)
          let A1B := Matrix.diagonal fun a => (w (a, 1) : ℂ)
          have hG0B : ∀ r s : Qubit, InStrictB2L H ((gBlk hᴴ r 0)ᴴ * gBlk hᴴ s 0) := fun r s =>
            (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B hᴴ hhH_mem s r).1
          have hG1B : ∀ r s : Qubit, InStrictB2L H ((gBlk hᴴ r 1)ᴴ * gBlk hᴴ s 1) := fun r s =>
            (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B hᴴ hhH_mem s r).2
          obtain ⟨hActAdj, F', σ, hσ, hW'⟩ :=
            nonbipartite_shifted_adj_nondiag_supplies_symW H hH hDiag hConn a b c hab hbc hca
              d0 γ0 hγ0 hG0_herm hG0_sq h hhl hhr hG0B hG1B hU01 hU11
          exact Or.inr ⟨hᴴ, hhH_mem, hActAdj, F', σ, hσ, hW'⟩
      -- Reuse `v4`'s exact site-A / site-B active bootstrap helpers:
      have hExtractA_from_B :
          (∃ hb, localLiftB hb ∈ ctx.G ∧ ¬ IsPassiveColSlice hb 0 ∧
            ∃ Fb : ActiveSliceFormGen G0 hb, ∃ σb : ℝ, (σb = 1 ∨ σb = -1) ∧
              Fb.Wᴴ * G0 * Fb.W = (σb : ℂ) • G0) →
          ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
            ∃ F : ActiveSliceFormGen G0 g,
              (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
              F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
              F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
              F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
        rintro ⟨hb, hhb, hhb_act, Fb, σb, hσb, hFbW⟩ g hg hAct0
        have hipB : ‖vecIP Fb.u0p Fb.u0m‖ < 1 :=
          activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq hb hhb_act Fb
        have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        have hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0) := fun r s =>
          (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).1
        have hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1) := fun r s =>
          (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).2
        have hAdj00 : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 0)ᴴ) :=
          (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 0 0).1
        have hAdj10 := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
        have hg2 : localLiftA (g * g) ∈ ctx.G := by
          rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
        have hSq00_L : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0) :=
          (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 (g * g) hg2 0 0).1
        have hPop : ∀ k : Qubit × B,
            InStrictB2LReal H
              ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                           ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
               (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                           ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
          intro k
          obtain ⟨hEq, hL⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
          rwa [hEq] at hL
        have hNoBeta_g : ∀ Fg : ActiveSliceFormGen G0 g, ‖Fg.u0p 0‖ ^ 2 ≠ ‖Fg.u0m 0‖ ^ 2 := by
          intro Fg hBeta
          have hActIP : ‖vecIP Fg.u0p Fg.u0m‖ < 1 :=
            activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq g hAct0 Fg
          apply nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false ctx H hH hDiag
            hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hω_diag
            B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hb hg hhb Fg hActIP hBeta
            Fb hipB σb hσb hFbW
          rintro ⟨hc_half, hSum0, hAnti⟩
          rcases hσb with rfl | rfl
          · exact hNoAntipodA g hg hAct0 Fg hActIP hBeta hc_half (by linarith) hAnti
          · linarith
        exact nonbipartite_shifted_alpha_monomial H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
          hG0_herm hG0_sq hTrPp hTrPm g hgl hgr hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L
          p0 p1 hp0 hp1 hpSum hPop hAct0 hNoBeta_g
      have hExtractB_from_A :
          (∃ ga, localLiftA ga ∈ ctx.G ∧ ¬ IsPassiveColSlice ga 0 ∧
            ∃ Fa : ActiveSliceFormGen G0 ga, ∃ σa : ℝ, (σa = 1 ∨ σa = -1) ∧
              Fa.Wᴴ * G0 * Fa.W = (σa : ℂ) • G0) →
          ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
            ∃ F : ActiveSliceFormGen G0 h,
              (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
              F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
              F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
              F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
        rintro ⟨ga, hga, hga_act, Fa, σa, hσa, hFaW⟩ h hh hAct0
        have hipA : ‖vecIP Fa.u0p Fa.u0m‖ < 1 :=
          activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq ga hga_act Fa
        have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
        have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
        let A0B := Matrix.diagonal fun a => (w (a, 0) : ℂ)
        let A1B := Matrix.diagonal fun a => (w (a, 1) : ℂ)
        have hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk h r 0)ᴴ * gBlk h s 0) := fun r s =>
          (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh s r).1
        have hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk h r 1)ᴴ * gBlk h s 1) := fun r s =>
          (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh s r).2
        have hAdj00 : InStrictB2L H (gBlk h 0 0 * (gBlk h 0 0)ᴴ) :=
          (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 0 0).1
        have hAdj10 := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 1 0
        have hh2 : localLiftB (h * h) ∈ ctx.G := by
          rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh _ hh
        have hSq00_L : InStrictB2L H ((gBlk (h * h) 0 0)ᴴ * gBlk (h * h) 0 0) :=
          (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B (h * h) hh2 0 0).1
        have hPop : ∀ k : Qubit × B,
            InStrictB2LReal H
              (((w (0, 0) + w (1, 0) : ℝ) : ℂ) •
                (ketBra (fun m => star (gBlk h 0 0 k m)) (fun m => star (gBlk h 0 0 k m)) +
                 ketBra (fun m => star (gBlk h 1 0 k m)) (fun m => star (gBlk h 1 0 k m))) +
               ((w (0, 1) + w (1, 1) : ℝ) : ℂ) •
                (ketBra (fun m => star (gBlk h 0 1 k m)) (fun m => star (gBlk h 0 1 k m)) +
                 ketBra (fun m => star (gBlk h 1 1 k m)) (fun m => star (gBlk h 1 1 k m)))) := by
          intro k
          obtain ⟨hEq, hL⟩ := localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern
            (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hMargB h hh k
          rwa [hEq] at hL
        have hNoBeta_h : ∀ Fh : ActiveSliceFormGen G0 h, ‖Fh.u0p 0‖ ^ 2 ≠ ‖Fh.u0m 0‖ ^ 2 := by
          intro Fh hBeta
          have hActIP : ‖vecIP Fh.u0p Fh.u0m‖ < 1 :=
            activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq h hAct0 Fh
          apply nonbipartite_shifted_beta_siteB_arbitrary_W_nonantipodal_twoSite_false ctx H hH
            hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw
            hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA ga h hga hh Fa hipA σa hσa
            hFaW Fh hActIP hBeta
          rintro ⟨hc_half, hSum0, hAnti⟩
          rcases hσa with rfl | rfl
          · exact hNoAntipodB h hh hAct0 Fh hActIP hBeta hc_half (by linarith) hAnti
          · linarith
        exact nonbipartite_shifted_alpha_monomial H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
          hG0_herm hG0_sq hTrPp hTrPm h hhl hhr hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPop hAct0 hNoBeta_h
      have hCommW : ∀ {U : CMatrix (Qubit × B) (Qubit × B)},
          Uᴴ * U = 1 →
          Uᴴ * invSectorP G0 0 = invSectorP G0 0 * Uᴴ →
          Uᴴ * invSectorP G0 1 = invSectorP G0 1 * Uᴴ →
          Uᴴ * G0 * U = (1 : ℂ) • G0 := by
        intro U hUl hP0 hP1
        have hSub : invSectorP G0 0 - invSectorP G0 1 = G0 := invSectorP_sub_eq G0
        have hC : Uᴴ * G0 = G0 * Uᴴ := by
          calc Uᴴ * G0 = Uᴴ * (invSectorP G0 0 - invSectorP G0 1) := congrArg (Uᴴ * ·) hSub.symm
            _ = Uᴴ * invSectorP G0 0 - Uᴴ * invSectorP G0 1 := Matrix.mul_sub _ _ _
            _ = invSectorP G0 0 * Uᴴ - invSectorP G0 1 * Uᴴ := by rw [hP0, hP1]
            _ = (invSectorP G0 0 - invSectorP G0 1) * Uᴴ := (Matrix.sub_mul _ _ _).symm
            _ = G0 * Uᴴ := congrArg (· * Uᴴ) hSub
        rw [hC, Matrix.mul_assoc, hUl, Matrix.mul_one, one_smul]
      -- Extract FULL active `(α)` forms for BOTH sites!
      have hBothForms :
          (∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
            ∃ F : ActiveSliceFormGen G0 g,
              (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
              F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
              F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
              F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0) ∧
          (∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
            ∃ F : ActiveSliceFormGen G0 h,
              (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
              F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
              F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
              F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0) := by
        rcases hSymTrigger with hSymA | hSymB
        · have hB := hExtractB_from_A hSymA
          obtain ⟨Fh0, _, hWh0_Pp, hWh0_Pm, _, _⟩ := hB h0 hh0_mem hh0_act
          have hSymB' : ∃ hb, localLiftB hb ∈ ctx.G ∧ ¬ IsPassiveColSlice hb 0 ∧
              ∃ Fb : ActiveSliceFormGen G0 hb, ∃ σb : ℝ, (σb = 1 ∨ σb = -1) ∧
                Fb.Wᴴ * G0 * Fb.W = (σb : ℂ) • G0 :=
            ⟨h0, hh0_mem, hh0_act, Fh0, 1, Or.inl rfl, hCommW Fh0.hW_l hWh0_Pp hWh0_Pm⟩
          exact ⟨hExtractA_from_B hSymB', hB⟩
        · have hA := hExtractA_from_B hSymB
          obtain ⟨Fg0, _, hWg0_Pp, hWg0_Pm, _, _⟩ := hA g0 hg0_mem hg0_act
          have hSymA' : ∃ ga, localLiftA ga ∈ ctx.G ∧ ¬ IsPassiveColSlice ga 0 ∧
              ∃ Fa : ActiveSliceFormGen G0 ga, ∃ σa : ℝ, (σa = 1 ∨ σa = -1) ∧
                Fa.Wᴴ * G0 * Fa.W = (σa : ℂ) • G0 :=
            ⟨g0, hg0_mem, hg0_act, Fg0, 1, Or.inl rfl, hCommW Fg0.hW_l hWg0_Pp hWg0_Pm⟩
          exact ⟨hA, hExtractB_from_A hSymA'⟩
      have hAllActA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
          IsSectorMonomialABPerm P (localLiftA g) := fun g hg hAct =>
        let ⟨F, h1, h2, h3, h4, h5⟩ := hBothForms.1 g hg hAct
        activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F h1 h2 h3 h4 h5
      have hAllActB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
          IsSectorMonomialABPerm P (localLiftB h) := fun h hh hAct =>
        let ⟨F, h1, h2, h3, h4, h5⟩ := hBothForms.2 h hh hAct
        activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F h1 h2 h3 h4 h5
      -- Helper: any `PreservesZOnA g` unitary has constant col-0 norm `c0 = 0` or `c0 = 1` (`≠ 1/2`)!
      have hPresConst : ∀ {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))},
          gᴴ * g = 1 → PreservesZOnA g →
          ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1 := by
        intro g hgl ⟨π, hπ⟩
        have hZero : ∀ a1 a2 : Qubit, a1 ≠ π a2 → gBlk g a1 a2 = 0 := fun a1 a2 ha => by
          ext m1 m2; exact hπ a1 a2 m1 m2 ha
        have hSum := gBlk_col_gram_sum g hgl 0 0
        have hpi : π 0 = 0 ∨ π 0 = 1 := by
          generalize hq : π 0 = q; fin_cases q <;> simp
        rcases hpi with hp0 | hp1
        · refine ⟨1, by norm_num, ?_⟩
          rw [Fin.sum_univ_two, hZero 1 0 (by rw [hp0]; decide), Matrix.conjTranspose_zero,
            Matrix.zero_mul, add_zero] at hSum
          simpa using hSum
        · refine ⟨0, by norm_num, ?_⟩
          rw [hZero 0 0 (by rw [hp1]; decide), Matrix.conjTranspose_zero, Matrix.zero_mul]
          simp
      obtain ⟨Fg0, _, _, _, hg0_ap, hg0_am⟩ := hBothForms.1 g0 hg0_mem hg0_act
      have hg0_ip : ‖vecIP Fg0.u0p Fg0.u0m‖ < 1 :=
        activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq g0 hg0_act Fg0
      obtain ⟨Fh0, _, _, _, hh0_ap, hh0_am⟩ := hBothForms.2 h0 hh0_mem hh0_act
      have hh0_ip : ‖vecIP Fh0.u0p Fh0.u0m‖ < 1 :=
        activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq h0 hh0_act Fh0
      have hAllMonoA : ∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialABPerm P (localLiftA g) := by
        intro g hg
        by_cases hPass : IsPassiveColSlice g 0
        · by_cases hPassH : IsPassiveColSlice gᴴ 0
          · have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
            have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
            apply siteA_passive_mul_active_isSectorMonomial ctx P
              (fun s => (invSectorP_herm G0 hG0_herm s).eq)
              (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
              g0 hg0_mem (hAllActA g0 hg0_mem hg0_act) hAllActA g hg
            by_cases hProd : IsProductLocalA g
            · exact productLocalA_hasActiveSixWordClosure g g0 hgl hProd hg0_act
            · by_cases hConst : ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1
              · rcases hConst with ⟨c0, hc0, h00⟩
                exact passive_const_norm_ne_half_hasActiveSixWordClosure_nonbipartite H hDiag hConn
                  a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr c0 hc0 h00 g0 Fg0 hg0_ip
                  hg0_ap hg0_am
              · have hNotPres : ¬ PreservesZOnA g := fun hP => hConst (hPresConst hgl hP)
                exact hSixWordA g0 hg0_mem hg0_act g hg hPass hPassH hNotPres hProd hConst
          · have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
              rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
              exact ctx.hG_adj _ hg
            exact isSectorMonomialABPerm_of_adj_siteA P (invSectorP_herm G0 hG0_herm) g
              (hAllActA gᴴ hgH_mem hPassH)
        · exact hAllActA g hg hPass
      have hAllMonoB : ∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialABPerm P (localLiftB h) := by
        intro h hh
        by_cases hPass : IsPassiveColSlice h 0
        · by_cases hPassH : IsPassiveColSlice hᴴ 0
          · have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
            have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
            apply siteB_passive_mul_active_isSectorMonomial ctx P
              (fun s => (invSectorP_herm G0 hG0_herm s).eq)
              (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
              h0 hh0_mem (hAllActB h0 hh0_mem hh0_act) hAllActB h hh
            by_cases hProd : IsProductLocalA h
            · exact productLocalA_hasActiveSixWordClosure h h0 hhl hProd hh0_act
            · by_cases hConst : ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1
              · rcases hConst with ⟨c0, hc0, h00⟩
                exact passive_const_norm_ne_half_hasActiveSixWordClosure_nonbipartite H hDiag hConn
                  a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq h hhl hhr c0 hc0 h00 h0 Fh0 hh0_ip
                  hh0_ap hh0_am
              · have hNotPres : ¬ PreservesZOnA h := fun hP => hConst (hPresConst hhl hP)
                exact hSixWordB h0 hh0_mem hh0_act h hh hPass hPassH hNotPres hProd hConst
          · have hhH_mem : localLiftB hᴴ ∈ ctx.G := by
              rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
              exact ctx.hG_adj _ hh
            exact isSectorMonomialABPerm_of_adj_siteB P (invSectorP_herm G0 hG0_herm) h
              (hAllActB hᴴ hhH_mem hPassH)
        · exact hAllActB h hh hPass
      rw [hω_diag, localCircuit_eq_reverse_prod]
      apply signedC4_all_structI_arbitrary_depth_sep P (invSectorP_herm G0 hG0_herm)
        (invSectorP_orth G0 hG0_sq) _ _ w hw ρM hρM
      apply isSectorMonomialAB_list_prod P (invSectorP_idem G0 hG0_sq)
        (invSectorP_orth G0 hG0_sq) (invSectorP_sum G0)
      intro W hW
      rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
      have hl' : l ∈ word := List.mem_reverse.mp hl
      cases l with
      | siteA g => exact (hAllMonoA g (hMem (.siteA g) hl')).toAB
      | siteB h => exact (hAllMonoB h (hMem (.siteB h) hl')).toAB

/-- **Zero-`(β)`-Guard Asymmetric-`ω` Shifted Non-Bipartite Master Separability `v5`
(`ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v5`):**
When `p0 ≠ p1` AND `q0 ≠ q1`, BOTH antipodal guards in `v5` are 100% VACUOUS — leaving ZERO
`(β)` exclusion premise on EITHER site, shrunk `hSixWordA`/`B` (ONLY `g, gᴴ` both passive,
non-product, non-`PreservesZ`, and non-constant-`c0 ≠ 1/2`), and shrunk `HasSymWOrAdjNonDiag`! -/
theorem ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v5
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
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
    (hpNe : w (0, 0) + w (0, 1) ≠ w (1, 0) + w (1, 1))
    (hqNe : w (0, 0) + w (1, 0) ≠ w (0, 1) + w (1, 1))
    (word : List (LocalLetter B))
    (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) h)) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) :=
  ctx_nonbipartite_shifted_involution_literal_sep_v5 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    (fun _ _ _ _ _ _ _ hEq _ => hqNe hEq)
    (fun _ _ _ _ _ _ _ hEq _ => hpNe hEq)

/-- Direct PPT corollary of `ctx_nonbipartite_shifted_involution_literal_sep_v5`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v5
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) h))
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (ctx_nonbipartite_shifted_involution_literal_sep_v5 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep
    hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA
    hSixWordB hExistsSymW hNoAntipodA hNoAntipodB)

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v5`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v5
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrAdjNonDiag (Matrix.diagonal d0 + γ0 • H) h))
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v5 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    hNoAntipodA hNoAntipodB

set_option maxHeartbeats 1200000 in
/-- **Complete Connected 4-Vertex Involution Master Separability `v6`
(`ctx_connected_4vertex_involution_r2_typeI_sep_v6`):**
Upgrades `ctx_connected_4vertex_involution_r2_typeI_sep_v5`:
1. **BOTH bipartite AND triangle branches** automatically discharge ALL `gᴴ`-active passive gates
   (`isSectorMonomialABPerm_of_adj_siteA`/`B`), ALL `IsProductLocalA` gates
   (`productLocalA_hasActiveSixWordClosure`), and ALL `PreservesZOnA` gates
   (`preservesZOnA_hasActiveSixWordClosure`)!
2. **Triangle branch** calls `ctx_nonbipartite_shifted_involution_literal_sep_v5` directly,
   so it ALSO gets the shrunk `HasSymWOrAdjNonDiag H` bootstrap AND automatic constant-norm
   `c0 ≠ 1/2` discharge! -/
theorem ctx_connected_4vertex_involution_r2_typeI_sep_v6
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    -- Shrunk passive closure guards on BOTH branches: ONLY invoked when BOTH `g` and `gᴴ` are
    -- passive on col 0, NOT `PreservesZOnA`, and NOT `IsProductLocalA`!
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h → HasActiveSixWordClosure h h0)
    -- Bootstrapped triangle branch: shrunk `HasSymWOrAdjNonDiag H` + measure-zero antipodal guards!
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrAdjNonDiag H g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧ HasSymWOrAdjNonDiag H h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False)
    -- Bipartite weighted signed-`C_4` branch:
    (hNoBetaActiveB_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaActiveA_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hNe : H ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hSq (Classical.arbitrary (Qubit × B))) (Classical.arbitrary (Qubit × B))
    simp [h0] at h1
  rcases connected_4vertex_involution_bipartite_or_triangle H hCard hHerm hDiag hSq hConn with
    ⟨⟨G⟩⟩ | ⟨a, b, c, hab, hbc, hca⟩
  · by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
    · exact oneSitePassiveSepClosureA_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassA hAllPassA)
    · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
      · exact oneSitePassiveSepClosureB_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassB hAllPassB)
      · push_neg at hAllPassA hAllPassB
        obtain ⟨g0, hg0_mem, hg0_act⟩ := hAllPassA
        obtain ⟨h0, hh0_mem, hh0_act⟩ := hAllPassB
        obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, hα_or⟩ :=
          r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
        obtain ⟨ct0, st0, Fg0, hct0, hst0_ne, hGt0, hV0_sym0, hWh0_Pp, hWh0_Pm, hu0p_m, hu0m_m,
            hNoScalP0, hNoScalM0⟩ :=
          ctx_weightedSignedC4_activeA_tilted_monomial ctx H hHerm hDiag hNe G hKern B0 B1 hIndep
            hω_r2 p0 p1 hp0 hp1 hpSum hMargA g0 hg0_mem hg0_act (hNoBetaActiveA_G G g0 hg0_mem hg0_act)
        obtain ⟨ctB0, stB0, Fh0, hctB0, hstB0_ne, hGtB0, _, hWhB0_Pp, hWhB0_Pm, huB0p_m, huB0m_m, _, _⟩ :=
          ctx_weightedSignedC4_activeB_tilted_monomial ctx H hHerm hDiag hNe G hKern
            (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
            hIndepB hω_r2B (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hMargB
            h0 hh0_mem hh0_act (hNoBetaActiveB_G G h0 hh0_mem hh0_act)
        have hLock0 : ct0 * stB0 - st0 * ctB0 = 0 :=
          ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h0
            hg0_mem hh0_mem ct0 st0 ctB0 stB0 hct0 hst0_ne hctB0 Fg0 hGt0
            (hNoBetaActiveA_G G g0 hg0_mem hg0_act Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
            Fh0 hGtB0 (hNoBetaActiveB_G G h0 hh0_mem hh0_act Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
        let P := gaugeTiltedSectorP G ct0 st0
        have hP_herm : ∀ s, (P s).IsHermitian := gaugeTiltedSectorP_herm G ct0 st0
        have hP_idem : ∀ s, P s * P s = P s := gaugeTiltedSectorP_idem G ct0 st0 hct0
        have hP_orth : ∀ s t, s ≠ t → P s * P t = 0 := gaugeTiltedSectorP_orth G ct0 st0 hct0
        have hP_sum : P 0 + P 1 = 1 := gaugeTiltedSectorP_sum G ct0 st0
        have hAllActB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
            IsSectorMonomialABPerm P (localLiftB h) := by
          intro h hh hAct
          obtain ⟨cth, sth, Fh, hcth, _, hGth, hV_sym, hWh_Pp, hWh_Pm, hup_m, hum_m, _, _⟩ :=
            ctx_weightedSignedC4_activeB_tilted_monomial ctx H hHerm hDiag hNe G hKern
              (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
              hIndepB hω_r2B (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hMargB
              h hh hAct (hNoBetaActiveB_G G h hh hAct)
          have hLock : ct0 * sth - st0 * cth = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h
              hg0_mem hh ct0 st0 cth sth hct0 hst0_ne hcth Fg0 hGt0
              (hNoBetaActiveA_G G g0 hg0_mem hg0_act Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
              Fh hGth (hNoBetaActiveB_G G h hh hAct Fh) hWh_Pp hWh_Pm hup_m hum_m
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 cth sth hct0 hcth
            hLock (localLiftB h)
            (activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteB G cth sth hcth h Fh
              hGth hV_sym hWh_Pp hWh_Pm hup_m hum_m)
        have hAllActA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
            IsSectorMonomialABPerm P (localLiftA g) := by
          intro g hg hAct
          obtain ⟨ctg, stg, Fg, hctg, hstg_ne, hGtg, hV_sym, hWh_Pp, hWh_Pm, hup_m, hum_m,
              hNoScalP, hNoScalM⟩ :=
            ctx_weightedSignedC4_activeA_tilted_monomial ctx H hHerm hDiag hNe G hKern B0 B1 hIndep
              hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hg hAct (hNoBetaActiveA_G G g hg hAct)
          have hLock_g : ctg * stB0 - stg * ctB0 = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g h0
              hg hh0_mem ctg stg ctB0 stB0 hctg hstg_ne hctB0 Fg hGtg
              (hNoBetaActiveA_G G g hg hAct Fg) hV_sym hWh_Pp hWh_Pm hup_m hum_m hNoScalP hNoScalM
              Fh0 hGtB0 (hNoBetaActiveB_G G h0 hh0_mem hh0_act Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
          have hLock : ct0 * stg - st0 * ctg = 0 := by
            have hId : (ct0 * stg - st0 * ctg) * (ctB0 ^ 2 + stB0 ^ 2) =
                (ct0 * stB0 - st0 * ctB0) * (ctg * ctB0 + stg * stB0) -
                (ctg * stB0 - stg * ctB0) * (ct0 * ctB0 + st0 * stB0) := by ring
            rw [hctB0, mul_one, hLock0, hLock_g] at hId; linarith
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 ctg stg hct0 hctg
            hLock (localLiftA g)
            (activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA G ctg stg hctg g Fg
              hGtg hV_sym hWh_Pp hWh_Pm hup_m hum_m)
        -- Helper: any active `(α)` gate `x` on `G` (`ActiveSliceForm`) has a non-diagonal diagonal
        -- col-0 Gram `((gBlk x 0 0)ᴴ * gBlk x 0 0) (G.e 0) (G.e 2) ≠ 0`!
        have hDiagActOfForm : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
            (ct st : ℝ) (Fx : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal x)),
            st ≠ 0 → Fx.Gtilde = tiltedGt G.cs G.sn ct st →
            Fx.u0p 0 * Fx.u0p 1 = 0 → Fx.u0m 0 * Fx.u0m 1 = 0 →
            ∃ i j : Qubit × B, i ≠ j ∧ ((gBlk x 0 0)ᴴ * gBlk x 0 0) i j ≠ 0 := by
          intro x ct st Fx hst hGt hAp hAm
          have hPull : ((gBlk (G.toCanonLocal x) 0 0)ᴴ * gBlk (G.toCanonLocal x) 0 0) 0 2 =
              star (G.φ 0) * ((gBlk x 0 0)ᴴ * gBlk x 0 0) (G.e 0) (G.e 2) * G.φ 2 := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
              WeightedSignedC4Gauge.toCanonLocal, Finset.mul_sum, Finset.sum_mul]
            rw [← Equiv.sum_comp G.e]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hφk : G.φ k * star (G.φ k) = 1 := G.hφ k
            simp only [star_mul', star_star]
            linear_combination (star (G.φ 0) * star (x (0, G.e k) (0, G.e 0)) *
              x (0, G.e k) (0, G.e 2) * G.φ 2) * hφk
          have hstcs : ((1 / 2 : ℝ) : ℂ) * ((st : ℂ) * (G.cs : ℂ)) ≠ 0 :=
            mul_ne_zero (by norm_num) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hst)
              (Complex.ofReal_ne_zero.mpr G.hcs_ne))
          refine ⟨G.e 0, G.e 2, fun h => absurd (G.e.injective h) (by decide), ?_⟩
          intro hZero
          rw [hZero, mul_zero, zero_mul] at hPull
          rcases alpha_coords_opposite_zero Fx.u0p Fx.u0m Fx.hu0p Fx.hu0m Fx.hip_lt hAp hAm with
            ⟨hp0, _, _, hmSum⟩ | ⟨_, hm0, hpSum, _⟩
          · have hGramC : (gBlk (G.toCanonLocal x) 0 0)ᴴ * gBlk (G.toCanonLocal x) 0 0 =
                ((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt G.cs G.sn ct st) := by
              rw [Fx.hBlk0 0, hp0, zero_smul, zero_add]
              have hPmH : (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde))ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde) := by
                simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
                  Fx.hGtilde_herm.eq, Complex.star_def, Complex.conj_ofReal]
              have hPm2 : (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde)) * (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde)) =
                  ((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
                  Matrix.one_mul, Matrix.mul_one, Fx.hGtilde_sq]
                ext a' b'; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
                push_cast; ring
              calc (Fx.u0m 0 • (Fx.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde))))ᴴ *
                   (Fx.u0m 0 • (Fx.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde))))
                  = (star (Fx.u0m 0) * Fx.u0m 0) •
                      ((((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde)) * (Fx.V0ᴴ * Fx.V0) *
                        (((1 / 2 : ℝ) : ℂ) • (1 - Fx.Gtilde))) := by
                      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                      simp only [Matrix.conjTranspose_mul, hPmH, Matrix.mul_assoc]
                _ = ((1 / 2 : ℝ) : ℂ) • (1 - tiltedGt G.cs G.sn ct st) := by
                      rw [hmSum, one_smul, Fx.hV0_l, Matrix.mul_one, hPm2, hGt]
            rw [hGramC] at hPull
            simp only [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.smul_apply,
              Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
              smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
              mul_zero, zero_add, zero_sub] at hPull
            exact neg_ne_zero.mpr hstcs (by linear_combination hPull)
          · have hGramC : (gBlk (G.toCanonLocal x) 0 0)ᴴ * gBlk (G.toCanonLocal x) 0 0 =
                ((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt G.cs G.sn ct st) := by
              rw [Fx.hBlk0 0, hm0, zero_smul, add_zero]
              have hPpH : (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde))ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde) := by
                simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
                  Fx.hGtilde_herm.eq, Complex.star_def, Complex.conj_ofReal]
              have hPp2 : (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde)) * (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde)) =
                  ((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
                  Matrix.one_mul, Matrix.mul_one, Fx.hGtilde_sq]
                ext a' b'; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                push_cast; ring
              calc (Fx.u0p 0 • (Fx.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde))))ᴴ *
                   (Fx.u0p 0 • (Fx.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde))))
                  = (star (Fx.u0p 0) * Fx.u0p 0) •
                      ((((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde)) * (Fx.V0ᴴ * Fx.V0) *
                        (((1 / 2 : ℝ) : ℂ) • (1 + Fx.Gtilde))) := by
                      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                      simp only [Matrix.conjTranspose_mul, hPpH, Matrix.mul_assoc]
                _ = ((1 / 2 : ℝ) : ℂ) • (1 + tiltedGt G.cs G.sn ct st) := by
                      rw [hpSum, one_smul, Fx.hV0_l, Matrix.mul_one, hPp2, hGt]
            rw [hGramC] at hPull
            simp only [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.smul_apply,
              Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
              smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
              mul_zero, zero_add] at hPull
            exact hstcs (by linear_combination hPull)
        have hAllMonoA : ∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialABPerm P (localLiftA g) := by
          intro g hg
          by_cases hPass : IsPassiveColSlice g 0
          · by_cases hPassH : IsPassiveColSlice gᴴ 0
            · have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
              apply siteA_passive_mul_active_isSectorMonomial ctx P (fun s => (hP_herm s).eq)
                hP_idem hP_orth g0 hg0_mem (hAllActA g0 hg0_mem hg0_act) hAllActA g hg
              by_cases hProd : IsProductLocalA g
              · exact productLocalA_hasActiveSixWordClosure g g0 hgl hProd hg0_act
              · by_cases hPres : PreservesZOnA g
                · obtain ⟨i, j, hij, hND⟩ := hDiagActOfForm g0 ct0 st0 Fg0 hst0_ne hGt0 hu0p_m hu0m_m
                  exact preservesZOnA_hasActiveSixWordClosure g g0 hgl hPres 0 i j hij hND
                · exact hSixWordA g0 hg0_mem hg0_act g hg hPass hPassH hPres hProd
            · have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
                rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
                exact ctx.hG_adj _ hg
              exact isSectorMonomialABPerm_of_adj_siteA P hP_herm g (hAllActA gᴴ hgH_mem hPassH)
          · exact hAllActA g hg hPass
        have hAllMonoB : ∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialABPerm P (localLiftB h) := by
          intro h hh
          by_cases hPass : IsPassiveColSlice h 0
          · by_cases hPassH : IsPassiveColSlice hᴴ 0
            · have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
              apply siteB_passive_mul_active_isSectorMonomial ctx P (fun s => (hP_herm s).eq)
                hP_idem hP_orth h0 hh0_mem (hAllActB h0 hh0_mem hh0_act) hAllActB h hh
              by_cases hProd : IsProductLocalA h
              · exact productLocalA_hasActiveSixWordClosure h h0 hhl hProd hh0_act
              · by_cases hPres : PreservesZOnA h
                · obtain ⟨i, j, hij, hND⟩ := hDiagActOfForm h0 ctB0 stB0 Fh0 hstB0_ne hGtB0 huB0p_m huB0m_m
                  exact preservesZOnA_hasActiveSixWordClosure h h0 hhl hPres 0 i j hij hND
                · exact hSixWordB h0 hh0_mem hh0_act h hh hPass hPassH hPres hProd
            · have hhH_mem : localLiftB hᴴ ∈ ctx.G := by
                rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
                exact ctx.hG_adj _ hh
              exact isSectorMonomialABPerm_of_adj_siteB P hP_herm h (hAllActB hᴴ hhH_mem hPassH)
          · exact hAllActB h hh hPass
        rw [hω_diag, localCircuit_eq_reverse_prod]
        apply signedC4_all_structI_arbitrary_depth_sep P hP_herm hP_orth _ _ w hw ρM hρM
        apply isSectorMonomialAB_list_prod P hP_idem hP_orth hP_sum
        intro W hW
        rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
        have hl' : l ∈ word := List.mem_reverse.mp hl
        cases l with
        | siteA g => exact (hAllMonoA g (hMem (.siteA g) hl')).toAB
        | siteB h => exact (hAllMonoB h (hMem (.siteB h) hl')).toAB
  · -- Triangle branch: invoke `ctx_nonbipartite_shifted_involution_literal_sep_v5`!
    have hG0_eq : Matrix.diagonal (fun _ : Qubit × B => (0 : ℂ)) + (1 : ℂ) • H = H := by
      simp [Matrix.diagonal_zero]
    have hTrH : Matrix.trace H = 0 := by simp [Matrix.trace, Matrix.diag_apply, hDiag]
    have hTr1 : Matrix.trace (1 : CMatrix (Qubit × B) (Qubit × B)) = (4 : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, hCard]
    have hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 0)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_add, Matrix.trace_smul, hTr1, hTrH]; norm_num
    have hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 1)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_sub, Matrix.trace_smul, hTr1, hTrH]; norm_num
    let unliftForm : ∀ {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))},
        ActiveSliceFormGen H g →
        ActiveSliceFormGen (Matrix.diagonal (fun _ : Qubit × B => (0 : ℂ)) + (1 : ℂ) • H) g := fun F =>
      { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
        W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
        u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
        hBlk0 := fun a' => by simpa only [hG0_eq] using F.hBlk0 a',
        hBlk1 := fun a' => by simpa only [hG0_eq] using F.hBlk1 a' }
    let liftForm : ∀ {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))},
        ActiveSliceFormGen (Matrix.diagonal (fun _ : Qubit × B => (0 : ℂ)) + (1 : ℂ) • H) g →
        ActiveSliceFormGen H g := fun F =>
      { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
        W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
        u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
        hBlk0 := fun a' => by simpa only [hG0_eq] using F.hBlk0 a',
        hBlk1 := fun a' => by simpa only [hG0_eq] using F.hBlk1 a' }
    exact ctx_nonbipartite_shifted_involution_literal_sep_v5 ctx H hHerm hDiag hConn a b c
      hab hbc hca (fun _ => 0) 1 one_ne_zero (by rwa [hG0_eq]) (by rwa [hG0_eq]) hTrPp hTrPm
      hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      hOneSitePassA hOneSitePassB
      (fun g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd _ =>
        hSixWordA g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd)
      (fun h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd _ =>
        hSixWordB h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd)
      (fun hEA hEB =>
        (hExistsSymW_tri hEA hEB).elim
          (fun ⟨g, hg, hAct, hSym⟩ => Or.inl ⟨g, hg, hAct,
            hSym.elim
              (fun ⟨F, σ, hσ, hW⟩ => Or.inl ⟨unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩)
              (fun hND => Or.inr hND)⟩)
          (fun ⟨h, hh, hAct, hSym⟩ => Or.inr ⟨h, hh, hAct,
            hSym.elim
              (fun ⟨F, σ, hσ, hW⟩ => Or.inl ⟨unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩)
              (fun hND => Or.inr hND)⟩))
      (fun g hg hAct Fg hIP hBeta hc hq hAnti =>
        hNoAntipodA_tri g hg hAct (liftForm Fg) hIP hBeta hc hq hAnti)
      (fun h hh hAct Fh hIP hBeta hc hp hAnti =>
        hNoAntipodB_tri h hh hAct (liftForm Fh) hIP hBeta hc hp hAnti)

/-- Direct PPT corollary of `ctx_connected_4vertex_involution_r2_typeI_sep_v6`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_v6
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h → HasActiveSixWordClosure h h0)
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrAdjNonDiag H g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧ HasSymWOrAdjNonDiag H h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False)
    (hNoBetaActiveB_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaActiveA_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (ctx_connected_4vertex_involution_r2_typeI_sep_v6 ctx H hCard hHerm hDiag
    hSq hConn hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G)

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_v6`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_v6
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
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h → HasActiveSixWordClosure h h0)
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrAdjNonDiag H g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧ HasSymWOrAdjNonDiag H h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False)
    (hNoBetaActiveB_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal h),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaActiveA_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
      (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ F : ActiveSliceForm (weightedSignedC4H G.cs G.sn) (G.toCanonLocal g),
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_v6 ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA
    hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete

