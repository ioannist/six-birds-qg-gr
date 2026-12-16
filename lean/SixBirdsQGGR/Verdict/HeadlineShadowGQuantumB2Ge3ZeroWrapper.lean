/-
Six Birds QG–GR: Strict-B2 Connected & Mixed `|J| ≥ 3` Final Zero-Wrapper Unification
(`HeadlineShadowGQuantumB2Ge3ZeroWrapper.lean`)

Final self-contained zero-wrapper capstone building strictly on top of
`HeadlineShadowGQuantumB2Ge3Final.lean` (keeping all 13 prior lane modules 100% byte-identical):

1. **Section 1 — Universal Two-Site & Single-Site Algebraic Laws:**
   - `comm_diag_involution_in_L_forces_const`: 3-line Universal Complex Commutator Law
     (`[diag z, G0] ∈ L_H → z` constant on every connected component of `H`, even for complex `z`!).
   - `alpha_active_pop_forces_p_half`: 5-line Spectral `Tr(Q)`/`Tr(Q^2)` Law proving EVERY active
     `(α)` gate (`‖vecIP F.u0p F.u0m‖ < 1`) on ANY connected involution `G0` with
     `Tr Pp ≥ 2, Tr Pm ≥ 2` unconditionally forces **`p0 = 1 / 2 ∧ p1 = 1 / 2`** AND
     **`(Tr Pp).re = 2 ∧ (Tr Pm).re = 2`** (simultaneously ruling out `max(r_+, r_-) ≥ 3` AND all
     asymmetric `p0 ≠ 1/2` / `r = 1` pure `p0 = 1` active `(α)` gates!).
   - `r2_typeI_diag_q_half_forces_diff_opp_ne_zero`: `q0 = q1 = 1/2 ∧ det(w) ≠ 0 → w00 - w01 = -(w10 - w11) ≠ 0`.
   - `twoSite_activeB_alpha_conj_diff_in_L` & `twoSite_activeA_alpha_conj_diff_in_L`:
     Universal `V0`/`W`-free two-site conjugation law from raw `ctx.hAnn (localLiftB h0 * localLiftA g)`.
   - `passive_mul_right_active_alpha_off_diag_zero`: pure one-site `(g0 * g)` zero-cross-term law.
   - `passive_c_half_mul_active_Q_anticomm_G0`: pure one-site `(g * g0)` `Q`-anticommutation law.

2. **Section 2 — 3-Line Col-1 Gram Breakthrough (`Wᴴ G0 W ∈ L_H`) & `(β)` Elimination:**
   - `beta_col1_gram_forces_conjW_in_L`: unconditional `Wᴴ G0 W ∈ InStrictB2L H` for EVERY active `(β)` gate.
   - `nonbipartite_shifted_beta_forces_symW_or_diagW`: `Wᴴ G0 W = ±G0` OR `Wᴴ G0 W` diagonal.
   - `nonbipartite_shifted_beta_diagW_both_nondiag_false`: 2-line kill of `(ω0 G0, ω1 G0)` under diagonal `Wᴴ G0 W`.
   - `bipartite_weightedSignedC4_twoSite_V0_conj_in_L`: Universal Two-Site `V0` Lock on `weightedSignedC4H`.

3. **Section 3 — Zero-Wrapper `r = 2` Type I Master Exports (All-Passive Block Partition + `v7` Upgrade).**

4. **Section 4 — Zero-Wrapper Mixed-Component Decoupling Bridge (Same & Disjoint Active Components `c1 ≠ c2`).**

5. **Section 5 — Literal-`ctx` `r = 1` & `r = 2` Type II `|J| ≥ 3` Zero-Wrapper Assembly.**

STRICT DISCIPLINE: zero `sorry`, zero `admit`, zero new `axiom`s, strictly std-3 axioms
`[propext, Quot.sound, Classical.choice]`.
-/

import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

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
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private theorem ketBra_apply_zw {M : Type*} (u v : M → ℂ) (i j : M) :
    ketBra u v i j = u i * star (v j) := rfl

private theorem diag_conjTranspose_zw {M : Type*} [DecidableEq M] (d : M → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

private theorem ketBra_mul_ketBra_zw {M : Type*} [Fintype M] (u1 v1 u2 v2 : M → ℂ) :
    ketBra u1 v1 * ketBra u2 v2 = (∑ k : M, star (v1 k) * u2 k) • ketBra u1 v2 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, ketBra_apply_zw, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem trace_ketBra_zw {M : Type*} [Fintype M] (u v : M → ℂ) :
    Matrix.trace (ketBra u v) = ∑ k : M, star (v k) * u k := by
  simp only [Matrix.trace, Matrix.diag, ketBra_apply_zw]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem ketBra_self_normSq_zw {M : Type*} [Fintype M] (u : M → ℂ) :
    Matrix.trace (ketBra u u) = ((∑ k : M, ‖u k‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_ketBra_zw, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private theorem invSectorP_idemp {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hSq : G0 * G0 = 1) (s : Qubit) :
    invSectorP G0 s * invSectorP G0 s = invSectorP G0 s :=
  invSectorP_idem G0 hSq s

private theorem invSectorP_orth01 {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hSq : G0 * G0 = 1) :
    invSectorP G0 0 * invSectorP G0 1 = 0 :=
  invSectorP_orth G0 hSq 0 1 (by decide)

private theorem invSectorP_orth10 {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hSq : G0 * G0 = 1) :
    invSectorP G0 1 * invSectorP G0 0 = 0 :=
  invSectorP_orth G0 hSq 1 0 (by decide)

private theorem invSectorP_add_eq_one {M : Type*} [DecidableEq M] (G0 : CMatrix M M) :
    invSectorP G0 0 + invSectorP G0 1 = 1 :=
  invSectorP_sum G0

private theorem invSectorP_sub_eq {M : Type*} [DecidableEq M] (G0 : CMatrix M M) :
    invSectorP G0 0 - invSectorP G0 1 = G0 := by
  ext i j; simp [invSectorP]; ring

private theorem inStrictB2L_sub {M : Type*} [DecidableEq M] {H A B : CMatrix M M}
    (hA : InStrictB2L H A) (hB : InStrictB2L H B) : InStrictB2L H (A - B) := by
  rcases hA with ⟨dA, cA, rfl⟩; rcases hB with ⟨dB, cB, rfl⟩
  refine ⟨fun i => dA i - dB i, cA - cB, ?_⟩
  ext i j; by_cases hij : i = j <;> simp [hij] <;> ring

private theorem orthQubitVec_0 (u : Qubit → ℂ) : orthQubitVec u 0 = -(star (u 1)) := rfl
private theorem orthQubitVec_1 (u : Qubit → ℂ) : orthQubitVec u 1 = star (u 0) := rfl

/-- Standalone 5-line Spectral `Tr(Q)`/`Tr(Q^2)` bound on any sector projector `P` with `Tr P ≥ 2`. -/
private theorem sector_rank2_pop_bound_zw
    {M : Type*} [Fintype M] [DecidableEq M]
    (P : CMatrix M M) (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hTrP : (2 : ℝ) ≤ (Matrix.trace P).re)
    (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hpSum : p0 + p1 = 1)
    (u v : M → ℂ) (hr_pos : 0 < ∑ m : M, ‖u m‖ ^ 2)
    (hNormUV : ∑ m : M, ‖v m‖ ^ 2 = ∑ m : M, ‖u m‖ ^ 2)
    (lam : ℂ) (hQeq : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v = lam • P) :
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ (Matrix.trace P).re = 2 := by
  let r2 : ℝ := ∑ m : M, ‖u m‖ ^ 2
  let tP : ℝ := (Matrix.trace P).re
  have htP_ge2 : (2 : ℝ) ≤ tP := hTrP
  have htP_pos : (0 : ℝ) < tP := by linarith
  have hTrP_real : Matrix.trace P = (tP : ℂ) := by
    have hIm : (Matrix.trace P).im = 0 := by
      have h1 := congrArg Matrix.trace hPh
      rw [Matrix.trace_conjTranspose] at h1
      have him := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    exact Complex.ext rfl (by simpa using hIm)
  have hTrQ : Matrix.trace ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) = (r2 : ℂ) := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ketBra_self_normSq_zw,
      ketBra_self_normSq_zw, hNormUV, smul_eq_mul, smul_eq_mul]
    have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
    change (p0 : ℂ) * (r2 : ℂ) + (p1 : ℂ) * (r2 : ℂ) = (r2 : ℂ)
    linear_combination (r2 : ℂ) * hpC
  have hLamEq : lam * (tP : ℂ) = (r2 : ℂ) := by
    have h := congrArg Matrix.trace hQeq
    rw [hTrQ, Matrix.trace_smul, smul_eq_mul, hTrP_real] at h
    exact h.symm
  have hLamReal : lam = ((r2 / tP : ℝ) : ℂ) := by
    have htC : (tP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htP_pos)
    rw [Complex.ofReal_div]
    field_simp [htC]
    exact hLamEq
  have hQsq_rhs : (Matrix.trace ((lam • P) * (lam • P))).re = r2 ^ 2 / tP := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, Matrix.trace_smul, smul_eq_mul,
      hTrP_real, hLamReal]
    have htC : (tP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htP_pos)
    have hC : ((r2 / tP : ℝ) : ℂ) * ((r2 / tP : ℝ) : ℂ) * (tP : ℂ) = (((r2 ^ 2 / tP : ℝ)) : ℂ) := by
      push_cast; field_simp [htC]
    rw [hC, Complex.ofReal_re]
  let ip : ℂ := ∑ m : M, star (u m) * v m
  have hIP_star : ∑ m : M, star (v m) * u m = star ip := by
    simp only [ip, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hrr : ∑ m : M, star (u m) * u m = (r2 : ℂ) := by
    have h := ketBra_self_normSq_zw u
    rw [trace_ketBra_zw] at h; exact h
  have hvv : ∑ m : M, star (v m) * v m = (r2 : ℂ) := by
    have h := ketBra_self_normSq_zw v
    rw [trace_ketBra_zw, hNormUV] at h; exact h
  have hQsq_lhs : (Matrix.trace (((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) *
      ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v))).re =
      (p0 ^ 2 + p1 ^ 2) * r2 ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 := by
    have hExp : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) *
        ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) =
        ((p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ)) • ketBra u u +
        ((p0 : ℂ) * (p1 : ℂ) * ip) • ketBra u v +
        ((p1 : ℂ) * (p0 : ℂ) * star ip) • ketBra v u +
        ((p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ)) • ketBra v v := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ketBra_mul_ketBra_zw, smul_smul, hrr, hvv, hIP_star]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ip]; ring
    rw [hExp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      ketBra_self_normSq_zw, ketBra_self_normSq_zw, hNormUV,
      trace_ketBra_zw u v, trace_ketBra_zw v u, hIP_star]
    have hIpNorm : ip * star ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hIpNorm' : star ip * ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hIpNorm]
    have hTot : (p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ) * (r2 : ℂ) +
        (p0 : ℂ) * (p1 : ℂ) * ip * star ip +
        (p1 : ℂ) * (p0 : ℂ) * star ip * ip +
        (p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ) * (r2 : ℂ) =
        (((p0 ^ 2 + p1 ^ 2) * r2 ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by
      calc (p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ) * (r2 : ℂ) +
            (p0 : ℂ) * (p1 : ℂ) * ip * star ip +
            (p1 : ℂ) * (p0 : ℂ) * star ip * ip +
            (p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ) * (r2 : ℂ)
          = (p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ) * (r2 : ℂ) +
            (p0 : ℂ) * (p1 : ℂ) * (ip * star ip) +
            (p1 : ℂ) * (p0 : ℂ) * (star ip * ip) +
            (p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ) * (r2 : ℂ) := by ring
        _ = (p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ) * (r2 : ℂ) +
            (p0 : ℂ) * (p1 : ℂ) * ((‖ip‖ ^ 2 : ℝ) : ℂ) +
            (p1 : ℂ) * (p0 : ℂ) * ((‖ip‖ ^ 2 : ℝ) : ℂ) +
            (p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ) * (r2 : ℂ) := by rw [hIpNorm, hIpNorm']
        _ = (((p0 ^ 2 + p1 ^ 2) * r2 ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hSumEq : ((p0 : ℂ) * (p0 : ℂ) * (r2 : ℂ)) • (r2 : ℂ) +
        ((p0 : ℂ) * (p1 : ℂ) * ip) • star ip +
        ((p1 : ℂ) * (p0 : ℂ) * star ip) • ip +
        ((p1 : ℂ) * (p1 : ℂ) * (r2 : ℂ)) • (r2 : ℂ) =
        (((p0 ^ 2 + p1 ^ 2) * r2 ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [smul_eq_mul] using hTot
    rw [hSumEq, Complex.ofReal_re]
  have hEqRe : (p0 ^ 2 + p1 ^ 2) * r2 ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 = r2 ^ 2 / tP := by
    have h := congrArg (fun X => (Matrix.trace (X * X)).re) hQeq
    dsimp only at h
    rw [hQsq_lhs, hQsq_rhs] at h; exact h
  have hNN : 0 ≤ 2 * p0 * p1 * ‖ip‖ ^ 2 := by positivity
  have hIneq1 : (p0 ^ 2 + p1 ^ 2) * r2 ^ 2 ≤ r2 ^ 2 / tP := by linarith
  have hHalf : (1 / 2 : ℝ) ≤ p0 ^ 2 + p1 ^ 2 := by nlinarith [sq_nonneg (p0 - p1)]
  have hIneq2 : (1 / 2 : ℝ) * r2 ^ 2 ≤ r2 ^ 2 / tP := by
    have h0 : (1 / 2 : ℝ) * r2 ^ 2 ≤ (p0 ^ 2 + p1 ^ 2) * r2 ^ 2 :=
      mul_le_mul_of_nonneg_right hHalf (sq_nonneg r2)
    linarith
  have hr2_sq_pos : 0 < r2 ^ 2 := sq_pos_of_pos hr_pos
  have htP_le2 : tP ≤ 2 := by
    have hMul : (1 / 2 : ℝ) * r2 ^ 2 * tP ≤ r2 ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hIneq2 (le_of_lt htP_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt htP_pos)] at h
    nlinarith
  have htP_eq2 : tP = 2 := le_antisymm htP_le2 htP_ge2
  rw [htP_eq2] at hIneq1
  have hp_sq_le : p0 ^ 2 + p1 ^ 2 ≤ 1 / 2 := by nlinarith
  have hp_eq : p0 = p1 := by nlinarith [sq_nonneg (p0 - p1)]
  exact ⟨by linarith, by linarith, htP_eq2⟩

/-- Standalone rank-2 sector orthogonality lemma (NO equal-norm assumption needed!). -/
private theorem sector_rank2_pop_orth_zw
    {M : Type*} [Fintype M] [DecidableEq M]
    (P : CMatrix M M) (hPh : Pᴴ = P) (hP2 : P * P = P)
    (hTrP : (2 : ℝ) ≤ (Matrix.trace P).re)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (u v : M → ℂ) (lam : ℂ)
    (hEq : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v = lam • P) :
    ∑ m : M, star (u m) * v m = 0 := by
  let ru : ℝ := ∑ m : M, ‖u m‖ ^ 2
  let rv : ℝ := ∑ m : M, ‖v m‖ ^ 2
  let tP : ℝ := (Matrix.trace P).re
  have htP_pos : (0 : ℝ) < tP := by linarith
  have hTrP_real : Matrix.trace P = (tP : ℂ) := by
    have hIm : (Matrix.trace P).im = 0 := by
      have h1 := congrArg Matrix.trace hPh; rw [Matrix.trace_conjTranspose] at h1
      have him := congrArg Complex.im h1; simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    exact Complex.ext rfl (by simpa using hIm)
  have hTrQ : Matrix.trace ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) =
      ((p0 * ru + p1 * rv : ℝ) : ℂ) := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ketBra_self_normSq_zw,
      ketBra_self_normSq_zw, smul_eq_mul, smul_eq_mul]
    simp only [ru, rv]; push_cast; rfl
  have hLamEq : lam * (tP : ℂ) = ((p0 * ru + p1 * rv : ℝ) : ℂ) := by
    have h := congrArg Matrix.trace hEq
    rw [hTrQ, Matrix.trace_smul, smul_eq_mul, hTrP_real] at h; exact h.symm
  have hLamReal : lam = (((p0 * ru + p1 * rv) / tP : ℝ) : ℂ) := by
    have htC : (tP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htP_pos)
    rw [Complex.ofReal_div]; field_simp [htC]; exact hLamEq
  have hRhs : (Matrix.trace ((lam • P) * (lam • P))).re = (p0 * ru + p1 * rv) ^ 2 / tP := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2, Matrix.trace_smul, smul_eq_mul,
      hTrP_real, hLamReal]
    have htC : (tP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htP_pos)
    have hC : (((p0 * ru + p1 * rv) / tP : ℝ) : ℂ) * (((p0 * ru + p1 * rv) / tP : ℝ) : ℂ) *
        (tP : ℂ) = (((p0 * ru + p1 * rv) ^ 2 / tP : ℝ) : ℂ) := by
      push_cast; field_simp [htC]
    rw [hC, Complex.ofReal_re]
  let ip : ℂ := ∑ m : M, star (u m) * v m
  have hIP_star : ∑ m : M, star (v m) * u m = star ip := by
    simp only [ip, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hrr : ∑ m : M, star (u m) * u m = (ru : ℂ) := by
    have h := ketBra_self_normSq_zw u; rw [trace_ketBra_zw] at h; exact h
  have hvv : ∑ m : M, star (v m) * v m = (rv : ℂ) := by
    have h := ketBra_self_normSq_zw v; rw [trace_ketBra_zw] at h; exact h
  have hLhs : (Matrix.trace (((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) *
      ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v))).re =
      (p0 * ru) ^ 2 + (p1 * rv) ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 := by
    have hExp : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) *
        ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra v v) =
        ((p0 : ℂ) * (p0 : ℂ) * (ru : ℂ)) • ketBra u u +
        ((p0 : ℂ) * (p1 : ℂ) * ip) • ketBra u v +
        ((p1 : ℂ) * (p0 : ℂ) * star ip) • ketBra v u +
        ((p1 : ℂ) * (p1 : ℂ) * (rv : ℂ)) • ketBra v v := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ketBra_mul_ketBra_zw, smul_smul, hrr, hvv, hIP_star]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ip]; ring
    rw [hExp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      ketBra_self_normSq_zw, ketBra_self_normSq_zw, trace_ketBra_zw u v, trace_ketBra_zw v u,
      hIP_star]
    have hIpNorm : ip * star ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hIpNorm' : star ip * ip = ((‖ip‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hIpNorm]
    have hTot : (p0 : ℂ) * (p0 : ℂ) * (ru : ℂ) * (ru : ℂ) + (p0 : ℂ) * (p1 : ℂ) * ip * star ip +
        (p1 : ℂ) * (p0 : ℂ) * star ip * ip + (p1 : ℂ) * (p1 : ℂ) * (rv : ℂ) * (rv : ℂ) =
        (((p0 * ru) ^ 2 + (p1 * rv) ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by
      calc (p0 : ℂ) * (p0 : ℂ) * (ru : ℂ) * (ru : ℂ) + (p0 : ℂ) * (p1 : ℂ) * ip * star ip +
            (p1 : ℂ) * (p0 : ℂ) * star ip * ip + (p1 : ℂ) * (p1 : ℂ) * (rv : ℂ) * (rv : ℂ)
          = (p0 : ℂ) * (p0 : ℂ) * (ru : ℂ) * (ru : ℂ) + (p0 : ℂ) * (p1 : ℂ) * (ip * star ip) +
            (p1 : ℂ) * (p0 : ℂ) * (star ip * ip) + (p1 : ℂ) * (p1 : ℂ) * (rv : ℂ) * (rv : ℂ) := by ring
        _ = (p0 : ℂ) * (p0 : ℂ) * (ru : ℂ) * (ru : ℂ) + (p0 : ℂ) * (p1 : ℂ) * ((‖ip‖ ^ 2 : ℝ) : ℂ) +
            (p1 : ℂ) * (p0 : ℂ) * ((‖ip‖ ^ 2 : ℝ) : ℂ) + (p1 : ℂ) * (p1 : ℂ) * (rv : ℂ) * (rv : ℂ) := by
              rw [hIpNorm, hIpNorm']
        _ = (((p0 * ru) ^ 2 + (p1 * rv) ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hSumEq : ((p0 : ℂ) * (p0 : ℂ) * (ru : ℂ)) • (ru : ℂ) +
        ((p0 : ℂ) * (p1 : ℂ) * ip) • star ip +
        ((p1 : ℂ) * (p0 : ℂ) * star ip) • ip +
        ((p1 : ℂ) * (p1 : ℂ) * (rv : ℂ)) • (rv : ℂ) =
        (((p0 * ru) ^ 2 + (p1 * rv) ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [smul_eq_mul] using hTot
    rw [hSumEq, Complex.ofReal_re]
  have hEqRe : (p0 * ru) ^ 2 + (p1 * rv) ^ 2 + 2 * p0 * p1 * ‖ip‖ ^ 2 =
      (p0 * ru + p1 * rv) ^ 2 / tP := by
    have h := congrArg (fun X => (Matrix.trace (X * X)).re) hEq
    dsimp only at h
    rw [hLhs, hRhs] at h; exact h
  have hDivLe : (p0 * ru + p1 * rv) ^ 2 / tP ≤ (p0 * ru + p1 * rv) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hTrP
  have hIP_zero : ‖ip‖ ^ 2 = 0 := by
    have hp01 : 0 < 2 * p0 * p1 := by positivity
    nlinarith [sq_nonneg (p0 * ru - p1 * rv), sq_nonneg ‖ip‖, mul_nonneg (le_of_lt hp01) (sq_nonneg ‖ip‖)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hIP_zero)

private theorem alpha_coords_opposite_zero_zw
    (u0p u0m : Qubit → ℂ) (hp : vecIP u0p u0p = 1) (hm : vecIP u0m u0m = 1)
    (hAct : ‖vecIP u0p u0m‖ < 1)
    (hAp : u0p 0 * u0p 1 = 0) (hAm : u0m 0 * u0m 1 = 0) :
    (u0p 1 = 0 ∧ u0m 0 = 0 ∧ star (u0p 0) * u0p 0 = 1 ∧ star (u0m 1) * u0m 1 = 1) ∨
    (u0p 0 = 0 ∧ u0m 1 = 0 ∧ star (u0p 1) * u0p 1 = 1 ∧ star (u0m 0) * u0m 0 = 1) := by
  have hp_sum : star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two] using hp
  have hm_sum : star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two] using hm
  have hNorm1 : ∀ z : ℂ, star z * z = 1 → ‖z‖ = 1 := fun z hz => by
    have h1 : (‖z‖ ^ 2 : ℝ) = 1 := by
      have hre := congrArg Complex.re hz
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg z]
  rcases mul_eq_zero.mp hAp with hp0 | hp1 <;> rcases mul_eq_zero.mp hAm with hm0 | hm1
  · exfalso
    have hp1_u : star (u0p 1) * u0p 1 = 1 := by rw [hp0, star_zero, zero_mul, zero_add] at hp_sum; exact hp_sum
    have hm1_u : star (u0m 1) * u0m 1 = 1 := by rw [hm0, star_zero, zero_mul, zero_add] at hm_sum; exact hm_sum
    have hIP : vecIP u0p u0m = star (u0p 1) * u0m 1 := by
      simp [vecIP, Fin.sum_univ_two, hp0, hm0]
    rw [hIP, norm_mul, norm_star, hNorm1 _ hp1_u, hNorm1 _ hm1_u, mul_one] at hAct
    exact lt_irrefl 1 hAct
  · right
    have hp1_u : star (u0p 1) * u0p 1 = 1 := by rw [hp0, star_zero, zero_mul, zero_add] at hp_sum; exact hp_sum
    have hm0_u : star (u0m 0) * u0m 0 = 1 := by rw [hm1, star_zero, zero_mul, add_zero] at hm_sum; exact hm_sum
    exact ⟨hp0, hm1, hp1_u, hm0_u⟩
  · left
    have hp0_u : star (u0p 0) * u0p 0 = 1 := by rw [hp1, star_zero, zero_mul, add_zero] at hp_sum; exact hp_sum
    have hm1_u : star (u0m 1) * u0m 1 = 1 := by rw [hm0, star_zero, zero_mul, zero_add] at hm_sum; exact hm_sum
    exact ⟨hp1, hm0, hp0_u, hm1_u⟩
  · exfalso
    have hp0_u : star (u0p 0) * u0p 0 = 1 := by rw [hp1, star_zero, zero_mul, add_zero] at hp_sum; exact hp_sum
    have hm0_u : star (u0m 0) * u0m 0 = 1 := by rw [hm1, star_zero, zero_mul, add_zero] at hm_sum; exact hm_sum
    have hIP : vecIP u0p u0m = star (u0p 0) * u0m 0 := by
      simp [vecIP, Fin.sum_univ_two, hp1, hm1]
    rw [hIP, norm_mul, norm_star, hNorm1 _ hp0_u, hNorm1 _ hm0_u, mul_one] at hAct
    exact lt_irrefl 1 hAct

private theorem gBlk_mul_zw {M : Type*} [Fintype M]
    (g1 g2 : CMatrix (Qubit × M) (Qubit × M)) (r c : Qubit) :
    gBlk (g1 * g2) r c = gBlk g1 r 0 * gBlk g2 0 c + gBlk g1 r 1 * gBlk g2 1 c := by
  ext i j
  simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply]

/-! ### Section 1: Universal Two-Site & Single-Site Algebraic Laws -/

/-- **3-Line Universal Complex Commutator Law (`comm_diag_involution_in_L_forces_const`):**
On ANY finite Hermitian graph `H` (`H i i = 0`) and ANY shifted matrix `G0 = diag(d0) + γ0 • H`
(`γ0 ≠ 0`), for ANY complex diagonal `z : M → ℂ`:
if `[diag(z), G0] ∈ InStrictB2L H`, then `z u = z v` on every connected component of `H`!
(Zero reality or Hermiticity required on `z`: on any edge `H u v ≠ 0`, Hermiticity gives `H v u ≠ 0`,
forcing `(z u - z v) * γ0 = c = (z v - z u) * γ0`, hence `z u = z v`!) -/
theorem comm_diag_involution_in_L_forces_const
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (z : M → ℂ)
    (hComm : InStrictB2L H (Matrix.diagonal z * (Matrix.diagonal d0 + γ0 • H) -
      (Matrix.diagonal d0 + γ0 • H) * Matrix.diagonal z)) :
    ∀ u v : M, graphReach H u v → z u = z v := by
  rcases hComm with ⟨δ, c, hEq⟩
  have hEdge : ∀ u v : M, H u v ≠ 0 → z u = z v := by
    intro u v huv
    have hne : u ≠ v := fun h => huv (h ▸ hDiag u)
    have hvu : H v u ≠ 0 := by
      have h1 := congrFun (congrFun hH.eq u) v
      simp only [Matrix.conjTranspose_apply] at h1
      intro h0; rw [h0, star_zero] at h1; exact huv h1.symm
    have hEval : ∀ p q : M, p ≠ q → H p q ≠ 0 → (z p - z q) * γ0 = c := by
      intro p q hpq hpqH
      have h1 := congrFun (congrFun hEq p) q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hpq,
        Matrix.smul_apply, smul_eq_mul, zero_add, zero_mul] at h1
      have h2 : ((z p - z q) * γ0 - c) * H p q = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpqH)
    have h1 := hEval u v hne huv
    have h2 := hEval v u (Ne.symm hne) hvu
    have h3 : (2 : ℂ) * (z u - z v) * γ0 = 0 := by linear_combination h1 - h2
    have h4 : (2 : ℂ) * (z u - z v) = 0 := (mul_eq_zero.mp h3).resolve_right hγ0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  intro u v hr
  induction hr with
  | refl => rfl
  | @tail x y _ hE ih => exact ih.trans (hEdge x y hE.2)

/-- **5-Line Spectral `POP(α)` Rigidity Law (`alpha_active_pop_forces_p_half`):**
On ANY connected zero-diagonal graph `H` and shifted Hermitian involution `G0 = diag(d0) + γ0 • H`
(`γ0 ≠ 0`) with `(Tr Pp).re ≥ 2` and `(Tr Pm).re ≥ 2`:
ANY active `(α)` gate `g` (`ActiveSliceFormGen G0 g`, `‖vecIP F.u0p F.u0m‖ < 1`,
`u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0`, `F.Wᴴ * Pp = Pp * F.Wᴴ`, `F.Wᴴ * Pm = Pm * F.Wᴴ`)
satisfying `POP(g, k) ∈ InStrictB2L H` for all `k` with `p0, p1 ≥ 0, p0 + p1 = 1`
UNCONDITIONALLY forces:
1. **`p0 = 1 / 2 ∧ p1 = 1 / 2`** (instantly killing ALL asymmetric `p0 ≠ 1/2` AND ALL `r = 1`
   pure `p0 = 1, p1 = 0` active `(α)` gates!), AND
2. **`(Matrix.trace Pp).re = 2 ∧ (Matrix.trace Pm).re = 2`** (simultaneously killing ALL
   `max(r_+, r_-) ≥ 3` components in the exact same 5 lines!). -/
theorem alpha_active_pop_forces_p_half
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAp : F.u0p 0 * F.u0p 1 = 0) (hAm : F.u0m 0 * F.u0m 1 = 0)
    (hWPp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWPm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ)
    (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    p0 = 1 / 2 ∧ p1 = 1 / 2 ∧
    (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re = 2 ∧
    (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re = 2 := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hW_Pp : Pp * F.W = F.W * Pp := by
    have h := congrArg Matrix.conjTranspose hWPp
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have h' : Ppᴴ * F.W = F.W * Ppᴴ := h
    rw [hPp_h] at h'; exact h'
  have hW_Pm : Pm * F.W = F.W * Pm := by
    have h := congrArg Matrix.conjTranspose hWPm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have h' : Pmᴴ * F.W = F.W * Pmᴴ := h
    rw [hPm_h] at h'; exact h'
  let vp : M → M → ℂ := fun k m => star ((F.V0 * Pp) k m)
  let vm : M → M → ℂ := fun k m => star ((F.V0 * Pm) k m)
  let wp : M → M → ℂ := fun k m => star ((F.V0 * Pp * F.W) k m)
  let wm : M → M → ℂ := fun k m => star ((F.V0 * Pm * F.W) k m)
  have hOrthAlpha := alpha_coords_opposite_zero_zw F.u0p F.u0m F.hu0p F.hu0m hAct hAp hAm
  have hRowCol0 : ∀ k : M,
      ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
      ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) =
      ketBra (vp k) (vp k) + ketBra (vm k) (vm k) := by
    intro k; ext i j
    simp only [Matrix.add_apply, ketBra_apply_zw, F.hBlk0, Matrix.smul_apply, smul_eq_mul, vp, vm]
    rcases hOrthAlpha with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
    · simp only [hp1, hm0, zero_mul, add_zero, zero_add, star_mul', star_star]
      linear_combination (star ((F.V0 * Pp) k i) * (F.V0 * Pp) k j) * hp0_u +
        (star ((F.V0 * Pm) k i) * (F.V0 * Pm) k j) * hm1_u
    · simp only [hp0, hm1, zero_mul, add_zero, zero_add, star_mul', star_star]
      linear_combination (star ((F.V0 * Pp) k i) * (F.V0 * Pp) k j) * hp1_u +
        (star ((F.V0 * Pm) k i) * (F.V0 * Pm) k j) * hm0_u
  have hRowCol1 : ∀ k : M,
      ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
      ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
      ketBra (wp k) (wp k) + ketBra (wm k) (wm k) := by
    intro k; ext i j
    simp only [Matrix.add_apply, ketBra_apply_zw, F.hBlk1, Matrix.smul_apply, smul_eq_mul,
      orthQubitVec_0, orthQubitVec_1, wp, wm]
    rcases hOrthAlpha with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
    · simp only [hp1, hm0, star_zero, neg_zero, zero_mul, add_zero, zero_add, star_mul',
        star_neg, star_star, neg_mul, mul_neg, neg_neg]
      linear_combination (star ((F.V0 * Pp * F.W) k i) * (F.V0 * Pp * F.W) k j) * hp0_u +
        (star ((F.V0 * Pm * F.W) k i) * (F.V0 * Pm * F.W) k j) * hm1_u
    · simp only [hp0, hm1, star_zero, neg_zero, zero_mul, add_zero, zero_add, star_mul',
        star_neg, star_star, neg_mul, mul_neg, neg_neg]
      linear_combination (star ((F.V0 * Pp * F.W) k i) * (F.V0 * Pp * F.W) k j) * hp1_u +
        (star ((F.V0 * Pm * F.W) k i) * (F.V0 * Pm * F.W) k j) * hm0_u
  have hMatMulKet : ∀ (A : CMatrix M M) (u : M → ℂ),
      A * ketBra u u = ketBra (A.mulVec u) u := fun A u => by
    ext i j; simp only [Matrix.mul_apply, ketBra_apply_zw, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hKetMulMat : ∀ (A : CMatrix M M) (u : M → ℂ),
      ketBra u u * A = ketBra u (Aᴴ.mulVec u) := fun A u => by
    ext i j
    simp only [Matrix.mul_apply, ketBra_apply_zw, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hEig : ∀ (A P : CMatrix M M) (hPh : Pᴴ = P) (hAP : A * P = A) (k : M),
      P.mulVec (fun m => star (A k m)) = (fun m => star (A k m)) := by
    intro A P hPh hAP k; ext i
    have h1 := congrFun (congrFun hAP k) i
    simp only [Matrix.mulVec, dotProduct]
    have h2 : ∑ j : M, P i j * star (A k j) = star (∑ j : M, A k j * P j i) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hH := congrFun (congrFun hPh i) j; simp only [Matrix.conjTranspose_apply] at hH
      rw [star_mul', hH, mul_comm]
    rw [h2]; exact congrArg star (by simpa [Matrix.mul_apply] using h1)
  have hPp_vp : ∀ k : M, Pp.mulVec (vp k) = vp k := fun k =>
    hEig (F.V0 * Pp) Pp hPp_h (by rw [Matrix.mul_assoc, hPp2]) k
  have hPm_vm : ∀ k : M, Pm.mulVec (vm k) = vm k := fun k =>
    hEig (F.V0 * Pm) Pm hPm_h (by rw [Matrix.mul_assoc, hPm2]) k
  have hPp_wp : ∀ k : M, Pp.mulVec (wp k) = wp k := fun k =>
    hEig (F.V0 * Pp * F.W) Pp hPp_h (by
      calc F.V0 * Pp * F.W * Pp = F.V0 * Pp * (F.W * Pp) := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (Pp * Pp) * F.W := by rw [← hW_Pp]; simp only [Matrix.mul_assoc]
        _ = F.V0 * Pp * F.W := by rw [hPp2]) k
  have hPm_wm : ∀ k : M, Pm.mulVec (wm k) = wm k := fun k =>
    hEig (F.V0 * Pm * F.W) Pm hPm_h (by
      calc F.V0 * Pm * F.W * Pm = F.V0 * Pm * (F.W * Pm) := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (Pm * Pm) * F.W := by rw [← hW_Pm]; simp only [Matrix.mul_assoc]
        _ = F.V0 * Pm * F.W := by rw [hPm2]) k
  have hPm_vp : ∀ k : M, Pm.mulVec (vp k) = 0 := fun k => by
    rw [← hPp_vp k, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
  have hPp_vm : ∀ k : M, Pp.mulVec (vm k) = 0 := fun k => by
    rw [← hPm_vm k, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
  have hPm_wp : ∀ k : M, Pm.mulVec (wp k) = 0 := fun k => by
    rw [← hPp_wp k, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
  have hPp_wm : ∀ k : M, Pp.mulVec (wm k) = 0 := fun k => by
    rw [← hPm_wm k, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
  have hNormEq_row : ∀ (A : CMatrix M M) (k : M),
      ∑ m : M, ‖star ((A * F.W) k m)‖ ^ 2 = ∑ m : M, ‖star (A k m)‖ ^ 2 := by
    intro A k
    have hC : ((∑ m : M, ‖star ((A * F.W) k m)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ m : M, ‖star (A k m)‖ ^ 2 : ℝ) : ℂ) := by
      have hU : (A * F.W) * (A * F.W)ᴴ = A * Aᴴ := by
        calc (A * F.W) * (A * F.W)ᴴ = A * (F.W * F.Wᴴ) * Aᴴ := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = A * Aᴴ := by rw [F.hW_r, Matrix.mul_one]
      have hk := congrFun (congrFun hU k) k
      have hLHS : ((A * F.W) * (A * F.W)ᴴ) k k = ((∑ m : M, ‖star ((A * F.W) k m)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.conjTranspose_apply, norm_star, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hRHS : (A * Aᴴ) k k = ((∑ m : M, ‖star (A k m)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.conjTranspose_apply, norm_star, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [← hLHS, ← hRHS]; exact hk
    exact Complex.ofReal_injective hC
  have hNormEq_wp : ∀ k : M, ∑ m : M, ‖wp k m‖ ^ 2 = ∑ m : M, ‖vp k m‖ ^ 2 := fun k =>
    hNormEq_row (F.V0 * Pp) k
  have hNormEq_wm : ∀ k : M, ∑ m : M, ‖wm k m‖ ^ 2 = ∑ m : M, ‖vm k m‖ ^ 2 := fun k =>
    hNormEq_row (F.V0 * Pm) k
  -- For EVERY `k : M`, `POP(g, k)` commutes with `G0` and lies in `InStrictB2L H`,
  -- hence `POP(g, k) = c • 1 + α • G0 = lamP • Pp + lamM • Pm`!
  have hPopSector : ∀ k : M, ∃ lamP lamM : ℂ,
      (p0 : ℂ) • ketBra (vp k) (vp k) + (p1 : ℂ) • ketBra (wp k) (wp k) = lamP • Pp ∧
      (p0 : ℂ) • ketBra (vm k) (vm k) + (p1 : ℂ) • ketBra (wm k) (wm k) = lamM • Pm := by
    intro k
    let PopK : CMatrix M M :=
      (p0 : ℂ) • (ketBra (vp k) (vp k) + ketBra (vm k) (vm k)) +
      (p1 : ℂ) • (ketBra (wp k) (wp k) + ketBra (wm k) (wm k))
    have hPopK_L : InStrictB2L H PopK := by
      simpa only [PopK, hRowCol0 k, hRowCol1 k] using hPop k
    have hCommG0 : G0 * PopK = PopK * G0 := by
      have hG0_ket : ∀ (u : M → ℂ) (s : ℂ), G0.mulVec u = s • u →
          G0 * ketBra u u = s • ketBra u u ∧ ketBra u u * G0 = star s • ketBra u u := by
        intro u s hs
        constructor
        · rw [hMatMulKet, hs]; ext i j; simp [ketBra_apply_zw]; ring
        · rw [hKetMulMat, hG0_herm.eq, hs]; ext i j; simp [ketBra_apply_zw, star_mul']; ring
      have hG0_vp : G0.mulVec (vp k) = (1 : ℂ) • vp k := by
        rw [← hPpSubPm, Matrix.sub_mulVec, hPp_vp k, hPm_vp k, sub_zero, one_smul]
      have hG0_vm : G0.mulVec (vm k) = (-1 : ℂ) • vm k := by
        rw [← hPpSubPm, Matrix.sub_mulVec, hPp_vm k, hPm_vm k, zero_sub, neg_one_smul]
      have hG0_wp : G0.mulVec (wp k) = (1 : ℂ) • wp k := by
        rw [← hPpSubPm, Matrix.sub_mulVec, hPp_wp k, hPm_wp k, sub_zero, one_smul]
      have hG0_wm : G0.mulVec (wm k) = (-1 : ℂ) • wm k := by
        rw [← hPpSubPm, Matrix.sub_mulVec, hPp_wm k, hPm_wm k, zero_sub, neg_one_smul]
      obtain ⟨h1l, h1r⟩ := hG0_ket (vp k) 1 hG0_vp
      obtain ⟨h2l, h2r⟩ := hG0_ket (vm k) (-1) hG0_vm
      obtain ⟨h3l, h3r⟩ := hG0_ket (wp k) 1 hG0_wp
      obtain ⟨h4l, h4r⟩ := hG0_ket (wm k) (-1) hG0_wm
      simp only [PopK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r, star_one, star_neg]
    obtain ⟨c, α, hEq⟩ := comm_G0_in_L_forces_scalar_plus_G0 H hDiag hConn d0 γ0 hγ0
      PopK hPopK_L hCommG0.symm
    refine ⟨c + α, c - α, ?_, ?_⟩
    · have hProj := congrArg (fun X => Pp * X) hEq
      dsimp only at hProj
      have hPp_G0 : Pp * G0 = Pp := by
        rw [← hPpSubPm, Matrix.mul_sub, hPp2, hPpPm, sub_zero]
      have hLHS : Pp * PopK = (p0 : ℂ) • ketBra (vp k) (vp k) + (p1 : ℂ) • ketBra (wp k) (wp k) := by
        simp only [PopK, Matrix.mul_add, Matrix.mul_smul, hMatMulKet, hPp_vp k, hPp_vm k,
          hPp_wp k, hPp_wm k]
        have hZ : ∀ u : M → ℂ, ketBra (0 : M → ℂ) u = 0 := fun u => by ext i j; simp [ketBra_apply_zw]
        rw [hZ, hZ, add_zero, add_zero]
      rw [hLHS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hPp_G0,
        ← add_smul] at hProj
      exact hProj
    · have hProj := congrArg (fun X => Pm * X) hEq
      dsimp only at hProj
      have hPm_G0 : Pm * G0 = -Pm := by
        rw [← hPpSubPm, Matrix.mul_sub, hPmPp, hPm2, zero_sub]
      have hLHS : Pm * PopK = (p0 : ℂ) • ketBra (vm k) (vm k) + (p1 : ℂ) • ketBra (wm k) (wm k) := by
        simp only [PopK, Matrix.mul_add, Matrix.mul_smul, hMatMulKet, hPm_vp k, hPm_vm k,
          hPm_wp k, hPm_wm k]
        have hZ : ∀ u : M → ℂ, ketBra (0 : M → ℂ) u = 0 := fun u => by ext i j; simp [ketBra_apply_zw]
        rw [hZ, hZ, zero_add, zero_add]
      rw [hLHS, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hPm_G0,
        smul_neg, ← sub_eq_add_neg, ← sub_smul] at hProj
      exact hProj
  have hExists_pos : ∀ (P : CMatrix M M) (hPh : Pᴴ = P) (hP2 : P * P = P)
      (hTrP : (2 : ℝ) ≤ (Matrix.trace P).re),
      ∃ k : M, 0 < ∑ m : M, ‖star ((F.V0 * P) k m)‖ ^ 2 := by
    intro P hPh hP2 hTrP
    by_contra hAll
    push_neg at hAll
    have hZero : ∑ k : M, ∑ m : M, ‖star ((F.V0 * P) k m)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hAll k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hTrEq : Matrix.trace P = ((∑ k : M, ∑ m : M, ‖star ((F.V0 * P) k m)‖ ^ 2 : ℝ) : ℂ) := by
      have hProd : (F.V0 * P)ᴴ * (F.V0 * P) = P := by
        calc (F.V0 * P)ᴴ * (F.V0 * P) = Pᴴ * (F.V0ᴴ * F.V0) * P := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = P := by rw [F.hV0_l, Matrix.mul_one, hPh, hP2]
      conv_lhs => rw [← hProd]
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      rw [norm_star, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hZero, Complex.ofReal_zero] at hTrEq
    have hre := congrArg Complex.re hTrEq
    rw [Complex.zero_re] at hre
    linarith
  obtain ⟨kp, hkp_pos⟩ := hExists_pos Pp hPp_h hPp2 hTrPp
  obtain ⟨km, hkm_pos⟩ := hExists_pos Pm hPm_h hPm2 hTrPm
  obtain ⟨lamP, _, hQp, _⟩ := hPopSector kp
  obtain ⟨_, lamM, _, hQm⟩ := hPopSector km
  obtain ⟨hp0_eq, hp1_eq, hTrPp_eq⟩ :=
    sector_rank2_pop_bound_zw Pp hPp_h hPp2 hTrPp p0 p1 hp0 hp1 hpSum (vp kp) (wp kp)
      hkp_pos (hNormEq_wp kp) lamP hQp
  obtain ⟨_, _, hTrPm_eq⟩ :=
    sector_rank2_pop_bound_zw Pm hPm_h hPm2 hTrPm p0 p1 hp0 hp1 hpSum (vm km) (wm km)
      hkm_pos (hNormEq_wm km) lamM hQm
  exact ⟨hp0_eq, hp1_eq, hTrPp_eq, hTrPm_eq⟩

/-- **3-Line Weight Identity (`r2_typeI_diag_q_half_forces_diff_opp_ne_zero`):**
Whenever `q0 = w(0,0) + w(1,0) = 1/2`, `q1 = w(0,1) + w(1,1) = 1/2`, and
`det(w) = w(0,0) * w(1,1) - w(0,1) * w(1,0) ≠ 0`, we AUTOMATICALLY have
`w(0,0) - w(0,1) = -(w(1,0) - w(1,1))` AND `w(0,0) - w(0,1) ≠ 0` — ZERO weight hyperplane! -/
theorem r2_typeI_diag_q_half_forces_diff_opp_ne_zero
    (w : Path → ℝ)
    (hq0 : w (0, 0) + w (1, 0) = 1 / 2)
    (hq1 : w (0, 1) + w (1, 1) = 1 / 2)
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0) :
    w (0, 0) - w (0, 1) = -(w (1, 0) - w (1, 1)) ∧ w (0, 0) - w (0, 1) ≠ 0 := by
  have hOpp : w (0, 0) - w (0, 1) = -(w (1, 0) - w (1, 1)) := by linarith
  refine ⟨hOpp, fun h0 => hDet ?_⟩
  have h1 : w (0, 0) = w (0, 1) := sub_eq_zero.mp h0
  have h2 : w (1, 0) = w (1, 1) := by linarith
  rw [h1, h2]; ring

/-- **Universal `V0`/`W`-Free Two-Site Conjugation Law on Site `A`
(`twoSite_activeB_alpha_conj_diff_in_L`):**
Directly from raw `ctx.hAnn (localLiftB h0 * localLiftA g)` with diagonal `ω = diag(w)`:
for ANY active `(α)` gate `h0 ∈ G_B` (with ARBITRARY `V0, W` commuting with `G0` — ZERO `V0 = 1`
or `W = 1` assumption!) on a connected `G0` (`Tr Pp ≥ 2, Tr Pm ≥ 2`), and ANY `g ∈ G_A`:
`∀ a1' a2', InStrictB2L H ((gBlk g a2' 0)ᴴ * G0 * gBlk g a1' 0 - (gBlk g a2' 1)ᴴ * G0 * gBlk g a1' 1)`! -/
theorem twoSite_activeB_alpha_conj_diff_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hSumW : w (0, 0) + w (0, 1) + (w (1, 0) + w (1, 1)) = 1)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (h0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh0 : localLiftB h0 ∈ ctx.G)
    (F0 : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0)
    (hWPp : F0.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F0.Wᴴ)
    (hWPm : F0.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F0.Wᴴ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ∀ a1' a2' : Qubit,
      InStrictB2L H ((gBlk g a2' 0)ᴴ * G0 * gBlk g a1' 0 -
                     (gBlk g a2' 1)ᴴ * G0 * gBlk g a1' 1) := by
  intro G0 a1' a2'
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- 1. Extract `q0 = w(0,0) + w(1,0) = 1/2` and `q1 = w(0,1) + w(1,1) = 1/2` from `POP(h0, k)`!
  let q0 : ℝ := w (0, 0) + w (1, 0)
  let q1 : ℝ := w (0, 1) + w (1, 1)
  have hq0_nn : 0 ≤ q0 := add_nonneg (hw (0, 0)) (hw (1, 0))
  have hq1_nn : 0 ≤ q1 := add_nonneg (hw (0, 1)) (hw (1, 1))
  have hqSum : q0 + q1 = 1 := by simp only [q0, q1]; linarith
  have hMargB : ∀ b1 b2 : Qubit, matterMarginalB ctx.ω.matrix b1 b2 =
      if b1 = b2 then (if b1 = 0 then (q0 : ℂ) else (q1 : ℂ)) else 0 := by
    intro b1 b2
    simp only [matterMarginalB, hω_diag, Fin.sum_univ_two, Matrix.diagonal_apply, Prod.mk.injEq]
    fin_cases b1 <;> fin_cases b2 <;> simp [q0, q1]
  have hPopB : ∀ k : Qubit × B, InStrictB2L H
      ((q0 : ℂ) • (ketBra (fun m => star (gBlk h0 0 0 k m)) (fun m => star (gBlk h0 0 0 k m)) +
                   ketBra (fun m => star (gBlk h0 1 0 k m)) (fun m => star (gBlk h0 1 0 k m))) +
       (q1 : ℂ) • (ketBra (fun m => star (gBlk h0 0 1 k m)) (fun m => star (gBlk h0 0 1 k m)) +
                   ketBra (fun m => star (gBlk h0 1 1 k m)) (fun m => star (gBlk h0 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, d, c, hR⟩ := localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern q0 q1 hMargB h0 hh0 k
    rw [hEq] at hR
    exact ⟨fun i => (d i : ℂ), (c : ℂ), hR⟩
  obtain ⟨hq0_half, hq1_half, _, _⟩ := alpha_active_pop_forces_p_half H hDiag hConn d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm h0 F0 hAct0 hAp hAm hWPp hWPm q0 q1 hq0_nn hq1_nn hqSum hPopB
  obtain ⟨hDiffOpp, hDiffNe⟩ :=
    r2_typeI_diag_q_half_forces_diff_opp_ne_zero w hq0_half hq1_half hDet
  -- 2. Compute `h0` diagonal col Grams: BOTH `V0` and `W` cancel completely!
  have hOrth0 := alpha_coords_opposite_zero_zw F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAp hAm
  have hH0_grams : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (gBlk h0 0 0)ᴴ * gBlk h0 0 0 - (gBlk h0 1 0)ᴴ * gBlk h0 1 0 = s • G0 ∧
      (gBlk h0 0 1)ᴴ * gBlk h0 0 1 - (gBlk h0 1 1)ᴴ * gBlk h0 1 1 = (-s) • G0 := by
    have hGramP : (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Pp := by
      calc (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Ppᴴ * (F0.V0ᴴ * F0.V0) * Pp := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pp := by rw [F0.hV0_l, Matrix.mul_one, hPp_h, hPp2]
    have hGramM : (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pm := by
      calc (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pmᴴ * (F0.V0ᴴ * F0.V0) * Pm := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pm := by rw [F0.hV0_l, Matrix.mul_one, hPm_h, hPm2]
    have hGramPW : (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W) = Pp := by
      calc (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = F0.Wᴴ * Pp * F0.W := by rw [hGramP]
        _ = Pp * (F0.Wᴴ * F0.W) := by rw [hWPp, Matrix.mul_assoc]
        _ = Pp := by rw [F0.hW_l, Matrix.mul_one]
    have hGramMW : (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W) = Pm := by
      calc (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = F0.Wᴴ * Pm * F0.W := by rw [hGramM]
        _ = Pm * (F0.Wᴴ * F0.W) := by rw [hWPm, Matrix.mul_assoc]
        _ = Pm := by rw [F0.hW_l, Matrix.mul_one]
    rcases hOrth0 with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · simp only [F0.hBlk0, hp1, hm0, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_smul]
        change (F0.u0p 0 * star (F0.u0p 0)) • ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) -
               (F0.u0m 1 * star (F0.u0m 1)) • ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) = G0
        rw [hGramP, hGramM, mul_comm (F0.u0p 0), mul_comm (F0.u0m 1), hp0_u, hm1_u, one_smul,
          one_smul, hPpSubPm]
      · simp only [F0.hBlk1, orthQubitVec_0, orthQubitVec_1, hp1, hm0,
          star_zero, neg_zero, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        change (star (F0.u0m 1) * F0.u0m 1) • ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)) -
               (star (F0.u0p 0) * F0.u0p 0) • ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)) = (-1 : ℂ) • G0
        rw [hGramPW, hGramMW, hm1_u, hp0_u, one_smul, one_smul, neg_one_smul, ← hPpSubPm, neg_sub]
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · simp only [F0.hBlk0, hp0, hm1, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        change (F0.u0m 0 * star (F0.u0m 0)) • ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) -
               (F0.u0p 1 * star (F0.u0p 1)) • ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) = (-1 : ℂ) • G0
        rw [hGramP, hGramM, mul_comm (F0.u0m 0), mul_comm (F0.u0p 1), hm0_u, hp1_u, one_smul,
          one_smul, neg_one_smul, ← hPpSubPm, neg_sub]
      · simp only [F0.hBlk1, orthQubitVec_0, orthQubitVec_1, hp0, hm1,
          star_zero, neg_zero, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, star_star, neg_mul, mul_neg,
          neg_neg, one_smul]
        change (star (F0.u0p 1) * F0.u0p 1) • ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)) -
               (star (F0.u0m 0) * F0.u0m 0) • ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)) = G0
        rw [hGramPW, hGramMW, hp1_u, hm0_u, one_smul, one_smul, hPpSubPm]
  obtain ⟨s, hs, hSub0, hSub1⟩ := hH0_grams
  -- 3. Extract `Q'_{(a1',0),(a2',0)} ∈ L_H` and `Q'_{(a1',1),(a2',1)} ∈ L_H` from `ctx.hAnn (localLiftB h0 * localLiftA g)`:
  have hQ_in_L : ∀ b' : Qubit, InStrictB2L H
      (∑ a : Qubit, (gBlk g a2' a)ᴴ *
        (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h0 b' b)ᴴ * gBlk h0 b' b)) * gBlk g a1' a) := by
    intro b'
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    have hProd : localLiftB h0 * localLiftA g ∈ ctx.G := ctx.hG_mul _ hh0 _ hg
    have hAnn := (ctx.hAnn _ hProd X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
    have hE := congrFun (congrFun hAnn (a1', b')) (a2', b')
    rwa [hω_diag, partialTraceRight_localLiftB_mul_localLiftA_diag_entry w h0 g X a1' b' a2' b'] at hE
  have hDiff_L := inStrictB2L_sub (hQ_in_L 0) (hQ_in_L 1)
  have hDiff_eq :
      (∑ a : Qubit, (gBlk g a2' a)ᴴ *
        (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h0 0 b)ᴴ * gBlk h0 0 b)) * gBlk g a1' a) -
      (∑ a : Qubit, (gBlk g a2' a)ᴴ *
        (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h0 1 b)ᴴ * gBlk h0 1 b)) * gBlk g a1' a) =
      (((w (0, 0) - w (0, 1) : ℝ) : ℂ) * s) •
        ((gBlk g a2' 0)ᴴ * G0 * gBlk g a1' 0 - (gBlk g a2' 1)ᴴ * G0 * gBlk g a1' 1) := by
    simp only [Fin.sum_univ_two]
    have hInn : ∀ a : Qubit,
        ((w (a, 0) : ℂ) • ((gBlk h0 0 0)ᴴ * gBlk h0 0 0) +
         (w (a, 1) : ℂ) • ((gBlk h0 0 1)ᴴ * gBlk h0 0 1)) -
        ((w (a, 0) : ℂ) • ((gBlk h0 1 0)ᴴ * gBlk h0 1 0) +
         (w (a, 1) : ℂ) • ((gBlk h0 1 1)ᴴ * gBlk h0 1 1)) =
        (((w (a, 0) - w (a, 1) : ℝ) : ℂ) * s) • G0 := fun a => by
      have h1 : ((w (a, 0) : ℂ) • ((gBlk h0 0 0)ᴴ * gBlk h0 0 0) +
           (w (a, 1) : ℂ) • ((gBlk h0 0 1)ᴴ * gBlk h0 0 1)) -
          ((w (a, 0) : ℂ) • ((gBlk h0 1 0)ᴴ * gBlk h0 1 0) +
           (w (a, 1) : ℂ) • ((gBlk h0 1 1)ᴴ * gBlk h0 1 1)) =
          (w (a, 0) : ℂ) • ((gBlk h0 0 0)ᴴ * gBlk h0 0 0 - (gBlk h0 1 0)ᴴ * gBlk h0 1 0) +
          (w (a, 1) : ℂ) • ((gBlk h0 0 1)ᴴ * gBlk h0 0 1 - (gBlk h0 1 1)ᴴ * gBlk h0 1 1) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [h1, hSub0, hSub1, smul_smul, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have hDist : ∀ (M1 M2 X Y : CMatrix (Qubit × B) (Qubit × B)),
        M1 * X * M2 - M1 * Y * M2 = M1 * (X - Y) * M2 := fun M1 M2 X Y => by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hRearr : ∀ (P0 P1 Q0 Q1 : CMatrix (Qubit × B) (Qubit × B)),
        (P0 + P1) - (Q0 + Q1) = (P0 - Q0) + (P1 - Q1) := fun P0 P1 Q0 Q1 => by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hRearr, hDist, hDist, hInn 0, hInn 1]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hOppC : ((w (1, 0) - w (1, 1) : ℝ) : ℂ) = -((w (0, 0) - w (0, 1) : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : w (1, 0) - w (1, 1) = -(w (0, 0) - w (0, 1)))
    rw [hOppC, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  rw [hDiff_eq] at hDiff_L
  have hCoeffNe : (((w (0, 0) - w (0, 1) : ℝ) : ℂ) * s) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hDiffNe) ?_
    rcases hs with rfl | rfl <;> norm_num
  rcases hDiff_L with ⟨δ, c, hEq⟩
  refine ⟨fun i => (((w (0, 0) - w (0, 1) : ℝ) : ℂ) * s)⁻¹ * δ i,
          (((w (0, 0) - w (0, 1) : ℝ) : ℂ) * s)⁻¹ * c, ?_⟩
  have hScaled := congrArg (fun X => (((w (0, 0) - w (0, 1) : ℝ) : ℂ) * s)⁻¹ • X) hEq
  dsimp only at hScaled
  rw [smul_smul, inv_mul_cancel₀ hCoeffNe, one_smul, smul_add, smul_smul] at hScaled
  rw [hScaled]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Universal `V0`/`W`-Free Two-Site Conjugation Law on Site `B`
(`twoSite_activeA_alpha_conj_diff_in_L`):** Exact mirror of `twoSite_activeB_alpha_conj_diff_in_L`. -/
theorem twoSite_activeA_alpha_conj_diff_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hSumW : w (0, 0) + w (0, 1) + (w (1, 0) + w (1, 1)) = 1)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg0 : localLiftA g0 ∈ ctx.G)
    (F0 : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g0)
    (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0)
    (hWPp : F0.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F0.Wᴴ)
    (hWPm : F0.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F0.Wᴴ)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ∀ b1' b2' : Qubit,
      InStrictB2L H ((gBlk h b2' 0)ᴴ * G0 * gBlk h b1' 0 -
                     (gBlk h b2' 1)ᴴ * G0 * gBlk h b1' 1) := by
  intro G0 b1' b2'
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  let p0 : ℝ := w (0, 0) + w (0, 1)
  let p1 : ℝ := w (1, 0) + w (1, 1)
  have hp0_nn : 0 ≤ p0 := add_nonneg (hw (0, 0)) (hw (0, 1))
  have hp1_nn : 0 ≤ p1 := add_nonneg (hw (1, 0)) (hw (1, 1))
  have hpSum : p0 + p1 = 1 := by simp only [p0, p1]; linarith
  have hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0 := by
    intro a1 a2
    simp only [matterMarginalA, hω_diag, Fin.sum_univ_two, Matrix.diagonal_apply, Prod.mk.injEq]
    fin_cases a1 <;> fin_cases a2 <;> simp [p0, p1]
  have hPopA : ∀ k : Qubit × B, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g0 0 0 k m)) (fun m => star (gBlk g0 0 0 k m)) +
                   ketBra (fun m => star (gBlk g0 1 0 k m)) (fun m => star (gBlk g0 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g0 0 1 k m)) (fun m => star (gBlk g0 0 1 k m)) +
                   ketBra (fun m => star (gBlk g0 1 1 k m)) (fun m => star (gBlk g0 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, d, c, hR⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g0 hg0 k
    rw [hEq] at hR
    exact ⟨fun i => (d i : ℂ), (c : ℂ), hR⟩
  obtain ⟨hp0_half, hp1_half, _, _⟩ := alpha_active_pop_forces_p_half H hDiag hConn d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm g0 F0 hAct0 hAp hAm hWPp hWPm p0 p1 hp0_nn hp1_nn hpSum hPopA
  have hDiffOpp : w (0, 0) - w (1, 0) = -(w (0, 1) - w (1, 1)) := by
    simp only [p0, p1] at hp0_half hp1_half; linarith
  have hDiffNe : w (0, 0) - w (1, 0) ≠ 0 := by
    intro h0; apply hDet
    have h1 : w (0, 0) = w (1, 0) := sub_eq_zero.mp h0
    have h2 : w (0, 1) = w (1, 1) := by linarith
    rw [h1, h2]; ring
  have hOrth0 := alpha_coords_opposite_zero_zw F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAp hAm
  have hG0_grams : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = s • G0 ∧
      (gBlk g0 0 1)ᴴ * gBlk g0 0 1 - (gBlk g0 1 1)ᴴ * gBlk g0 1 1 = (-s) • G0 := by
    have hGramP : (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Pp := by
      calc (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Ppᴴ * (F0.V0ᴴ * F0.V0) * Pp := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pp := by rw [F0.hV0_l, Matrix.mul_one, hPp_h, hPp2]
    have hGramM : (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pm := by
      calc (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pmᴴ * (F0.V0ᴴ * F0.V0) * Pm := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pm := by rw [F0.hV0_l, Matrix.mul_one, hPm_h, hPm2]
    have hGramPW : (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W) = Pp := by
      calc (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = F0.Wᴴ * Pp * F0.W := by rw [hGramP]
        _ = Pp * (F0.Wᴴ * F0.W) := by rw [hWPp, Matrix.mul_assoc]
        _ = Pp := by rw [F0.hW_l, Matrix.mul_one]
    have hGramMW : (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W) = Pm := by
      calc (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = F0.Wᴴ * Pm * F0.W := by rw [hGramM]
        _ = Pm * (F0.Wᴴ * F0.W) := by rw [hWPm, Matrix.mul_assoc]
        _ = Pm := by rw [F0.hW_l, Matrix.mul_one]
    rcases hOrth0 with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · simp only [F0.hBlk0, hp1, hm0, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_smul]
        change (F0.u0p 0 * star (F0.u0p 0)) • ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) -
               (F0.u0m 1 * star (F0.u0m 1)) • ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) = G0
        rw [hGramP, hGramM, mul_comm (F0.u0p 0), mul_comm (F0.u0m 1), hp0_u, hm1_u, one_smul,
          one_smul, hPpSubPm]
      · simp only [F0.hBlk1, orthQubitVec_0, orthQubitVec_1, hp1, hm0,
          star_zero, neg_zero, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, star_star, neg_mul, mul_neg, neg_neg]
        change (star (F0.u0m 1) * F0.u0m 1) • ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)) -
               (star (F0.u0p 0) * F0.u0p 0) • ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)) = (-1 : ℂ) • G0
        rw [hGramPW, hGramMW, hm1_u, hp0_u, one_smul, one_smul, neg_one_smul, ← hPpSubPm, neg_sub]
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · simp only [F0.hBlk0, hp0, hm1, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        change (F0.u0m 0 * star (F0.u0m 0)) • ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) -
               (F0.u0p 1 * star (F0.u0p 1)) • ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) = (-1 : ℂ) • G0
        rw [hGramP, hGramM, mul_comm (F0.u0m 0), mul_comm (F0.u0p 1), hm0_u, hp1_u, one_smul,
          one_smul, neg_one_smul, ← hPpSubPm, neg_sub]
      · simp only [F0.hBlk1, orthQubitVec_0, orthQubitVec_1, hp0, hm1,
          star_zero, neg_zero, zero_smul, add_zero, zero_add, Matrix.conjTranspose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_neg, star_star, neg_mul, mul_neg,
          neg_neg, one_smul]
        change (star (F0.u0p 1) * F0.u0p 1) • ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)) -
               (star (F0.u0m 0) * F0.u0m 0) • ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)) = G0
        rw [hGramPW, hGramMW, hp1_u, hm0_u, one_smul, one_smul, hPpSubPm]
  obtain ⟨s, hs, hSub0, hSub1⟩ := hG0_grams
  have hQ_in_L : ∀ a' : Qubit, InStrictB2L H
      (∑ b : Qubit, (gBlk h b2' b)ᴴ *
        (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g0 a' a)ᴴ * gBlk g0 a' a)) * gBlk h b1' b) := by
    intro a'
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    have hProd : localLiftA g0 * localLiftB h ∈ ctx.G := ctx.hG_mul _ hg0 _ hh
    have hAnn := (ctx.hAnn _ hProd X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
    have hE := congrFun (congrFun hAnn (a', b1')) (a', b2')
    rwa [hω_diag, partialTraceRight_localLiftA_mul_localLiftB_diag_entry w g0 h X a' b1' a' b2'] at hE
  have hDiff_L := inStrictB2L_sub (hQ_in_L 0) (hQ_in_L 1)
  have hDiff_eq :
      (∑ b : Qubit, (gBlk h b2' b)ᴴ *
        (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g0 0 a)ᴴ * gBlk g0 0 a)) * gBlk h b1' b) -
      (∑ b : Qubit, (gBlk h b2' b)ᴴ *
        (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g0 1 a)ᴴ * gBlk g0 1 a)) * gBlk h b1' b) =
      (((w (0, 0) - w (1, 0) : ℝ) : ℂ) * s) •
        ((gBlk h b2' 0)ᴴ * G0 * gBlk h b1' 0 - (gBlk h b2' 1)ᴴ * G0 * gBlk h b1' 1) := by
    simp only [Fin.sum_univ_two]
    have hInn : ∀ b : Qubit,
        ((w (0, b) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) +
         (w (1, b) : ℂ) • ((gBlk g0 0 1)ᴴ * gBlk g0 0 1)) -
        ((w (0, b) : ℂ) • ((gBlk g0 1 0)ᴴ * gBlk g0 1 0) +
         (w (1, b) : ℂ) • ((gBlk g0 1 1)ᴴ * gBlk g0 1 1)) =
        (((w (0, b) - w (1, b) : ℝ) : ℂ) * s) • G0 := fun b => by
      have h1 : ((w (0, b) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) +
           (w (1, b) : ℂ) • ((gBlk g0 0 1)ᴴ * gBlk g0 0 1)) -
          ((w (0, b) : ℂ) • ((gBlk g0 1 0)ᴴ * gBlk g0 1 0) +
           (w (1, b) : ℂ) • ((gBlk g0 1 1)ᴴ * gBlk g0 1 1)) =
          (w (0, b) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0) +
          (w (1, b) : ℂ) • ((gBlk g0 0 1)ᴴ * gBlk g0 0 1 - (gBlk g0 1 1)ᴴ * gBlk g0 1 1) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [h1, hSub0, hSub1, smul_smul, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have hDist : ∀ (M1 M2 X Y : CMatrix (Qubit × B) (Qubit × B)),
        M1 * X * M2 - M1 * Y * M2 = M1 * (X - Y) * M2 := fun M1 M2 X Y => by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have hRearr : ∀ (P0 P1 Q0 Q1 : CMatrix (Qubit × B) (Qubit × B)),
        (P0 + P1) - (Q0 + Q1) = (P0 - Q0) + (P1 - Q1) := fun P0 P1 Q0 Q1 => by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hRearr, hDist, hDist, hInn 0, hInn 1]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hOppC : ((w (0, 1) - w (1, 1) : ℝ) : ℂ) = -((w (0, 0) - w (1, 0) : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : w (0, 1) - w (1, 1) = -(w (0, 0) - w (1, 0)))
    rw [hOppC, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  rw [hDiff_eq] at hDiff_L
  have hCoeffNe : (((w (0, 0) - w (1, 0) : ℝ) : ℂ) * s) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hDiffNe) ?_
    rcases hs with rfl | rfl <;> norm_num
  rcases hDiff_L with ⟨δ, c, hEq⟩
  refine ⟨fun i => (((w (0, 0) - w (1, 0) : ℝ) : ℂ) * s)⁻¹ * δ i,
          (((w (0, 0) - w (1, 0) : ℝ) : ℂ) * s)⁻¹ * c, ?_⟩
  have hScaled := congrArg (fun X => (((w (0, 0) - w (1, 0) : ℝ) : ℂ) * s)⁻¹ • X) hEq
  dsimp only at hScaled
  rw [smul_smul, inv_mul_cancel₀ hCoeffNe, one_smul, smul_add, smul_smul] at hScaled
  rw [hScaled]
  congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Pure One-Site `(g0 * g)` Zero-Cross-Term Law (`passive_mul_right_active_alpha_off_diag_zero`):**
For ANY Hermitian involution `G0`, ANY active `(α)` gate `g0` (`W` commuting with `G0`), and ANY
unitary passive gate `g` (`B00 = V * diag u0`, `B10 = V * diag u1`, `‖u0 m‖^2 + ‖u1 m‖^2 = 1`):
if `g0 * g` is passive on col 0, then for ALL `i ≠ j`:
`(Vᴴ * G0 * V) i j * (star (u0 i) * u0 j - star (u1 i) * u1 j) = 0`,
and in particular `(Vᴴ * G0 * V) i j ≠ 0 → ‖u0 i‖^2 + ‖u0 j‖^2 = 1`! -/
theorem passive_mul_right_active_alpha_off_diag_zero
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen G0 g0) (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0)
    (hWPp : F0.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F0.Wᴴ)
    (hWPm : F0.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F0.Wᴴ)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (V : CMatrix M M) (hVl : Vᴴ * V = 1) (u0 u1 : M → ℂ)
    (hB00 : gBlk g 0 0 = V * Matrix.diagonal u0)
    (hB10 : gBlk g 1 0 = V * Matrix.diagonal u1)
    (hNorm : ∀ m : M, ‖u0 m‖ ^ 2 + ‖u1 m‖ ^ 2 = 1)
    (hPass : IsPassiveColSlice (g0 * g) 0) :
    ∀ i j : M, i ≠ j →
      (Vᴴ * G0 * V) i j * (star (u0 i) * u0 j - star (u1 i) * u1 j) = 0 ∧
      ((Vᴴ * G0 * V) i j ≠ 0 → ‖u0 i‖ ^ 2 + ‖u0 j‖ ^ 2 = 1) := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hOrth := alpha_coords_opposite_zero_zw F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAp hAm
  have hM00_eq : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (gBlk (g0 * g) 0 0)ᴴ * gBlk (g0 * g) 0 0 =
        (Matrix.diagonal u0)ᴴ * (Vᴴ * (if s = 1 then Pp else Pm) * V) * Matrix.diagonal u0 +
        (Matrix.diagonal u1)ᴴ * (Vᴴ * (if s = 1 then Pm else Pp) * V) * Matrix.diagonal u1 := by
    have hGramP : (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Pp := by
      calc (F0.V0 * Pp)ᴴ * (F0.V0 * Pp) = Ppᴴ * (F0.V0ᴴ * F0.V0) * Pp := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pp := by rw [F0.hV0_l, Matrix.mul_one, hPp_h, hPp2]
    have hGramM : (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pm := by
      calc (F0.V0 * Pm)ᴴ * (F0.V0 * Pm) = Pmᴴ * (F0.V0ᴴ * F0.V0) * Pm := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pm := by rw [F0.hV0_l, Matrix.mul_one, hPm_h, hPm2]
    have hGramPM : (F0.V0 * Pp)ᴴ * (F0.V0 * Pm) = 0 := by
      calc (F0.V0 * Pp)ᴴ * (F0.V0 * Pm) = Ppᴴ * (F0.V0ᴴ * F0.V0) * Pm := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [F0.hV0_l, Matrix.mul_one, hPp_h, hPpPm]
    have hGramMP : (F0.V0 * Pm)ᴴ * (F0.V0 * Pp) = 0 := by
      calc (F0.V0 * Pm)ᴴ * (F0.V0 * Pp) = Pmᴴ * (F0.V0ᴴ * F0.V0) * Pp := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [F0.hV0_l, Matrix.mul_one, hPm_h, hPmPp]
    have hGramPW : (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W) = Pp := by
      calc (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pp := by rw [hGramP, hWPp, Matrix.mul_assoc, F0.hW_l, Matrix.mul_one]
    have hGramMW : (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W) = Pm := by
      calc (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)
          = F0.Wᴴ * ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) * F0.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Pm := by rw [hGramM, hWPm, Matrix.mul_assoc, F0.hW_l, Matrix.mul_one]
    have hGramPMW : (F0.V0 * Pp)ᴴ * (F0.V0 * Pm * F0.W) = 0 := by
      rw [← Matrix.mul_assoc (F0.V0 * Pp)ᴴ (F0.V0 * Pm), hGramPM, Matrix.zero_mul]
    have hGramMPW : (F0.V0 * Pm)ᴴ * (F0.V0 * Pp * F0.W) = 0 := by
      rw [← Matrix.mul_assoc (F0.V0 * Pm)ᴴ (F0.V0 * Pp), hGramMP, Matrix.zero_mul]
    have hGramMWP : (F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pp) = 0 := by
      have h := congrArg Matrix.conjTranspose hGramPMW; simpa using h
    have hGramPWM : (F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pm) = 0 := by
      have h := congrArg Matrix.conjTranspose hGramMPW; simpa using h
    rcases hOrth with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [if_pos rfl, if_pos rfl, gBlk_mul_zw, F0.hBlk0, F0.hBlk1, hB00, hB10]
      simp only [orthQubitVec_0, hp1, hm0, star_zero, neg_zero, zero_smul, add_zero, zero_add]
      have hBlk : F0.u0p 0 • (F0.V0 * Pp) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0m 1))) • (F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1) =
          F0.u0p 0 • ((F0.V0 * Pp) * (V * Matrix.diagonal u0)) +
          (-(star (F0.u0m 1))) • ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1)) := by
        simp only [Matrix.smul_mul]
      change (F0.u0p 0 • (F0.V0 * Pp) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0m 1))) • (F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))ᴴ *
        (F0.u0p 0 • (F0.V0 * Pp) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0m 1))) • (F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1)) = _
      rw [hBlk]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, star_neg, star_star]
      have h2 : F0.u0p 0 * star (F0.u0p 0) = 1 := by rw [mul_comm]; exact hp0_u
      have hC1 : ((F0.V0 * Pp) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pp) * (V * Matrix.diagonal u0)) =
          (Matrix.diagonal u0)ᴴ * (Vᴴ * Pp * V) * Matrix.diagonal u0 := by
        calc ((F0.V0 * Pp) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pp) * (V * Matrix.diagonal u0))
            = (Matrix.diagonal u0)ᴴ * (Vᴴ * ((F0.V0 * Pp)ᴴ * (F0.V0 * Pp)) * V) * Matrix.diagonal u0 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (Matrix.diagonal u0)ᴴ * (Vᴴ * Pp * V) * Matrix.diagonal u0 := by rw [hGramP]
      have hC2 : ((F0.V0 * Pp) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1)) = 0 := by
        calc ((F0.V0 * Pp) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))
            = (Matrix.diagonal u0)ᴴ * Vᴴ * ((F0.V0 * Pp)ᴴ * (F0.V0 * Pm * F0.W)) * (V * Matrix.diagonal u1) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hGramPMW, Matrix.mul_zero, Matrix.zero_mul]
      have hC3 : ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pp) * (V * Matrix.diagonal u0)) = 0 := by
        calc ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pp) * (V * Matrix.diagonal u0))
            = (Matrix.diagonal u1)ᴴ * Vᴴ * ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pp)) * (V * Matrix.diagonal u0) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hGramMWP, Matrix.mul_zero, Matrix.zero_mul]
      have hC4 : ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1)) =
          (Matrix.diagonal u1)ᴴ * (Vᴴ * Pm * V) * Matrix.diagonal u1 := by
        calc ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pm * F0.W) * (V * Matrix.diagonal u1))
            = (Matrix.diagonal u1)ᴴ * (Vᴴ * ((F0.V0 * Pm * F0.W)ᴴ * (F0.V0 * Pm * F0.W)) * V) * Matrix.diagonal u1 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (Matrix.diagonal u1)ᴴ * (Vᴴ * Pm * V) * Matrix.diagonal u1 := by rw [hGramMW]
      rw [hC1, hC2, hC3, hC4]
      simp only [smul_smul, smul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        h2, hm1_u, one_smul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hne : (-1 : ℂ) ≠ 1 := by norm_num
      rw [if_neg hne, if_neg hne, gBlk_mul_zw, F0.hBlk0, F0.hBlk1, hB00, hB10]
      simp only [orthQubitVec_0, hp0, hm1, star_zero, neg_zero, zero_smul, add_zero, zero_add]
      have hBlk : F0.u0m 0 • (F0.V0 * Pm) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0p 1))) • (F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1) =
          F0.u0m 0 • ((F0.V0 * Pm) * (V * Matrix.diagonal u0)) +
          (-(star (F0.u0p 1))) • ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1)) := by
        simp only [Matrix.smul_mul]
      change (F0.u0m 0 • (F0.V0 * Pm) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0p 1))) • (F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))ᴴ *
        (F0.u0m 0 • (F0.V0 * Pm) * (V * Matrix.diagonal u0) +
          (-(star (F0.u0p 1))) • (F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1)) = _
      rw [hBlk]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, star_neg, star_star]
      have h2 : F0.u0m 0 * star (F0.u0m 0) = 1 := by rw [mul_comm]; exact hm0_u
      have hC1 : ((F0.V0 * Pm) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pm) * (V * Matrix.diagonal u0)) =
          (Matrix.diagonal u0)ᴴ * (Vᴴ * Pm * V) * Matrix.diagonal u0 := by
        calc ((F0.V0 * Pm) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pm) * (V * Matrix.diagonal u0))
            = (Matrix.diagonal u0)ᴴ * (Vᴴ * ((F0.V0 * Pm)ᴴ * (F0.V0 * Pm)) * V) * Matrix.diagonal u0 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (Matrix.diagonal u0)ᴴ * (Vᴴ * Pm * V) * Matrix.diagonal u0 := by rw [hGramM]
      have hC2 : ((F0.V0 * Pm) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1)) = 0 := by
        calc ((F0.V0 * Pm) * (V * Matrix.diagonal u0))ᴴ * ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))
            = (Matrix.diagonal u0)ᴴ * Vᴴ * ((F0.V0 * Pm)ᴴ * (F0.V0 * Pp * F0.W)) * (V * Matrix.diagonal u1) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hGramMPW, Matrix.mul_zero, Matrix.zero_mul]
      have hC3 : ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pm) * (V * Matrix.diagonal u0)) = 0 := by
        calc ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pm) * (V * Matrix.diagonal u0))
            = (Matrix.diagonal u1)ᴴ * Vᴴ * ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pm)) * (V * Matrix.diagonal u0) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hGramPWM, Matrix.mul_zero, Matrix.zero_mul]
      have hC4 : ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1)) =
          (Matrix.diagonal u1)ᴴ * (Vᴴ * Pp * V) * Matrix.diagonal u1 := by
        calc ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))ᴴ * ((F0.V0 * Pp * F0.W) * (V * Matrix.diagonal u1))
            = (Matrix.diagonal u1)ᴴ * (Vᴴ * ((F0.V0 * Pp * F0.W)ᴴ * (F0.V0 * Pp * F0.W)) * V) * Matrix.diagonal u1 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (Matrix.diagonal u1)ᴴ * (Vᴴ * Pp * V) * Matrix.diagonal u1 := by rw [hGramPW]
      rw [hC1, hC2, hC3, hC4]
      simp only [smul_smul, smul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        h2, hp1_u, one_smul]
  obtain ⟨s, hs, hM00⟩ := hM00_eq
  intro i j hij
  have hOff := hPass 0 0 i j hij
  rw [hM00] at hOff
  have hVPpV : Vᴴ * Pp * V = ((1 / 2 : ℝ) : ℂ) • (1 + Vᴴ * G0 * V) := by
    simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hVl]
  have hVPmV : Vᴴ * Pm * V = ((1 / 2 : ℝ) : ℂ) • (1 - Vᴴ * G0 * V) := by
    simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hVl]
  have hProd0 : (Vᴴ * G0 * V) i j * (star (u0 i) * u0 j - star (u1 i) * u1 j) = 0 := by
    rcases hs with rfl | rfl
    · simp only [↓reduceIte, hVPpV, hVPmV, diag_conjTranspose_zw, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_ne hij, zero_add, zero_sub, smul_eq_mul] at hOff
      push_cast at hOff; linear_combination 2 * hOff
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte, hVPpV, hVPmV, diag_conjTranspose_zw, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply_ne hij, zero_add, zero_sub, smul_eq_mul] at hOff
      push_cast at hOff; linear_combination -2 * hOff
  refine ⟨hProd0, fun hGne => ?_⟩
  have hSub0 : star (u0 i) * u0 j = star (u1 i) * u1 j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProd0).resolve_left hGne)
  have hNormEq : ‖u0 i‖ * ‖u0 j‖ = ‖u1 i‖ * ‖u1 j‖ := by
    have h := congrArg norm hSub0
    simpa only [norm_mul, norm_star] using h
  have hSq : ‖u0 i‖ ^ 2 * ‖u0 j‖ ^ 2 = ‖u1 i‖ ^ 2 * ‖u1 j‖ ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hNormEq
    linarith [mul_pow ‖u0 i‖ ‖u0 j‖ 2, mul_pow ‖u1 i‖ ‖u1 j‖ 2]
  have hi := hNorm i; have hj := hNorm j
  nlinarith

/-- **Pure One-Site `(g * g0)` `Q`-Anticommutation Law (`passive_c_half_mul_active_Q_anticomm_G0`):**
At `c0 = 1/2`, if `g` is unitary with `(gBlk g 0 0)ᴴ * gBlk g 0 0 = (1/2) • 1` and `g0` is an active
`(α)` gate on a Hermitian involution `G0` such that `IsPassiveColSlice (g * g0) 0`, then
`Q := 2 • ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0) - 1` is **DIAGONAL** and **ANTICOMMUTES WITH `G0`**
(`G0 * Q + Q * G0 = 0`)! In particular, on ANY connected non-bipartite graph `H` (with a triangle),
`Q = 0`! -/
theorem passive_c_half_mul_active_Q_anticomm_G0
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1)
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen G0 g0) (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0)
    (hPass : IsPassiveColSlice (g * g0) 0) :
    let Q := (2 : ℂ) • ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0) - 1
    (∀ i j : M, i ≠ j → Q i j = 0) ∧ G0 * Q + Q * G0 = 0 := by
  intro Q
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpAddPm : Pp + Pm = 1 := invSectorP_add_eq_one G0
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- From `B00ᴴ B00 = (1/2) I` and unitarity of `g`, `B01ᴴ B01 = (1/2) I` as well!
  have hB00_r : gBlk g 0 0 * (gBlk g 0 0)ᴴ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have hL : ((2 : ℂ) • (gBlk g 0 0)ᴴ) * gBlk g 0 0 = 1 := by
      rw [Matrix.smul_mul, h00, smul_smul]; norm_num
    have hR := mul_eq_one_comm.mp hL
    rw [Matrix.mul_smul] at hR
    have h2 := congrArg (fun X => ((1 / 2 : ℝ) : ℂ) • X) hR
    simpa [smul_smul] using h2
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp hgl
  have hRow0Sum : gBlk g 0 0 * (gBlk g 0 0)ᴴ + gBlk g 0 1 * (gBlk g 0 1)ᴴ = 1 := by
    have h1 := gBlk_col_gram_sum gᴴ (by simpa using hgr) 0 0
    simpa only [Fin.sum_univ_two, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] using h1
  have hB01_r : gBlk g 0 1 * (gBlk g 0 1)ᴴ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have h1 : gBlk g 0 1 * (gBlk g 0 1)ᴴ = 1 - ((1 / 2 : ℝ) : ℂ) • 1 := by
      rw [← hB00_r]; exact eq_sub_of_add_eq' hRow0Sum
    rw [h1]; ext i j; by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  have h01 : (gBlk g 0 1)ᴴ * gBlk g 0 1 = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have hL : gBlk g 0 1 * ((2 : ℂ) • (gBlk g 0 1)ᴴ) = 1 := by
      rw [Matrix.mul_smul, hB01_r, smul_smul]; norm_num
    have hR := mul_eq_one_comm.mp hL
    rw [Matrix.smul_mul] at hR
    have h2 := congrArg (fun X => ((1 / 2 : ℝ) : ℂ) • X) hR
    simpa [smul_smul] using h2
  constructor
  · intro i j hij
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      hPass 0 0 i j hij, mul_zero, sub_zero]
  · have hOrth := alpha_coords_opposite_zero_zw F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAp hAm
    have hQ_off : ∃ K : CMatrix M M, Q = Pp * K * Pm + Pm * Kᴴ * Pp := by
      rcases hOrth with ⟨hp1, hm0, hp0_u, hm1_u⟩ | ⟨hp0, hm1, hp1_u, hm0_u⟩
      · refine ⟨(2 : ℂ) • (star (F0.u0p 0) * F0.u0m 1) • (F0.V0ᴴ * (gBlk g 0 0)ᴴ * gBlk g 0 1 * F0.V0), ?_⟩
        have hG00 : gBlk (g * g0) 0 0 =
            F0.u0p 0 • (gBlk g 0 0 * F0.V0 * Pp) + F0.u0m 1 • (gBlk g 0 1 * F0.V0 * Pm) := by
          rw [gBlk_mul_zw, F0.hBlk0 0, F0.hBlk0 1]
          simp only [hp1, hm0, zero_smul, add_zero, zero_add, Matrix.mul_smul]
          change F0.u0p 0 • (gBlk g 0 0 * (F0.V0 * Pp)) + F0.u0m 1 • (gBlk g 0 1 * (F0.V0 * Pm)) = _
          simp only [Matrix.mul_assoc]
        have hM00 : (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0 =
            ((1 / 2 : ℝ) : ℂ) • 1 +
            (star (F0.u0p 0) * F0.u0m 1) • (Pp * (F0.V0ᴴ * (gBlk g 0 0)ᴴ * gBlk g 0 1 * F0.V0) * Pm) +
            (star (F0.u0m 1) * F0.u0p 0) • (Pm * (F0.V0ᴴ * (gBlk g 0 1)ᴴ * gBlk g 0 0 * F0.V0) * Pp) := by
          rw [hG00]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
          have hT1 : Pp * F0.V0ᴴ * (gBlk g 0 0)ᴴ * (gBlk g 0 0 * F0.V0 * Pp) = ((1 / 2 : ℝ) : ℂ) • Pp := by
            calc Pp * F0.V0ᴴ * (gBlk g 0 0)ᴴ * (gBlk g 0 0 * F0.V0 * Pp)
                = Pp * F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 0) * F0.V0 * Pp := by simp only [Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • (Pp * (F0.V0ᴴ * F0.V0) * Pp) := by
                    rw [h00]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • Pp := by rw [F0.hV0_l, Matrix.mul_one, hPp2]
          have hT4 : Pm * F0.V0ᴴ * (gBlk g 0 1)ᴴ * (gBlk g 0 1 * F0.V0 * Pm) = ((1 / 2 : ℝ) : ℂ) • Pm := by
            calc Pm * F0.V0ᴴ * (gBlk g 0 1)ᴴ * (gBlk g 0 1 * F0.V0 * Pm)
                = Pm * F0.V0ᴴ * ((gBlk g 0 1)ᴴ * gBlk g 0 1) * F0.V0 * Pm := by simp only [Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • (Pm * (F0.V0ᴴ * F0.V0) * Pm) := by
                    rw [h01]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • Pm := by rw [F0.hV0_l, Matrix.mul_one, hPm2]
          have hT1' : Pp * (F0.V0ᴴ * (gBlk g 0 0)ᴴ) * (gBlk g 0 0 * F0.V0 * Pp) = ((1 / 2 : ℝ) : ℂ) • Pp := by
            simpa only [Matrix.mul_assoc] using hT1
          have hT4' : Pm * (F0.V0ᴴ * (gBlk g 0 1)ᴴ) * (gBlk g 0 1 * F0.V0 * Pm) = ((1 / 2 : ℝ) : ℂ) • Pm := by
            simpa only [Matrix.mul_assoc] using hT4
          rw [hT1', hT4']
          have hSumPM : ((1 / 2 : ℝ) : ℂ) • Pp + ((1 / 2 : ℝ) : ℂ) • Pm = ((1 / 2 : ℝ) : ℂ) • 1 := by
            rw [← smul_add, hPpAddPm]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
          have hPM := congrFun (congrFun hSumPM i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hPM
          linear_combination hPM + (((1 / 2 : ℝ) : ℂ) * Pp i j) * hp0_u +
            (((1 / 2 : ℝ) : ℂ) * Pm i j) * hm1_u
        simp only [Q, hM00, smul_add, smul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, star_mul', star_star]
        have hTwoHalf : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
        have hSt2 : star (2 : ℂ) = 2 := by simp
        rw [hTwoHalf, one_smul, hSt2, add_assoc, add_sub_cancel_left]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]; ring
      · refine ⟨(2 : ℂ) • (star (F0.u0p 1) * F0.u0m 0) • (F0.V0ᴴ * (gBlk g 0 1)ᴴ * gBlk g 0 0 * F0.V0), ?_⟩
        have hG00 : gBlk (g * g0) 0 0 =
            F0.u0m 0 • (gBlk g 0 0 * F0.V0 * Pm) + F0.u0p 1 • (gBlk g 0 1 * F0.V0 * Pp) := by
          rw [gBlk_mul_zw, F0.hBlk0 0, F0.hBlk0 1]
          simp only [hp0, hm1, zero_smul, add_zero, zero_add, Matrix.mul_smul]
          change F0.u0m 0 • (gBlk g 0 0 * (F0.V0 * Pm)) + F0.u0p 1 • (gBlk g 0 1 * (F0.V0 * Pp)) = _
          simp only [Matrix.mul_assoc]
        have hM00 : (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0 =
            ((1 / 2 : ℝ) : ℂ) • 1 +
            (star (F0.u0p 1) * F0.u0m 0) • (Pp * (F0.V0ᴴ * (gBlk g 0 1)ᴴ * gBlk g 0 0 * F0.V0) * Pm) +
            (star (F0.u0m 0) * F0.u0p 1) • (Pm * (F0.V0ᴴ * (gBlk g 0 0)ᴴ * gBlk g 0 1 * F0.V0) * Pp) := by
          rw [hG00]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
          have hT1 : Pm * F0.V0ᴴ * (gBlk g 0 0)ᴴ * (gBlk g 0 0 * F0.V0 * Pm) = ((1 / 2 : ℝ) : ℂ) • Pm := by
            calc Pm * F0.V0ᴴ * (gBlk g 0 0)ᴴ * (gBlk g 0 0 * F0.V0 * Pm)
                = Pm * F0.V0ᴴ * ((gBlk g 0 0)ᴴ * gBlk g 0 0) * F0.V0 * Pm := by simp only [Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • (Pm * (F0.V0ᴴ * F0.V0) * Pm) := by
                    rw [h00]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • Pm := by rw [F0.hV0_l, Matrix.mul_one, hPm2]
          have hT4 : Pp * F0.V0ᴴ * (gBlk g 0 1)ᴴ * (gBlk g 0 1 * F0.V0 * Pp) = ((1 / 2 : ℝ) : ℂ) • Pp := by
            calc Pp * F0.V0ᴴ * (gBlk g 0 1)ᴴ * (gBlk g 0 1 * F0.V0 * Pp)
                = Pp * F0.V0ᴴ * ((gBlk g 0 1)ᴴ * gBlk g 0 1) * F0.V0 * Pp := by simp only [Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • (Pp * (F0.V0ᴴ * F0.V0) * Pp) := by
                    rw [h01]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
              _ = ((1 / 2 : ℝ) : ℂ) • Pp := by rw [F0.hV0_l, Matrix.mul_one, hPp2]
          have hT1' : Pm * (F0.V0ᴴ * (gBlk g 0 0)ᴴ) * (gBlk g 0 0 * F0.V0 * Pm) = ((1 / 2 : ℝ) : ℂ) • Pm := by
            simpa only [Matrix.mul_assoc] using hT1
          have hT4' : Pp * (F0.V0ᴴ * (gBlk g 0 1)ᴴ) * (gBlk g 0 1 * F0.V0 * Pp) = ((1 / 2 : ℝ) : ℂ) • Pp := by
            simpa only [Matrix.mul_assoc] using hT4
          rw [hT1', hT4']
          have hSumPM : ((1 / 2 : ℝ) : ℂ) • Pm + ((1 / 2 : ℝ) : ℂ) • Pp = ((1 / 2 : ℝ) : ℂ) • 1 := by
            rw [← smul_add, add_comm, hPpAddPm]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
          have hPM := congrFun (congrFun hSumPM i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hPM
          linear_combination hPM + (((1 / 2 : ℝ) : ℂ) * Pm i j) * hm0_u +
            (((1 / 2 : ℝ) : ℂ) * Pp i j) * hp1_u
        simp only [Q, hM00, smul_add, smul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, star_mul', star_star]
        have hTwoHalf : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
        have hSt2 : star (2 : ℂ) = 2 := by simp
        rw [hTwoHalf, one_smul, hSt2, add_assoc, add_sub_cancel_left]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]; ring
    obtain ⟨K, hQ⟩ := hQ_off
    have hG0_Pp : G0 * Pp = Pp := by rw [← hPpSubPm, Matrix.sub_mul, hPp2, hPmPp, sub_zero]
    have hG0_Pm : G0 * Pm = -Pm := by rw [← hPpSubPm, Matrix.sub_mul, hPpPm, hPm2, zero_sub]
    have hPp_G0 : Pp * G0 = Pp := by rw [← hPpSubPm, Matrix.mul_sub, hPp2, hPpPm, sub_zero]
    have hPm_G0 : Pm * G0 = -Pm := by rw [← hPpSubPm, Matrix.mul_sub, hPmPp, hPm2, zero_sub]
    have hL1 : G0 * (Pp * K * Pm) = Pp * K * Pm := by
      rw [← Matrix.mul_assoc G0 (Pp * K), ← Matrix.mul_assoc G0 Pp, hG0_Pp]
    have hL2 : G0 * (Pm * Kᴴ * Pp) = -(Pm * Kᴴ * Pp) := by
      rw [← Matrix.mul_assoc G0 (Pm * Kᴴ), ← Matrix.mul_assoc G0 Pm, hG0_Pm, Matrix.neg_mul, Matrix.neg_mul]
    have hR1 : (Pp * K * Pm) * G0 = -(Pp * K * Pm) := by
      rw [Matrix.mul_assoc (Pp * K) Pm G0, hPm_G0, Matrix.mul_neg]
    have hR2 : (Pm * Kᴴ * Pp) * G0 = Pm * Kᴴ * Pp := by
      rw [Matrix.mul_assoc (Pm * Kᴴ) Pp G0, hPp_G0]
    rw [hQ, Matrix.mul_add, Matrix.add_mul, hL1, hL2, hR1, hR2]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply]; ring

/-! ### Section 2: 3-Line Col-1 Gram Breakthrough (`Wᴴ G0 W ∈ L_H`) & `(β)` Elimination -/

/-- **THE 3-LINE COL-1 GRAM BREAKTHROUGH (`beta_col1_gram_forces_conjW_in_L`):**
For ANY Hermitian involution `G0`, ANY active `(β)` gate `g` (`ActiveSliceFormGen G0 g`,
`‖vecIP F.u0p F.u0m‖ < 1`, `‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`), and ANY `H` with
`(gBlk g 0 1)ᴴ * gBlk g 1 1 ∈ InStrictB2L H`:
**`InStrictB2L H (F.Wᴴ * G0 * F.W)` UNCONDITIONALLY** (ZERO hypotheses on `R0, R1`, ZERO `HasSymW`!)! -/
theorem beta_col1_gram_forces_conjW_in_L
    {M : Type*} [Fintype M] [DecidableEq M]
    (H G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen G0 g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hCol1Off : InStrictB2L H ((gBlk g 0 1)ᴴ * gBlk g 1 1)) :
    InStrictB2L H (F.Wᴴ * G0 * F.W) := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpAddPm : Pp + Pm = 1 := invSectorP_add_eq_one G0
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  let αp : ℂ := star (orthQubitVec F.u0p 0) * orthQubitVec F.u0p 1
  let αm : ℂ := star (orthQubitVec F.u0m 0) * orthQubitVec F.u0m 1
  have hGram1 : (gBlk g 0 1)ᴴ * gBlk g 1 1 =
      ((αp + αm) / 2) • (1 : CMatrix M M) + ((αp - αm) / 2) • (F.Wᴴ * G0 * F.W) := by
    rw [F.hBlk1 0, F.hBlk1 1]
    change (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W))ᴴ *
      (orthQubitVec F.u0p 1 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 1 • (F.V0 * Pm * F.W)) = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    have hT : ∀ (P1 P2 : CMatrix M M), P1ᴴ = P1 →
        (F.V0 * P1 * F.W)ᴴ * (F.V0 * P2 * F.W) = F.Wᴴ * (P1 * P2) * F.W := fun P1 P2 h1 => by
      calc (F.V0 * P1 * F.W)ᴴ * (F.V0 * P2 * F.W)
          = F.Wᴴ * P1ᴴ * (F.V0ᴴ * F.V0) * P2 * F.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = F.Wᴴ * (P1 * P2) * F.W := by rw [h1, F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hT Pp Pp hPp_h, hT Pp Pm hPp_h, hT Pm Pp hPm_h, hT Pm Pm hPm_h, hPp2, hPm2, hPpPm, hPmPp,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, smul_zero, add_zero, zero_add]
    have hComb : αp • Pp + αm • Pm = ((αp + αm) / 2) • (1 : CMatrix M M) + ((αp - αm) / 2) • G0 := by
      ext i j
      have h1 := congrFun (congrFun hPpAddPm i) j
      have h2 := congrFun (congrFun hPpSubPm i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [← h1, ← h2]; ring
    have hMid : (orthQubitVec F.u0p 1 * star (orthQubitVec F.u0p 0)) • (F.Wᴴ * Pp * F.W) +
        (orthQubitVec F.u0m 1 * star (orthQubitVec F.u0m 0)) • (F.Wᴴ * Pm * F.W) =
        αp • (F.Wᴴ * Pp * F.W) + αm • (F.Wᴴ * Pm * F.W) := by
      simp only [αp, αm, mul_comm]
    rw [smul_smul, smul_smul, hMid]
    calc αp • (F.Wᴴ * Pp * F.W) + αm • (F.Wᴴ * Pm * F.W)
        = F.Wᴴ * (αp • Pp + αm • Pm) * F.W := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = F.Wᴴ * (((αp + αm) / 2) • (1 : CMatrix M M) + ((αp - αm) / 2) • G0) * F.W := by rw [hComb]
      _ = ((αp + αm) / 2) • (1 : CMatrix M M) + ((αp - αm) / 2) • (F.Wᴴ * G0 * F.W) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, F.hW_l]
  -- Prove `αp ≠ αm` from `‖vecIP F.u0p F.u0m‖ < 1` and `hBeta`:
  have hDiffNe : (αp - αm) / 2 ≠ 0 := by
    intro h0
    have hEqα : αp = αm := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by norm_num))
    have hProdEq : F.u0p 1 * star (F.u0p 0) = F.u0m 1 * star (F.u0m 0) := by
      simp only [αp, αm, orthQubitVec_0, orthQubitVec_1, star_neg, star_star, neg_mul] at hEqα
      exact neg_inj.mp hEqα
    have hNorm0p : star (F.u0p 0) * F.u0p 0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hNorm0m : star (F.u0m 0) * F.u0m 0 = ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hNorm1p : star (F.u0p 1) * F.u0p 1 = ((1 - ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two, hNorm0p] at h
      rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
    have hNorm1m : star (F.u0m 1) * F.u0m 1 = ((1 - ‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
      have h := F.hu0m; simp only [vecIP, Fin.sum_univ_two, hNorm0m] at h
      rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
    -- Compute `‖vecIP F.u0p F.u0m‖^2 = 1`:
    have hIP_sq : star (vecIP F.u0p F.u0m) * vecIP F.u0p F.u0m = 1 := by
      simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
      have hSt : F.u0p 0 * star (F.u0p 1) = F.u0m 0 * star (F.u0m 1) := by
        have h := congrArg star hProdEq
        simpa only [star_mul', star_star, mul_comm] using h
      have hCross : F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1) =
          ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
        calc F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1)
            = (F.u0p 0 * star (F.u0p 1)) * (star (F.u0m 0) * F.u0m 1) := by ring
          _ = (F.u0m 0 * star (F.u0m 1)) * (star (F.u0m 0) * F.u0m 1) := by rw [hSt]
          _ = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 1) * F.u0m 1) := by ring
          _ = ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
                rw [hNorm0m, hNorm1m, ← hBeta]; push_cast; ring
      have hCross' : F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0) =
          ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
        calc F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0)
            = (F.u0p 1 * star (F.u0p 0)) * (star (F.u0m 1) * F.u0m 0) := by ring
          _ = (F.u0m 1 * star (F.u0m 0)) * (star (F.u0m 1) * F.u0m 0) := by rw [hProdEq]
          _ = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 1) * F.u0m 1) := by ring
          _ = ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
                rw [hNorm0m, hNorm1m, ← hBeta]; push_cast; ring
      have h00 : F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0) =
          ((‖F.u0p 0‖ ^ 2 * ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
        calc F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0)
            = (star (F.u0p 0) * F.u0p 0) * (star (F.u0m 0) * F.u0m 0) := by ring
          _ = ((‖F.u0p 0‖ ^ 2 * ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
                rw [hNorm0p, hNorm0m, ← hBeta]; push_cast; ring
      have h11 : F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1) =
          (((1 - ‖F.u0p 0‖ ^ 2) * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
        calc F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1)
            = (star (F.u0p 1) * F.u0p 1) * (star (F.u0m 1) * F.u0m 1) := by ring
          _ = (((1 - ‖F.u0p 0‖ ^ 2) * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
                rw [hNorm1p, hNorm1m, ← hBeta]; push_cast; ring
      calc (F.u0p 0 * star (F.u0m 0) + F.u0p 1 * star (F.u0m 1)) *
            (star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1)
          = F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0) +
            F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1) +
            F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0) +
            F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1) := by ring
        _ = 1 := by rw [h00, hCross, hCross', h11]; push_cast; ring
    have hRe := congrArg Complex.re hIP_sq
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hRe
    nlinarith [norm_nonneg (vecIP F.u0p F.u0m)]
  rw [hGram1] at hCol1Off
  rcases hCol1Off with ⟨δ, c, hEq⟩
  refine ⟨fun i => ((αp - αm) / 2)⁻¹ * (δ i - (αp + αm) / 2), ((αp - αm) / 2)⁻¹ * c, ?_⟩
  have hSub : ((αp - αm) / 2) • (F.Wᴴ * G0 * F.W) =
      Matrix.diagonal (fun i => δ i - (αp + αm) / 2) + c • H := by
    have h1 := congrArg (fun X => X - ((αp + αm) / 2) • (1 : CMatrix M M)) hEq
    dsimp only at h1
    rw [add_sub_cancel_left] at h1
    rw [h1]; ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hSc := congrArg (fun X => ((αp - αm) / 2)⁻¹ • X) hSub
  dsimp only at hSc
  rw [smul_smul, inv_mul_cancel₀ hDiffNe, one_smul, smul_add, smul_smul] at hSc
  rw [hSc]; congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Unconditional Shifted Non-Bipartite `(β)` `W`-Dichotomy
(`nonbipartite_shifted_beta_forces_symW_or_diagW`):**
On ANY connected non-bipartite graph `H` (with triangle `a, b, c`) and shifted involution
`G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), EVERY active `(β)` gate `g` with col-1 Gram in `InStrictB2L H`
AUTOMATICALLY satisfies:
**`F.Wᴴ * G0 * F.W = G0 ∨ F.Wᴴ * G0 * F.W = -G0 ∨ (∀ i j, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0)`**! -/
theorem nonbipartite_shifted_beta_forces_symW_or_diagW
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hCol1Off : InStrictB2L H ((gBlk g 0 1)ᴴ * gBlk g 1 1)) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    F.Wᴴ * G0 * F.W = G0 ∨ F.Wᴴ * G0 * F.W = -G0 ∨
      ∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0 := by
  intro G0
  obtain ⟨d1, γ1, hEq⟩ := beta_col1_gram_forces_conjW_in_L H G0 hG0_herm hG0_sq g F hAct hBeta hCol1Off
  by_cases hγ1 : γ1 = 0
  · right; right
    intro i j hij
    rw [hEq, hγ1, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]
  · have hG1_sq : (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1 := by
      rw [← hEq]
      calc (F.Wᴴ * G0 * F.W) * (F.Wᴴ * G0 * F.W)
          = F.Wᴴ * G0 * (F.W * F.Wᴴ) * G0 * F.W := by simp only [Matrix.mul_assoc]
        _ = F.Wᴴ * (G0 * G0) * F.W := by rw [F.hW_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG0_sq, Matrix.mul_one, F.hW_l]
    have hUniq := nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
      (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 d1 γ0 γ1 hγ0 hγ1 hG0_sq hG1_sq
    rcases hUniq with ⟨hγEq, hdEq⟩ | ⟨hγNeg, hdNeg⟩
    · left; rw [hEq, hγEq]
      ext i j; simp only [G0, Matrix.add_apply, Matrix.diagonal_apply, hdEq i trivial]
    · right; left; rw [hEq, hγNeg]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [G0, hdNeg i trivial, hDiag i]
      · simp [G0, hij]

/-- **2-Line Kill of `(ω0 G0, ω1 G0)` under Diagonal `Wᴴ G0 W`
(`nonbipartite_shifted_beta_diagW_both_nondiag_false`):**
If an active `(β)` gate `g` has `F.Wᴴ * G0 * F.W` diagonal (`∀ i ≠ j, (Wᴴ G0 W) i j = 0`),
then BOTH off-diagonal row Grams `R0 = B00 * B01ᴴ` and `R1 = B10 * B11ᴴ` CANNOT be nonzero phase
multiples of `G0` (`R0 = z0 • G0` and `R1 = z1 • G0` with `z0, z1 ≠ 0`)!
(2-line proof: `R1 * R0ᴴ = (z1 * star z0) • 1` is scalar, whereas
`R1 * R0ᴴ = -(c0(1-c0)) • V0 * Φ1 * (Wᴴ (Φ0 Φ1ᴴ) W) * Φ0ᴴ * V0ᴴ`, forcing `Φ0ᴴ Φ1` diagonal,
contradicting `G0` non-diagonal!) -/
theorem nonbipartite_shifted_beta_diagW_both_nondiag_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (u v : M) (huv : u ≠ v) (hG0_uv : G0 u v ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen G0 g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0)
    (z0 z1 : ℂ) (hz0 : z0 ≠ 0) (hz1 : z1 ≠ 0)
    (hR0 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • G0)
    (hR1 : gBlk g 1 0 * (gBlk g 1 1)ᴴ = z1 • G0) :
    False := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpAddPm : Pp + Pm = 1 := invSectorP_add_eq_one G0
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- Note `c0 = ‖u0p 0‖^2 ∈ (0, 1)` (cannot be `0` or `1` because `z0 ≠ 0`!):
  have hc0_ne0 : F.u0p 0 ≠ 0 ∧ F.u0m 0 ≠ 0 := by
    constructor <;> intro h0
    · have h0m : F.u0m 0 = 0 := by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hBeta
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hBeta.symm)
      have hB00 : gBlk g 0 0 = 0 := by simp [F.hBlk0 0, h0, h0m]
      rw [hB00, Matrix.zero_mul] at hR0
      have h1 := congrFun (congrFun hR0 u) v
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
      exact hz0 ((mul_eq_zero.mp h1.symm).resolve_right hG0_uv)
    · have h0p : F.u0p 0 = 0 := by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hBeta
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hBeta)
      have hB00 : gBlk g 0 0 = 0 := by simp [F.hBlk0 0, h0p, h0]
      rw [hB00, Matrix.zero_mul] at hR0
      have h1 := congrFun (congrFun hR0 u) v
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
      exact hz0 ((mul_eq_zero.mp h1.symm).resolve_right hG0_uv)
  have hNorm1_eq : ‖F.u0p 1‖ ^ 2 = ‖F.u0m 1‖ ^ 2 := by
    have hp := congrArg Complex.re F.hu0p
    have hm := congrArg Complex.re F.hu0m
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hp hm
    linarith
  have hc1_ne0 : F.u0p 1 ≠ 0 ∧ F.u0m 1 ≠ 0 := by
    constructor <;> intro h0
    · have h0m : F.u0m 1 = 0 := by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hNorm1_eq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm1_eq.symm)
      have hB10 : gBlk g 1 0 = 0 := by simp [F.hBlk0 1, h0, h0m]
      rw [hB10, Matrix.zero_mul] at hR1
      have h1 := congrFun (congrFun hR1 u) v
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
      exact hz1 ((mul_eq_zero.mp h1.symm).resolve_right hG0_uv)
    · have h0p : F.u0p 1 = 0 := by
        rw [h0, norm_zero, zero_pow (by norm_num)] at hNorm1_eq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNorm1_eq)
      have hB10 : gBlk g 1 0 = 0 := by simp [F.hBlk0 1, h0p, h0]
      rw [hB10, Matrix.zero_mul] at hR1
      have h1 := congrFun (congrFun hR1 u) v
      simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
      exact hz1 ((mul_eq_zero.mp h1.symm).resolve_right hG0_uv)
  -- Express `R0 = -(V0 * D0 * Wᴴ * D1 * V0ᴴ)` and `R1 = V0 * D1 * Wᴴ * D0 * V0ᴴ`:
  let D0 : CMatrix M M := F.u0p 0 • Pp + F.u0m 0 • Pm
  let D1 : CMatrix M M := F.u0p 1 • Pp + F.u0m 1 • Pm
  have hR0_exp : gBlk g 0 0 * (gBlk g 0 1)ᴴ = -(F.V0 * D0 * F.Wᴴ * D1 * F.V0ᴴ) := by
    rw [F.hBlk0 0, F.hBlk1 0]
    change (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm)) *
      (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W))ᴴ = _
    simp only [orthQubitVec_0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, star_star, hPp_h, hPm_h,
      neg_smul, D0, D1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR1_exp : gBlk g 1 0 * (gBlk g 1 1)ᴴ = F.V0 * D1 * F.Wᴴ * D0 * F.V0ᴴ := by
    rw [F.hBlk0 1, F.hBlk1 1]
    change (F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm)) *
      (orthQubitVec F.u0p 1 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 1 • (F.V0 * Pm * F.W))ᴴ = _
    simp only [orthQubitVec_1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, star_star, hPp_h, hPm_h, D0, D1,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hR1R0 : (z1 * star z0) • (1 : CMatrix M M) = -(F.V0 * D1 * (F.Wᴴ * (D0 * D1ᴴ) * F.W) * D0ᴴ * F.V0ᴴ) := by
    have h1 : (gBlk g 1 0 * (gBlk g 1 1)ᴴ) * (gBlk g 0 0 * (gBlk g 0 1)ᴴ)ᴴ =
        (z1 * star z0) • (1 : CMatrix M M) := by
      rw [hR1, hR0, Matrix.conjTranspose_smul, hG0_herm.eq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hG0_sq]
    rw [← h1, hR1_exp, hR0_exp, Matrix.conjTranspose_neg, Matrix.mul_neg]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
  have hD0_sq : D0ᴴ * D0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [D0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    have h1 : F.u0p 0 * star (F.u0p 0) = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h2 : F.u0m 0 * star (F.u0m 0) = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← hBeta]
    rw [h1, h2, ← smul_add, hPpAddPm]
  have hD1_sq : D1ᴴ * D1 = ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [D1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    have h1 : F.u0p 1 * star (F.u0p 1) = ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h2 : F.u0m 1 * star (F.u0m 1) = ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← hNorm1_eq]
    rw [h1, h2, ← smul_add, hPpAddPm]
  have hConj : (z1 * star z0) • (D1ᴴ * D0) =
      -((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • (((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.Wᴴ * (D0 * D1ᴴ) * F.W)) := by
    have h1 := congrArg (fun X => D1ᴴ * F.V0ᴴ * X * F.V0 * D0) hR1R0
    dsimp only at h1
    have hL : D1ᴴ * F.V0ᴴ * ((z1 * star z0) • (1 : CMatrix M M)) * F.V0 * D0 =
        (z1 * star z0) • (D1ᴴ * D0) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    have hR : D1ᴴ * F.V0ᴴ * (-(F.V0 * D1 * (F.Wᴴ * (D0 * D1ᴴ) * F.W) * D0ᴴ * F.V0ᴴ)) * F.V0 * D0 =
        -((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • (((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.Wᴴ * (D0 * D1ᴴ) * F.W)) := by
      have hPos : D1ᴴ * F.V0ᴴ * (F.V0 * D1 * (F.Wᴴ * (D0 * D1ᴴ) * F.W) * D0ᴴ * F.V0ᴴ) * F.V0 * D0 =
          ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • (((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.Wᴴ * (D0 * D1ᴴ) * F.W)) := by
        calc D1ᴴ * F.V0ᴴ * (F.V0 * D1 * (F.Wᴴ * (D0 * D1ᴴ) * F.W) * D0ᴴ * F.V0ᴴ) * F.V0 * D0
            = (D1ᴴ * (F.V0ᴴ * F.V0) * D1) * ((F.Wᴴ * (D0 * D1ᴴ) * F.W) * (D0ᴴ * (F.V0ᴴ * F.V0) * D0)) := by
                simp only [Matrix.mul_assoc]
          _ = (D1ᴴ * D1) * ((F.Wᴴ * (D0 * D1ᴴ) * F.W) * (D0ᴴ * D0)) := by simp only [F.hV0_l, Matrix.mul_one]
          _ = ((‖F.u0p 1‖ ^ 2 : ℝ) : ℂ) • (((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • (F.Wᴴ * (D0 * D1ᴴ) * F.W)) := by
                rw [hD1_sq, hD0_sq]
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
                rw [smul_comm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_smul, hPos]
    rw [hL, hR] at h1; exact h1
  have hD0D1H : D0 * D1ᴴ =
      ((F.u0p 0 * star (F.u0p 1) + F.u0m 0 * star (F.u0m 1)) / 2) • (1 : CMatrix M M) +
      ((F.u0p 0 * star (F.u0p 1) - F.u0m 0 * star (F.u0m 1)) / 2) • G0 := by
    simp only [D0, D1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    ext i j
    have h1 := congrFun (congrFun hPpAddPm i) j
    have h2 := congrFun (congrFun hPpSubPm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← h1, ← h2]; ring
  have hRHS_uv : (F.Wᴴ * (D0 * D1ᴴ) * F.W) u v = 0 := by
    rw [hD0D1H]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      F.hW_l, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, hWdiag u v huv,
      smul_eq_mul, mul_zero, add_zero]
  have hD1HD0 : D1ᴴ * D0 =
      ((star (F.u0p 1) * F.u0p 0 + star (F.u0m 1) * F.u0m 0) / 2) • (1 : CMatrix M M) +
      ((star (F.u0p 1) * F.u0p 0 - star (F.u0m 1) * F.u0m 0) / 2) • G0 := by
    simp only [D0, D1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    ext i j
    have h1 := congrFun (congrFun hPpAddPm i) j
    have h2 := congrFun (congrFun hPpSubPm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [← h1, ← h2]; ring
  have hEval := congrFun (congrFun hConj u) v
  simp only [Matrix.smul_apply, hRHS_uv, smul_eq_mul, mul_zero] at hEval
  rw [hD1HD0] at hEval
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero,
    zero_add] at hEval
  have hZne : z1 * star z0 ≠ 0 := mul_ne_zero hz1 (star_ne_zero.mpr hz0)
  have hDiff0 : (star (F.u0p 1) * F.u0p 0 - star (F.u0m 1) * F.u0m 0) / 2 = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp hEval).resolve_left hZne)).resolve_right hG0_uv)
  have hEqProd : star (F.u0p 1) * F.u0p 0 = star (F.u0m 1) * F.u0m 0 :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hDiff0).resolve_right (by norm_num))
  have hNorm0p : star (F.u0p 0) * F.u0p 0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hNorm0m : star (F.u0m 0) * F.u0m 0 = ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hNorm1p : star (F.u0p 1) * F.u0p 1 = ((1 - ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
    have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two, hNorm0p] at h
    rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
  have hNorm1m : star (F.u0m 1) * F.u0m 1 = ((1 - ‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
    have h := F.hu0m; simp only [vecIP, Fin.sum_univ_two, hNorm0m] at h
    rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination h
  have hSt : F.u0p 1 * star (F.u0p 0) = F.u0m 1 * star (F.u0m 0) := by
    have h := congrArg star hEqProd
    simpa only [star_mul', star_star, mul_comm] using h
  have hIP_sq : star (vecIP F.u0p F.u0m) * vecIP F.u0p F.u0m = 1 := by
    simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]
    have hC1 : F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1) =
        ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
      calc F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1)
          = (star (F.u0p 1) * F.u0p 0) * (star (F.u0m 0) * F.u0m 1) := by ring
        _ = (star (F.u0m 1) * F.u0m 0) * (star (F.u0m 0) * F.u0m 1) := by rw [hEqProd]
        _ = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 1) * F.u0m 1) := by ring
        _ = ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
              rw [hNorm0m, hNorm1m, ← hBeta]; push_cast; ring
    have hC2 : F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0) =
        ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
      calc F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0)
          = (F.u0p 1 * star (F.u0p 0)) * (star (F.u0m 1) * F.u0m 0) := by ring
        _ = (F.u0m 1 * star (F.u0m 0)) * (star (F.u0m 1) * F.u0m 0) := by rw [hSt]
        _ = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 1) * F.u0m 1) := by ring
        _ = ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
              rw [hNorm0m, hNorm1m, ← hBeta]; push_cast; ring
    have h00 : F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0) =
        ((‖F.u0p 0‖ ^ 2 * ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      calc F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0)
          = (star (F.u0p 0) * F.u0p 0) * (star (F.u0m 0) * F.u0m 0) := by ring
        _ = ((‖F.u0p 0‖ ^ 2 * ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
              rw [hNorm0p, hNorm0m, ← hBeta]; push_cast; ring
    have h11 : F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1) =
        (((1 - ‖F.u0p 0‖ ^ 2) * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
      calc F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1)
          = (star (F.u0p 1) * F.u0p 1) * (star (F.u0m 1) * F.u0m 1) := by ring
        _ = (((1 - ‖F.u0p 0‖ ^ 2) * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) := by
              rw [hNorm1p, hNorm1m, ← hBeta]; push_cast; ring
    calc (F.u0p 0 * star (F.u0m 0) + F.u0p 1 * star (F.u0m 1)) *
          (star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1)
        = F.u0p 0 * star (F.u0m 0) * (star (F.u0p 0) * F.u0m 0) +
          F.u0p 0 * star (F.u0m 0) * (star (F.u0p 1) * F.u0m 1) +
          F.u0p 1 * star (F.u0m 1) * (star (F.u0p 0) * F.u0m 0) +
          F.u0p 1 * star (F.u0m 1) * (star (F.u0p 1) * F.u0m 1) := by ring
      _ = 1 := by rw [h00, hC1, hC2, h11]; push_cast; ring
  have hRe := congrArg Complex.re hIP_sq
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.one_re] at hRe
  nlinarith [norm_nonneg (vecIP F.u0p F.u0m)]

/-- **Antipodal `c0 = 1/2` `Wᴴ G0 W = -G0` Shifted Non-Bipartite Kill
(`beta_antipodal_c_half_negSymW_pop_kills_shifted`):**
Exact companion to `beta_antipodal_c_half_symW_pop_kills_shifted` (`Ge3Final`):
on ANY genuinely shifted (`∃ i, d0 i ≠ 0`) connected non-bipartite Hermitian involution
`G0 = diag(d0) + γ0 • H`, NO active `(β)` gate `g` at the antipodal `c0 = 1/2` corner with
`F.Wᴴ * G0 * F.W = -G0` satisfies `R0 ∈ InStrictB2L H` and `POP(g, k) ∈ InStrictB2L H`!
(Proof: `Wᴴ` swaps `Pp ↔ Pm`, so `POP(g, k)` STILL commutes with `G0`! The exact same 5-line
`Tr(Q)`/`Tr(Q^2)` identity forces `⟨vp_k | Wᴴ vm_k⟩ = 0` and `⟨vm_k | Wᴴ vp_k⟩ = 0` for ALL `k`,
making `R0` zero on the entire diagonal, contradicting `R0 = z • G0` at the shifted vertex `d0 i ≠ 0`!) -/
theorem beta_antipodal_c_half_negSymW_pop_kills_shifted
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (hShift : ∃ i : M, d0 i ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hHalf : ‖F.u0p 0‖ ^ 2 = 1 / 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hW_neg : F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = -(Matrix.diagonal d0 + γ0 • H))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (_hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpAddPm : Pp + Pm = 1 := invSectorP_add_eq_one G0
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hWh_G0 : F.Wᴴ * G0 = -(G0 * F.Wᴴ) := by
    calc F.Wᴴ * G0 = F.Wᴴ * G0 * (F.W * F.Wᴴ) := by rw [F.hW_r, Matrix.mul_one]
      _ = (F.Wᴴ * G0 * F.W) * F.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = -(G0 * F.Wᴴ) := by rw [hW_neg, Matrix.neg_mul]
  have hWh_Pp : F.Wᴴ * Pp = Pm * F.Wᴴ := by
    simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hWh_G0, sub_eq_add_neg, Matrix.neg_mul]
  have hWh_Pm : F.Wᴴ * Pm = Pp * F.Wᴴ := by
    simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hWh_G0, sub_neg_eq_add]
  have hIP0 : vecIP F.u0p F.u0m = 0 := by
    have hNorm0p : star (F.u0p 0) * F.u0p 0 = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hHalf]
    have hNorm1p : star (F.u0p 1) * F.u0p 1 = ((1 / 2 : ℝ) : ℂ) := by
      have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two, hNorm0p] at h
      push_cast at h ⊢; linear_combination h
    have h0ne : F.u0p 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hNorm0p; norm_num at hNorm0p
    have h1 : F.u0p 0 * vecIP F.u0p F.u0m =
        (star (F.u0p 0) * F.u0p 0) * F.u0m 0 + (star (F.u0p 1) * F.u0p 0) * F.u0m 1 := by
      simp only [vecIP, Fin.sum_univ_two]; ring
    have h3 : star (F.u0p 1) * (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0) = 0 := by rw [hAnti, mul_zero]
    have h4 : F.u0p 0 * vecIP F.u0p F.u0m = 0 := by
      calc F.u0p 0 * vecIP F.u0p F.u0m
          = ((1 / 2 : ℝ) : ℂ) * F.u0m 0 + star (F.u0p 1) * F.u0p 0 * F.u0m 1 := by rw [h1, hNorm0p]
        _ = (star (F.u0p 1) * F.u0p 1) * F.u0m 0 + star (F.u0p 1) * F.u0p 0 * F.u0m 1 := by rw [hNorm1p]
        _ = star (F.u0p 1) * (F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0) := by ring
        _ = 0 := h3
    exact (mul_eq_zero.mp h4).resolve_left h0ne
  -- 2. Express `POP(g, k)` using `vp k, vm k, Wᴴ (vp k) ∈ Pm, Wᴴ (vm k) ∈ Pp`:
  let vp : M → M → ℂ := fun k m => star ((F.V0 * Pp) k m)
  let vm : M → M → ℂ := fun k m => star ((F.V0 * Pm) k m)
  let wp : M → M → ℂ := fun k m => star ((F.V0 * Pp * F.W) k m)
  let wm : M → M → ℂ := fun k m => star ((F.V0 * Pm * F.W) k m)
  have hCol0 : ∀ k : M,
      ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
      ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) =
      ketBra (vp k) (vp k) + ketBra (vm k) (vm k) := by
    intro k; ext i j
    simp only [Matrix.add_apply, ketBra_apply_zw, F.hBlk0, Matrix.smul_apply, smul_eq_mul, vp, vm,
      star_add, star_mul', star_star]
    have hp := F.hu0p; have hm := F.hu0m
    have hIPs : star (vecIP F.u0p F.u0m) = 0 := by rw [hIP0, star_zero]
    simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star] at hp hm hIP0 hIPs
    linear_combination
      (star ((F.V0 * Pp) k i) * (F.V0 * Pp) k j) * hp +
      (star ((F.V0 * Pm) k i) * (F.V0 * Pm) k j) * hm +
      (star ((F.V0 * Pp) k i) * (F.V0 * Pm) k j) * hIP0 +
      (star ((F.V0 * Pm) k i) * (F.V0 * Pp) k j) * hIPs
  have hCol1 : ∀ k : M,
      ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
      ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
      ketBra (wp k) (wp k) + ketBra (wm k) (wm k) := by
    intro k; ext i j
    simp only [Matrix.add_apply, ketBra_apply_zw, F.hBlk1, Matrix.smul_apply, smul_eq_mul,
      orthQubitVec_0, orthQubitVec_1, wp, wm, star_add, star_mul', star_neg, star_star, neg_mul]
    have hp := F.hu0p; have hm := F.hu0m
    have hIPs : star (vecIP F.u0p F.u0m) = 0 := by rw [hIP0, star_zero]
    simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star] at hp hm hIP0 hIPs
    linear_combination
      (star ((F.V0 * Pp * F.W) k i) * (F.V0 * Pp * F.W) k j) * hp +
      (star ((F.V0 * Pm * F.W) k i) * (F.V0 * Pm * F.W) k j) * hm +
      (star ((F.V0 * Pp * F.W) k i) * (F.V0 * Pm * F.W) k j) * hIPs +
      (star ((F.V0 * Pm * F.W) k i) * (F.V0 * Pp * F.W) k j) * hIP0
  have hW_Pp : F.W * Pp = Pm * F.W := by
    have h := congrArg Matrix.conjTranspose hWh_Pm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have h' : Pmᴴ * F.W = F.W * Ppᴴ := h
    rw [hPp_h, hPm_h] at h'; exact h'.symm
  have hW_Pm : F.W * Pm = Pp * F.W := by
    have h := congrArg Matrix.conjTranspose hWh_Pp
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have h' : Ppᴴ * F.W = F.W * Pmᴴ := h
    rw [hPp_h, hPm_h] at h'; exact h'.symm
  have hMatMulKet : ∀ (A : CMatrix M M) (u : M → ℂ), A * ketBra u u = ketBra (A.mulVec u) u := fun A u => by
    ext i j; simp only [Matrix.mul_apply, ketBra_apply_zw, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hKetMulMat : ∀ (A : CMatrix M M) (u : M → ℂ), ketBra u u * A = ketBra u (Aᴴ.mulVec u) := fun A u => by
    ext i j
    simp only [Matrix.mul_apply, ketBra_apply_zw, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hEig : ∀ (A P : CMatrix M M) (hPh : Pᴴ = P) (hAP : A * P = A) (k : M),
      P.mulVec (fun m => star (A k m)) = (fun m => star (A k m)) := by
    intro A P hPh hAP k; ext i
    have h1 := congrFun (congrFun hAP k) i
    simp only [Matrix.mulVec, dotProduct]
    have h2 : ∑ j : M, P i j * star (A k j) = star (∑ j : M, A k j * P j i) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hH := congrFun (congrFun hPh i) j; simp only [Matrix.conjTranspose_apply] at hH
      rw [star_mul', hH, mul_comm]
    rw [h2]; exact congrArg star (by simpa [Matrix.mul_apply] using h1)
  have hPp_vp : ∀ k, Pp.mulVec (vp k) = vp k := fun k =>
    hEig (F.V0 * Pp) Pp hPp_h (by rw [Matrix.mul_assoc, hPp2]) k
  have hPm_vm : ∀ k, Pm.mulVec (vm k) = vm k := fun k =>
    hEig (F.V0 * Pm) Pm hPm_h (by rw [Matrix.mul_assoc, hPm2]) k
  have hPm_wp : ∀ k, Pm.mulVec (wp k) = wp k := fun k =>
    hEig (F.V0 * Pp * F.W) Pm hPm_h (by
      calc F.V0 * Pp * F.W * Pm = F.V0 * Pp * (F.W * Pm) := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (Pp * Pp) * F.W := by rw [hW_Pm]; simp only [Matrix.mul_assoc]
        _ = F.V0 * Pp * F.W := by rw [hPp2]) k
  have hPp_wm : ∀ k, Pp.mulVec (wm k) = wm k := fun k =>
    hEig (F.V0 * Pm * F.W) Pp hPp_h (by
      calc F.V0 * Pm * F.W * Pp = F.V0 * Pm * (F.W * Pp) := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (Pm * Pm) * F.W := by rw [hW_Pp]; simp only [Matrix.mul_assoc]
        _ = F.V0 * Pm * F.W := by rw [hPm2]) k
  -- 3. For EVERY `k : M`, `⟨vp k | wm k⟩ = 0` and `⟨vm k | wp k⟩ = 0` → `R0 k k = 0`!
  have hR0_diag0 : ∀ k : M, (gBlk g 0 0 * (gBlk g 0 1)ᴴ) k k = 0 := by
    intro k
    let PopK : CMatrix M M :=
      (p0 : ℂ) • (ketBra (vp k) (vp k) + ketBra (vm k) (vm k)) +
      (p1 : ℂ) • (ketBra (wp k) (wp k) + ketBra (wm k) (wm k))
    have hPopK_L : InStrictB2L H PopK := by
      simpa only [PopK, hCol0 k, hCol1 k] using hPop k
    have hPm_vp : Pm.mulVec (vp k) = 0 := by rw [← hPp_vp k, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
    have hPp_vm : Pp.mulVec (vm k) = 0 := by rw [← hPm_vm k, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
    have hPp_wp : Pp.mulVec (wp k) = 0 := by rw [← hPm_wp k, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
    have hPm_wm : Pm.mulVec (wm k) = 0 := by rw [← hPp_wm k, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
    have hCommG0 : G0 * PopK = PopK * G0 := by
      have hG0_ket : ∀ (u : M → ℂ) (s : ℂ), G0.mulVec u = s • u →
          G0 * ketBra u u = s • ketBra u u ∧ ketBra u u * G0 = star s • ketBra u u := fun u s hs =>
        ⟨by rw [hMatMulKet, hs]; ext i j; simp [ketBra_apply_zw]; ring,
         by rw [hKetMulMat, hG0_herm.eq, hs]; ext i j; simp [ketBra_apply_zw, star_mul']; ring⟩
      have h1 := hG0_ket (vp k) 1 (by rw [← hPpSubPm, Matrix.sub_mulVec, hPp_vp k, hPm_vp, sub_zero, one_smul])
      have h2 := hG0_ket (vm k) (-1) (by rw [← hPpSubPm, Matrix.sub_mulVec, hPp_vm, hPm_vm k, zero_sub, neg_one_smul])
      have h3 := hG0_ket (wp k) (-1) (by rw [← hPpSubPm, Matrix.sub_mulVec, hPp_wp, hPm_wp k, zero_sub, neg_one_smul])
      have h4 := hG0_ket (wm k) 1 (by rw [← hPpSubPm, Matrix.sub_mulVec, hPp_wm k, hPm_wm, sub_zero, one_smul])
      simp only [PopK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, star_one, star_neg]
    obtain ⟨c0, α0, hEq⟩ := comm_G0_in_L_forces_scalar_plus_G0 H hDiag hConn d0 γ0 hγ0
      PopK hPopK_L hCommG0.symm
    have hZ : ∀ u : M → ℂ, ketBra (0 : M → ℂ) u = 0 := fun u => by ext i j; simp [ketBra_apply_zw]
    have hQp : (p0 : ℂ) • ketBra (vp k) (vp k) + (p1 : ℂ) • ketBra (wm k) (wm k) = (c0 + α0) • Pp := by
      have hProj := congrArg (fun X => Pp * X) hEq
      dsimp only at hProj
      have hPp_G0 : Pp * G0 = Pp := by rw [← hPpSubPm, Matrix.mul_sub, hPp2, hPpPm, sub_zero]
      have hL : Pp * PopK = (p0 : ℂ) • ketBra (vp k) (vp k) + (p1 : ℂ) • ketBra (wm k) (wm k) := by
        simp only [PopK, Matrix.mul_add, Matrix.mul_smul, hMatMulKet, hPp_vp k, hPp_vm, hPp_wp,
          hPp_wm k, hZ, add_zero, zero_add]
      rw [hL, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hPp_G0, ← add_smul] at hProj
      exact hProj
    have hQm : (p0 : ℂ) • ketBra (vm k) (vm k) + (p1 : ℂ) • ketBra (wp k) (wp k) = (c0 - α0) • Pm := by
      have hProj := congrArg (fun X => Pm * X) hEq
      dsimp only at hProj
      have hPm_G0 : Pm * G0 = -Pm := by rw [← hPpSubPm, Matrix.mul_sub, hPmPp, hPm2, zero_sub]
      have hL : Pm * PopK = (p0 : ℂ) • ketBra (vm k) (vm k) + (p1 : ℂ) • ketBra (wp k) (wp k) := by
        simp only [PopK, Matrix.mul_add, Matrix.mul_smul, hMatMulKet, hPm_vp, hPm_vm k, hPm_wp k,
          hPm_wm, hZ, add_zero, zero_add]
      rw [hL, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hPm_G0,
        smul_neg, ← sub_eq_add_neg, ← sub_smul] at hProj
      exact hProj
    have hOrthP : ∑ m : M, star (vp k m) * wm k m = 0 :=
      sector_rank2_pop_orth_zw Pp hPp_h hPp2 hTrPp p0 p1 hp0 hp1 (vp k) (wm k) (c0 + α0) hQp
    have hOrthM : ∑ m : M, star (vm k m) * wp k m = 0 :=
      sector_rank2_pop_orth_zw Pm hPm_h hPm2 hTrPm p0 p1 hp0 hp1 (vm k) (wp k) (c0 - α0) hQm
    have hT1 : (F.V0 * Pp * (F.V0 * Pp * F.W)ᴴ) k k = 0 := by
      have h0 : F.V0 * Pp * (F.V0 * Pp * F.W)ᴴ = 0 := by
        calc F.V0 * Pp * (F.V0 * Pp * F.W)ᴴ
            = F.V0 * Pp * F.Wᴴ * Pp * F.V0ᴴ := by
                simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
          _ = F.V0 * (Pp * Pm) * F.Wᴴ * F.V0ᴴ := by
                rw [Matrix.mul_assoc (F.V0 * Pp) F.Wᴴ Pp, hWh_Pp]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [h0]; rfl
    have hT4 : (F.V0 * Pm * (F.V0 * Pm * F.W)ᴴ) k k = 0 := by
      have h0 : F.V0 * Pm * (F.V0 * Pm * F.W)ᴴ = 0 := by
        calc F.V0 * Pm * (F.V0 * Pm * F.W)ᴴ
            = F.V0 * Pm * F.Wᴴ * Pm * F.V0ᴴ := by
                simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
          _ = F.V0 * (Pm * Pp) * F.Wᴴ * F.V0ᴴ := by
                rw [Matrix.mul_assoc (F.V0 * Pm) F.Wᴴ Pm, hWh_Pm]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPmPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [h0]; rfl
    have hT2 : (F.V0 * Pp * (F.V0 * Pm * F.W)ᴴ) k k = 0 := by
      rw [Matrix.mul_apply]
      simpa only [Matrix.conjTranspose_apply, vp, wm, star_star] using hOrthP
    have hT3 : (F.V0 * Pm * (F.V0 * Pp * F.W)ᴴ) k k = 0 := by
      rw [Matrix.mul_apply]
      simpa only [Matrix.conjTranspose_apply, vm, wp, star_star] using hOrthM
    rw [F.hBlk0 0, F.hBlk1 0]
    change ((F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm)) *
      (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W))ᴴ) k k = 0
    simp only [orthQubitVec_0, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hT1, hT2, hT3, hT4, mul_zero, add_zero]
  have hR0_sq : (gBlk g 0 0 * (gBlk g 0 1)ᴴ)ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) =
      ((1 / 4 : ℝ) : ℂ) • 1 := by
    have hU := (beta_adj_grams_unitary_scaled G0 hG0_herm hG0_sq g hgl hgr F hAct hBeta).2.1
    rw [hHalf] at hU
    have hQ : (((1 / 2 : ℝ) * (1 - 1 / 2) : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rwa [hQ] at hU
  have h2R0_unit : ((2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ))ᴴ *
      ((2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ)) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR0_sq, smul_smul]
    norm_num
  have h2R0_L : InStrictB2L H ((2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ)) := by
    rcases hRow01_L with ⟨δ, c0, hEq⟩
    refine ⟨fun i => 2 * δ i, 2 * c0, ?_⟩
    rw [hEq, smul_add, smul_smul]; congr 1; ext i j
    by_cases hij : i = j <;> simp [hij]
  rcases h2R0_L with ⟨δ, γ, hEq⟩
  have hδ0 : ∀ i : M, δ i = 0 := by
    intro i
    have hi := congrFun (congrFun hEq i) i
    simp only [Matrix.smul_apply, hR0_diag0 i, smul_eq_mul, mul_zero, Matrix.add_apply,
      Matrix.diagonal_apply_eq, hDiag i, add_zero] at hi
    exact hi.symm
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hZ : (2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ) = 0 := by
      rw [hEq, h0, zero_smul, add_zero]
      ext i j; by_cases hij : i = j <;> simp [hij, hδ0]
    rw [hZ, Matrix.mul_zero] at h2R0_unit
    have h1 := congrFun (congrFun h2R0_unit a) a; simp at h1
  -- So `γ • H` is unitary (`(γ • H)ᴴ * (γ • H) = 1`), hence `(|γ|^2) • (H * H) = 1`!
  -- Wait: since `H` is Hermitian, `(γ • H) * (γ • H) = (γ / star γ) • 1` — i.e., `(z • H)^2 = 1`
  -- with zero diagonal! By `nonbipartite_comp_involution_unique_on_J`, `d0 i = 0` for all `i`,
  -- contradicting `hShift : ∃ i, d0 i ≠ 0`!
  have hNormγ : star γ * γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hH_sq : ((‖γ‖ : ℂ) • H) * ((‖γ‖ : ℂ) • H) = 1 := by
    have hEq' : (2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ) = γ • H := by
      rw [hEq]; ext i j; by_cases hij : i = j <;> simp [hij, hδ0]
    rw [hEq', Matrix.conjTranspose_smul, hH.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hNormγ] at h2R0_unit
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simpa [pow_two] using h2R0_unit
  have hNormγ_ne : (‖γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne)
  have hG1_sq : (Matrix.diagonal (fun _ : M => (0 : ℂ)) + (‖γ‖ : ℂ) • H) *
      (Matrix.diagonal (fun _ : M => (0 : ℂ)) + (‖γ‖ : ℂ) • H) = 1 := by
    simpa [Matrix.diagonal_zero] using hH_sq
  have hUniq := nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
    (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 (fun _ => 0) γ0 (‖γ‖ : ℂ)
    hγ0 hNormγ_ne hG0_sq hG1_sq
  obtain ⟨i0, hi0⟩ := hShift
  rcases hUniq with ⟨_, hdEq⟩ | ⟨_, hdNeg⟩
  · exact hi0 (hdEq i0 trivial).symm
  · exact hi0 (by have h0 := hdNeg i0 trivial; simp at h0; exact h0)

/-- **Raw Two-Site Conjugation Block Formula (`twoSite_active_conj_blocks_in_L`):**
Directly from `ctx.hAnn (localLiftA g * localLiftB h)` with diagonal `ω = diag(w)`:
for ALL `a1', a2', b1', b2' : Qubit`, the conjugated mediator sum lies in `InStrictB2L H`. -/
theorem twoSite_active_conj_blocks_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (a1' a2' b1' b2' : Qubit) :
    InStrictB2L H
      ((gBlk h b2' 0)ᴴ *
          ((w (0, 0) : ℂ) • ((gBlk g a2' 0)ᴴ * gBlk g a1' 0) +
           (w (1, 0) : ℂ) • ((gBlk g a2' 1)ᴴ * gBlk g a1' 1)) * gBlk h b1' 0 +
       (gBlk h b2' 1)ᴴ *
          ((w (0, 1) : ℂ) • ((gBlk g a2' 0)ᴴ * gBlk g a1' 0) +
           (w (1, 1) : ℂ) • ((gBlk g a2' 1)ᴴ * gBlk g a1' 1)) * gBlk h b1' 1) := by
  have hQ_L : InStrictB2L H
      (∑ b : Qubit, (gBlk h b2' b)ᴴ *
        (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2' a)ᴴ * gBlk g a1' a)) * gBlk h b1' b) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    have hProd : localLiftA g * localLiftB h ∈ ctx.G := ctx.hG_mul _ hg _ hh
    have hAnn := (ctx.hAnn _ hProd X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
    have hE := congrFun (congrFun hAnn (a1', b1')) (a2', b2')
    rwa [hω_diag, partialTraceRight_localLiftA_mul_localLiftB_diag_entry w g h X a1' b1' a2' b2'] at hE
  simpa only [Fin.sum_univ_two] using hQ_L

/-- **Universal Two-Site `V0` Lock (`twoSite_active_beta_V0_conj_in_L`):**
Whenever site A supplies ANY Gram pair `M0 = α0 • 1 + β0 • G_A`, `M1 = α1 • 1 + β1 • G_A`
(from EITHER an active `(α)` OR an active `(β)` gate `g`!) and site B has a `g_beta`-type gate `h`
(`h00 = c0 • V0`, `h01 = c1 • (V0 * G_A * W)`) satisfying the exact conjugation symmetry
`Wᴴ * G_A * (V0ᴴ * G_A * V0) * G_A * W = sW • (V0ᴴ * G_A * V0)` (which holds with `sW = 1` for
`betaV0 = blockDiag2 1 matY2`, `betaW = blockDiag2 (-matY2) (-matY2)` on EVERY `weightedSignedC4H cs sn`!),
two-site `ctx.hAnn (localLiftA g * localLiftB h)` IMMEDIATELY forces **`V0ᴴ * G_A * V0 ∈ InStrictB2L H`**! -/
theorem twoSite_active_beta_V0_conj_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (G_A : CMatrix (Qubit × B) (Qubit × B)) (hGA_sq : G_A * G_A = 1) (hGA_herm : G_A.IsHermitian)
    (a1' a2' : Qubit)
    (α0 β0 α1 β1 : ℂ)
    (hM0 : (w (0, 0) : ℂ) • ((gBlk g a2' 0)ᴴ * gBlk g a1' 0) +
           (w (1, 0) : ℂ) • ((gBlk g a2' 1)ᴴ * gBlk g a1' 1) = α0 • 1 + β0 • G_A)
    (hM1 : (w (0, 1) : ℂ) • ((gBlk g a2' 0)ᴴ * gBlk g a1' 0) +
           (w (1, 1) : ℂ) • ((gBlk g a2' 1)ᴴ * gBlk g a1' 1) = α1 • 1 + β1 • G_A)
    (V0 W : CMatrix (Qubit × B) (Qubit × B)) (hV0_l : V0ᴴ * V0 = 1) (hW_l : Wᴴ * W = 1)
    (c0 c1 sW : ℂ)
    (hH00 : gBlk h 0 0 = c0 • V0)
    (hH01 : gBlk h 0 1 = c1 • (V0 * G_A * W))
    (hSymConj : Wᴴ * G_A * (V0ᴴ * G_A * V0) * G_A * W = sW • (V0ᴴ * G_A * V0))
    (hCoeffNe : star c0 * c0 * β0 + star c1 * c1 * β1 * sW ≠ 0) :
    InStrictB2L H (V0ᴴ * G_A * V0) := by
  have hQ_L := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω_diag g h hg hh a1' a2' 0 0
  rw [hM0, hM1, hH00, hH01] at hQ_L
  have hT0 : (c0 • V0)ᴴ * (α0 • 1 + β0 • G_A) * (c0 • V0) =
      (star c0 * c0 * α0) • (1 : CMatrix (Qubit × B) (Qubit × B)) +
      (star c0 * c0 * β0) • (V0ᴴ * G_A * V0) := by
    simp only [Matrix.conjTranspose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, hV0_l]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hT1 : (c1 • (V0 * G_A * W))ᴴ * (α1 • 1 + β1 • G_A) * (c1 • (V0 * G_A * W)) =
      (star c1 * c1 * α1) • (1 : CMatrix (Qubit × B) (Qubit × B)) +
      (star c1 * c1 * β1 * sW) • (V0ᴴ * G_A * V0) := by
    have hUnit1 : (V0 * G_A * W)ᴴ * (V0 * G_A * W) = 1 := by
      calc (V0 * G_A * W)ᴴ * (V0 * G_A * W)
          = Wᴴ * G_A * (V0ᴴ * V0) * G_A * W := by
              simp only [Matrix.conjTranspose_mul, hGA_herm.eq, Matrix.mul_assoc]
        _ = Wᴴ * (G_A * G_A) * W := by rw [hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hGA_sq, Matrix.mul_one, hW_l]
    have hConj1 : (V0 * G_A * W)ᴴ * G_A * (V0 * G_A * W) = sW • (V0ᴴ * G_A * V0) := by
      calc (V0 * G_A * W)ᴴ * G_A * (V0 * G_A * W)
          = Wᴴ * G_A * (V0ᴴ * G_A * V0) * G_A * W := by
              simp only [Matrix.conjTranspose_mul, hGA_herm.eq, Matrix.mul_assoc]
        _ = sW • (V0ᴴ * G_A * V0) := hSymConj
    simp only [Matrix.conjTranspose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, hUnit1, hConj1]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hT0, hT1] at hQ_L
  have hRearr :
      ((star c0 * c0 * α0) • (1 : CMatrix (Qubit × B) (Qubit × B)) +
       (star c0 * c0 * β0) • (V0ᴴ * G_A * V0)) +
      ((star c1 * c1 * α1) • (1 : CMatrix (Qubit × B) (Qubit × B)) +
       (star c1 * c1 * β1 * sW) • (V0ᴴ * G_A * V0)) =
      (star c0 * c0 * α0 + star c1 * c1 * α1) • (1 : CMatrix (Qubit × B) (Qubit × B)) +
      (star c0 * c0 * β0 + star c1 * c1 * β1 * sW) • (V0ᴴ * G_A * V0) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hRearr] at hQ_L
  rcases hQ_L with ⟨δ, c, hEq⟩
  let κ : ℂ := star c0 * c0 * β0 + star c1 * c1 * β1 * sW
  let μ : ℂ := star c0 * c0 * α0 + star c1 * c1 * α1
  refine ⟨fun i => κ⁻¹ * (δ i - μ), κ⁻¹ * c, ?_⟩
  have hSub : κ • (V0ᴴ * G_A * V0) = Matrix.diagonal (fun i => δ i - μ) + c • H := by
    have h1 := congrArg (fun X => X - μ • (1 : CMatrix (Qubit × B) (Qubit × B))) hEq
    dsimp only at h1
    change μ • (1 : CMatrix (Qubit × B) (Qubit × B)) + κ • (V0ᴴ * G_A * V0) - μ • 1 = _ at h1
    rw [add_sub_cancel_left] at h1
    rw [h1]; ext i j; by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hSc := congrArg (fun X => κ⁻¹ • X) hSub
  dsimp only at hSc
  rw [smul_smul, inv_mul_cancel₀ hCoeffNe, one_smul, smul_add, smul_smul] at hSc
  rw [hSc]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-! ### Section 3: Two-Column Passive Rigidity (Codex Finding 1), `(β)` Dichotomy & `v8` Upgraded Masters -/

/-- **Two-Column Passive Product-Local Rigidity (`unitary_passive_col0_and_adj_scalar_forces_productLocalA`):**
Clean repair for Codex `17:02Z` Finding 1 (`g = H ⊗ P_0 + (HZ) ⊗ P_1` counterexample):
col-0 scalar Grams (`B00ᴴ B00 = c0 • 1`, `B00ᴴ B10 = z • 1`) ALONE do not force `IsProductLocalA g`
because col-1 can flip phase across a coordinate projection `P_0, P_1`. Adding the scalar row-0
off-diagonal Gram `B00 * B01ᴴ = w • 1` (i.e. col-0 off-diagonal Gram of `gᴴ ∈ G_A`) UNCONDITIONALLY
forces ALL four blocks to be scalar multiples of the same unitary `V`, giving `IsProductLocalA g`! -/
theorem unitary_passive_col0_and_adj_scalar_forces_productLocalA
    {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (_hgr : g * gᴴ = 1)
    (c0 : ℝ) (hc0_pos : 0 < c0) (hc0_lt1 : c0 < 1)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1)
    (z w : ℂ)
    (h01_col : (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1)
    (h01_row : gBlk g 0 0 * (gBlk g 0 1)ᴴ = w • 1) :
    IsProductLocalA g := by
  by_cases hE : IsEmpty M
  · refine ⟨0, 0, ?_⟩; ext ⟨_, m⟩; exact hE.elim m
  haveI : Nonempty M := not_isEmpty_iff.mp hE
  let r0 : ℝ := Real.sqrt c0
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hc0_pos
  have hr0_sq : r0 ^ 2 = c0 := Real.sq_sqrt (le_of_lt hc0_pos)
  have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0_pos)
  have hc0_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
  let V : CMatrix M M := ((r0 : ℂ)⁻¹) • gBlk g 0 0
  have hVl : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h00]
    have hStar : star ((r0 : ℂ)⁻¹) = (r0 : ℂ)⁻¹ := by simp
    rw [hStar]
    have hProd : (r0 : ℂ)⁻¹ * ((r0 : ℂ)⁻¹ * (c0 : ℂ)) = 1 := by
      have hSqC : (r0 : ℂ) * (r0 : ℂ) = (c0 : ℂ) := by exact_mod_cast (by linarith [sq r0] : r0 * r0 = c0)
      rw [← hSqC]; field_simp [hr0_ne]
    rw [hProd, one_smul]
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hB00 : gBlk g 0 0 = (r0 : ℂ) • V := by
    simp only [V, smul_smul, mul_inv_cancel₀ hr0_ne, one_smul]
  have hB10 : gBlk g 1 0 = (z / (r0 : ℂ)) • V := by
    have h1 : Vᴴ * gBlk g 1 0 = (z / (r0 : ℂ)) • 1 := by
      simp only [V, Matrix.conjTranspose_smul, Matrix.smul_mul, h01_col, smul_smul]
      have hStar : star ((r0 : ℂ)⁻¹) = (r0 : ℂ)⁻¹ := by simp
      rw [hStar, div_eq_inv_mul]
    calc gBlk g 1 0 = (V * Vᴴ) * gBlk g 1 0 := by rw [hVr, Matrix.one_mul]
      _ = V * (Vᴴ * gBlk g 1 0) := by rw [Matrix.mul_assoc]
      _ = (z / (r0 : ℂ)) • V := by rw [h1, Matrix.mul_smul, Matrix.mul_one]
  have hB01 : gBlk g 0 1 = (star w / (r0 : ℂ)) • V := by
    have hAdj : gBlk g 0 1 * (gBlk g 0 0)ᴴ = star w • 1 := by
      have h := congrArg Matrix.conjTranspose h01_row
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using h
    have h1 : gBlk g 0 1 * Vᴴ = (star w / (r0 : ℂ)) • 1 := by
      simp only [V, Matrix.conjTranspose_smul, Matrix.mul_smul, hAdj, smul_smul]
      have hStar : star ((r0 : ℂ)⁻¹) = (r0 : ℂ)⁻¹ := by simp
      rw [hStar, div_eq_inv_mul]
    calc gBlk g 0 1 = gBlk g 0 1 * (Vᴴ * V) := by rw [hVl, Matrix.mul_one]
      _ = (gBlk g 0 1 * Vᴴ) * V := by rw [← Matrix.mul_assoc]
      _ = (star w / (r0 : ℂ)) • V := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
  -- Prove `z ≠ 0` from `g00ᴴ g00 + g10ᴴ g10 = 1` (since `c0 < 1`!):
  have hCol0Sum : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    have h := gBlk_col_gram_sum g hgl 0 0
    simpa only [Fin.sum_univ_two] using h
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h10_0 : gBlk g 1 0 = 0 := by rw [hB10, hz0, zero_div, zero_smul]
    rw [h00, h10_0, Matrix.mul_zero, add_zero] at hCol0Sum
    let m0 : M := Classical.arbitrary M
    have h1 := congrFun (congrFun hCol0Sum m0) m0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith
  have hCol01 : (gBlk g 0 0)ᴴ * gBlk g 0 1 + (gBlk g 1 0)ᴴ * gBlk g 1 1 = 0 := by
    have h := gBlk_col_gram_sum g hgl 0 1
    simpa only [Fin.sum_univ_two] using h
  have hB11 : gBlk g 1 1 = (-( (r0 : ℂ) * star w / star z )) • V := by
    have hStarR : star (r0 : ℂ) = (r0 : ℂ) := by simp
    have hsz_ne : star z ≠ 0 := star_ne_zero.mpr hz_ne
    have h1 : (star z / (r0 : ℂ)) • (Vᴴ * gBlk g 1 1) = (-(star w)) • 1 := by
      rw [hB00, hB01, hB10] at hCol01
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVl,
        hStarR, star_div₀] at hCol01
      have hCanc : (star w / (r0 : ℂ)) * (r0 : ℂ) = star w := div_mul_cancel₀ _ hr0_ne
      rw [hCanc] at hCol01
      have hEq : (star z / (r0 : ℂ)) • (Vᴴ * gBlk g 1 1) = -(star w • (1 : CMatrix M M)) :=
        eq_neg_of_add_eq_zero_right hCol01
      simpa only [neg_smul] using hEq
    have h2 : Vᴴ * gBlk g 1 1 = (-( (r0 : ℂ) * star w / star z )) • 1 := by
      have hsc := congrArg (fun X => ((r0 : ℂ) / star z) • X) h1
      dsimp only at hsc
      rw [smul_smul, smul_smul] at hsc
      have hL : ((r0 : ℂ) / star z) * (star z / (r0 : ℂ)) = 1 := by field_simp [hr0_ne, hsz_ne]
      have hR : ((r0 : ℂ) / star z) * (-star w) = -((r0 : ℂ) * star w / star z) := by
        field_simp [hsz_ne]
      rw [hL, one_smul, hR] at hsc; exact hsc
    calc gBlk g 1 1 = (V * Vᴴ) * gBlk g 1 1 := by rw [hVr, Matrix.one_mul]
      _ = V * (Vᴴ * gBlk g 1 1) := by rw [Matrix.mul_assoc]
      _ = (-( (r0 : ℂ) * star w / star z )) • V := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨![![(r0 : ℂ), star w / (r0 : ℂ)], ![z / (r0 : ℂ), -((r0 : ℂ) * star w / star z)]], V, ?_⟩
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  fin_cases a1 <;> fin_cases a2
  · simpa [gBlk, Matrix.kroneckerMap_apply] using congrFun (congrFun hB00 m1) m2
  · simpa [gBlk, Matrix.kroneckerMap_apply] using congrFun (congrFun hB01 m1) m2
  · simpa [gBlk, Matrix.kroneckerMap_apply] using congrFun (congrFun hB10 m1) m2
  · simpa [gBlk, Matrix.kroneckerMap_apply] using congrFun (congrFun hB11 m1) m2

/-- **4-Line Kill of Scalar `R0` under Diagonal `Wᴴ G0 W` (`beta_diagW_scalar_R0_false`):**
If an active `(β)` gate `g` on a Hermitian involution `G0` with a nonzero off-diagonal entry
`G0 u v ≠ 0` has `F.Wᴴ * G0 * F.W` diagonal, then `R0 = B00 * B01ᴴ` CANNOT be a scalar multiple
`z0 • 1` (since `-(V0 * D0 * Wᴴ * D1 * V0ᴴ) = z0 • 1` forces `W` to commute with `G0`, yielding
`Wᴴ G0 W = +G0`, contradicting `Wᴴ G0 W` diagonal at `(u, v)`!). -/
theorem beta_diagW_scalar_R0_false
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (u v : M) (huv : u ≠ v) (hG0_uv : G0 u v ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen G0 g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hWdiag : ∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0)
    (z0 : ℂ) (hR0 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • 1) :
    False := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hPpAddPm : Pp + Pm = 1 := invSectorP_add_eq_one G0
  have hPpSubPm : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hc0_pos : 0 < ‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) :=
    (beta_adj_grams_unitary_scaled G0 hG0_herm hG0_sq g hgl hgr F hAct hBeta).1
  have hNorm1_eq : ‖F.u0p 1‖ ^ 2 = ‖F.u0m 1‖ ^ 2 := by
    have hp := congrArg Complex.re F.hu0p; have hm := congrArg Complex.re F.hu0m
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hp hm
    linarith
  have hNorm1_val : ‖F.u0p 1‖ ^ 2 = 1 - ‖F.u0p 0‖ ^ 2 := by
    have hp := congrArg Complex.re F.hu0p
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hp
    linarith
  let D0 : CMatrix M M := F.u0p 0 • Pp + F.u0m 0 • Pm
  let D1 : CMatrix M M := F.u0p 1 • Pp + F.u0m 1 • Pm
  have hR0_exp : gBlk g 0 0 * (gBlk g 0 1)ᴴ = -(F.V0 * D0 * F.Wᴴ * D1 * F.V0ᴴ) := by
    rw [F.hBlk0 0, F.hBlk1 0]
    change (F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm)) *
      (orthQubitVec F.u0p 0 • (F.V0 * Pp * F.W) + orthQubitVec F.u0m 0 • (F.V0 * Pm * F.W))ᴴ = _
    simp only [orthQubitVec_0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, star_star, hPp_h, hPm_h,
      neg_smul, D0, D1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hD0_sq : D0ᴴ * D0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [D0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    have h1 : F.u0p 0 * star (F.u0p 0) = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h2 : F.u0m 0 * star (F.u0m 0) = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← hBeta]
    rw [h1, h2, ← smul_add, hPpAddPm]
  have hD1_sq : D1 * D1ᴴ = ((1 - ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [D1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    have h1 : star (F.u0p 1) * F.u0p 1 = ((1 - ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hNorm1_val]
    have h2 : star (F.u0m 1) * F.u0m 1 = ((1 - ‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← hNorm1_eq, hNorm1_val]
    rw [h1, h2, ← smul_add, hPpAddPm]
  -- Multiply `-(V0 * D0 * Wᴴ * D1 * V0ᴴ) = z0 • 1` on left by `D0ᴴ * V0ᴴ` and right by `V0 * D1ᴴ`:
  have hW_eq : ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • F.Wᴴ = (-z0) • (D0ᴴ * D1ᴴ) := by
    have hEq := hR0_exp.symm.trans hR0
    have h1 := congrArg (fun X => D0ᴴ * F.V0ᴴ * X * F.V0 * D1ᴴ) hEq
    dsimp only at h1
    have hL : D0ᴴ * F.V0ᴴ * (-(F.V0 * D0 * F.Wᴴ * D1 * F.V0ᴴ)) * F.V0 * D1ᴴ =
        -((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • F.Wᴴ := by
      have hP : D0ᴴ * F.V0ᴴ * (F.V0 * D0 * F.Wᴴ * D1 * F.V0ᴴ) * F.V0 * D1ᴴ =
          ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • F.Wᴴ := by
        calc D0ᴴ * F.V0ᴴ * (F.V0 * D0 * F.Wᴴ * D1 * F.V0ᴴ) * F.V0 * D1ᴴ
            = (D0ᴴ * (F.V0ᴴ * F.V0) * D0) * F.Wᴴ * (D1 * (F.V0ᴴ * F.V0) * D1ᴴ) := by
                simp only [Matrix.mul_assoc]
          _ = (D0ᴴ * D0) * F.Wᴴ * (D1 * D1ᴴ) := by simp only [F.hV0_l, Matrix.mul_one]
          _ = ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • F.Wᴴ := by
                rw [hD0_sq, hD1_sq]
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
                  smul_smul, Complex.ofReal_mul, mul_comm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_smul, hP]
    have hR : D0ᴴ * F.V0ᴴ * (z0 • (1 : CMatrix M M)) * F.V0 * D1ᴴ = z0 • (D0ᴴ * D1ᴴ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
    rw [hL, hR] at h1
    have h2 := congrArg Neg.neg h1
    simpa only [neg_neg, neg_smul] using h2
  -- Therefore `Wᴴ` commutes with `G0` (since `D0ᴴ * D1ᴴ` is a linear combination of `Pp, Pm`)!
  have hComm : F.Wᴴ * G0 = G0 * F.Wᴴ := by
    have hG_D : (D0ᴴ * D1ᴴ) * G0 = G0 * (D0ᴴ * D1ᴴ) := by
      have hPpG : Pp * G0 = Pp := by rw [← hPpSubPm, Matrix.mul_sub, hPp2, hPpPm, sub_zero]
      have hPmG : Pm * G0 = -Pm := by rw [← hPpSubPm, Matrix.mul_sub, hPmPp, hPm2, zero_sub]
      have hGPp : G0 * Pp = Pp := by rw [← hPpSubPm, Matrix.sub_mul, hPp2, hPmPp, sub_zero]
      have hGPm : G0 * Pm = -Pm := by rw [← hPpSubPm, Matrix.sub_mul, hPpPm, hPm2, zero_sub]
      simp only [D0, D1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hPp2, hPm2, hPpPm,
        hPmPp, smul_zero, add_zero, zero_add, hPpG, hPmG, hGPp, hGPm]
    have hκ : ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
    have hScaled : ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • (F.Wᴴ * G0) =
        ((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ) • (G0 * F.Wᴴ) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hW_eq, Matrix.smul_mul, Matrix.mul_smul, hG_D]
    have hInv := congrArg (fun X => (((‖F.u0p 0‖ ^ 2 * (1 - ‖F.u0p 0‖ ^ 2) : ℝ) : ℂ))⁻¹ • X) hScaled
    dsimp only at hInv
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul, one_smul] at hInv
  have hWGW : F.Wᴴ * G0 * F.W = G0 := by
    rw [hComm, Matrix.mul_assoc, F.hW_l, Matrix.mul_one]
  have h0 := hWdiag u v huv
  rw [hWGW] at h0
  exact hG0_uv h0

/-- **Complete Shifted Non-Bipartite `(β)` Branch Dichotomy
(`nonbipartite_shifted_active_beta_branch_dichotomy`):**
Combines `nonbipartite_shifted_beta_forces_symW_or_diagW` (`beta_col1_gram_forces_conjW_in_L`) with
exact `(R0, R1)` diagonal/non-diagonal classification: for EVERY active `(β)` gate `g` on a
connected non-bipartite shifted Hermitian involution `G0` with col-1 Gram in `InStrictB2L H`, EITHER:
1. **`F.Wᴴ * G0 * F.W = G0 ∨ F.Wᴴ * G0 * F.W = -G0`** (already discharges `HasSymWOrSameTypeAdj` AND kills shifted antipodal `c0 = 1/2`!), OR
2. **`F.Wᴴ * G0 * F.W` is diagonal AND BOTH `R0` and `R1` are non-diagonal** (already discharges `HasSymWOrSameTypeAdj` unconditionally!), OR
3. **`F.Wᴴ * G0 * F.W` is diagonal AND BOTH `R0` and `R1` are diagonal** (kills antipodal `c0 = 1/2 ∨ p0 = p1`!), OR
4. **`F.Wᴴ * G0 * F.W` is diagonal AND `(R0, R1)` is mixed (one diagonal, one non-diagonal)**! -/
theorem nonbipartite_shifted_active_beta_branch_dichotomy
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hCol1Off : InStrictB2L H ((gBlk g 0 1)ᴴ * gBlk g 1 1)) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    (F.Wᴴ * G0 * F.W = G0 ∨ F.Wᴴ * G0 * F.W = -G0) ∨
    ((∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0) ∧
     (∃ i j : M, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
     (∃ i j : M, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
    ((∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0) ∧
     (∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
     (∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) ∨
    ((∀ i j : M, i ≠ j → (F.Wᴴ * G0 * F.W) i j = 0) ∧
     (((∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
       (∃ i j : M, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
      ((∃ i j : M, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
       (∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)))) := by
  intro G0
  rcases nonbipartite_shifted_beta_forces_symW_or_diagW H hDiag hConn a b c hab hbc hca
      d0 γ0 hγ0 hG0_herm hG0_sq g F hAct hBeta hCol1Off with hWp | hWm | hWdiag
  · exact Or.inl (Or.inl hWp)
  · exact Or.inl (Or.inr hWm)
  · by_cases hR0d : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0
    · by_cases hR1d : ∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hWdiag, hR0d, hR1d⟩))
      · push_neg at hR1d; exact Or.inr (Or.inr (Or.inr ⟨hWdiag, Or.inl ⟨hR0d, hR1d⟩⟩))
    · by_cases hR1d : ∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0
      · push_neg at hR0d; exact Or.inr (Or.inr (Or.inr ⟨hWdiag, Or.inr ⟨hR0d, hR1d⟩⟩))
      · push_neg at hR0d hR1d; exact Or.inr (Or.inl ⟨hWdiag, hR0d, hR1d⟩)

/-- **Direct `max(r_+, r_-) ≥ 3` Active-`(α)` Kill (`ctx_nonbipartite_shifted_max_rank_ge3_no_active_alpha`):**
1-line corollary of `alpha_active_pop_forces_p_half`: whenever `(Tr Pp).re ≥ 2, (Tr Pm).re ≥ 2`
AND `3 ≤ (Tr Pp).re ∨ 3 ≤ (Tr Pm).re`, NO active `(α)` gate exists! -/
theorem ctx_nonbipartite_shifted_max_rank_ge3_no_active_alpha
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (hMax3 : (3 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re ∨
             (3 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAp : F.u0p 0 * F.u0p 1 = 0) (hAm : F.u0m 0 * F.u0m 1 = 0)
    (hWPp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWPm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ)
    (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  obtain ⟨_, _, hTp2, hTm2⟩ := alpha_active_pop_forces_p_half H hDiag hConn d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm g F hAct hAp hAm hWPp hWPm p0 p1 hp0 hp1 hpSum hPop
  rcases hMax3 with h3 | h3 <;> linarith

/-- **Direct Asymmetric-Weight Active-`(α)` Kill (`ctx_nonbipartite_shifted_asymmetric_no_active_alpha`):**
1-line corollary of `alpha_active_pop_forces_p_half`: whenever `p0 ≠ 1 / 2` (covering ALL asymmetric
marginals AND ALL `r = 1` pure `p0 = 1, p1 = 0` states!), NO active `(α)` gate exists! -/
theorem ctx_nonbipartite_shifted_asymmetric_no_active_alpha
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAp : F.u0p 0 * F.u0p 1 = 0) (hAm : F.u0m 0 * F.u0m 1 = 0)
    (hWPp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWPm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ)
    (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hpSum : p0 + p1 = 1) (hpNe : p0 ≠ 1 / 2)
    (hPop : ∀ k : M, InStrictB2L H
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False :=
  hpNe (alpha_active_pop_forces_p_half H hDiag hConn d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm
    g F hAct hAp hAm hWPp hWPm p0 p1 hp0 hp1 hpSum hPop).1

private theorem activeSliceFormGen_u0_norms_unique_zw
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP G0 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP G0 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F₁ F₂ : ActiveSliceFormGen G0 g) :
    ‖F₁.u0p 0‖ ^ 2 = ‖F₂.u0p 0‖ ^ 2 ∧ ‖F₁.u0m 0‖ ^ 2 = ‖F₂.u0m 0‖ ^ 2 := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idemp G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idemp G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth01 G0 hG0_sq
  have hPmPp : Pm * Pp = 0 := invSectorP_orth10 G0 hG0_sq
  have hGram : ∀ F : ActiveSliceFormGen G0 g,
      (gBlk g 0 0)ᴴ * gBlk g 0 0 =
        ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) • Pp + ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) • Pm := fun F => by
    have hV : ∀ X : CMatrix M M, F.V0ᴴ * (F.V0 * X) = X := fun X => by
      rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    rw [h00]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, hV, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, mul_comm (F.u0p 0), mul_comm (F.u0m 0),
      Complex.star_def, Complex.conj_mul', Complex.conj_mul', Complex.ofReal_pow, Complex.ofReal_pow]
  have hEq := (hGram F₁).symm.trans (hGram F₂)
  have hTrPp_ne : Matrix.trace Pp ≠ 0 := by intro h; rw [h] at hTrPp; norm_num at hTrPp
  have hTrPm_ne : Matrix.trace Pm ≠ 0 := by intro h; rw [h] at hTrPm; norm_num at hTrPm
  constructor
  · have h1 := congrArg (fun X => Matrix.trace (X * Pp)) hEq
    dsimp only at h1
    simp only [Matrix.add_mul, Matrix.smul_mul, hPp2, hPmPp, smul_zero, add_zero,
      Matrix.trace_smul, smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hTrPp_ne h1)
  · have h1 := congrArg (fun X => Matrix.trace (X * Pm)) hEq
    dsimp only at h1
    simp only [Matrix.add_mul, Matrix.smul_mul, hPm2, hPpPm, smul_zero, zero_add,
      Matrix.trace_smul, smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hTrPm_ne h1)

set_option maxHeartbeats 1200000 in
/-- **Upgraded Shifted Non-Bipartite Master Separability `v8`
(`ctx_nonbipartite_shifted_involution_literal_sep_v8`):**
Upgrades `ctx_nonbipartite_shifted_involution_literal_sep_v7` (`Ge3Final`) using Section 2's
3-Line Col-1 Gram Breakthrough (`beta_col1_gram_forces_conjW_in_L`), `Wᴴ G0 W = -G0` kill
(`beta_antipodal_c_half_negSymW_pop_kills_shifted`), and `nonbipartite_shifted_active_beta_branch_dichotomy`:
1. **ZERO `hExistsSymW` wrapper** for ALL active `(α)` gates, ALL `(β)` gates with `Wᴴ G0 W = ±G0`,
   AND ALL `(β)` gates with BOTH `R0, R1` non-diagonal!
2. **ZERO `hNoAntipodA`/`B` wrapper** for ALL `Wᴴ G0 W = +G0`, ALL `Wᴴ G0 W = -G0`, ALL `(diag, diag)`,
   AND ALL pure `R0 = z0 • G0, R1 = z1 • G0` cases on genuinely shifted `G0` (`∃ i, d0 i ≠ 0`)!
3. All remaining `(β)` micro-guards live strictly inside the `Wᴴ G0 W` diagonal branch (`hNoDiagWMixed`,
   `hNoDiagWAntipodBothNondiag` for nonzero scalar part at `c0 = 1/2` antipodal, and
   `hNoDiagDiagAsymAntipodA` for `(diag, diag)` asymmetric antipodal `c0 ≠ 1/2, p0 ≠ p1`)! -/
theorem ctx_nonbipartite_shifted_involution_literal_sep_v8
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
    (hShift : ∃ i : Qubit × B, d0 i ≠ 0)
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
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hNoDiagWMixedA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWMixedB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWAntipodBothNondiagA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk g 1 0 * (gBlk g 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagWAntipodBothNondiagB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk h 0 0 * (gBlk h 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk h 1 0 * (gBlk h 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagDiagAsymAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) →
        (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hab_ne : a ≠ b := fun h => hab (h ▸ hDiag b)
  have hG0_ab : G0 a b ≠ 0 := by
    simp only [G0, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab_ne, Matrix.smul_apply,
      smul_eq_mul, zero_add]
    exact mul_ne_zero hγ0 hab
  obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let A0B := Matrix.diagonal fun a => (w (a, 0) : ℂ)
  let A1B := Matrix.diagonal fun a => (w (a, 1) : ℂ)
  -- 1. AUTOMATICALLY discharge `hExistsSymW` for ALL `(α)`, ALL `Wᴴ G0 W = ±G0`, AND ALL both-non-diag `(β)`!
  have hExistsSymW_auto :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrSameTypeAdj G0 p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj G0 (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h) := by
    rintro ⟨g, hg, hActA⟩ _
    have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
    have hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0) := fun r s =>
      (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).1
    have hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1) := fun r s =>
      (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r).2
    have hAdj00 : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 0)ᴴ) :=
      (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 0 0).1
    have hAdj10 := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    obtain ⟨Fg, hIPg, _⟩ := nonbipartite_shifted_active_slice_normal_form H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr hGram0 hGram1 hActA
    by_cases hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2
    · -- Active `(β)`: apply `nonbipartite_shifted_active_beta_branch_dichotomy`!
      rcases nonbipartite_shifted_active_beta_branch_dichotomy H hDiag hConn a b c hab hbc hca
          d0 γ0 hγ0 hG0_herm hG0_sq g Fg hIPg hBeta (hGram1 0 1) with
        (hWp | hWm) | ⟨_, hR0ne, hR1ne⟩ | ⟨_, hR0d, hR1d⟩ | ⟨hWdiag, hMixed⟩
      · exact Or.inl ⟨g, hg, hActA, Or.inl ⟨Fg, 1, Or.inl rfl, by rw [hWp]; simp only [Complex.ofReal_one, one_smul]; rfl⟩⟩
      · exact Or.inl ⟨g, hg, hActA, Or.inl ⟨Fg, -1, Or.inr rfl, by rw [hWm]; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]; rfl⟩⟩
      · exact Or.inl ⟨g, hg, hActA, Or.inr (Or.inl ⟨hR0ne, hR1ne⟩)⟩
      · exact Or.inl ⟨g, hg, hActA, Or.inr (Or.inr ⟨hR0d, hR1d, fun F' hIP' hB' hAnti' =>
          hNoDiagDiagAsymAntipodA g hg hActA F' hIP' hB' hAnti' hR0d hR1d⟩)⟩
      · exact (hNoDiagWMixedA g hg hActA Fg hIPg hBeta hWdiag hMixed).elim
    · -- Active `(α)`: `nonbipartite_shifted_alpha_monomial` UNCONDITIONALLY supplies `Wᴴ G0 W = +G0`!
      have hNoBetaAll : ∀ F' : ActiveSliceFormGen G0 g, ‖F'.u0p 0‖ ^ 2 ≠ ‖F'.u0m 0‖ ^ 2 := by
        intro F'
        obtain ⟨hp, hm⟩ := activeSliceFormGen_u0_norms_unique_zw G0 hG0_herm hG0_sq hTrPp hTrPm g Fg F'
        rw [← hp, ← hm]; exact hBeta
      have hg2 : localLiftA (g * g) ∈ ctx.G := by
        rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg
      have hSq00_L : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0) :=
        (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 (g * g) hg2 0 0).1
      have hPopR : ∀ k : Qubit × B, InStrictB2LReal H
          ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                       ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
           (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                       ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
        intro k
        obtain ⟨hEq, hR⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
        rwa [← hEq]
      obtain ⟨F', _, hP0, hP1, _, _⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn
        a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr hGram0 hGram1 hAdj00
        hAdj10.1 hAdj10.2 hSq00_L p0 p1 hp0 hp1 hpSum hPopR hActA hNoBetaAll
      have hW_G0 : F'.Wᴴ * G0 * F'.W = (1 : ℂ) • G0 := by
        have hSub : F'.Wᴴ * G0 = G0 * F'.Wᴴ := by
          rw [← invSectorP_sub_eq G0, Matrix.mul_sub, Matrix.sub_mul, hP0, hP1]
        rw [hSub, Matrix.mul_assoc, F'.hW_l, Matrix.mul_one, one_smul]
      exact Or.inl ⟨g, hg, hActA, Or.inl ⟨F', 1, Or.inl rfl, hW_G0⟩⟩
  -- 2. AUTOMATICALLY discharge `hNoAntipodA` and `hNoAntipodB` for `Wᴴ G0 W = +G0`, `Wᴴ G0 W = -G0`,
  -- `(diag, diag)`, AND pure `R0 = z0 • G0 ∧ R1 = z1 • G0`!
  have hNoAntipodA_auto : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen G0 g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) → Fg.Wᴴ * G0 * Fg.W ≠ G0) → False := by
    intro g hg hActA Fg hIP hBeta hHalf _ hAnti hNotBothDiag hNotPlusW
    have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
    have hCol1Off : InStrictB2L H ((gBlk g 0 1)ᴴ * gBlk g 1 1) :=
      (localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
    have hAdj10 := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    have hPopC : ∀ k : Qubit × B, InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
      intro k
      obtain ⟨hEq, δ, c0, hL⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
      rw [hEq] at hL; exact ⟨fun i => (δ i : ℂ), (c0 : ℂ), hL⟩
    rcases nonbipartite_shifted_active_beta_branch_dichotomy H hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq g Fg hIP hBeta hCol1Off with
      (hWp | hWm) | ⟨hWdiag, hR0ne, hR1ne⟩ | ⟨_, hR0d, hR1d⟩ | ⟨hWdiag, hMixed⟩
    · exact hNotPlusW hShift hWp
    · exact beta_antipodal_c_half_negSymW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift g hgl hgr Fg hIP hBeta hHalf hAnti
        hWm hAdj10.1 p0 p1 hp0 hp1 hpSum hPopC
    · by_cases hPure0 : ∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • G0
      · by_cases hPure1 : ∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk g 1 0 * (gBlk g 1 1)ᴴ = z1 • G0
        · rcases hPure0 with ⟨z0, hz0, hR0eq⟩; rcases hPure1 with ⟨z1, hz1, hR1eq⟩
          exact nonbipartite_shifted_beta_diagW_both_nondiag_false G0 hG0_herm hG0_sq a b hab_ne
            hG0_ab g Fg hIP hBeta hWdiag z0 z1 hz0 hz1 hR0eq hR1eq
        · exact hNoDiagWAntipodBothNondiagA g hg hActA Fg hIP hBeta hHalf hAnti hWdiag hR0ne hR1ne (Or.inr hPure1)
      · exact hNoDiagWAntipodBothNondiagA g hg hActA Fg hIP hBeta hHalf hAnti hWdiag hR0ne hR1ne (Or.inl hPure0)
    · exact hNotBothDiag ⟨hR0d, hR1d⟩
    · exact hNoDiagWMixedA g hg hActA Fg hIP hBeta hWdiag hMixed
  have hNoAntipodB_auto : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen G0 h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) → Fh.Wᴴ * G0 * Fh.W ≠ G0) → False := by
    intro h hh hActB Fh hIP hBeta hHalf _ hAnti hNotBothDiag hNotPlusW
    have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
    have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
    have hCol1Off : InStrictB2L H ((gBlk h 0 1)ᴴ * gBlk h 1 1) :=
      (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 1 0).2
    have hAdj10 := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 1 0
    have hPopC : ∀ k : Qubit × B, InStrictB2L H
        (((w (0, 0) + w (1, 0) : ℝ) : ℂ) •
          (ketBra (fun m => star (gBlk h 0 0 k m)) (fun m => star (gBlk h 0 0 k m)) +
           ketBra (fun m => star (gBlk h 1 0 k m)) (fun m => star (gBlk h 1 0 k m))) +
         ((w (0, 1) + w (1, 1) : ℝ) : ℂ) •
          (ketBra (fun m => star (gBlk h 0 1 k m)) (fun m => star (gBlk h 0 1 k m)) +
           ketBra (fun m => star (gBlk h 1 1 k m)) (fun m => star (gBlk h 1 1 k m)))) := by
      intro k
      obtain ⟨hEq, δ, c0, hL⟩ := localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern
        (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hMargB h hh k
      rw [hEq] at hL; exact ⟨fun i => (δ i : ℂ), (c0 : ℂ), hL⟩
    rcases nonbipartite_shifted_active_beta_branch_dichotomy H hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq h Fh hIP hBeta hCol1Off with
      (hWp | hWm) | ⟨hWdiag, hR0ne, hR1ne⟩ | ⟨_, hR0d, hR1d⟩ | ⟨hWdiag, hMixed⟩
    · exact hNotPlusW hShift hWp
    · exact beta_antipodal_c_half_negSymW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift h hhl hhr Fh hIP hBeta hHalf hAnti
        hWm hAdj10.1 (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPopC
    · by_cases hPure0 : ∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk h 0 0 * (gBlk h 0 1)ᴴ = z0 • G0
      · by_cases hPure1 : ∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk h 1 0 * (gBlk h 1 1)ᴴ = z1 • G0
        · rcases hPure0 with ⟨z0, hz0, hR0eq⟩; rcases hPure1 with ⟨z1, hz1, hR1eq⟩
          exact nonbipartite_shifted_beta_diagW_both_nondiag_false G0 hG0_herm hG0_sq a b hab_ne
            hG0_ab h Fh hIP hBeta hWdiag z0 z1 hz0 hz1 hR0eq hR1eq
        · exact hNoDiagWAntipodBothNondiagB h hh hActB Fh hIP hBeta hHalf hAnti hWdiag hR0ne hR1ne (Or.inr hPure1)
      · exact hNoDiagWAntipodBothNondiagB h hh hActB Fh hIP hBeta hHalf hAnti hWdiag hR0ne hR1ne (Or.inl hPure0)
    · exact hNotBothDiag ⟨hR0d, hR1d⟩
    · exact hNoDiagWMixedB h hh hActB Fh hIP hBeta hWdiag hMixed
  exact ctx_nonbipartite_shifted_involution_literal_sep_v7 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB
    hExistsSymW_auto hNoAntipodA_auto hNoAntipodB_auto

/-- Direct PPT return of `ctx_nonbipartite_shifted_involution_literal_sep_v8`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v8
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
    (hShift : ∃ i : Qubit × B, d0 i ≠ 0)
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
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hNoDiagWMixedA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWMixedB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWAntipodBothNondiagA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk g 1 0 * (gBlk g 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagWAntipodBothNondiagB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk h 0 0 * (gBlk h 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk h 1 0 * (gBlk h 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagDiagAsymAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) →
        (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (ctx_nonbipartite_shifted_involution_literal_sep_v8 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift hKern w hw hω_diag B0 B1
    hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB
    hSixWordA hSixWordB hNoDiagWMixedA hNoDiagWMixedB hNoDiagWAntipodBothNondiagA
    hNoDiagWAntipodBothNondiagB hNoDiagDiagAsymAntipodA)

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v8`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v8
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
    (hShift : ∃ i : Qubit × B, d0 i ≠ 0)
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
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ))
    (hOneSitePassA : (∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0) →
      HasOneSitePassiveSepClosureA ctx)
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      HasOneSitePassiveSepClosureB ctx)
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hNoDiagWMixedA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWMixedB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
          (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0)) ∨
         ((∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) ∧
          (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0))) →
        False)
    (hNoDiagWAntipodBothNondiagA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk g 0 0 * (gBlk g 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk g 1 0 * (gBlk g 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagWAntipodBothNondiagB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        (∀ i j, i ≠ j → (Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W) i j = 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j ≠ 0) →
        (∃ i j, i ≠ j ∧ (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j ≠ 0) →
        (¬ (∃ z0 : ℂ, z0 ≠ 0 ∧ gBlk h 0 0 * (gBlk h 0 1)ᴴ = z0 • (Matrix.diagonal d0 + γ0 • H)) ∨
         ¬ (∃ z1 : ℂ, z1 ≠ 0 ∧ gBlk h 1 0 * (gBlk h 1 1)ᴴ = z1 • (Matrix.diagonal d0 + γ0 • H))) →
        False)
    (hNoDiagDiagAsymAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        (∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) →
        (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v8 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0
    hp1 hpSum hMargA word hMem ρM.matrix ρM.positive hOneSitePassA hOneSitePassB hSixWordA hSixWordB
    hNoDiagWMixedA hNoDiagWMixedB hNoDiagWAntipodBothNondiagA hNoDiagWAntipodBothNondiagB
    hNoDiagDiagAsymAntipodA

/-! ### Section 4: Common PPT-Summing Mixed Master (Codex Finding 3) & Component Support Laws -/

/-- `Classification.partialTranspose` distributes over finite sums of `Path × Path` matrices. -/
theorem classification_partialTranspose_sum {ι : Type*} (s : Finset ι) (f : ι → CMatrix Path Path) :
    Classification.partialTranspose (∑ r ∈ s, f r) =
      ∑ r ∈ s, Classification.partialTranspose (f r) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Classification.partialTranspose, Matrix.sum_apply]

/-- Finite sums of `PosSemidef` matrices are `PosSemidef`. -/
theorem posSemidef_finset_sum {ι : Type*} {M : Type*} [Fintype M]
    (s : Finset ι) (f : ι → CMatrix M M) (hf : ∀ r ∈ s, (f r).PosSemidef) :
    (∑ r ∈ s, f r).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : CMatrix M M).PosSemidef)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

/-- **Common PPT-Summing Mixed-Component Master (`ctx_strictB2_mixed_component_ppt_master`):**
Direct repair for Codex `17:02Z` Finding 3 (`PairsD2` interoperability):
uses `strictB2_componentPinch_eq` (`GraphDispatch.lean:227`) + `classification_partialTranspose_sum`
to compose:
- `|c| ≤ 2` components supplying **PPT directly** (exact `PairsD2Close` return type — ZERO
  `IsPSDProductSum` requirement on `|c| ≤ 2`!), AND
- `|c| ≥ 3` components supplying EITHER `IsCompLocalizedSectorMonomial` OR `IsPSDProductSum` OR PPT directly!
Returns FULL-SPACE PPT for ANY PSD mediator state `ρM` (including arbitrary cross-component coherences)! -/
theorem ctx_strictB2_mixed_component_ppt_master
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hSmallComp : ∀ r : GraphComp H hH,
      Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2 →
      (Classification.partialTranspose
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ))).PosSemidef)
    (hLargeComp : ∀ r : GraphComp H hH,
      3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} →
      (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
         (P_in P_out : S → CMatrix (Qubit × B) (Qubit × B)),
         (∑ s : S, P_in s = componentProj (compOf H hH) r) ∧
         (∀ s, (P_out s)ᴴ = P_out s) ∧
         (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
         IsCompLocalizedSectorMonomial P_in P_out W) ∨
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ)) ∨
      (Classification.partialTranspose
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ))).PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ))).PosSemidef := by
  rw [strictB2_componentPinch_eq ctx H hH hKern W hW ρM, classification_partialTranspose_sum]
  refine posSemidef_finset_sum Finset.univ _ fun r _ => ?_
  by_cases hCard : Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2
  · exact hSmallComp r hCard
  · have hGe3 : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} := by omega
    rcases hLargeComp r hGe3 with
      ⟨S, _, _, P_in, P_out, hPin_sum, hPout_h, hPout_o, hLoc⟩ | hSep | hPPT
    · rw [hω_diag]
      exact isPSDProductSum_ppt (componentBlock_fullword_localizedSectorMonomial_sep
        (compOf H hH) r P_in P_out hPin_sum hPout_h hPout_o W hLoc w hw ρM hρM)
    · exact isPSDProductSum_ppt hSep
    · exact hPPT

/-- **Direct `not_gie` Return of `ctx_strictB2_mixed_component_ppt_master`:**
Single unified `not_gie` assembly directly bridging `PairsD2Close` (`|c| ≤ 2`, PPT) and `|c| ≥ 3`
components for `HeadlineShadowGQuantumExclusion.lean`! -/
theorem ctx_strictB2_mixed_component_ppt_master_not_gie
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM.matrix) * Wᴴ))
    (hSmallComp : ∀ r : GraphComp H hH,
      Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2 →
      (Classification.partialTranspose
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM.matrix) * Wᴴ))).PosSemidef)
    (hLargeComp : ∀ r : GraphComp H hH,
      3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} →
      (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
         (P_in P_out : S → CMatrix (Qubit × B) (Qubit × B)),
         (∑ s : S, P_in s = componentProj (compOf H hH) r) ∧
         (∀ s, (P_out s)ᴴ = P_out s) ∧
         (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
         IsCompLocalizedSectorMonomial P_in P_out W) ∨
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM.matrix) * Wᴴ)) ∨
      (Classification.partialTranspose
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM.matrix) * Wᴴ))).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_strictB2_mixed_component_ppt_master ctx H hH hKern w hw hω_diag W hW ρM.matrix
    ρM.positive hSmallComp hLargeComp

/-- **Cross-Component Block-Diagonality of Any `InStrictB2L H` Operator (`inStrictB2L_cross_comp_zero`):**
Every matrix `A ∈ InStrictB2L H` vanishes identically between distinct connected components of `H`
(`compOf H hH i ≠ compOf H hH j → A i j = 0`). Applies immediately to BOTH two-site conjugated
Grams (`Uᴴ M U ∈ L_H`) AND compressed population matrices (`POP(g, k) ∈ L_H`).
(Note Codex `17:02Z` Finding 3 control: global-`H` conjugation alone allows equal-eigenvalue rotations
between components; localization requires population / single-component support probes.) -/
theorem inStrictB2L_cross_comp_zero
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (A : CMatrix M M) (hAL : InStrictB2L H A)
    (i j : M) (hne : compOf H hH i ≠ compOf H hH j) :
    A i j = 0 := by
  rcases hAL with ⟨d, c, rfl⟩
  have hij : i ≠ j := fun h => hne (congrArg (compOf H hH) h)
  simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul,
    H_eq_zero_across_comp H hH hne, mul_zero, add_zero]

/-! ### Section 5: Literal-`ctx` `r = 1` & `r = 2` Type II `|J| ≥ 3` Zero-Wrapper Assembly -/

/-- **Literal-`ctx` `r = 1` Pure `|00⟩⟨00|` Active-`(α)` Kill on `|J| ≥ 3`
(`ctx_strictB2_r1_ge3_no_active_alpha_A`):**
Direct 5-line corollary of `alpha_active_pop_forces_p_half` at `p0 = 1, p1 = 0`:
on ANY connected `|J| ≥ 3` Hermitian involution `G0 = diag(d0) + γ0 • H` (`Tr Pp ≥ 2, Tr Pm ≥ 2`),
when `ctx.ω.matrix = |00⟩⟨00|`, site A admits **ZERO active `(α)` gates**! -/
theorem ctx_strictB2_r1_ge3_no_active_alpha_A
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hω00 : ctx.ω.matrix = Matrix.diagonal (fun p : Path => if p = (0, 0) then (1 : ℂ) else 0))
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAp : F.u0p 0 * F.u0p 1 = 0) (hAm : F.u0m 0 * F.u0m 1 = 0)
    (hWPp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWPm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ) :
    False := by
  have hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then ((1 : ℝ) : ℂ) else ((0 : ℝ) : ℂ)) else 0 := by
    intro a1 a2
    simp only [matterMarginalA, hω00, Fin.sum_univ_two, Matrix.diagonal_apply, Prod.mk.injEq]
    fin_cases a1 <;> fin_cases a2 <;> simp
  have hPopA : ∀ k : Qubit × B, InStrictB2L H
      (((1 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                        ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       ((0 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                        ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, d, c0, hR⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern 1 0 hMargA g hg k
    rw [hEq] at hR; exact ⟨fun i => (d i : ℂ), (c0 : ℂ), hR⟩
  exact ctx_nonbipartite_shifted_asymmetric_no_active_alpha H hDiag hConn d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm g F hAct hAp hAm hWPp hWPm 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hPopA

/-- **Literal-`ctx` `r = 1` Pure `|00⟩⟨00|` Active-`(α)` Kill on Site `B`
(`ctx_strictB2_r1_ge3_no_active_alpha_B`):** Exact mirror on site `B`. -/
theorem ctx_strictB2_r1_ge3_no_active_alpha_B
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hω00 : ctx.ω.matrix = Matrix.diagonal (fun p : Path => if p = (0, 0) then (1 : ℂ) else 0))
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hAp : F.u0p 0 * F.u0p 1 = 0) (hAm : F.u0m 0 * F.u0m 1 = 0)
    (hWPp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWPm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
      invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ) :
    False := by
  have hMargB : ∀ b1 b2 : Qubit, matterMarginalB ctx.ω.matrix b1 b2 =
      if b1 = b2 then (if b1 = 0 then ((1 : ℝ) : ℂ) else ((0 : ℝ) : ℂ)) else 0 := by
    intro b1 b2
    simp only [matterMarginalB, hω00, Fin.sum_univ_two, Matrix.diagonal_apply, Prod.mk.injEq]
    fin_cases b1 <;> fin_cases b2 <;> simp
  have hPopB : ∀ k : Qubit × B, InStrictB2L H
      (((1 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk h 0 0 k m)) (fun m => star (gBlk h 0 0 k m)) +
                        ketBra (fun m => star (gBlk h 1 0 k m)) (fun m => star (gBlk h 1 0 k m))) +
       ((0 : ℝ) : ℂ) • (ketBra (fun m => star (gBlk h 0 1 k m)) (fun m => star (gBlk h 0 1 k m)) +
                        ketBra (fun m => star (gBlk h 1 1 k m)) (fun m => star (gBlk h 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, d, c0, hR⟩ := localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern 1 0 hMargB h hh k
    rw [hEq] at hR; exact ⟨fun i => (d i : ℂ), (c0 : ℂ), hR⟩
  exact ctx_nonbipartite_shifted_asymmetric_no_active_alpha H hDiag hConn d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm h F hAct hAp hAm hWPp hWPm 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hPopB

/-- **Literal-`ctx` `r = 2` Type II Non-Bipartite (`u0 = u1 = 0`) Triangle Kill
(`ctx_strictB2_r2_typeII_u0_u1_zero_nonbipartite_kill`):**
Direct literal-`QuantumContext` wiring from `ctx.hAnn` into `ctx_strictB2_r2_typeII_u0_u1_zero_bipartite_lock`
(`Ge3Unconditional.lean`): if a connected component `c : GraphComp H hH` contains a triangle
`(a, b, c')` (`H a b ≠ 0, H b c' ≠ 0, H c' a ≠ 0`), then NO `r = 2` Type II `u0 = u1 = 0` active
gate exists on component `c`! -/
theorem ctx_strictB2_r2_typeII_u0_u1_zero_nonbipartite_kill
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH)
    (a b c' : {i : Qubit × B // compOf H hH i = c})
    (hab : H a.1 b.1 ≠ 0) (hbc : H b.1 c'.1 ≠ 0) (hca : H c'.1 a.1 ≠ 0)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde Yop : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j, i ≠ j ∧ Gtilde i j ≠ 0)
    (hY_sq : Yop * Yop = 1)
    (hGY : Gtilde * Yop + Yop * Gtilde = 0)
    (lam mu bx0 by0 bz0 bx1 by1 bz1 w0 w1 : ℝ)
    (hlam : 0 < lam) (hmu : 0 < mu) (hLM : lam ^ 2 + mu ^ 2 = 1)
    (hNorm0 : bx0 ^ 2 + by0 ^ 2 + bz0 ^ 2 = 1)
    (hNorm1 : bx1 ^ 2 + by1 ^ 2 + bz1 ^ 2 = 1)
    (hOv_gt : -1 < bx0 * bx1 + by0 * by1 + bz0 * bz1)
    (hOv_lt : bx0 * bx1 + by0 * by1 + bz0 * bz1 < 1)
    (hu0 : mu * bz0 - lam * bx0 = 0)
    (hu1 : mu * bz1 - lam * bx1 = 0)
    (M0 M1 : CMatrix (Qubit × B) (Qubit × B))
    (hM0_h : M0.IsHermitian) (hM1_h : M1.IsHermitian)
    (hM0_ann : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (M0 * X) = 0)
    (hM1_ann : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (M1 * X) = 0)
    (hM0_eq : restrictToComp H hH c M0 = (w0 : ℂ) • Gtilde + ((-lam * by0 : ℝ) : ℂ) • Yop)
    (hM1_eq : restrictToComp H hH c M1 = (w1 : ℂ) • Gtilde + ((-lam * by1 : ℝ) : ℂ) • Yop) :
    False := by
  have hM0_L : InStrictB2LReal H M0 :=
    mem_L_real_of_herm_ann_kern H hH hDiag hNe M0 hM0_h
      (mem_L_complex_of_ann_kern H hDiag hNe M0 fun X hXd hTrH => hM0_ann X ((hKern X).mpr ⟨hXd, hTrH⟩))
  have hM1_L : InStrictB2LReal H M1 :=
    mem_L_real_of_herm_ann_kern H hH hDiag hNe M1 hM1_h
      (mem_L_complex_of_ann_kern H hDiag hNe M1 fun X hXd hTrH => hM1_ann X ((hKern X).mpr ⟨hXd, hTrH⟩))
  obtain ⟨ε, hεSign, hεFlip⟩ := ctx_strictB2_r2_typeII_u0_u1_zero_bipartite_lock H hH c Δ' δ hδ
    Gtilde Yop hG_eq hG_sq hG_off hY_sq hGY lam mu bx0 by0 bz0 bx1 by1 bz1 w0 w1 hlam hmu hLM
    hNorm0 hNorm1 hOv_gt hOv_lt hu0 hu1 M0 M1 hM0_L hM1_L hM0_eq hM1_eq
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b.1)
  have hbc_ne : b ≠ c' := fun h => hbc (by rw [h]; exact hDiag c'.1)
  have hca_ne : c' ≠ a := fun h => hca (by rw [h]; exact hDiag a.1)
  have h1 : ε a = -ε b := hεFlip a b hab_ne hab
  have h2 : ε b = -ε c' := hεFlip b c' hbc_ne hbc
  have h3 : ε c' = -ε a := hεFlip c' a hca_ne hca
  rcases hεSign a with ha | ha <;> linarith

/-- **Literal-`ctx` `r = 2` Type II Pauli-Triple Kill (`ctx_strictB2_r2_typeII_pauli_kill_ctx`):**
Direct literal-`QuantumContext` wiring from `ctx.hAnn` into `ctx_strictB2_r2_typeII_pauli_kill`
(`Ge3Unconditional.lean`)! -/
theorem ctx_strictB2_r2_typeII_pauli_kill_ctx
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde J1 J2 J3 : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hSq1 : J1 * J1 = 1) (hSq2 : J2 * J2 = 1) (hSq3 : J3 * J3 = 1)
    (hA12 : J1 * J2 + J2 * J1 = 0) (hA13 : J1 * J3 + J3 * J1 = 0) (hA23 : J2 * J3 + J3 * J2 = 0)
    (s r mu u v : ℝ) (hr : r ≠ 0) (hmu : mu ≠ 0) (hu : u ≠ 0)
    (MA MRe MIm : CMatrix (Qubit × B) (Qubit × B))
    (hMA_h : MA.IsHermitian) (hMRe_h : MRe.IsHermitian) (hMIm_h : MIm.IsHermitian)
    (hMA_ann : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (MA * X) = 0)
    (hMRe_ann : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (MRe * X) = 0)
    (hMIm_ann : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (MIm * X) = 0)
    (hMA_eq : restrictToComp H hH c MA = ((mu * u / 2 : ℝ) : ℂ) • J1)
    (hMRe_eq : restrictToComp H hH c MRe =
      ((s * mu / 2 : ℝ) : ℂ) • (1 : CMatrix _ _) + ((u / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2))
    (hMIm_eq : restrictToComp H hH c MIm =
      ((v / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2) - ((r * mu / 2 : ℝ) : ℂ) • J3) :
    False := by
  have hMA_L : InStrictB2LReal H MA :=
    mem_L_real_of_herm_ann_kern H hH hDiag hNe MA hMA_h
      (mem_L_complex_of_ann_kern H hDiag hNe MA fun X hXd hTrH => hMA_ann X ((hKern X).mpr ⟨hXd, hTrH⟩))
  have hMRe_L : InStrictB2LReal H MRe :=
    mem_L_real_of_herm_ann_kern H hH hDiag hNe MRe hMRe_h
      (mem_L_complex_of_ann_kern H hDiag hNe MRe fun X hXd hTrH => hMRe_ann X ((hKern X).mpr ⟨hXd, hTrH⟩))
  have hMIm_L : InStrictB2LReal H MIm :=
    mem_L_real_of_herm_ann_kern H hH hDiag hNe MIm hMIm_h
      (mem_L_complex_of_ann_kern H hDiag hNe MIm fun X hXd hTrH => hMIm_ann X ((hKern X).mpr ⟨hXd, hTrH⟩))
  exact ctx_strictB2_r2_typeII_pauli_kill H hH c Δ' δ hδ Gtilde J1 J2 J3 hG_eq hSq1 hSq2 hSq3
    hA12 hA13 hA23 s r mu u v hr hmu hu MA MRe MIm hMA_L hMRe_L hMIm_L hMA_eq hMRe_eq hMIm_eq

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper
