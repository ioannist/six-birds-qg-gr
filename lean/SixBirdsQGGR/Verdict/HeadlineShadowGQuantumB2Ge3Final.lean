/-
Six Birds QG–GR: Strict-B2 Connected `|J| ≥ 3` Final Zero-Wrapper Elimination Pass & Sharp Boundaries
(`HeadlineShadowGQuantumB2Ge3Final.lean`)

Final elimination pass building strictly on top of
`HeadlineShadowGQuantumB2Ge3Complete.lean` (keeping all 12 prior lane modules 100% byte-identical):

1. **Section 1 — Universal Rank-1-Per-Sector Commutant Obstruction & Shifted Antipodal Kill:**
   - `comm_G0_in_L_forces_scalar_plus_G0`: on ANY connected zero-diagonal graph `H` and shifted
     involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), EVERY `M ∈ InStrictB2L H` commuting with `G0`
     has the exact form `c • 1 + α • G0`.
   - `comm_G0_rank1_per_sector_not_in_L`: when `Tr Pp ≥ 2` and `Tr Pm ≥ 2`, NO nonzero sum
     `ketBra vp vp + ketBra vm vm` with `vp ∈ im Pp, vm ∈ im Pm` belongs to `InStrictB2L H`
     (6-line elementary `(Tr)^2` vs `Tr(·^2)` proof — works for BOTH shifted non-bipartite `G0`
     AND bipartite weighted signed-`C_4` `tiltedGt`, arbitrary `p0, p1 > 0`!).
   - `beta_antipodal_c_half_symW_pop_kills_shifted`: kills active `(β)` gates at the antipodal
     `c0 = 1/2` corner with `F.Wᴴ * G0 * F.W = G0` whenever `∃ i, d0 i ≠ 0`
     (eliminating the shifted non-bipartite `Wᴴ G0 W = +G0` antipodal corner completely!).

2. **Section 2 — 5-Line Trace Miracle for `(β)` Row-Gram Commutativity:**
   - `beta_both_row_grams_diag_forces_symW_or_antipodal`: for ANY Hermitian involution `G0` and ANY
     active `(β)` gate `g`, if BOTH off-diagonal row Grams `B00 * B01ᴴ` and `B10 * B11ᴴ` are
     diagonal, then EITHER **`F.Wᴴ * G0 * F.W = G0`** OR **`F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0`**!
   - `beta_both_row_grams_diag_antipodal_c_half_or_p_half_false`: combines Section 1 + Section 2 to
     kill `(diag, diag)` + antipodal whenever `c0 = 1/2` OR `p0 = p1`!

3. **Section 3 — Complete `c0 = 1/2` Passive × Active Reduction & Exact 4×4 `g_magic` Countermodel:**
   - `passive_const_norm_c_half_scalar_D1_mul_active_isActive`
   - `passive_const_norm_c_half_scalar_Q_mul_active_isActive_nonbipartite`
   - `passive_const_norm_c_half_col1_nondiag_mul_active_isActive_nonbipartite`
   - `passive_const_norm_c_half_both_adj_pop_entry_formula`
   - `countermodel_six_word_closure_false_on_bipartite_c4`

4. **Section 4 — All-Passive Group Law & Exact `GA_bip / GB_bip` Countermodel:**
   - `countermodel_all_passive_preservesZ_entangles_plus_state`

5. **Section 5 — Final Upgraded `v7` Zero-Wrapper Masters:**
   - `HasSymWOrSameTypeAdj`
   - `ctx_nonbipartite_shifted_involution_literal_sep_v7`, `_ppt_v7`, `_not_gie_v7`
   - `ctx_connected_4vertex_involution_r2_typeI_sep_v7`, `_ppt_v7`, `_not_gie_v7`

STRICT DISCIPLINE: zero `sorry`, zero `admit`, zero new `axiom`s, strictly std-3 axioms
`[propext, Quot.sound, Classical.choice]`.
-/

import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private theorem ketBra_apply_f {M : Type*} (u v : M → ℂ) (i j : M) :
    ketBra u v i j = u i * star (v j) := rfl

private theorem diag_conjTranspose_f {M : Type*} [DecidableEq M] (d : M → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

/-! ### Section 1: Universal Rank-1-Per-Sector Commutant Obstruction & Shifted Antipodal Kill -/

/-- On ANY connected zero-diagonal graph `H` and shifted operator `G0 = diag(d0) + γ0 • H`
(`γ0 ≠ 0`), EVERY matrix `X ∈ InStrictB2L H` commuting with `G0` has the exact form
`c • 1 + α • G0`! -/
theorem comm_G0_in_L_forces_scalar_plus_G0 {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (X : CMatrix M M) (hXL : InStrictB2L H X)
    (hComm : X * (Matrix.diagonal d0 + γ0 • H) = (Matrix.diagonal d0 + γ0 • H) * X) :
    ∃ c α : ℂ, X = c • (1 : CMatrix M M) + α • (Matrix.diagonal d0 + γ0 • H) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  by_cases hE : IsEmpty M
  · refine ⟨0, 0, ?_⟩; ext i; exact hE.elim i
  · haveI : Nonempty M := not_isEmpty_iff.mp hE
    rcases hXL with ⟨dX, β, hX⟩
    let α : ℂ := β / γ0
    let d' : M → ℂ := fun i => dX i - α * d0 i
    have hX_eq : X = Matrix.diagonal d' + α • G0 := by
      rw [hX]; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [G0, d', Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
          hDiag i, smul_eq_mul, mul_zero, add_zero]; ring
      · simp only [G0, d', α, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
          smul_eq_mul, zero_add]
        have h1 : (β / γ0) * (γ0 * H i j) = β * H i j := by
          rw [← mul_assoc, div_mul_cancel₀ _ hγ0]
        exact h1.symm
    have hD_comm : Matrix.diagonal d' * G0 = G0 * Matrix.diagonal d' := by
      have h1 : Matrix.diagonal d' * G0 + α • (G0 * G0) =
          G0 * Matrix.diagonal d' + α • (G0 * G0) := by
        calc Matrix.diagonal d' * G0 + α • (G0 * G0)
            = (Matrix.diagonal d' + α • G0) * G0 := by
                rw [Matrix.add_mul (Matrix.diagonal d') (α • G0) G0, Matrix.smul_mul]
          _ = X * G0 := by rw [← hX_eq]
          _ = G0 * X := hComm
          _ = G0 * (Matrix.diagonal d' + α • G0) := by rw [hX_eq]
          _ = G0 * Matrix.diagonal d' + α • (G0 * G0) := by
                rw [Matrix.mul_add G0 (Matrix.diagonal d') (α • G0), Matrix.mul_smul]
      exact add_right_cancel h1
    have hEdge : ∀ u v : M, H u v ≠ 0 → d' u = d' v := by
      intro u v huv
      have hne : u ≠ v := fun h => huv (by rw [h]; exact hDiag v)
      have h1 := congrFun (congrFun hD_comm u) v
      simp only [G0, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply, smul_eq_mul, zero_add] at h1
      have h2 : (d' u - d' v) * (γ0 * H u v) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hγ0 huv))
    let i0 : M := Classical.arbitrary M
    have hd_const : ∀ i : M, d' i = d' i0 := by
      intro i
      have hr := hConn i0 i
      induction hr with
      | refl => rfl
      | @tail u v _ hE ih => exact (hEdge u v hE.2).symm.trans ih
    refine ⟨d' i0, α, ?_⟩
    rw [hX_eq]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_const i]
    · simp [hij]

/-- Trace of `ketBra v v` equals `vecIP v v`. -/
private theorem trace_ketBra_eq_vecIP {M : Type*} [Fintype M] (v : M → ℂ) :
    Matrix.trace (ketBra v v) = vecIP v v := by
  simp only [Matrix.trace, Matrix.diag, ketBra_apply_f, vecIP]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (star (v i))

/-- Square of `ketBra v v` equals `(vecIP v v) • ketBra v v`. -/
private theorem ketBra_mul_ketBra_self {M : Type*} [Fintype M] (v : M → ℂ) :
    ketBra v v * ketBra v v = vecIP v v • ketBra v v := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply_f, vecIP, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Elementary `(Tr)^2 = Tr(·^2)` rank-1-vs-rank-≥2 obstruction:
if `Q` is an idempotent (`Q * Q = Q`) with `(Tr Q).re ≥ 2` and `ketBra v v = λ • Q`, then `λ = 0`! -/
private theorem ketBra_eq_smul_idem_zero {M : Type*} [Fintype M] [DecidableEq M]
    (Q : CMatrix M M) (hQ2 : Q * Q = Q) (hTrQ : (2 : ℝ) ≤ (Matrix.trace Q).re)
    (v : M → ℂ) (lam : ℂ) (hEq : ketBra v v = lam • Q) : lam = 0 := by
  have hT1 : vecIP v v = lam * Matrix.trace Q := by
    have h := congrArg Matrix.trace hEq
    rw [trace_ketBra_eq_vecIP, Matrix.trace_smul, smul_eq_mul] at h
    exact h
  have hT2 : (vecIP v v) ^ 2 = lam ^ 2 * Matrix.trace Q := by
    have hSq : ketBra v v * ketBra v v = (lam • Q) * (lam • Q) := by rw [hEq]
    rw [ketBra_mul_ketBra_self, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2] at hSq
    have h := congrArg Matrix.trace hSq
    rw [Matrix.trace_smul, trace_ketBra_eq_vecIP, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have hPoly : lam ^ 2 * (Matrix.trace Q * (Matrix.trace Q - 1)) = 0 := by
    rw [hT1] at hT2; linear_combination hT2
  have hTrNe0 : Matrix.trace Q ≠ 0 := by
    intro h0; rw [h0] at hTrQ; simp at hTrQ; linarith
  have hTrNe1 : Matrix.trace Q - 1 ≠ 0 := by
    intro h0
    have h1 : Matrix.trace Q = 1 := sub_eq_zero.mp h0
    rw [h1] at hTrQ; simp at hTrQ
  have hLam2 : lam ^ 2 = 0 := (mul_eq_zero.mp hPoly).resolve_right (mul_ne_zero hTrNe0 hTrNe1)
  exact eq_zero_of_pow_eq_zero hLam2

/-- Left multiplication of `ketBra u v` by `A`: `A * ketBra u v = ketBra (A.mulVec u) v`. -/
private theorem mul_ketBra_left {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (u v : M → ℂ) :
    A * ketBra u v = ketBra (A.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply_f, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Right multiplication of `ketBra u v` by Hermitian `A`:
`ketBra u v * A = ketBra u (A.mulVec v)`. -/
private theorem ketBra_mul_herm_right {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (hA : Aᴴ = A) (u v : M → ℂ) :
    ketBra u v * A = ketBra u (A.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply_f, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAjk : star (A j k) = A k j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA k) j
  rw [hAjk]; ring

/-- Matrix left-right conjugation of `ketBra v v` by a Hermitian matrix `A`:
`A * (ketBra v v * A) = ketBra (A.mulVec v) (A.mulVec v)`. -/
private theorem herm_mul_ketBra_mul_herm {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (hA : Aᴴ = A) (v : M → ℂ) :
    A * (ketBra v v * A) = ketBra (A.mulVec v) (A.mulVec v) := by
  rw [ketBra_mul_herm_right A hA, mul_ketBra_left]

/-- **Universal Rank-1-Per-Sector Commutant Obstruction (`comm_G0_rank1_per_sector_not_in_L`):**
On ANY connected zero-diagonal graph `H` and ANY shifted Hermitian involution
`G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`, `Tr Pp ≥ 2`, `Tr Pm ≥ 2` — covers BOTH shifted non-bipartite
AND bipartite weighted signed-`C_4` `tiltedGt`!), NO nonzero sum `ketBra vp vp + ketBra vm vm`
with `vp ∈ im Pp` and `vm ∈ im Pm` belongs to `InStrictB2L H`! -/
theorem comm_G0_rank1_per_sector_not_in_L {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (vp vm : M → ℂ)
    (hvp : (invSectorP (Matrix.diagonal d0 + γ0 • H) 0).mulVec vp = vp)
    (hvm : (invSectorP (Matrix.diagonal d0 + γ0 • H) 1).mulVec vm = vm)
    (hNe : vecIP vp vp + vecIP vm vm ≠ 0) :
    ¬ InStrictB2L H (ketBra vp vp + ketBra vm vm) := by
  intro hML
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hG0_vp : G0.mulVec vp = vp := by
    have h1 : (Pp - Pm).mulVec vp = vp := by
      rw [Matrix.sub_mulVec, hvp]
      have hPm_vp : Pm.mulVec vp = 0 := by
        rw [← hvp, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
      rw [hPm_vp, sub_zero]
    rwa [invSectorP_sub_eq G0] at h1
  have hG0_vm : G0.mulVec vm = -vm := by
    have h1 : (Pp - Pm).mulVec vm = -vm := by
      rw [Matrix.sub_mulVec, hvm]
      have hPp_vm : Pp.mulVec vm = 0 := by
        rw [← hvm, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
      rw [hPp_vm, zero_sub]
    rwa [invSectorP_sub_eq G0] at h1
  have hComm : (ketBra vp vp + ketBra vm vm) * G0 = G0 * (ketBra vp vp + ketBra vm vm) := by
    rw [Matrix.add_mul (ketBra vp vp) (ketBra vm vm) G0, Matrix.mul_add G0 (ketBra vp vp) (ketBra vm vm),
      mul_ketBra_left G0, mul_ketBra_left G0,
      ketBra_mul_herm_right G0 hG0_herm.eq, ketBra_mul_herm_right G0 hG0_herm.eq,
      hG0_vp, hG0_vm]
    congr 1; ext i j; simp [ketBra_apply_f]
  obtain ⟨c, α, hEq⟩ := comm_G0_in_L_forces_scalar_plus_G0 H hDiag hConn d0 γ0 hγ0
    (ketBra vp vp + ketBra vm vm) hML hComm
  have hSplit : ketBra vp vp + ketBra vm vm = (c + α) • Pp + (c - α) • Pm := by
    change ketBra vp vp + ketBra vm vm = c • (1 : CMatrix M M) + α • G0 at hEq
    have hOne : (1 : CMatrix M M) = Pp + Pm := (invSectorP_sum G0).symm
    have hSub : G0 = Pp - Pm := (invSectorP_sub_eq G0).symm
    rw [hEq, hOne, hSub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPp_eq : ketBra vp vp = (c + α) • Pp := by
    have h1 := congrArg (fun X => Pp * (X * Pp)) hSplit
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hPp2, hPmPp, smul_zero, add_zero] at h1
    rw [herm_mul_ketBra_mul_herm Pp hPp_h vp, herm_mul_ketBra_mul_herm Pp hPp_h vm, hvp] at h1
    have hPp_vm : Pp.mulVec vm = 0 := by
      rw [← hvm, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
    rw [hPp_vm] at h1
    have hZ : ketBra (0 : M → ℂ) 0 = 0 := by ext i j; simp [ketBra_apply_f]
    simpa [hZ] using h1
  have hPm_eq : ketBra vm vm = (c - α) • Pm := by
    have h1 := congrArg (fun X => Pm * (X * Pm)) hSplit
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hPm2, hPpPm, smul_zero, zero_add] at h1
    rw [herm_mul_ketBra_mul_herm Pm hPm_h vp, herm_mul_ketBra_mul_herm Pm hPm_h vm, hvm] at h1
    have hPm_vp : Pm.mulVec vp = 0 := by
      rw [← hvp, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
    rw [hPm_vp] at h1
    have hZ : ketBra (0 : M → ℂ) 0 = 0 := by ext i j; simp [ketBra_apply_f]
    simpa [hZ] using h1
  have hca0 : c + α = 0 := ketBra_eq_smul_idem_zero Pp hPp2 hTrPp vp (c + α) hPp_eq
  have hcma0 : c - α = 0 := ketBra_eq_smul_idem_zero Pm hPm2 hTrPm vm (c - α) hPm_eq
  have hM0 : ketBra vp vp + ketBra vm vm = 0 := by
    rw [hSplit, hca0, hcma0, zero_smul, zero_smul, add_zero]
  have hTr0 := congrArg Matrix.trace hM0
  rw [Matrix.trace_add, trace_ketBra_eq_vecIP, trace_ketBra_eq_vecIP, Matrix.trace_zero] at hTr0
  exact hNe hTr0

/-- Helper: for any active `(β)` gate `g` (`F : ActiveSliceFormGen G0 g`) at the antipodal `c0 = 1/2`
point (`‖F.u0p 0‖^2 = ‖F.u0m 0‖^2 = 1/2`, `F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0`),
`vecIP F.u0p F.u0m = 0` and for every `k : M`, the column-0 and column-1 `POP` slices satisfy
`P_c0(k) = ketBra wp wp + ketBra wm wm` and `P_c1(k) = ketBra (Wᴴ wp) (Wᴴ wp) + ketBra (Wᴴ wm) (Wᴴ wm)`
where `wp := Pp.mulVec (fun m => star (F.V0 k m))`, `wm := Pm.mulVec (fun m => star (F.V0 k m))`! -/
private theorem beta_antipodal_c_half_pop_decomp {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (_hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G0 g)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hHalf : ‖F.u0p 0‖ ^ 2 = 1 / 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0) (k : M) :
    let Pp := invSectorP G0 0
    let Pm := invSectorP G0 1
    let w : M → ℂ := fun m => star (F.V0 k m)
    let wp : M → ℂ := Pp.mulVec w
    let wm : M → ℂ := Pm.mulVec w
    vecIP F.u0p F.u0m = 0 ∧
    (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) =
       ketBra wp wp + ketBra wm wm) ∧
    (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
       ketBra (F.Wᴴ.mulVec wp) (F.Wᴴ.mulVec wp) + ketBra (F.Wᴴ.mulVec wm) (F.Wᴴ.mulVec wm)) := by
  intro Pp Pm w wp wm
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hNormSq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hp0_sq : star (F.u0p 0) * F.u0p 0 = (1 / 2 : ℂ) := by
    rw [hNormSq, hHalf]; push_cast; ring
  have hm0_sq : star (F.u0m 0) * F.u0m 0 = (1 / 2 : ℂ) := by
    rw [hNormSq, ← hBeta, hHalf]; push_cast; ring
  have hp1_sq : star (F.u0p 1) * F.u0p 1 = (1 / 2 : ℂ) := by
    have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two] at h; linear_combination h - hp0_sq
  have hm1_sq : star (F.u0m 1) * F.u0m 1 = (1 / 2 : ℂ) := by
    have h := F.hu0m; simp only [vecIP, Fin.sum_univ_two] at h; linear_combination h - hm0_sq
  have hp0_ne : F.u0p 0 ≠ 0 := fun h => by rw [h, mul_zero] at hp0_sq; norm_num at hp0_sq
  have hIP0 : vecIP F.u0p F.u0m = 0 := by
    simp only [vecIP, Fin.sum_univ_two]
    have h1 : F.u0p 0 * (star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1) = 0 := by
      have h2 : F.u0p 0 * F.u0m 1 = -(F.u0p 1 * F.u0m 0) := by linear_combination hAnti
      calc F.u0p 0 * (star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1)
          = (star (F.u0p 0) * F.u0p 0) * F.u0m 0 + star (F.u0p 1) * (F.u0p 0 * F.u0m 1) := by ring
        _ = (1 / 2 : ℂ) * F.u0m 0 + star (F.u0p 1) * (-(F.u0p 1 * F.u0m 0)) := by rw [hp0_sq, h2]
        _ = ((1 / 2 : ℂ) - star (F.u0p 1) * F.u0p 1) * F.u0m 0 := by ring
        _ = 0 := by rw [hp1_sq]; ring
    exact (mul_eq_zero.mp h1).resolve_left hp0_ne
  have hRowP : ∀ (a : Qubit) (m : M),
      star (gBlk g a 0 k m) = star (F.u0p a) * wp m + star (F.u0m a) * wm m := by
    intro a m
    have hB := congrFun (congrFun (F.hBlk0 a) k) m
    rw [hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, star_add,
      star_mul', star_sum, wp, wm, Matrix.mulVec, dotProduct, w, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
    · have hPmx : star (Pp x m) = Pp m x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h m) x
      rw [hPmx]; ring
    · have hPmx : star (Pm x m) = Pm m x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h m) x
      rw [hPmx]; ring
  have hRowQ : ∀ (a : Qubit) (m : M),
      star (gBlk g a 1 k m) =
        star (orthQubitVec F.u0p a) * (F.Wᴴ.mulVec wp) m +
        star (orthQubitVec F.u0m a) * (F.Wᴴ.mulVec wm) m := by
    intro a m
    have hB := congrFun (congrFun (F.hBlk1 a) k) m
    rw [hB]
    have hM1 : ∀ (P : CMatrix M M), Pᴴ = P →
        star ((F.V0 * P * F.W) k m) = (F.Wᴴ.mulVec (P.mulVec w)) m := by
      intro P hPh
      have h1 : (F.V0 * P * F.W) k m = ∑ y : M, (∑ x : M, F.V0 k x * P x y) * F.W y m := by
        simp [Matrix.mul_apply]
      rw [h1, star_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, w, Finset.mul_sum,
        Finset.sum_mul, star_mul', star_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      have hPxy : star (P x y) = P y x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh y) x
      rw [hPxy]; ring
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul']
    change star (orthQubitVec F.u0p a) * star ((F.V0 * Pp * F.W) k m) +
      star (orthQubitVec F.u0m a) * star ((F.V0 * Pm * F.W) k m) = _
    rw [hM1 Pp hPp_h, hM1 Pm hPm_h]
  have hIP_star : F.u0p 0 * star (F.u0m 0) + F.u0p 1 * star (F.u0m 1) = 0 := by
    have h := congrArg star hIP0
    simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star, star_zero] at h
    linear_combination h
  have hIP_raw : star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1 = 0 := by
    simpa [vecIP, Fin.sum_univ_two] using hIP0
  refine ⟨hIP0, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, ketBra_apply_f, hRowP 0 i, hRowP 0 j, hRowP 1 i, hRowP 1 j,
      star_add, star_mul', star_star]
    have hpSum : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
      linear_combination hp0_sq + hp1_sq
    have hmSum : star (F.u0m 0) * F.u0m 0 + star (F.u0m 1) * F.u0m 1 = 1 := by
      linear_combination hm0_sq + hm1_sq
    linear_combination (wp i * star (wp j)) * hpSum + (wm i * star (wm j)) * hmSum +
      (wp i * star (wm j)) * hIP_raw + (wm i * star (wp j)) * hIP_star
  · ext i j
    simp only [Matrix.add_apply, ketBra_apply_f, hRowQ 0 i, hRowQ 0 j, hRowQ 1 i, hRowQ 1 j,
      orthQubitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_add, star_mul', star_neg, star_star]
    have hpSum : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
      linear_combination hp0_sq + hp1_sq
    have hmSum : star (F.u0m 0) * F.u0m 0 + star (F.u0m 1) * F.u0m 1 = 1 := by
      linear_combination hm0_sq + hm1_sq
    linear_combination
      ((F.Wᴴ.mulVec wp) i * star ((F.Wᴴ.mulVec wp) j)) * hpSum +
      ((F.Wᴴ.mulVec wm) i * star ((F.Wᴴ.mulVec wm) j)) * hmSum +
      ((F.Wᴴ.mulVec wp) i * star ((F.Wᴴ.mulVec wm) j)) * hIP_star +
      ((F.Wᴴ.mulVec wm) i * star ((F.Wᴴ.mulVec wp) j)) * hIP_raw

set_option maxHeartbeats 400000 in
/-- **Antipodal `c0 = 1/2` + `Wᴴ G0 W = +G0` Shifted Non-Bipartite Kill
(`beta_antipodal_c_half_symW_pop_kills_shifted`):**
On ANY connected non-bipartite shifted Hermitian involution `G0 = diag(d0) + γ0 • H`
(`Tr Pp ≥ 2`, `Tr Pm ≥ 2`) with `∃ i, d0 i ≠ 0` (genuinely shifted, e.g. Codex `G0`!):
NO active `(β)` gate `g` at the antipodal `c0 = 1/2` corner with `F.Wᴴ * G0 * F.W = G0` satisfies
`InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ)` AND `POP(g, k) ∈ InStrictB2L H` (for ANY `p0, p1 > 0`
with `p0 + p1 = 1`, including `p0 = p1 = 1/2`!)! -/
theorem beta_antipodal_c_half_symW_pop_kills_shifted {M : Type*} [Fintype M] [DecidableEq M]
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
    (hW_sym : F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = Matrix.diagonal d0 + γ0 • H)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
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
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hWh_G0 : F.Wᴴ * G0 = G0 * F.Wᴴ := by
    calc F.Wᴴ * G0 = F.Wᴴ * G0 * (F.W * F.Wᴴ) := by rw [F.hW_r, Matrix.mul_one]
      _ = (F.Wᴴ * G0 * F.W) * F.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = G0 * F.Wᴴ := by rw [hW_sym]
  have hWh_Pp : F.Wᴴ * Pp = Pp * F.Wᴴ := by
    simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hWh_G0]
  have hWh_Pm : F.Wᴴ * Pm = Pm * F.Wᴴ := by
    simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hWh_G0]
  have hTraceReal : ∀ Q : CMatrix M M, Qᴴ = Q → Q * Q = Q →
      Matrix.trace Q = ((Matrix.trace Q).re : ℂ) := by
    intro Q hQh _
    have hHerm : star (Matrix.trace Q) = Matrix.trace Q := by
      rw [← Matrix.trace_conjTranspose, hQh]
    have hIm : (Matrix.trace Q).im = 0 := by
      have h := congrArg Complex.im hHerm
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    exact Complex.ext rfl (by simp [hIm])
  have hPairOrth : ∀ (Q : CMatrix M M), Qᴴ = Q → Q * Q = Q → (2 : ℝ) ≤ (Matrix.trace Q).re →
      ∀ (v : M → ℂ) (lam : ℂ),
      (p0 : ℂ) • ketBra v v + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec v) (F.Wᴴ.mulVec v) = lam • Q →
      vecIP v (F.Wᴴ.mulVec v) = 0 := by
    intro Q hQh hQ2 hTrQ v lam hEq
    have hWnorm : vecIP (F.Wᴴ.mulVec v) (F.Wᴴ.mulVec v) = vecIP v v := by
      simp only [vecIP, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      calc ∑ x : M, ∑ z : M, ∑ y : M,
              star (F.Wᴴ x y) * star (v y) * (F.Wᴴ x z * v z)
          = ∑ y : M, ∑ z : M, star (v y) * v z * (∑ x : M, F.W y x * F.Wᴴ x z) := by
              rw [Finset.sum_comm]
              have h1 : ∀ z : M, ∑ x : M, ∑ y : M, star (F.Wᴴ x y) * star (v y) * (F.Wᴴ x z * v z) =
                  ∑ y : M, ∑ x : M, star (F.Wᴴ x y) * star (v y) * (F.Wᴴ x z * v z) := fun _ =>
                Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              simp only [Matrix.conjTranspose_apply, star_star]; ring
        _ = ∑ y : M, ∑ z : M, star (v y) * v z * (1 : CMatrix M M) y z := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
              have h1 := congrFun (congrFun F.hW_r y) z
              simpa [Matrix.mul_apply] using congrArg (fun t => star (v y) * v z * t) h1
        _ = ∑ y : M, star (v y) * v y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single y]
              · simp
              · intro z _ hzy; simp [Matrix.one_apply_ne (Ne.symm hzy)]
              · intro h; exact (h (Finset.mem_univ y)).elim
    have hNormReal : ∀ u : M → ℂ, vecIP u u = ((∑ i : M, ‖u i‖ ^ 2 : ℝ) : ℂ) := fun u => by
      simp only [vecIP, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    let nv : ℝ := ∑ i : M, ‖v i‖ ^ 2
    have hnv_eq : vecIP v v = (nv : ℂ) := hNormReal v
    have hT1 : (nv : ℂ) = lam * Matrix.trace Q := by
      have h := congrArg Matrix.trace hEq
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_ketBra_eq_vecIP,
        trace_ketBra_eq_vecIP, hWnorm, hnv_eq, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul] at h
      have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      linear_combination h - (nv : ℂ) * hpC
    set tQ : ℝ := (Matrix.trace Q).re
    have hTrQ_real : Matrix.trace Q = (tQ : ℂ) := hTraceReal Q hQh hQ2
    have hTrQ_pos : (0 : ℝ) < tQ := by linarith
    have hlam_eq : lam = ((nv / tQ : ℝ) : ℂ) := by
      have hTrC : (tQ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hTrQ_pos)
      rw [hTrQ_real] at hT1
      push_cast; field_simp [hTrC]; linear_combination hT1.symm
    have hKetMul : ∀ u1 u2 : M → ℂ,
        Matrix.trace (ketBra u1 u1 * ketBra u2 u2) = vecIP u1 u2 * vecIP u2 u1 := by
      intro u1 u2
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra_apply_f, vecIP, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hIP_sym : vecIP (F.Wᴴ.mulVec v) v = star (vecIP v (F.Wᴴ.mulVec v)) := by
      simp only [vecIP, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hSq : Matrix.trace (((p0 : ℂ) • ketBra v v +
          (p1 : ℂ) • ketBra (F.Wᴴ.mulVec v) (F.Wᴴ.mulVec v)) *
        ((p0 : ℂ) • ketBra v v +
          (p1 : ℂ) • ketBra (F.Wᴴ.mulVec v) (F.Wᴴ.mulVec v))) =
        Matrix.trace ((lam • Q) * (lam • Q)) := by rw [hEq]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      hQ2] at hSq
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hKetMul, hWnorm, hnv_eq,
      hIP_sym] at hSq
    have hIP_norm : vecIP v (F.Wᴴ.mulVec v) * star (vecIP v (F.Wᴴ.mulVec v)) =
        ((‖vecIP v (F.Wᴴ.mulVec v)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hLHS_eq :
        ((p0 : ℂ) * (p0 : ℂ) * ((nv : ℂ) * (nv : ℂ)) +
         (p0 : ℂ) * (p1 : ℂ) * (vecIP v (F.Wᴴ.mulVec v) * star (vecIP v (F.Wᴴ.mulVec v)))) +
        ((p1 : ℂ) * (p0 : ℂ) * (star (vecIP v (F.Wᴴ.mulVec v)) * vecIP v (F.Wᴴ.mulVec v)) +
         (p1 : ℂ) * (p1 : ℂ) * ((nv : ℂ) * (nv : ℂ))) =
        (((p0 ^ 2 + p1 ^ 2) * nv ^ 2 + 2 * p0 * p1 * ‖vecIP v (F.Wᴴ.mulVec v)‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : star (vecIP v (F.Wᴴ.mulVec v)) * vecIP v (F.Wᴴ.mulVec v) =
          ((‖vecIP v (F.Wᴴ.mulVec v)‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm]; exact hIP_norm
      rw [hIP_norm, h2]; push_cast; ring
    rw [hLHS_eq, hlam_eq, hTrQ_real] at hSq
    have hRHS_eq : ((nv / tQ : ℝ) : ℂ) * ((nv / tQ : ℝ) : ℂ) * (tQ : ℂ) =
        ((nv ^ 2 / tQ : ℝ) : ℂ) := by
      have hTrC : (tQ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hTrQ_pos)
      push_cast; field_simp [hTrC]
    rw [hRHS_eq] at hSq
    have hRealEq : (p0 ^ 2 + p1 ^ 2) * nv ^ 2 + 2 * p0 * p1 * ‖vecIP v (F.Wᴴ.mulVec v)‖ ^ 2 =
        nv ^ 2 / tQ := Complex.ofReal_injective hSq
    have hGeHalf : nv ^ 2 / tQ ≤ (1 / 2) * nv ^ 2 := by
      have hTrQ' : (2 : ℝ) ≤ tQ := hTrQ
      rw [div_le_iff₀ hTrQ_pos]
      have hNonneg : (0 : ℝ) ≤ (tQ - 2) * nv ^ 2 := mul_nonneg (by linarith) (sq_nonneg nv)
      linarith
    have hPsq : (1 / 2 : ℝ) ≤ p0 ^ 2 + p1 ^ 2 := by nlinarith [sq_nonneg (p0 - p1)]
    have hPsqNv : (1 / 2) * nv ^ 2 ≤ (p0 ^ 2 + p1 ^ 2) * nv ^ 2 :=
      mul_le_mul_of_nonneg_right hPsq (sq_nonneg nv)
    have hPos2p : 0 < 2 * p0 * p1 := by positivity
    have hNorm0 : ‖vecIP v (F.Wᴴ.mulVec v)‖ ^ 2 ≤ 0 := by nlinarith
    have hN0 : ‖vecIP v (F.Wᴴ.mulVec v)‖ = 0 := by
      nlinarith [sq_nonneg ‖vecIP v (F.Wᴴ.mulVec v)‖, norm_nonneg (vecIP v (F.Wᴴ.mulVec v))]
    exact norm_eq_zero.mp hN0
  have hDiagZero : ∀ k : M, (gBlk g 0 0 * (gBlk g 0 1)ᴴ) k k = 0 := by
    intro k
    let w : M → ℂ := fun m => star (F.V0 k m)
    let wp : M → ℂ := Pp.mulVec w
    let wm : M → ℂ := Pm.mulVec w
    obtain ⟨_, hPc0, hPc1⟩ := beta_antipodal_c_half_pop_decomp G0 hG0_herm hG0_sq g F hBeta hHalf hAnti k
    let PopK := (p0 : ℂ) • (ketBra wp wp + ketBra wm wm) +
      (p1 : ℂ) • (ketBra (F.Wᴴ.mulVec wp) (F.Wᴴ.mulVec wp) + ketBra (F.Wᴴ.mulVec wm) (F.Wᴴ.mulVec wm))
    have hPopK_L : InStrictB2L H PopK := by
      have h := hPop k; rwa [hPc0, hPc1] at h
    have hG0_mul : ∀ u : M → ℂ, (Pp.mulVec u = u → G0.mulVec u = u) ∧
        (Pm.mulVec u = u → G0.mulVec u = -u) := by
      intro u
      constructor
      · intro hu
        have h1 : (Pp - Pm).mulVec u = u := by
          rw [Matrix.sub_mulVec, hu]
          have h0 : Pm.mulVec u = 0 := by rw [← hu, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
          rw [h0, sub_zero]
        rwa [invSectorP_sub_eq G0] at h1
      · intro hu
        have h1 : (Pp - Pm).mulVec u = -u := by
          rw [Matrix.sub_mulVec, hu]
          have h0 : Pp.mulVec u = 0 := by rw [← hu, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
          rw [h0, zero_sub]
        rwa [invSectorP_sub_eq G0] at h1
    have hPp_wp : Pp.mulVec wp = wp := by simp [wp, Matrix.mulVec_mulVec, hPp2]
    have hPm_wm : Pm.mulVec wm = wm := by simp [wm, Matrix.mulVec_mulVec, hPm2]
    have hPp_Wwp : Pp.mulVec (F.Wᴴ.mulVec wp) = F.Wᴴ.mulVec wp := by
      rw [Matrix.mulVec_mulVec, ← hWh_Pp, ← Matrix.mulVec_mulVec, hPp_wp]
    have hPm_Wwm : Pm.mulVec (F.Wᴴ.mulVec wm) = F.Wᴴ.mulVec wm := by
      rw [Matrix.mulVec_mulVec, ← hWh_Pm, ← Matrix.mulVec_mulVec, hPm_wm]
    have hCommK : PopK * G0 = G0 * PopK := by
      have hK_comm : ∀ u : M → ℂ, (G0.mulVec u = u ∨ G0.mulVec u = -u) →
          ketBra u u * G0 = G0 * ketBra u u := by
        intro u hu
        rw [mul_ketBra_left, ketBra_mul_herm_right G0 hG0_herm.eq]
        rcases hu with h | h <;> rw [h]
        ext i j; simp [ketBra_apply_f]
      simp only [PopK, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hK_comm wp (Or.inl ((hG0_mul wp).1 hPp_wp)),
        hK_comm wm (Or.inr ((hG0_mul wm).2 hPm_wm)),
        hK_comm (F.Wᴴ.mulVec wp) (Or.inl ((hG0_mul _).1 hPp_Wwp)),
        hK_comm (F.Wᴴ.mulVec wm) (Or.inr ((hG0_mul _).2 hPm_Wwm))]
    obtain ⟨cK, αK, hEqK⟩ := comm_G0_in_L_forces_scalar_plus_G0 H hDiag hConn d0 γ0 hγ0 PopK hPopK_L hCommK
    have hSplitK : PopK = (cK + αK) • Pp + (cK - αK) • Pm := by
      change PopK = cK • (1 : CMatrix M M) + αK • G0 at hEqK
      have hOne : (1 : CMatrix M M) = Pp + Pm := (invSectorP_sum G0).symm
      have hSub : G0 = Pp - Pm := (invSectorP_sub_eq G0).symm
      rw [hEqK, hOne, hSub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hPp_proj : (p0 : ℂ) • ketBra wp wp + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec wp) (F.Wᴴ.mulVec wp) =
        (cK + αK) • Pp := by
      have h1 := congrArg (fun X => Pp * (X * Pp)) hSplitK
      simp only [PopK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hPp2, hPmPp, smul_zero, add_zero] at h1
      rw [herm_mul_ketBra_mul_herm Pp hPp_h wp, herm_mul_ketBra_mul_herm Pp hPp_h wm,
        herm_mul_ketBra_mul_herm Pp hPp_h (F.Wᴴ.mulVec wp),
        herm_mul_ketBra_mul_herm Pp hPp_h (F.Wᴴ.mulVec wm), hPp_wp, hPp_Wwp] at h1
      have h0a : Pp.mulVec wm = 0 := by rw [← hPm_wm, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
      have h0b : Pp.mulVec (F.Wᴴ.mulVec wm) = 0 := by
        rw [← hPm_Wwm, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
      have hZ : ketBra (0 : M → ℂ) 0 = 0 := by ext i j; simp [ketBra_apply_f]
      simpa [h0a, h0b, hZ] using h1
    have hPm_proj : (p0 : ℂ) • ketBra wm wm + (p1 : ℂ) • ketBra (F.Wᴴ.mulVec wm) (F.Wᴴ.mulVec wm) =
        (cK - αK) • Pm := by
      have h1 := congrArg (fun X => Pm * (X * Pm)) hSplitK
      simp only [PopK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hPm2, hPpPm, smul_zero, zero_add] at h1
      rw [herm_mul_ketBra_mul_herm Pm hPm_h wp, herm_mul_ketBra_mul_herm Pm hPm_h wm,
        herm_mul_ketBra_mul_herm Pm hPm_h (F.Wᴴ.mulVec wp),
        herm_mul_ketBra_mul_herm Pm hPm_h (F.Wᴴ.mulVec wm), hPm_wm, hPm_Wwm] at h1
      have h0a : Pm.mulVec wp = 0 := by rw [← hPp_wp, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
      have h0b : Pm.mulVec (F.Wᴴ.mulVec wp) = 0 := by
        rw [← hPp_Wwp, Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
      have hZ : ketBra (0 : M → ℂ) 0 = 0 := by ext i j; simp [ketBra_apply_f]
      simpa [h0a, h0b, hZ] using h1
    have hOrthP : vecIP wp (F.Wᴴ.mulVec wp) = 0 := hPairOrth Pp hPp_h hPp2 hTrPp wp (cK + αK) hPp_proj
    have hOrthM : vecIP wm (F.Wᴴ.mulVec wm) = 0 := hPairOrth Pm hPm_h hPm2 hTrPm wm (cK - αK) hPm_proj
    have hB01_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
        (-(F.u0p 0 * F.u0p 1)) • (F.V0 * Pp * F.Wᴴ * Pp * F.V0ᴴ) +
        (-(F.u0m 0 * F.u0m 1)) • (F.V0 * Pm * F.Wᴴ * Pm * F.V0ᴴ) := by
      have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
      have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
        simpa [orthQubitVec] using F.hBlk1 0
      rw [h00, h01]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        star_neg, star_star, hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
      have h12 : F.V0 * (Pp * (F.Wᴴ * (Pm * F.V0ᴴ))) = 0 := by
        rw [← Matrix.mul_assoc Pp F.Wᴴ, ← hWh_Pp, Matrix.mul_assoc F.Wᴴ Pp, ← Matrix.mul_assoc Pp Pm,
          hPpPm, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      have h21 : F.V0 * (Pm * (F.Wᴴ * (Pp * F.V0ᴴ))) = 0 := by
        rw [← Matrix.mul_assoc Pm F.Wᴴ, ← hWh_Pm, Matrix.mul_assoc F.Wᴴ Pm, ← Matrix.mul_assoc Pm Pp,
          hPmPp, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
      rw [h12, h21, smul_zero, smul_zero, add_zero, zero_add]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hQuad : ∀ (P : CMatrix M M), Pᴴ = P →
        (F.V0 * P * F.Wᴴ * P * F.V0ᴴ) k k = vecIP (P.mulVec w) (F.Wᴴ.mulVec (P.mulVec w)) := by
      intro P hPh
      have h1 : (F.V0 * P * F.Wᴴ * P * F.V0ᴴ) k k =
          ∑ x : M, (F.V0 * P) k x * (F.Wᴴ * (P * F.V0ᴴ)) x k := by
        have hA : F.V0 * P * F.Wᴴ * P * F.V0ᴴ = (F.V0 * P) * (F.Wᴴ * (P * F.V0ᴴ)) := by
          simp only [Matrix.mul_assoc]
        rw [hA, Matrix.mul_apply]
      rw [h1]
      simp only [vecIP, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        w, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have hPyx : star (P x y) = P y x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh y) x
      rw [hPyx]; ring
    rw [hB01_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      hQuad Pp hPp_h, hQuad Pm hPm_h]
    change -(F.u0p 0 * F.u0p 1) * vecIP wp (F.Wᴴ.mulVec wp) +
      -(F.u0m 0 * F.u0m 1) * vecIP wm (F.Wᴴ.mulVec wm) = 0
    rw [hOrthP, hOrthM, mul_zero, mul_zero, add_zero]
  obtain ⟨_, hU01, _⟩ := beta_adj_grams_unitary_scaled G0 hG0_herm hG0_sq g hgl hgr F hAct hBeta
  let Y : CMatrix M M := (2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ)
  have hY_unit : Yᴴ * Y = 1 := by
    simp only [Y, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU01,
      hHalf]
    norm_num
  have hYL : InStrictB2L H Y := inStrictB2L_smul (2 : ℂ) hRow01_L
  rcases hYL with ⟨δY, cY, hY_eq⟩
  rcases nonbipartite_shifted_unitary_in_L_dichotomy H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq Y hY_unit δY cY hY_eq with
    ⟨hcY0, _⟩ | ⟨hcY_ne, zY, hYG0, _⟩
  · have hY0 : Y = 0 := by
      rw [hY_eq, hcY0, zero_smul, add_zero]; ext i j
      by_cases hij : i = j
      · subst hij
        have h1 := congrFun (congrFun (show Y = (2 : ℂ) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ) from rfl) i) i
        rw [hY_eq, hcY0, zero_smul, add_zero] at h1
        simpa [hDiagZero i] using h1
      · simp [hij]
    rw [hY0, Matrix.conjTranspose_zero, Matrix.zero_mul] at hY_unit
    obtain ⟨i0, _⟩ := hShift
    have h1 := congrFun (congrFun hY_unit i0) i0
    simp at h1
  · have hDiagY0 : ∀ i : M, (cY / γ0) * d0 i + zY = 0 := by
      intro i
      have h1 := congrFun (congrFun hYG0 i) i
      have hYi : Y i i = 0 := by simp [Y, hDiagZero i]
      rw [hYi] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        hDiag i, smul_eq_mul, mul_zero, add_zero, mul_one] at h1
      exact h1.symm
    obtain ⟨i0, hi0⟩ := hShift
    have hd_const : ∀ i : M, d0 i = d0 i0 := by
      intro i
      have h1 := hDiagY0 i; have h2 := hDiagY0 i0
      have h3 : (cY / γ0) * (d0 i - d0 i0) = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (div_ne_zero hcY_ne hγ0))
    have hY_cH : Y = cY • H := by
      rw [hYG0]; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          hDiag i, smul_eq_mul, mul_zero, add_zero, mul_one]
        exact hDiagY0 i
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.one_apply_ne hij, smul_eq_mul, zero_add, mul_zero, add_zero]
        rw [← mul_assoc, div_mul_cancel₀ _ hγ0]
    have hH_sq_diag : (star cY * cY) • (H * H) = 1 := by
      have h1 := hY_unit
      rw [hY_cH, Matrix.conjTranspose_smul, hH.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
      exact h1
    have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
    have hHH_ab : (H * H) a b = 0 := by
      have h1 := congrFun (congrFun hH_sq_diag a) b
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hab_ne, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (star_ne_zero.mpr hcY_ne) hcY_ne)
    have hG0_const : G0 = d0 i0 • (1 : CMatrix M M) + γ0 • H := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [G0, hd_const i]
      · simp [G0, hij]
    have hSq_ab := congrFun (congrFun hG0_sq a) b
    change (G0 * G0) a b = (1 : CMatrix M M) a b at hSq_ab
    rw [hG0_const, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at hSq_ab
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_mul,
      Matrix.one_apply_ne hab_ne, hHH_ab, smul_eq_mul, mul_zero, zero_add, add_zero] at hSq_ab
    have hFac : (2 * d0 i0 * γ0) * H a b = 0 := by linear_combination hSq_ab
    have h2dg : 2 * d0 i0 * γ0 = 0 := (mul_eq_zero.mp hFac).resolve_right hab
    have h2d : 2 * d0 i0 = 0 := (mul_eq_zero.mp h2dg).resolve_right hγ0
    exact hi0 ((mul_eq_zero.mp h2d).resolve_left (by norm_num))

/-! ### Section 2: 5-Line Trace Miracle for `(β)` Row-Gram Commutativity -/

private theorem matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero_f
    {M : Type*} [Fintype M] [DecidableEq M] (A : CMatrix M M)
    (hTr : Matrix.trace (A * Aᴴ) = 0) : A = 0 := by
  have hRe : ∑ i : M, ∑ j : M, ‖A i j‖ ^ 2 = 0 := by
    have h1 := congrArg Complex.re hTr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.zero_re] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h2 : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h2, Complex.ofReal_re]
  ext i j
  have hSumI : ∑ k : M, ‖A i k‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _).mp hRe
      i (Finset.mem_univ i)
  have hSq0 : ‖A i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hSumI j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq0)

set_option maxHeartbeats 600000 in
/-- **5-Line Trace Miracle (`beta_both_row_grams_diag_forces_symW_or_antipodal`):**
For ANY Hermitian involution `G0` on ANY finite type `M` and ANY active `(β)` gate `g`
(`F : ActiveSliceFormGen G0 g`, `‖vecIP F.u0p F.u0m‖ < 1`, `‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`):
if BOTH off-diagonal row Grams `B00 * B01ᴴ` and `B10 * B11ᴴ` are diagonal, then EITHER
1. **`F.Wᴴ * G0 * F.W = G0`** (`W` commutes with `G0`, supplying `hSymW` with `σ = +1`!), OR
2. **ANTIPODAL:** **`F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0`**! -/
theorem beta_both_row_grams_diag_forces_symW_or_antipodal {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen G0 g) (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hRow0_diag : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1_diag : ∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) :
    F.Wᴴ * G0 * F.W = G0 ∨ F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0 := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hAddP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  obtain ⟨hc0_prod_pos, _, _⟩ := beta_adj_grams_unitary_scaled G0 hG0_herm hG0_sq g hgl hgr F hAct hBeta
  set c0 : ℝ := ‖F.u0p 0‖ ^ 2
  have hc0_pos : 0 < c0 := by
    by_contra h; push_neg at h
    have h0 : c0 = 0 := le_antisymm h (sq_nonneg _)
    rw [h0] at hc0_prod_pos; norm_num at hc0_prod_pos
  have hc1_pos : 0 < 1 - c0 := by nlinarith
  have hNormSq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hp1_sq : ‖F.u0p 1‖ ^ 2 = 1 - c0 := by
    have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two, hNormSq] at h
    have hR : c0 + ‖F.u0p 1‖ ^ 2 = 1 := by exact_mod_cast h
    linarith
  have hm1_sq : ‖F.u0m 1‖ ^ 2 = 1 - c0 := by
    have h := F.hu0m; simp only [vecIP, Fin.sum_univ_two, hNormSq] at h
    have hR : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by exact_mod_cast h
    linarith
  let s0 : ℝ := Real.sqrt c0
  let s1 : ℝ := Real.sqrt (1 - c0)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hc0_pos
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hc1_pos
  have hs0_ne : (s0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs0_pos)
  have hs1_ne : (s1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs1_pos)
  have hs0_sq : (s0 : ℂ) * (s0 : ℂ) = (c0 : ℂ) := by
    have : s0 * s0 = c0 := Real.mul_self_sqrt (le_of_lt hc0_pos); exact_mod_cast this
  have hs1_sq : (s1 : ℂ) * (s1 : ℂ) = ((1 - c0 : ℝ) : ℂ) := by
    have : s1 * s1 = 1 - c0 := Real.mul_self_sqrt (le_of_lt hc1_pos); exact_mod_cast this
  let a0 : ℂ := F.u0p 0 / (s0 : ℂ)
  let b0 : ℂ := F.u0m 0 / (s0 : ℂ)
  let a1 : ℂ := F.u0p 1 / (s1 : ℂ)
  let b1 : ℂ := F.u0m 1 / (s1 : ℂ)
  have ha0 : star a0 * a0 = 1 := by
    simp only [a0, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hNormSq, hs0_sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos))
  have hb0 : star b0 * b0 = 1 := by
    simp only [b0, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hNormSq, ← hBeta, hs0_sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos))
  have ha1 : star a1 * a1 = 1 := by
    simp only [a1, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hNormSq, hp1_sq, hs1_sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hc1_pos))
  have hb1 : star b1 * b1 = 1 := by
    simp only [b1, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hNormSq, hm1_sq, hs1_sq]
    exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hc1_pos))
  let lam : ℂ := b1 * star a1 * (a0 * star b0)
  have hlam_unit : star lam * lam = 1 := by
    simp only [lam, star_mul', star_star]
    calc star b1 * a1 * (star a0 * b0) * (b1 * star a1 * (a0 * star b0))
        = (star a0 * a0) * (star b0 * b0) * (star a1 * a1) * (star b1 * b1) := by ring
      _ = 1 := by rw [ha0, hb0, ha1, hb1]; ring
  have hlam_ne1 : lam ≠ 1 := by
    intro h1
    have hb1_eq : b1 * a0 = a1 * b0 := by
      have h2 : lam * (a1 * b0) = 1 * (a1 * b0) := by rw [h1]
      have hL : lam * (a1 * b0) = b1 * a0 := by
        simp only [lam]
        calc b1 * star a1 * (a0 * star b0) * (a1 * b0)
            = b1 * a0 * (star a1 * a1) * (star b0 * b0) := by ring
          _ = b1 * a0 := by rw [ha1, hb0]; ring
      rwa [hL, one_mul] at h2
    have hIP_eq : vecIP F.u0p F.u0m = star a0 * b0 := by
      have hu0p0 : F.u0p 0 = (s0 : ℂ) * a0 := (mul_div_cancel₀ _ hs0_ne).symm
      have hu0m0 : F.u0m 0 = (s0 : ℂ) * b0 := (mul_div_cancel₀ _ hs0_ne).symm
      have hu0p1 : F.u0p 1 = (s1 : ℂ) * a1 := (mul_div_cancel₀ _ hs1_ne).symm
      have hu0m1 : F.u0m 1 = (s1 : ℂ) * b1 := (mul_div_cancel₀ _ hs1_ne).symm
      have hRat : star a1 * b1 = star a0 * b0 := by
        calc star a1 * b1 = star a1 * (b1 * a0) * star a0 := by
                calc star a1 * b1 = star a1 * b1 * (star a0 * a0) := by rw [ha0, mul_one]
                  _ = star a1 * (b1 * a0) * star a0 := by ring
          _ = star a1 * (a1 * b0) * star a0 := by rw [hb1_eq]
          _ = (star a1 * a1) * (star a0 * b0) := by ring
          _ = star a0 * b0 := by rw [ha1, one_mul]
      simp only [vecIP, Fin.sum_univ_two, hu0p0, hu0m0, hu0p1, hu0m1, star_mul']
      have hss0 : star (s0 : ℂ) = (s0 : ℂ) := by simp
      have hss1 : star (s1 : ℂ) = (s1 : ℂ) := by simp
      rw [hss0, hss1]
      calc (s0 : ℂ) * star a0 * ((s0 : ℂ) * b0) + (s1 : ℂ) * star a1 * ((s1 : ℂ) * b1)
          = ((s0 : ℂ) * (s0 : ℂ)) * (star a0 * b0) + ((s1 : ℂ) * (s1 : ℂ)) * (star a1 * b1) := by ring
        _ = (c0 : ℂ) * (star a0 * b0) + ((1 - c0 : ℝ) : ℂ) * (star a0 * b0) := by
            rw [hs0_sq, hs1_sq, hRat]
        _ = star a0 * b0 := by push_cast; ring
    have hNorm1 : ‖vecIP F.u0p F.u0m‖ ^ 2 = 1 := by
      have hC : ((‖vecIP F.u0p F.u0m‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hNormSq, hIP_eq, star_mul', star_star]
        calc (a0 * star b0) * (star a0 * b0) = (star a0 * a0) * (star b0 * b0) := by ring
          _ = 1 := by rw [ha0, hb0, mul_one]
      exact_mod_cast hC
    have hLt1 : ‖vecIP F.u0p F.u0m‖ ^ 2 < 1 := by nlinarith [norm_nonneg (vecIP F.u0p F.u0m)]
    linarith
  let U0 : CMatrix M M := a0 • Pp + b0 • Pm
  let Dlam : CMatrix M M := Pp + lam • Pm
  let K : CMatrix M M := U0 * F.Wᴴ * U0
  have ha0' : a0 * star a0 = 1 := by rw [mul_comm]; exact ha0
  have hb0' : b0 * star b0 = 1 := by rw [mul_comm]; exact hb0
  have hU0_l : U0ᴴ * U0 = 1 := by
    simp only [U0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add, ha0', hb0', one_smul, hAddP]
  have hU0_r : U0 * U0ᴴ = 1 := by
    simp only [U0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add, ha0, hb0, one_smul, hAddP]
  have hK_l : Kᴴ * K = 1 := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U0ᴴ U0, hU0_l, Matrix.one_mul, ← Matrix.mul_assoc F.W F.Wᴴ, F.hW_r,
      Matrix.one_mul, hU0_l]
  have hK_r : K * Kᴴ = 1 := by
    simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U0 U0ᴴ, hU0_r, Matrix.one_mul, ← Matrix.mul_assoc F.Wᴴ F.W, F.hW_l,
      Matrix.one_mul, hU0_r]
  have hU1_eq : (a1 • Pp + b1 • Pm) = (a1 * star a0) • (U0 * Dlam) := by
    simp only [U0, Dlam, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add, smul_add]
    congr 1
    · congr 1; calc a1 = a1 * (star a0 * a0) := by rw [ha0, mul_one]
        _ = a1 * star a0 * a0 := by ring
    · congr 1; simp only [lam]
      calc b1 = b1 * (star a0 * a0) * (star b0 * b0) * (star a1 * a1) := by rw [ha0, hb0, ha1]; ring
        _ = a1 * star a0 * (b1 * star a1 * (a0 * star b0) * b0) := by ring
  have hU1_eq' : (a1 • Pp + b1 • Pm) = (a1 * star a0) • (Dlam * U0) := by
    rw [hU1_eq]; congr 1
    simp only [U0, Dlam, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    congr 1; congr 1; ring
  let αc : ℂ := (s0 : ℂ) * (s1 : ℂ) * (a1 * star a0)
  have hαc_ne : αc ≠ 0 := by
    have ha0_ne : star a0 ≠ 0 := fun h => by rw [h, zero_mul] at ha0; norm_num at ha0
    have ha1_ne : a1 ≠ 0 := fun h => by rw [h, mul_zero] at ha1; norm_num at ha1
    exact mul_ne_zero (mul_ne_zero hs0_ne hs1_ne) (mul_ne_zero ha1_ne ha0_ne)
  have hB00_eq : gBlk g 0 0 = (s0 : ℂ) • (F.V0 * U0) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    rw [h00]; simp only [U0, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> [exact (mul_div_cancel₀ _ hs0_ne).symm; exact (mul_div_cancel₀ _ hs0_ne).symm]
  have hB10_eq : gBlk g 1 0 = (s1 : ℂ) • (F.V0 * (a1 • Pp + b1 • Pm)) := by
    have h10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
    rw [h10]; simp only [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> [exact (mul_div_cancel₀ _ hs1_ne).symm; exact (mul_div_cancel₀ _ hs1_ne).symm]
  have hB01_h : (gBlk g 0 1)ᴴ = (-(s1 : ℂ)) • (F.Wᴴ * (a1 • Pp + b1 • Pm) * F.V0ᴴ) := by
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 0
    rw [h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      star_neg, star_star, hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
    congr 1 <;> congr 1
    · rw [neg_mul, mul_div_cancel₀ _ hs1_ne]
    · rw [neg_mul, mul_div_cancel₀ _ hs1_ne]
  have hB11_h : (gBlk g 1 1)ᴴ = (s0 : ℂ) • (F.Wᴴ * U0 * F.V0ᴴ) := by
    have h11 : gBlk g 1 1 = (star (F.u0p 0)) • (F.V0 * Pp * F.W) + (star (F.u0m 0)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 1
    rw [h11]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      star_star, hPp_h, hPm_h, U0, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
    congr 1 <;> congr 1
    · exact (mul_div_cancel₀ _ hs0_ne).symm
    · exact (mul_div_cancel₀ _ hs0_ne).symm
  let A := K * Dlam
  let B := Dlam * K
  have hX0_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ = (-αc) • (F.V0 * A * F.V0ᴴ) := by
    rw [hB00_eq, hB01_h, hU1_eq]
    simp only [A, K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; simp only [αc]; ring
  have hX1_eq : gBlk g 1 0 * (gBlk g 1 1)ᴴ = αc • (F.V0 * B * F.V0ᴴ) := by
    rw [hB10_eq, hB11_h, hU1_eq']
    simp only [B, K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; simp only [αc]; ring
  have hDiagComm : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ =
      (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
    have hD0 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = Matrix.diagonal (fun i => (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hRow0_diag i j hij]
    have hD1 : (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ =
        Matrix.diagonal (fun i => star ((gBlk g 1 0 * (gBlk g 1 1)ᴴ) i i)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [hij, Matrix.conjTranspose_apply, hRow1_diag j i (Ne.symm hij)]
    rw [hD0, hD1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hAB_comm : A * Bᴴ = Bᴴ * A := by
    rw [hX0_eq, hX1_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul] at hDiagComm
    have h1 : (-αc * star αc) • (F.V0 * (A * Bᴴ) * F.V0ᴴ) =
        (-αc * star αc) • (F.V0 * (Bᴴ * A) * F.V0ᴴ) := by
      have hL : (F.V0 * A * F.V0ᴴ) * (F.V0 * B * F.V0ᴴ)ᴴ = F.V0 * (A * Bᴴ) * F.V0ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      have hR : (F.V0 * B * F.V0ᴴ)ᴴ * (F.V0 * A * F.V0ᴴ) = F.V0 * (Bᴴ * A) * F.V0ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
      rw [hL, hR] at hDiagComm
      have hSc : star αc * (-αc) = -αc * star αc := by ring
      rwa [hSc] at hDiagComm
    have h2 : F.V0 * (A * Bᴴ) * F.V0ᴴ = F.V0 * (Bᴴ * A) * F.V0ᴴ :=
      smul_right_injective _ (mul_ne_zero (neg_ne_zero.mpr hαc_ne) (star_ne_zero.mpr hαc_ne)) h1
    have h3 := congrArg (fun X => F.V0ᴴ * X * F.V0) h2
    dsimp only at h3
    have hV0_conj : ∀ M0 : CMatrix M M, F.V0ᴴ * (F.V0 * M0 * F.V0ᴴ) * F.V0 = M0 := fun M0 => by
      calc F.V0ᴴ * (F.V0 * M0 * F.V0ᴴ) * F.V0
          = (F.V0ᴴ * F.V0) * M0 * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
        _ = M0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    rwa [hV0_conj, hV0_conj] at h3
  have hDlam_h : Dlamᴴ = Pp + star lam • Pm := by simp [Dlam, hPp_h, hPm_h]
  have hDlam_Pp : Dlam * Pp = Pp := by simp [Dlam, Matrix.add_mul, hPp2, hPmPp]
  have hDlam_h_Pp : Dlamᴴ * Pp = Pp := by simp [hDlam_h, Matrix.add_mul, hPp2, hPmPp]
  have hPp_ABh_Pp : Pp * (A * Bᴴ) * Pp =
      (Pp * K * Pp) * (Pp * K * Pp)ᴴ + lam • ((Pp * K * Pm) * (Pp * K * Pm)ᴴ) := by
    have h1 : Pp * (A * Bᴴ) * Pp = Pp * K * Dlam * Kᴴ * Pp := by
      simp only [A, B, Matrix.conjTranspose_mul, Matrix.mul_assoc, hDlam_h_Pp]
    rw [h1]
    simp only [Dlam, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
    congr 1
    · rw [← Matrix.mul_assoc Pp Pp, hPp2]
    · congr 1; rw [← Matrix.mul_assoc Pm Pm, hPm2]
  have hPp_BhA_Pp : Pp * (Bᴴ * A) * Pp =
      (Pp * K * Pp)ᴴ * (Pp * K * Pp) + star lam • ((Pm * K * Pp)ᴴ * (Pm * K * Pp)) := by
    have h1 : Pp * (Bᴴ * A) * Pp = Pp * Kᴴ * Dlamᴴ * K * Pp := by
      simp only [A, B, Matrix.conjTranspose_mul, Matrix.mul_assoc, hDlam_Pp]
    rw [h1]
    simp only [hDlam_h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
    congr 1
    · rw [← Matrix.mul_assoc Pp Pp, hPp2]
    · congr 1; rw [← Matrix.mul_assoc Pm Pm, hPm2]
  have hTrEq1 : Matrix.trace ((Pp * K * Pp) * (Pp * K * Pp)ᴴ) =
      Matrix.trace ((Pp * K * Pp)ᴴ * (Pp * K * Pp)) := Matrix.trace_mul_comm _ _
  have hTrEq2 : Matrix.trace ((Pp * K * Pm) * (Pp * K * Pm)ᴴ) =
      Matrix.trace ((Pm * K * Pp)ᴴ * (Pm * K * Pp)) := by
    have hSumR : (Pp * K * Pp) * (Pp * K * Pp)ᴴ + (Pp * K * Pm) * (Pp * K * Pm)ᴴ = Pp := by
      simp only [Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
      calc Pp * (K * (Pp * (Pp * (Kᴴ * Pp)))) + Pp * (K * (Pm * (Pm * (Kᴴ * Pp))))
          = Pp * K * (Pp + Pm) * Kᴴ * Pp := by
              rw [← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pm Pm, hPm2]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Pp * (K * Kᴴ) * Pp := by rw [hAddP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pp := by rw [hK_r, Matrix.mul_one, hPp2]
    have hSumL : (Pp * K * Pp)ᴴ * (Pp * K * Pp) + (Pm * K * Pp)ᴴ * (Pm * K * Pp) = Pp := by
      simp only [Matrix.conjTranspose_mul, hPp_h, hPm_h, Matrix.mul_assoc]
      calc Pp * (Kᴴ * (Pp * (Pp * (K * Pp)))) + Pp * (Kᴴ * (Pm * (Pm * (K * Pp))))
          = Pp * Kᴴ * (Pp + Pm) * K * Pp := by
              rw [← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc Pm Pm, hPm2]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Pp * (Kᴴ * K) * Pp := by rw [hAddP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pp := by rw [hK_l, Matrix.mul_one, hPp2]
    have h1 := congrArg Matrix.trace hSumR
    have h2 := congrArg Matrix.trace hSumL
    rw [Matrix.trace_add] at h1 h2
    linear_combination h1 - h2 - hTrEq1
  have hTrDiff : (lam - star lam) * Matrix.trace ((Pp * K * Pm) * (Pp * K * Pm)ᴴ) = 0 := by
    have h1 : Matrix.trace (Pp * (A * Bᴴ) * Pp) = Matrix.trace (Pp * (Bᴴ * A) * Pp) := by
      rw [hAB_comm]
    rw [hPp_ABh_Pp, hPp_BhA_Pp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hTrEq1, ← hTrEq2] at h1
    linear_combination h1
  rcases mul_eq_zero.mp hTrDiff with hLamReal | hTr0
  · right
    have hLamEq : lam = star lam := sub_eq_zero.mp hLamReal
    have hLam2 : lam ^ 2 = 1 := by rw [sq]; nth_rw 1 [hLamEq]; exact hlam_unit
    have hLamM1 : lam = -1 := (sq_eq_one_iff.mp hLam2).resolve_left hlam_ne1
    have hb1_eq : b1 * a0 = -(a1 * b0) := by
      have h2 : lam * (a1 * b0) = (-1) * (a1 * b0) := by rw [hLamM1]
      have hL : lam * (a1 * b0) = b1 * a0 := by
        simp only [lam]
        calc b1 * star a1 * (a0 * star b0) * (a1 * b0)
            = b1 * a0 * (star a1 * a1) * (star b0 * b0) := by ring
          _ = b1 * a0 := by rw [ha1, hb0]; ring
      rw [hL] at h2; linear_combination h2
    have hu0p0 : F.u0p 0 = (s0 : ℂ) * a0 := (mul_div_cancel₀ _ hs0_ne).symm
    have hu0m0 : F.u0m 0 = (s0 : ℂ) * b0 := (mul_div_cancel₀ _ hs0_ne).symm
    have hu0p1 : F.u0p 1 = (s1 : ℂ) * a1 := (mul_div_cancel₀ _ hs1_ne).symm
    have hu0m1 : F.u0m 1 = (s1 : ℂ) * b1 := (mul_div_cancel₀ _ hs1_ne).symm
    rw [hu0p0, hu0m0, hu0p1, hu0m1]
    linear_combination ((s0 : ℂ) * (s1 : ℂ)) * hb1_eq
  · left
    have hPpKPm : Pp * K * Pm = 0 := matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero_f _ hTr0
    have hPmKPp : Pm * K * Pp = 0 := by
      have hTr0' : Matrix.trace ((Pm * K * Pp) * (Pm * K * Pp)ᴴ) = 0 := by
        rw [Matrix.trace_mul_comm, ← hTrEq2, hTr0]
      exact matrix_eq_zero_of_trace_mul_conjTranspose_eq_zero_f _ hTr0'
    have hK_comm : K * G0 = G0 * K := by
      calc K * G0 = (Pp + Pm) * K * (Pp - Pm) := by rw [hAddP, Matrix.one_mul, hSubP]
        _ = Pp * K * Pp - Pm * K * Pm := by
            simp only [Matrix.add_mul, Matrix.mul_sub, hPpKPm, hPmKPp]; abel
        _ = (Pp - Pm) * K * (Pp + Pm) := by
            simp only [Matrix.sub_mul, Matrix.mul_add, hPpKPm, hPmKPp]; abel
        _ = G0 * K := by rw [hSubP, hAddP, Matrix.mul_one]
    have hU0_comm : U0 * G0 = G0 * U0 := by
      calc U0 * G0 = (a0 • Pp + b0 • Pm) * (Pp - Pm) := by rw [← hSubP]
        _ = a0 • Pp - b0 • Pm := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, hPp2, hPm2, hPpPm, hPmPp,
              smul_zero, add_zero, zero_add]
        _ = (Pp - Pm) * (a0 • Pp + b0 • Pm) := by
            symm
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, hPp2, hPm2, hPpPm, hPmPp,
              sub_zero, zero_sub]
            simp only [smul_neg, sub_eq_add_neg]
        _ = G0 * U0 := by rw [hSubP]
    have hU0h_comm : U0ᴴ * G0 = G0 * U0ᴴ := by
      have h := congrArg Matrix.conjTranspose hU0_comm
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG0_herm.eq] at h
      exact h.symm
    have hWh_comm : F.Wᴴ * G0 = G0 * F.Wᴴ := by
      have hWh_eq : F.Wᴴ = U0ᴴ * K * U0ᴴ := by
        simp only [K, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U0ᴴ U0, hU0_l, Matrix.one_mul,
          ← Matrix.mul_assoc F.Wᴴ U0, Matrix.mul_assoc F.Wᴴ U0 U0ᴴ, hU0_r, Matrix.mul_one]
      rw [hWh_eq]
      calc U0ᴴ * K * U0ᴴ * G0 = U0ᴴ * (K * (U0ᴴ * G0)) := by simp only [Matrix.mul_assoc]
        _ = U0ᴴ * (K * (G0 * U0ᴴ)) := by rw [hU0h_comm]
        _ = U0ᴴ * ((K * G0) * U0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = U0ᴴ * ((G0 * K) * U0ᴴ) := by rw [hK_comm]
        _ = (U0ᴴ * G0) * (K * U0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (G0 * U0ᴴ) * (K * U0ᴴ) := by rw [hU0h_comm]
        _ = G0 * (U0ᴴ * K * U0ᴴ) := by simp only [Matrix.mul_assoc]
    calc F.Wᴴ * G0 * F.W = G0 * (F.Wᴴ * F.W) := by rw [hWh_comm, Matrix.mul_assoc]
      _ = G0 := by rw [F.hW_l, Matrix.mul_one]

set_option maxHeartbeats 400000 in
/-- **Instant Kill of `(diag, diag)` + Antipodal at `c0 = 1/2 ∨ p0 = p1`
(`beta_both_row_grams_diag_antipodal_c_half_or_p_half_false`):**
For ANY connected shifted Hermitian involution `G0 = diag(d0) + γ0 • H` (`Tr Pp ≥ 2`, `Tr Pm ≥ 2` —
BOTH shifted non-bipartite AND bipartite `tiltedGt`!) and ANY active `(β)` gate `g` with BOTH
off-diagonal row Grams diagonal AND antipodal (`F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0`) AND
(`‖F.u0p 0‖^2 = 1/2 ∨ p0 = p1`):
`POP(g, k) = ketBra wp wp + ketBra wm wm ∈ InStrictB2L H` — IMMEDIATE CONTRADICTION with
`comm_G0_rank1_per_sector_not_in_L`!! -/
theorem beta_both_row_grams_diag_antipodal_c_half_or_p_half_false
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hRow0_diag : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1_diag : ∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hHalfOr : ‖F.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1)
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
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  obtain ⟨hc0_prod_pos, hU01, hU11⟩ := beta_adj_grams_unitary_scaled G0 hG0_herm hG0_sq g hgl hgr F hAct hBeta
  set c0 : ℝ := ‖F.u0p 0‖ ^ 2
  have hc0_pos : 0 < c0 := by
    by_contra h; push_neg at h
    have h0 : c0 = 0 := le_antisymm h (sq_nonneg _)
    rw [h0] at hc0_prod_pos; norm_num at hc0_prod_pos
  have hc1_pos : 0 < 1 - c0 := by nlinarith
  have hc0_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
  have hc1_ne : ((1 - c0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc1_pos)
  have hNormSq : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hp0_sq : star (F.u0p 0) * F.u0p 0 = (c0 : ℂ) := hNormSq _
  have hm0_sq : star (F.u0m 0) * F.u0m 0 = (c0 : ℂ) := by rw [hNormSq, ← hBeta]
  have hp1_sq : star (F.u0p 1) * F.u0p 1 = ((1 - c0 : ℝ) : ℂ) := by
    have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two] at h; push_cast; linear_combination h - hp0_sq
  have hm1_sq : star (F.u0m 1) * F.u0m 1 = ((1 - c0 : ℝ) : ℂ) := by
    have h := F.hu0m; simp only [vecIP, Fin.sum_univ_two] at h; push_cast; linear_combination h - hm0_sq
  have hV0_mul : ∀ X : CMatrix M M, F.V0ᴴ * (F.V0 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
  have hB00_sq : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    rw [h00]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, hV0_mul, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, mul_comm (F.u0p 0), mul_comm (F.u0m 0), hp0_sq, hm0_sq,
      ← smul_add, invSectorP_sum G0]
  have hB10_sq : (gBlk g 1 0)ᴴ * gBlk g 1 0 = ((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    have h10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
    rw [h10]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, hV0_mul, hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [smul_smul, smul_smul, mul_comm (F.u0p 1), mul_comm (F.u0m 1), hp1_sq, hm1_sq,
      ← smul_add, invSectorP_sum G0]
  let d0v : M → ℂ := fun i => (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i i
  let d1v : M → ℂ := fun i => (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i i
  have hD0_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ = Matrix.diagonal d0v := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [d0v]
    · simp [hij, hRow0_diag i j hij]
  have hD1_eq : gBlk g 1 0 * (gBlk g 1 1)ᴴ = Matrix.diagonal d1v := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [d1v]
    · simp [hij, hRow1_diag i j hij]
  have hd0_sq : ∀ k : M, star (d0v k) * d0v k = ((c0 * (1 - c0) : ℝ) : ℂ) := fun k => by
    have h1 := congrFun (congrFun hU01 k) k
    rw [hD0_eq] at h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h1
  have hd1_sq : ∀ k : M, star (d1v k) * d1v k = ((c0 * (1 - c0) : ℝ) : ℂ) := fun k => by
    have h1 := congrFun (congrFun hU11 k) k
    rw [hD1_eq] at h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h1
  have hB01_row : ∀ k m : M, gBlk g 0 1 k m = (star (d0v k) / (c0 : ℂ)) * gBlk g 0 0 k m := by
    have hEq : (c0 : ℂ) • gBlk g 0 1 = (Matrix.diagonal d0v)ᴴ * gBlk g 0 0 := by
      calc (c0 : ℂ) • gBlk g 0 1 = gBlk g 0 1 * ((c0 : ℂ) • (1 : CMatrix M M)) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
        _ = gBlk g 0 1 * ((gBlk g 0 0)ᴴ * gBlk g 0 0) := by rw [hB00_sq]
        _ = (gBlk g 0 0 * (gBlk g 0 1)ᴴ)ᴴ * gBlk g 0 0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Matrix.diagonal d0v)ᴴ * gBlk g 0 0 := by rw [hD0_eq]
    intro k m
    have h1 := congrFun (congrFun hEq k) m
    rw [diag_conjTranspose_f, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h1
    field_simp [hc0_ne]; linear_combination h1
  have hB11_row : ∀ k m : M, gBlk g 1 1 k m = (star (d1v k) / ((1 - c0 : ℝ) : ℂ)) * gBlk g 1 0 k m := by
    have hEq : ((1 - c0 : ℝ) : ℂ) • gBlk g 1 1 = (Matrix.diagonal d1v)ᴴ * gBlk g 1 0 := by
      calc ((1 - c0 : ℝ) : ℂ) • gBlk g 1 1 = gBlk g 1 1 * (((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M)) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
        _ = gBlk g 1 1 * ((gBlk g 1 0)ᴴ * gBlk g 1 0) := by rw [hB10_sq]
        _ = (gBlk g 1 0 * (gBlk g 1 1)ᴴ)ᴴ * gBlk g 1 0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Matrix.diagonal d1v)ᴴ * gBlk g 1 0 := by rw [hD1_eq]
    intro k m
    have h1 := congrFun (congrFun hEq k) m
    rw [diag_conjTranspose_f, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h1
    field_simp [hc1_ne]; linear_combination h1
  let k : M := Classical.arbitrary M
  let w : M → ℂ := fun m => star (F.V0 k m)
  let wp : M → ℂ := Pp.mulVec w
  let wm : M → ℂ := Pm.mulVec w
  have hRowP : ∀ (a : Qubit) (m : M),
      star (gBlk g a 0 k m) = star (F.u0p a) * wp m + star (F.u0m a) * wm m := by
    intro a m
    have hB := congrFun (congrFun (F.hBlk0 a) k) m
    rw [hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, star_add,
      star_mul', star_sum, wp, wm, Matrix.mulVec, dotProduct, w, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
    · have hPmx : star (Pp x m) = Pp m x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h m) x
      rw [hPmx]; ring
    · have hPmx : star (Pm x m) = Pm m x := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h m) x
      rw [hPmx]; ring
  have hKb01 : ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) =
      (((1 - c0) / c0 : ℝ) : ℂ) •
        ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) := by
    ext i j
    simp only [ketBra_apply_f, Matrix.smul_apply, smul_eq_mul, hB01_row k i, hB01_row k j,
      star_mul', star_div₀, star_star]
    have hsc : star (c0 : ℂ) = (c0 : ℂ) := by simp
    rw [hsc]
    have h1 : (d0v k / (c0 : ℂ)) * (star (d0v k) / (c0 : ℂ)) = (((1 - c0) / c0 : ℝ) : ℂ) := by
      have h2 : d0v k * star (d0v k) = ((c0 * (1 - c0) : ℝ) : ℂ) := by rw [mul_comm]; exact hd0_sq k
      push_cast; field_simp [hc0_ne]; push_cast at h2; linear_combination h2
    calc d0v k / (c0 : ℂ) * star (gBlk g 0 0 k i) * (star (d0v k) / (c0 : ℂ) * gBlk g 0 0 k j)
        = (d0v k / (c0 : ℂ) * (star (d0v k) / (c0 : ℂ))) * (star (gBlk g 0 0 k i) * gBlk g 0 0 k j) := by ring
      _ = (((1 - c0) / c0 : ℝ) : ℂ) * (star (gBlk g 0 0 k i) * gBlk g 0 0 k j) := by rw [h1]
  have hc1_ne' : (1 : ℂ) - (c0 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc1_pos)
  have hKb11 : ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)) =
      ((c0 / (1 - c0) : ℝ) : ℂ) •
        ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m)) := by
    ext i j
    simp only [ketBra_apply_f, Matrix.smul_apply, smul_eq_mul, hB11_row k i, hB11_row k j,
      star_mul', star_div₀, star_star]
    have hsc : star ((1 - c0 : ℝ) : ℂ) = ((1 - c0 : ℝ) : ℂ) := by simp
    rw [hsc]
    have h1 : (d1v k / ((1 - c0 : ℝ) : ℂ)) * (star (d1v k) / ((1 - c0 : ℝ) : ℂ)) =
        ((c0 / (1 - c0) : ℝ) : ℂ) := by
      have h2 : d1v k * star (d1v k) = ((c0 * (1 - c0) : ℝ) : ℂ) := by rw [mul_comm]; exact hd1_sq k
      push_cast; field_simp [hc1_ne']; push_cast at h2; linear_combination h2
    calc d1v k / ((1 - c0 : ℝ) : ℂ) * star (gBlk g 1 0 k i) *
            (star (d1v k) / ((1 - c0 : ℝ) : ℂ) * gBlk g 1 0 k j)
        = (d1v k / ((1 - c0 : ℝ) : ℂ) * (star (d1v k) / ((1 - c0 : ℝ) : ℂ))) *
            (star (gBlk g 1 0 k i) * gBlk g 1 0 k j) := by ring
      _ = ((c0 / (1 - c0) : ℝ) : ℂ) * (star (gBlk g 1 0 k i) * gBlk g 1 0 k j) := by rw [h1]
  have hCross0 : ((1 - c0 : ℝ) : ℂ) * (star (F.u0p 0) * F.u0m 0) +
      (c0 : ℂ) * (star (F.u0p 1) * F.u0m 1) = 0 := by
    have hp0_ne : F.u0p 0 ≠ 0 := fun h => by rw [h, mul_zero] at hp0_sq; exact hc0_ne hp0_sq.symm
    have h1 : F.u0p 0 * (((1 - c0 : ℝ) : ℂ) * (star (F.u0p 0) * F.u0m 0) +
        (c0 : ℂ) * (star (F.u0p 1) * F.u0m 1)) = 0 := by
      have h2 : F.u0p 0 * F.u0m 1 = -(F.u0p 1 * F.u0m 0) := by linear_combination hAnti
      calc F.u0p 0 * (((1 - c0 : ℝ) : ℂ) * (star (F.u0p 0) * F.u0m 0) +
              (c0 : ℂ) * (star (F.u0p 1) * F.u0m 1))
          = ((1 - c0 : ℝ) : ℂ) * (star (F.u0p 0) * F.u0p 0) * F.u0m 0 +
            (c0 : ℂ) * star (F.u0p 1) * (F.u0p 0 * F.u0m 1) := by ring
        _ = ((1 - c0 : ℝ) : ℂ) * (c0 : ℂ) * F.u0m 0 +
            (c0 : ℂ) * star (F.u0p 1) * (-(F.u0p 1 * F.u0m 0)) := by rw [hp0_sq, h2]
        _ = (c0 : ℂ) * (((1 - c0 : ℝ) : ℂ) - star (F.u0p 1) * F.u0p 1) * F.u0m 0 := by ring
        _ = 0 := by rw [hp1_sq]; ring
    exact (mul_eq_zero.mp h1).resolve_left hp0_ne
  have hPopEq :
      (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                  ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
      (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                  ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
      ketBra wp wp + ketBra wm wm := by
    rw [hKb01, hKb11]
    have hHalfOr' : c0 = 1 / 2 ∨ p0 = p1 := hHalfOr
    have hCoef1 : p0 * c0 + p1 * (1 - c0) = 1 / 2 := by
      rcases hHalfOr' with hH | hP
      · rw [hH]; linarith
      · rw [hP] at hpSum ⊢; linarith [mul_add p1 c0 (1 - c0)]
    have hCoef2 : p0 * (1 - c0) + p1 * c0 = 1 / 2 := by
      rcases hHalfOr' with hH | hP
      · rw [hH]; linarith
      · rw [hP] at hpSum ⊢; linarith [mul_add p1 (1 - c0) c0]
    have hα0 : (p0 : ℂ) + (p1 : ℂ) * (((1 - c0) / c0 : ℝ) : ℂ) = (1 / 2 : ℂ) / (c0 : ℂ) := by
      have h1 : (p0 : ℂ) * (c0 : ℂ) + (p1 : ℂ) * (1 - (c0 : ℂ)) = (1 / 2 : ℂ) := by
        have h := congrArg ((↑) : ℝ → ℂ) hCoef1
        push_cast at h; exact h
      calc (p0 : ℂ) + (p1 : ℂ) * (((1 - c0) / c0 : ℝ) : ℂ)
          = ((p0 : ℂ) * (c0 : ℂ) + (p1 : ℂ) * (1 - (c0 : ℂ))) / (c0 : ℂ) := by
              push_cast; field_simp [hc0_ne]
        _ = (1 / 2 : ℂ) / (c0 : ℂ) := by rw [h1]
    have hα1 : (p0 : ℂ) + (p1 : ℂ) * ((c0 / (1 - c0) : ℝ) : ℂ) = (1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ) := by
      have h1 : (p0 : ℂ) * (1 - (c0 : ℂ)) + (p1 : ℂ) * (c0 : ℂ) = (1 / 2 : ℂ) := by
        have h := congrArg ((↑) : ℝ → ℂ) hCoef2
        push_cast at h; exact h
      calc (p0 : ℂ) + (p1 : ℂ) * ((c0 / (1 - c0) : ℝ) : ℂ)
          = ((p0 : ℂ) * (1 - (c0 : ℂ)) + (p1 : ℂ) * (c0 : ℂ)) / ((1 - c0 : ℝ) : ℂ) := by
              push_cast; field_simp [hc1_ne']
        _ = (1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ) := by rw [h1]
    have hCross_star : ((1 - c0 : ℝ) : ℂ) * (F.u0p 0 * star (F.u0m 0)) +
        (c0 : ℂ) * (F.u0p 1 * star (F.u0m 1)) = 0 := by
      have hsc1 : star ((1 - c0 : ℝ) : ℂ) = ((1 - c0 : ℝ) : ℂ) := by simp
      have hsc0 : star (c0 : ℂ) = (c0 : ℂ) := by simp
      have h := congrArg star hCross0
      simp only [star_add, star_mul', star_star, star_zero, hsc1, hsc0] at h
      linear_combination h
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply_f, star_star]
    have hGroup :
        (p0 : ℂ) * (star (gBlk g 0 0 k i) * gBlk g 0 0 k j + star (gBlk g 1 0 k i) * gBlk g 1 0 k j) +
        (p1 : ℂ) * ((((1 - c0) / c0 : ℝ) : ℂ) * (star (gBlk g 0 0 k i) * gBlk g 0 0 k j) +
                    ((c0 / (1 - c0) : ℝ) : ℂ) * (star (gBlk g 1 0 k i) * gBlk g 1 0 k j)) =
        ((1 / 2 : ℂ) / (c0 : ℂ)) * (star (gBlk g 0 0 k i) * gBlk g 0 0 k j) +
        ((1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ)) * (star (gBlk g 1 0 k i) * gBlk g 1 0 k j) := by
      rw [← hα0, ← hα1]; ring
    rw [hGroup]
    have h0j : gBlk g 0 0 k j = F.u0p 0 * star (wp j) + F.u0m 0 * star (wm j) := by
      have h := congrArg star (hRowP 0 j)
      simpa [star_add, star_mul', star_star] using h
    have h1j : gBlk g 1 0 k j = F.u0p 1 * star (wp j) + F.u0m 1 * star (wm j) := by
      have h := congrArg star (hRowP 1 j)
      simpa [star_add, star_mul', star_star] using h
    rw [hRowP 0 i, hRowP 1 i, h0j, h1j]
    have hCoeffPP : ((1 / 2 : ℂ) / (c0 : ℂ)) * (star (F.u0p 0) * F.u0p 0) +
        ((1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ)) * (star (F.u0p 1) * F.u0p 1) = 1 := by
      rw [hp0_sq, hp1_sq]; field_simp [hc0_ne, hc1_ne]; ring
    have hCoeffMM : ((1 / 2 : ℂ) / (c0 : ℂ)) * (star (F.u0m 0) * F.u0m 0) +
        ((1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ)) * (star (F.u0m 1) * F.u0m 1) = 1 := by
      rw [hm0_sq, hm1_sq]; field_simp [hc0_ne, hc1_ne]; ring
    have hCoeffPM : ((1 / 2 : ℂ) / (c0 : ℂ)) * (star (F.u0p 0) * F.u0m 0) +
        ((1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ)) * (star (F.u0p 1) * F.u0m 1) = 0 := by
      field_simp [hc0_ne, hc1_ne]; linear_combination hCross0
    have hCoeffMP : ((1 / 2 : ℂ) / (c0 : ℂ)) * (star (F.u0m 0) * F.u0p 0) +
        ((1 / 2 : ℂ) / ((1 - c0 : ℝ) : ℂ)) * (star (F.u0m 1) * F.u0p 1) = 0 := by
      field_simp [hc0_ne, hc1_ne]; linear_combination hCross_star
    linear_combination
      (wp i * star (wp j)) * hCoeffPP + (wm i * star (wm j)) * hCoeffMM +
      (wp i * star (wm j)) * hCoeffPM + (wm i * star (wp j)) * hCoeffMP
  have hPopL : InStrictB2L H (ketBra wp wp + ketBra wm wm) := by
    have h := hPop k; rwa [hPopEq] at h
  have hPp_wp : Pp.mulVec wp = wp := by simp [wp, Matrix.mulVec_mulVec, hPp2]
  have hPm_wm : Pm.mulVec wm = wm := by simp [wm, Matrix.mulVec_mulVec, hPm2]
  have hNorm1 : vecIP wp wp + vecIP wm wm = 1 := by
    have hW1 : vecIP w w = 1 := by
      have h1 := congrFun (congrFun F.hV0_r k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      simp only [vecIP, w, star_star]; exact h1
    have hAddW : wp + wm = w := by
      calc wp + wm = (Pp + Pm).mulVec w := (Matrix.add_mulVec Pp Pm w).symm
        _ = (1 : CMatrix M M).mulVec w := by rw [invSectorP_sum G0]
        _ = w := Matrix.one_mulVec w
    have hOrthW : vecIP wp wm = 0 := by
      simp only [vecIP, wp, wm, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
        Finset.mul_sum]
      calc ∑ x : M, ∑ z : M, ∑ y : M, star (Pp x y) * star (w y) * (Pm x z * w z)
          = ∑ y : M, ∑ z : M, star (w y) * w z * (∑ x : M, Pp y x * Pm x z) := by
              rw [Finset.sum_comm]
              have h1 : ∀ z : M, ∑ x : M, ∑ y : M, star (Pp x y) * star (w y) * (Pm x z * w z) =
                  ∑ y : M, ∑ x : M, star (Pp x y) * star (w y) * (Pm x z * w z) := fun _ =>
                Finset.sum_comm
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              have hPxy : star (Pp x y) = Pp y x := by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h y) x
              rw [hPxy]; ring
        _ = ∑ y : M, ∑ z : M, star (w y) * w z * (Pp * Pm) y z := rfl
        _ = 0 := by simp [hPpPm]
    have hOrthW' : vecIP wm wp = 0 := by
      have h := congrArg star hOrthW
      simp only [vecIP, star_sum, star_mul', star_star, star_zero] at h ⊢
      have : ∑ x : M, star (wm x) * wp x = ∑ x : M, wp x * star (wm x) :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [this]; exact h
    calc vecIP wp wp + vecIP wm wm
        = vecIP (wp + wm) (wp + wm) := by
            simp only [vecIP, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
            have h1 : ∑ x : M, star (wp x) * wm x = 0 := hOrthW
            have h2 : ∑ x : M, star (wm x) * wp x = 0 := hOrthW'
            linear_combination -h1 - h2
      _ = vecIP w w := by rw [hAddW]
      _ = 1 := hW1
  exact comm_G0_rank1_per_sector_not_in_L H hDiag hConn d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm
    wp wm hPp_wp hPm_wm (by rw [hNorm1]; exact one_ne_zero) hPopL

/-! ### Section 3: `c0 = 1/2` Passive × Active Closure Laws & Sharp 4×4 `g_magic` Countermodel -/

private lemma gBlk_mul_f {M : Type*} [Fintype M]
    (g₁ g₂ : CMatrix (Qubit × M) (Qubit × M)) (a b : Qubit) :
    gBlk (g₁ * g₂) a b = ∑ c : Qubit, gBlk g₁ a c * gBlk g₂ c b := by
  ext i j
  simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private theorem alpha_coords_opposite_zero_f (u0p u0m : Qubit → ℂ)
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

/-- **5-Line Book Proof (`passive_const_norm_c_half_scalar_D1_mul_active_isActive`):**
On ANY finite mediator `M` and ANY Hermitian involution `G0` with at least one nonzero
off-diagonal entry `G0 u v ≠ 0` (`u ≠ v` — covers BOTH bipartite AND shifted non-bipartite graphs,
ZERO triangle needed, ZERO `L_H` needed!):
if `g` is unitary with `(gBlk g 0 0)ᴴ * gBlk g 0 0 = (1/2) • 1` AND scalar off-diagonal Gram
`(gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1`, and `g0` is ANY active `(α)` gate (`ActiveSliceFormGen G0 g0`
with `u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0`), then **`g * g0` is STRICTLY ACTIVE**
(`¬ IsPassiveColSlice (g * g0) 0`, hence `HasActiveSixWordClosure g g0`)! -/
theorem passive_const_norm_c_half_scalar_D1_mul_active_isActive
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (u v : M) (huv : u ≠ v) (hG0_uv : G0 u v ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (_hgr : g * gᴴ = 1)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1)
    (z : ℂ) (hD1 : (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1)
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen G0 g0) (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0) :
    ¬ IsPassiveColSlice (g * g0) 0 := by
  intro hPass
  let B00 := gBlk g 0 0; let B01 := gBlk g 0 1
  let B10 := gBlk g 1 0; let B11 := gBlk g 1 1
  have hB00_r : B00 * B00ᴴ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have hL : ((2 : ℂ) • B00ᴴ) * B00 = 1 := by
      rw [Matrix.smul_mul, h00, smul_smul]; norm_num
    have hR : B00 * ((2 : ℂ) • B00ᴴ) = 1 := mul_eq_one_comm.mp hL
    rw [Matrix.mul_smul] at hR
    have h2 := congrArg (fun X => ((1 / 2 : ℝ) : ℂ) • X) hR
    simpa [smul_smul] using h2
  let d : ℂ := 2 * z
  have hB10_eq : B10 = d • B00 := by
    have hDiff : B00ᴴ * (B10 - d • B00) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hD1, h00, smul_smul]
      have h1 : d * ((1 / 2 : ℝ) : ℂ) = z := by simp only [d]; push_cast; ring
      rw [h1, sub_self]
    have hMul := congrArg (fun X => ((2 : ℂ) • B00) * X) hDiff
    dsimp only at hMul
    rw [Matrix.mul_zero, Matrix.smul_mul, ← Matrix.mul_assoc, hB00_r, Matrix.smul_mul, smul_smul] at hMul
    have h2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [h2, one_smul, Matrix.one_mul] at hMul
    exact sub_eq_zero.mp hMul
  have hd_unit : star d * d = 1 := by
    have hSum : B00ᴴ * B00 + B10ᴴ * B10 = 1 := by
      simpa [B00, B10, Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
    rw [hB10_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h00] at hSum
    have h1 := congrFun (congrFun hSum u) u
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h1
    push_cast at h1; linear_combination 2 * h1
  have hB11_eq : B11 = (-d) • B01 := by
    have hOff : B00ᴴ * B01 + B10ᴴ * B11 = 0 := by
      simpa [B00, B01, B10, B11, Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 1
    rw [hB10_eq, Matrix.conjTranspose_smul, Matrix.smul_mul] at hOff
    have hFac : B00ᴴ * (B01 + star d • B11) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_smul]; exact hOff
    have hMul := congrArg (fun X => ((2 : ℂ) • B00) * X) hFac
    dsimp only at hMul
    rw [Matrix.mul_zero, Matrix.smul_mul, ← Matrix.mul_assoc, hB00_r, Matrix.smul_mul, smul_smul] at hMul
    have h2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [h2, one_smul, Matrix.one_mul] at hMul
    have hMulD := congrArg (fun X => d • X) hMul
    dsimp only at hMulD
    rw [smul_add, smul_smul, mul_comm d (star d), hd_unit, one_smul, smul_zero] at hMulD
    exact (eq_neg_of_add_eq_zero_right hMulD).trans (by simp [neg_smul])
  have hB01_l : B01ᴴ * B01 = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have hSum : B01ᴴ * B01 + B11ᴴ * B11 = 1 := by
      simpa [B01, B11, Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 1 1
    rw [hB11_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_neg, neg_mul_neg, hd_unit, one_smul] at hSum
    have h2 := congrArg (fun X => ((1 / 2 : ℝ) : ℂ) • X) hSum
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij ⊢
    push_cast at hij ⊢; linear_combination hij
  have hMul00 : gBlk (g * g0) 0 0 = B00 * gBlk g0 0 0 + B01 * gBlk g0 1 0 := by
    simpa [B00, B01, Fin.sum_univ_two] using gBlk_mul_f g g0 0 0
  have hMul10 : gBlk (g * g0) 1 0 = d • (B00 * gBlk g0 0 0 - B01 * gBlk g0 1 0) := by
    have h := gBlk_mul_f g g0 1 0
    simp only [Fin.sum_univ_two] at h
    change gBlk (g * g0) 1 0 = B10 * gBlk g0 0 0 + B11 * gBlk g0 1 0 at h
    rw [h, hB10_eq, hB11_eq, Matrix.smul_mul, Matrix.smul_mul, neg_smul, smul_sub, sub_eq_add_neg]
  let A := B00 * gBlk g0 0 0
  let B := B01 * gBlk g0 1 0
  have hAA : Aᴴ * A = ((1 / 2 : ℝ) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B00ᴴ B00, h00, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hBB : Bᴴ * B = ((1 / 2 : ℝ) : ℂ) • ((gBlk g0 1 0)ᴴ * gBlk g0 1 0) := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B01ᴴ B01, hB01_l, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hG0_grams : (gBlk g0 0 0)ᴴ * gBlk g0 0 0 + (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = 1 ∧
      ((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = G0 ∨
       (gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = -G0) := by
    have hV0_mul : ∀ X : CMatrix M M, F0.V0ᴴ * (F0.V0 * X) = X := fun X => by
      rw [← Matrix.mul_assoc, F0.hV0_l, Matrix.one_mul]
    rcases alpha_coords_opposite_zero_f F0.u0p F0.u0m F0.hu0p F0.hu0m hAct0 hAp hAm with
      ⟨hp0, hm1, hp1, hm0⟩ | ⟨hp1, hm0, hp0, hm1⟩
    · have h0 : (gBlk g0 0 0)ᴴ * gBlk g0 0 0 = Pm := by
        have hb : gBlk g0 0 0 = F0.u0p 0 • (F0.V0 * Pp) + F0.u0m 0 • (F0.V0 * Pm) := F0.hBlk0 0
        rw [hb, hp0, zero_smul, zero_add]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPm_h, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hV0_mul, hPm2]
        rw [mul_comm (F0.u0m 0), hm0, one_smul]
      have h1 : (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = Pp := by
        have hb : gBlk g0 1 0 = F0.u0p 1 • (F0.V0 * Pp) + F0.u0m 1 • (F0.V0 * Pm) := F0.hBlk0 1
        rw [hb, hm1, zero_smul, add_zero]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPp_h, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hV0_mul, hPp2]
        rw [mul_comm (F0.u0p 1), hp1, one_smul]
      rw [h0, h1, add_comm Pm Pp, invSectorP_sum G0]
      refine ⟨rfl, Or.inr ?_⟩
      rw [← invSectorP_sub_eq G0]; abel
    · have h0 : (gBlk g0 0 0)ᴴ * gBlk g0 0 0 = Pp := by
        have hb : gBlk g0 0 0 = F0.u0p 0 • (F0.V0 * Pp) + F0.u0m 0 • (F0.V0 * Pm) := F0.hBlk0 0
        rw [hb, hm0, zero_smul, add_zero]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPp_h, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hV0_mul, hPp2]
        rw [mul_comm (F0.u0p 0), hp0, one_smul]
      have h1 : (gBlk g0 1 0)ᴴ * gBlk g0 1 0 = Pm := by
        have hb : gBlk g0 1 0 = F0.u0p 1 • (F0.V0 * Pp) + F0.u0m 1 • (F0.V0 * Pm) := F0.hBlk0 1
        rw [hb, hp1, zero_smul, zero_add]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPm_h, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hV0_mul, hPm2]
        rw [mul_comm (F0.u0m 1), hm1, one_smul]
      rw [h0, h1, invSectorP_sum G0, invSectorP_sub_eq G0]
      exact ⟨rfl, Or.inl rfl⟩
  let X := Aᴴ * B
  have hM00_eq : (gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0 =
      ((1 / 2 : ℝ) : ℂ) • 1 + X + Xᴴ := by
    rw [hMul00]
    change (A + B)ᴴ * (A + B) = ((1 / 2 : ℝ) : ℂ) • 1 + X + Xᴴ
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAA, hBB]
    have hSum : ((1 / 2 : ℝ) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) +
        ((1 / 2 : ℝ) : ℂ) • ((gBlk g0 1 0)ᴴ * gBlk g0 1 0) = ((1 / 2 : ℝ) : ℂ) • 1 := by
      rw [← smul_add, hG0_grams.1]
    have hXh : Xᴴ = Bᴴ * A := by simp [X, Matrix.conjTranspose_mul]
    rw [hXh]; abel_nf; rw [← hSum]; abel
  have hM01_eq : star d • ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 1 0) =
      ((1 / 2 : ℝ) : ℂ) • ((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0) - X + Xᴴ := by
    rw [hMul00, hMul10]
    change star d • ((A + B)ᴴ * (d • (A - B))) = _
    rw [Matrix.mul_smul, smul_smul, hd_unit, one_smul, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, hBB, smul_sub]
    have hXh : Xᴴ = Bᴴ * A := by simp [X, Matrix.conjTranspose_mul]
    rw [hXh]; abel
  have hM00_uv : ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0) u v = 0 := hPass 0 0 u v huv
  have hM01_uv : ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 1 0) u v = 0 := hPass 0 1 u v huv
  have hM00_vu : ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 0 0) v u = 0 := hPass 0 0 v u (Ne.symm huv)
  have hM01_vu : ((gBlk (g * g0) 0 0)ᴴ * gBlk (g * g0) 1 0) v u = 0 := hPass 0 1 v u (Ne.symm huv)
  have h1_uv : X u v + star (X v u) = 0 := by
    have h := congrFun (congrFun hM00_eq u) v
    rw [hM00_uv] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, Matrix.conjTranspose_apply,
      smul_eq_mul, mul_zero, zero_add] at h
    exact h.symm
  have h2_uv : ((1 / 2 : ℝ) : ℂ) * ((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0) u v =
      X u v - star (X v u) := by
    have h := congrFun (congrFun hM01_eq u) v
    rw [Matrix.smul_apply, smul_eq_mul, hM01_uv, mul_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h
    linear_combination -h
  have h2_vu : ((1 / 2 : ℝ) : ℂ) * ((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0) v u =
      X v u - star (X u v) := by
    have h := congrFun (congrFun hM01_eq v) u
    rw [Matrix.smul_apply, smul_eq_mul, hM01_vu, mul_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] at h
    linear_combination -h
  have hStar2_vu : ((1 / 2 : ℝ) : ℂ) * star (((gBlk g0 0 0)ᴴ * gBlk g0 0 0 - (gBlk g0 1 0)ᴴ * gBlk g0 1 0) v u) =
      star (X v u) - X u v := by
    have h := congrArg star h2_vu
    have hsh : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
    simp only [star_mul', star_sub, star_star, hsh] at h
    exact h
  have hG0_vu : star (G0 v u) = G0 u v := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG0_herm.eq u) v
  rcases hG0_grams.2 with hDiff | hDiff
  · rw [hDiff] at h2_uv hStar2_vu
    rw [hG0_vu] at hStar2_vu
    have h0 : G0 u v = 0 := by push_cast at h2_uv hStar2_vu; linear_combination h2_uv + hStar2_vu
    exact hG0_uv h0
  · rw [hDiff] at h2_uv hStar2_vu
    simp only [Matrix.neg_apply, star_neg, hG0_vu] at h2_uv hStar2_vu
    have h0 : G0 u v = 0 := by push_cast at h2_uv hStar2_vu; linear_combination -(h2_uv + hStar2_vu)
    exact hG0_uv h0

/-- **1-Line Dual Corollary (`passive_const_norm_c_half_scalar_adj01_mul_active_isActive`):**
If `(gBlk g 0 0)ᴴ * gBlk g 0 0 = (1/2) • 1` AND `gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1`, then
applying `passive_const_norm_c_half_scalar_D1_mul_active_isActive` to `gᴴ` immediately gives
**`¬ IsPassiveColSlice (gᴴ * g0) 0`** (hence `HasActiveSixWordClosure g g0`)! -/
theorem passive_const_norm_c_half_scalar_adj01_mul_active_isActive
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (u v : M) (huv : u ≠ v) (hG0_uv : G0 u v ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (h00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1)
    (z : ℂ) (hAdj01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)
    (g0 : CMatrix (Qubit × M) (Qubit × M))
    (F0 : ActiveSliceFormGen G0 g0) (hAct0 : ‖vecIP F0.u0p F0.u0m‖ < 1)
    (hAp : F0.u0p 0 * F0.u0p 1 = 0) (hAm : F0.u0m 0 * F0.u0m 1 = 0) :
    ¬ IsPassiveColSlice (gᴴ * g0) 0 := by
  have hghl : (gᴴ)ᴴ * gᴴ = 1 := by simpa using hgr
  have hghr : gᴴ * (gᴴ)ᴴ = 1 := by simpa using hgl
  have hB00_r : gBlk g 0 0 * (gBlk g 0 0)ᴴ = ((1 / 2 : ℝ) : ℂ) • 1 := by
    have hL : ((2 : ℂ) • (gBlk g 0 0)ᴴ) * gBlk g 0 0 = 1 := by
      rw [Matrix.smul_mul, h00, smul_smul]; norm_num
    have hR : gBlk g 0 0 * ((2 : ℂ) • (gBlk g 0 0)ᴴ) = 1 := mul_eq_one_comm.mp hL
    rw [Matrix.mul_smul] at hR
    have h2 := congrArg (fun X => ((1 / 2 : ℝ) : ℂ) • X) hR
    simpa [smul_smul] using h2
  have hgH00 : (gBlk gᴴ 0 0)ᴴ * gBlk gᴴ 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 := by
    simpa [gBlk_conjTranspose] using hB00_r
  have hgH01 : (gBlk gᴴ 0 0)ᴴ * gBlk gᴴ 1 0 = z • 1 := by
    simpa [gBlk_conjTranspose] using hAdj01
  exact passive_const_norm_c_half_scalar_D1_mul_active_isActive G0 hG0_herm hG0_sq u v huv hG0_uv
    gᴴ hghl hghr hgH00 z hgH01 g0 F0 hAct0 hAp hAm

section MagicSixWordCountermodel

/-- Assemble a `2×2` block matrix on `Qubit × M` from four `M × M` blocks. -/
def block2x2C {M : Type*} (B00 B01 B10 B11 : CMatrix M M) : CMatrix (Qubit × M) (Qubit × M) :=
  fun (a, i) (b, j) =>
    if a = 0 then (if b = 0 then B00 i j else B01 i j)
    else (if b = 0 then B10 i j else B11 i j)

private lemma gBlk_block2x2C {M : Type*} (B00 B01 B10 B11 : CMatrix M M) :
    gBlk (block2x2C B00 B01 B10 B11) 0 0 = B00 ∧
    gBlk (block2x2C B00 B01 B10 B11) 0 1 = B01 ∧
    gBlk (block2x2C B00 B01 B10 B11) 1 0 = B10 ∧
    gBlk (block2x2C B00 B01 B10 B11) 1 1 = B11 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; simp [gBlk, block2x2C])

private lemma block2x2C_conjTranspose {M : Type*} (B00 B01 B10 B11 : CMatrix M M) :
    (block2x2C B00 B01 B10 B11)ᴴ = block2x2C B00ᴴ B10ᴴ B01ᴴ B11ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.conjTranspose_apply]

private lemma block2x2C_mul {M : Type*} [Fintype M]
    (A00 A01 A10 A11 B00 B01 B10 B11 : CMatrix M M) :
    block2x2C A00 A01 A10 A11 * block2x2C B00 B01 B10 B11 =
      block2x2C (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
                (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.add_apply, Matrix.mul_apply]

/-- Canonical rational weighted signed-`C_4` Hamiltonian `H_c = weightedSignedC4H (3/5) (4/5)`. -/
def magicHc : CMatrix (Fin 4) (Fin 4) := weightedSignedC4H (3 / 5) (4 / 5)

/-- Bipartite parity involution `Z_bip = diag(1, -1, 1, -1)` on `Fin 4`. -/
def magicZbip : CMatrix (Fin 4) (Fin 4) := weightedSignedC4Zbip

/-- Exact Gaussian-rational `g_magic` on `Qubit × Fin 4` (`c0 = 1/2`):
`B00 = (1/2)(Zbip + Hc)`, `B01 = (-i/2)(1 - Hc*Zbip)`,
`B10 = (-i/2)(1 + Hc*Zbip)`, `B11 = (1/2)(Hc - Zbip)`. -/
def gMagic : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
  block2x2C
    (((1 / 2 : ℝ) : ℂ) • (magicZbip + magicHc))
    ((-(Complex.I / 2)) • (1 - magicHc * magicZbip))
    ((-(Complex.I / 2)) • (1 + magicHc * magicZbip))
    (((1 / 2 : ℝ) : ℂ) • (magicHc - magicZbip))

/-- Exact active `(α)` sector-controlled bit-flip `g0_magic` on `Qubit × Fin 4`:
`g0 = [[P_+, P_-], [P_-, P_+]]` where `P_± = (1/2)(1 ± Hc)`. -/
def g0Magic : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
  block2x2C (invSectorP magicHc 0) (invSectorP magicHc 1)
            (invSectorP magicHc 1) (invSectorP magicHc 0)

private lemma magic_clifford_laws :
    magicHcᴴ = magicHc ∧
    magicHc * magicHc = 1 ∧
    magicZbipᴴ = magicZbip ∧
    magicZbip * magicZbip = 1 ∧
    magicHc * magicZbip = -(magicZbip * magicHc) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicHc, weightedSignedC4H, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicHc, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicZbip, weightedSignedC4Zbip, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicZbip, weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [magicHc, magicZbip, weightedSignedC4H, weightedSignedC4Zbip, Matrix.mul_apply,
        Fin.sum_univ_four]

private lemma isPassiveColSlice_of_blocks_diag {M : Type*} [Fintype M] [DecidableEq M]
    (U : CMatrix (Qubit × M) (Qubit × M)) (c : Qubit)
    (h00 : ∀ i j : M, i ≠ j → ((gBlk U 0 c)ᴴ * gBlk U 0 c) i j = 0)
    (h01 : ∀ i j : M, i ≠ j → ((gBlk U 0 c)ᴴ * gBlk U 1 c) i j = 0)
    (h10 : ∀ i j : M, i ≠ j → ((gBlk U 1 c)ᴴ * gBlk U 0 c) i j = 0)
    (h11 : ∀ i j : M, i ≠ j → ((gBlk U 1 c)ᴴ * gBlk U 1 c) i j = 0) :
    IsPassiveColSlice U c := by
  intro r s i j hij
  fin_cases r <;> fin_cases s
  · exact h00 i j hij
  · exact h01 i j hij
  · exact h10 i j hij
  · exact h11 i j hij

private lemma diag_smul_off {M : Type*} [DecidableEq M] (α : ℂ) (d : M → ℂ)
    (i j : M) (hij : i ≠ j) : (α • Matrix.diagonal d) i j = 0 := by
  simp [hij]

private def cl4 (a b c d : ℂ) : CMatrix (Fin 4) (Fin 4) :=
  a • 1 + b • magicZbip + c • magicHc + d • (magicHc * magicZbip)

private lemma cl4_add (a1 b1 c1 d1 a2 b2 c2 d2 : ℂ) :
    cl4 a1 b1 c1 d1 + cl4 a2 b2 c2 d2 = cl4 (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) := by
  ext i j; simp only [cl4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma cl4_conjTranspose (a b c d : ℂ) :
    (cl4 a b c d)ᴴ = cl4 (star a) (star b) (star c) (-star d) := by
  obtain ⟨hHc_h, _, hZ_h, _, hAnti⟩ := magic_clifford_laws
  have hZHc : magicZbip * magicHc = -(magicHc * magicZbip) := by
    have h := congrArg Neg.neg hAnti; simpa using h.symm
  have hHZ_h : (magicHc * magicZbip)ᴴ = -(magicHc * magicZbip) := by
    rw [Matrix.conjTranspose_mul, hHc_h, hZ_h, hZHc]
  simp only [cl4, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hZ_h, hHc_h, hHZ_h, smul_neg, neg_smul]

private lemma cl4_mul (a1 b1 c1 d1 a2 b2 c2 d2 : ℂ) :
    cl4 a1 b1 c1 d1 * cl4 a2 b2 c2 d2 =
      cl4 (a1 * a2 + b1 * b2 + c1 * c2 - d1 * d2)
          (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2)
          (a1 * c2 + c1 * a2 - b1 * d2 + d1 * b2)
          (a1 * d2 + d1 * a2 - b1 * c2 + c1 * b2) := by
  obtain ⟨_, hHc2, _, hZ2, hAnti⟩ := magic_clifford_laws
  have hZHc : magicZbip * magicHc = -(magicHc * magicZbip) := by
    have h := congrArg Neg.neg hAnti; simpa using h.symm
  have hHZ2 : (magicHc * magicZbip) * (magicHc * magicZbip) = -1 := by
    calc (magicHc * magicZbip) * (magicHc * magicZbip)
        = magicHc * (magicZbip * magicHc) * magicZbip := by simp only [Matrix.mul_assoc]
      _ = magicHc * (-(magicHc * magicZbip)) * magicZbip := by rw [hZHc]
      _ = -((magicHc * magicHc) * (magicZbip * magicZbip)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hHc2, hZ2, Matrix.one_mul]
  have hZ_HZ : magicZbip * (magicHc * magicZbip) = -magicHc := by
    rw [← Matrix.mul_assoc, hZHc, Matrix.neg_mul, Matrix.mul_assoc, hZ2, Matrix.mul_one]
  have hHZ_Z : (magicHc * magicZbip) * magicZbip = magicHc := by
    rw [Matrix.mul_assoc, hZ2, Matrix.mul_one]
  have hH_HZ : magicHc * (magicHc * magicZbip) = magicZbip := by
    rw [← Matrix.mul_assoc, hHc2, Matrix.one_mul]
  have hHZ_H : (magicHc * magicZbip) * magicHc = -magicZbip := by
    rw [Matrix.mul_assoc, hZHc, Matrix.mul_neg, ← Matrix.mul_assoc, hHc2, Matrix.one_mul]
  simp only [cl4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hZ2, hHc2, hZHc, hHZ2, hZ_HZ, hHZ_Z, hH_HZ, hHZ_H]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma cl4_diag_off (a b : ℂ) (i j : Fin 4) (hij : i ≠ j) : cl4 a b 0 0 i j = 0 := by
  simp [cl4, magicZbip, weightedSignedC4Zbip, hij]

set_option maxHeartbeats 600000 in
/-- **Sharp Countermodel to `HasActiveSixWordClosure` (`countermodel_six_word_closure_false_on_bipartite_c4`):**
On the exact rational weighted signed-`C_4` Hamiltonian `magicHc = weightedSignedC4H (3/5) (4/5)`,
the exact Gaussian-rational unitary `gMagic` (`c0 = 1/2`) and active `(α)` gate `g0Magic` satisfy:
1. Both `gMagic` and `g0Magic` are unitary (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`), and `g0Magic` is active;
2. ALL 8 `MAT`/`ADJ` Grams of `gMagic` are diagonal (`IsPassiveColSlice` on `gMagic` col 0/1 and `gMagicᴴ` col 0/1);
3. **ALL 6 WORDS** `gMagic, gMagicᴴ, gMagic * g0Magic, gMagicᴴ * g0Magic, g0Magic * gMagic, g0Magic * gMagicᴴ`
   AND `gMagic * gMagic` are **100% PASSIVE** — so **`¬ HasActiveSixWordClosure gMagic g0Magic`**;
4. `gMagic` is **NOT** `PreservesZOnA`, **NOT** `IsProductLocalA`, and **NOT** sector-monomial on `magicHc`
   (`P_+ * gBlk gMagic 0 0 * P_+ ≠ 0` AND `P_- * gBlk gMagic 0 0 * P_+ ≠ 0`);
5. YET BOTH the 7th word **`gMagic * gMagic * g0Magic` IS ACTIVE** (`¬ IsPassiveColSlice _ 0`)
   AND **`POP(gMagic, 0) ∉ InStrictB2L magicHc`** (for EVERY `p0, p1` with `p0 + p1 = 1`: non-edge
   entry `(2, 3) = 6/25 ≠ 0` while `magicHc 2 3 = 0`)!
This proves `HasActiveSixWordClosure` CANNOT be discharged from `MAT + ADJ` alone without `POP` or word length ≥ 3! -/
theorem countermodel_six_word_closure_false_on_bipartite_c4 :
    gMagicᴴ * gMagic = 1 ∧ gMagic * gMagicᴴ = 1 ∧
    g0Magicᴴ * g0Magic = 1 ∧ g0Magic * g0Magicᴴ = 1 ∧
    ¬ IsPassiveColSlice g0Magic 0 ∧
    IsPassiveColSlice gMagic 0 ∧ IsPassiveColSlice gMagicᴴ 0 ∧
    IsPassiveColSlice gMagic 1 ∧ IsPassiveColSlice gMagicᴴ 1 ∧
    ¬ HasActiveSixWordClosure gMagic g0Magic ∧
    IsPassiveColSlice (gMagic * gMagic) 0 ∧
    ¬ PreservesZOnA gMagic ∧ ¬ IsProductLocalA gMagic ∧
    (invSectorP magicHc 0 * gBlk gMagic 0 0 * invSectorP magicHc 0 ≠ 0 ∧
     invSectorP magicHc 1 * gBlk gMagic 0 0 * invSectorP magicHc 0 ≠ 0) ∧
    ¬ IsPassiveColSlice (gMagic * gMagic * g0Magic) 0 ∧
    ∀ p0 p1 : ℝ, p0 + p1 = 1 →
      ¬ InStrictB2L magicHc
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gMagic 0 0 0 m)) (fun m => star (gBlk gMagic 0 0 0 m)) +
                     ketBra (fun m => star (gBlk gMagic 1 0 0 m)) (fun m => star (gBlk gMagic 1 0 0 m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gMagic 0 1 0 m)) (fun m => star (gBlk gMagic 0 1 0 m)) +
                     ketBra (fun m => star (gBlk gMagic 1 1 0 m)) (fun m => star (gBlk gMagic 1 1 0 m)))) := by
  have hgMagic_cl : gMagic =
      block2x2C (cl4 0 (1 / 2) (1 / 2) 0) (cl4 (-(Complex.I / 2)) 0 0 (Complex.I / 2))
                (cl4 (-(Complex.I / 2)) 0 0 (-(Complex.I / 2))) (cl4 0 (-(1 / 2)) (1 / 2) 0) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [gMagic, block2x2C, cl4] <;> ring
  have hg0_cl : g0Magic =
      block2x2C (cl4 (1 / 2) 0 (1 / 2) 0) (cl4 (1 / 2) 0 (-(1 / 2)) 0)
                (cl4 (1 / 2) 0 (-(1 / 2)) 0) (cl4 (1 / 2) 0 (1 / 2) 0) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [g0Magic, block2x2C, cl4, invSectorP] <;> ring
  have hcl_one : cl4 1 0 0 0 = 1 := by simp [cl4]
  have hcl_zero : cl4 0 0 0 0 = 0 := by simp [cl4]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hStI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have hStHalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hStNHalf : star (-(1 / 2 : ℂ)) = -(1 / 2) := by simp
  have hStIHalf : star (Complex.I / 2) = -(Complex.I / 2) := by
    rw [star_div₀, hStI]; simp [neg_div]
  have hStNIHalf : star (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [star_neg, hStIHalf, neg_neg]
  have hgMagic_h_cl : gMagicᴴ =
      block2x2C (cl4 0 (1 / 2) (1 / 2) 0) (cl4 (Complex.I / 2) 0 0 (-(Complex.I / 2)))
                (cl4 (Complex.I / 2) 0 0 (Complex.I / 2)) (cl4 0 (-(1 / 2)) (1 / 2) 0) := by
    rw [hgMagic_cl, block2x2C_conjTranspose, cl4_conjTranspose, cl4_conjTranspose,
      cl4_conjTranspose, cl4_conjTranspose]
    simp only [star_zero, neg_zero, hStHalf, hStNHalf, hStIHalf, hStNIHalf, neg_neg]
  have hClEq : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : ℂ,
      a1 = a2 → b1 = b2 → c1 = c2 → d1 = d2 → cl4 a1 b1 c1 d1 = cl4 a2 b2 c2 d2 := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  -- 1. Unitarity of `gMagic` and `g0Magic`:
  have hgMagic_l : gMagicᴴ * gMagic = 1 := by
    rw [hgMagic_h_cl, hgMagic_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    have h1 : cl4 (0 * 0 + 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 +
          (Complex.I / 2 * -(Complex.I / 2) + 0 * 0 + 0 * 0 - -(Complex.I / 2) * -(Complex.I / 2)))
        (0 * (1 / 2) + 1 / 2 * 0 + 1 / 2 * 0 - 0 * (1 / 2) +
          (Complex.I / 2 * 0 + 0 * -(Complex.I / 2) + 0 * -(Complex.I / 2) - -(Complex.I / 2) * 0))
        (0 * (1 / 2) + 1 / 2 * 0 - 1 / 2 * 0 + 0 * (1 / 2) +
          (Complex.I / 2 * 0 + 0 * -(Complex.I / 2) - 0 * -(Complex.I / 2) + -(Complex.I / 2) * 0))
        (0 * 0 + 0 * 0 - 1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) +
          (Complex.I / 2 * -(Complex.I / 2) + -(Complex.I / 2) * -(Complex.I / 2) - 0 * 0 + 0 * 0)) = 1 := by
      rw [← hcl_one]; apply hClEq <;> (ring_nf; try (rw [Complex.I_sq]; ring))
    have h0a : cl4 (0 * -(Complex.I / 2) + 1 / 2 * 0 + 1 / 2 * 0 - 0 * (Complex.I / 2) +
          (Complex.I / 2 * 0 + 0 * -(1 / 2) + 0 * (1 / 2) - -(Complex.I / 2) * 0))
        (0 * 0 + 1 / 2 * -(Complex.I / 2) + 1 / 2 * (Complex.I / 2) - 0 * 0 +
          (Complex.I / 2 * -(1 / 2) + 0 * 0 + 0 * 0 - -(Complex.I / 2) * (1 / 2)))
        (0 * 0 + 1 / 2 * -(Complex.I / 2) - 1 / 2 * (Complex.I / 2) + 0 * 0 +
          (Complex.I / 2 * (1 / 2) + 0 * 0 - 0 * 0 + -(Complex.I / 2) * -(1 / 2)))
        (0 * (Complex.I / 2) + 0 * -(Complex.I / 2) - 1 / 2 * 0 + 1 / 2 * 0 +
          (Complex.I / 2 * 0 + -(Complex.I / 2) * 0 - 0 * (1 / 2) + 0 * -(1 / 2))) = 0 := by
      rw [← hcl_zero]; apply hClEq <;> ring
    have h0b : cl4 (Complex.I / 2 * 0 + 0 * (1 / 2) + 0 * (1 / 2) - Complex.I / 2 * 0 +
          (0 * -(Complex.I / 2) + -(1 / 2) * 0 + 1 / 2 * 0 - 0 * -(Complex.I / 2)))
        (Complex.I / 2 * (1 / 2) + 0 * 0 + 0 * 0 - Complex.I / 2 * (1 / 2) +
          (0 * 0 + -(1 / 2) * -(Complex.I / 2) + 1 / 2 * -(Complex.I / 2) - 0 * 0))
        (Complex.I / 2 * (1 / 2) + 0 * 0 - 0 * 0 + Complex.I / 2 * (1 / 2) +
          (0 * 0 + 1 / 2 * -(Complex.I / 2) - -(1 / 2) * -(Complex.I / 2) + 0 * 0))
        (Complex.I / 2 * 0 + Complex.I / 2 * 0 - 0 * (1 / 2) + 0 * (1 / 2) +
          (0 * -(Complex.I / 2) + 0 * -(Complex.I / 2) - -(1 / 2) * 0 + 1 / 2 * 0)) = 0 := by
      rw [← hcl_zero]; apply hClEq <;> ring
    have h2 : cl4 (Complex.I / 2 * -(Complex.I / 2) + 0 * 0 + 0 * 0 - Complex.I / 2 * (Complex.I / 2) +
          (0 * 0 + -(1 / 2) * -(1 / 2) + 1 / 2 * (1 / 2) - 0 * 0))
        (Complex.I / 2 * 0 + 0 * -(Complex.I / 2) + 0 * (Complex.I / 2) - Complex.I / 2 * 0 +
          (0 * -(1 / 2) + -(1 / 2) * 0 + 1 / 2 * 0 - 0 * (1 / 2)))
        (Complex.I / 2 * 0 + 0 * -(Complex.I / 2) - 0 * (Complex.I / 2) + Complex.I / 2 * 0 +
          (0 * (1 / 2) + 1 / 2 * 0 - -(1 / 2) * 0 + 0 * -(1 / 2)))
        (Complex.I / 2 * (Complex.I / 2) + Complex.I / 2 * -(Complex.I / 2) - 0 * 0 + 0 * 0 +
          (0 * 0 + 0 * 0 - -(1 / 2) * (1 / 2) + 1 / 2 * -(1 / 2))) = 1 := by
      rw [← hcl_one]; apply hClEq <;> (ring_nf; try (rw [Complex.I_sq]; ring))
    rw [h1, h0a, h0b, h2]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.one_apply]
  have hgMagic_r : gMagic * gMagicᴴ = 1 := mul_eq_one_comm.mp hgMagic_l
  have hg0_l : g0Magicᴴ * g0Magic = 1 := by
    rw [hg0_cl, block2x2C_conjTranspose, block2x2C_mul]
    simp only [cl4_conjTranspose, star_zero, neg_zero, hStHalf, hStNHalf, cl4_mul, cl4_add]
    have h1 : cl4 (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * (1 / 2) - 0 * 0 +
          (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * -(1 / 2) - 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * 0 - 0 * (1 / 2) +
          (1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * 0 - 0 * -(1 / 2)))
        (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 + 0 * 0 +
          (1 / 2 * -(1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0 + 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + 1 / 2 * 0 +
          (1 / 2 * 0 + 0 * (1 / 2) - 0 * -(1 / 2) + -(1 / 2) * 0)) = 1 := by
      rw [← hcl_one]; apply hClEq <;> ring
    have h0 : cl4 (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * -(1 / 2) - 0 * 0 +
          (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * (1 / 2) - 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * 0 - 0 * -(1 / 2) +
          (1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * 0 - 0 * (1 / 2)))
        (1 / 2 * -(1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 + 0 * 0 +
          (1 / 2 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0 + 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) - 0 * -(1 / 2) + 1 / 2 * 0 +
          (1 / 2 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + -(1 / 2) * 0)) = 0 := by
      rw [← hcl_zero]; apply hClEq <;> ring
    have h0' : cl4 (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * (1 / 2) - 0 * 0 +
          (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * -(1 / 2) - 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * 0 - 0 * (1 / 2) +
          (1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * 0 - 0 * -(1 / 2)))
        (1 / 2 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0 + 0 * 0 +
          (1 / 2 * -(1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 + 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + -(1 / 2) * 0 +
          (1 / 2 * 0 + 0 * (1 / 2) - 0 * -(1 / 2) + 1 / 2 * 0)) = 0 := by
      rw [← hcl_zero]; apply hClEq <;> ring
    have h2 : cl4 (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * -(1 / 2) - 0 * 0 +
          (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * (1 / 2) - 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * 0 - 0 * -(1 / 2) +
          (1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * 0 - 0 * (1 / 2)))
        (1 / 2 * -(1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0 + 0 * 0 +
          (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 + 0 * 0))
        (1 / 2 * 0 + 0 * (1 / 2) - 0 * -(1 / 2) + -(1 / 2) * 0 +
          (1 / 2 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + 1 / 2 * 0)) = 1 := by
      rw [← hcl_one]; apply hClEq <;> ring
    rw [h1, h0, h0', h2]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.one_apply]
  have hg0_r : g0Magic * g0Magicᴴ = 1 := mul_eq_one_comm.mp hg0_l
  -- 2. `g0Magic` is active (test edge `(0, 2)` where `magicHc 0 2 = 3/5 ≠ 0`!):
  have hg0_act : ¬ IsPassiveColSlice g0Magic 0 := by
    intro hP
    have h02 := hP 0 0 0 2 (by decide)
    rw [hg0_cl, (gBlk_block2x2C ..).1, cl4_conjTranspose, cl4_mul] at h02
    simp only [star_zero, neg_zero, hStHalf] at h02
    have hEq : cl4 (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * (1 / 2) - 0 * 0)
        (1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * 0 - 0 * (1 / 2))
        (1 / 2 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0 + 0 * 0)
        (1 / 2 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + 1 / 2 * 0) = cl4 (1 / 2) 0 (1 / 2) 0 := by
      apply hClEq <;> ring
    rw [hEq] at h02
    simp [cl4, magicHc, weightedSignedC4H] at h02
  -- Generic passive helper: if `(cl4 a b c d)ᴴ * (cl4 a' b' c' d')` has `c_out = 0 ∧ d_out = 0`, it is diagonal!
  have hClGramDiag : ∀ (a0 b0 c0 d0 a1 b1 c1 d1 : ℂ),
      star a0 * c1 + star c0 * a1 - star b0 * d1 + (-star d0) * b1 = 0 →
      star a0 * d1 + (-star d0) * a1 - star b0 * c1 + star c0 * b1 = 0 →
      ∀ i j : Fin 4, i ≠ j → ((cl4 a0 b0 c0 d0)ᴴ * cl4 a1 b1 c1 d1) i j = 0 := by
    intro a0 b0 c0 d0 a1 b1 c1 d1 hc hd i j hij
    rw [cl4_conjTranspose, cl4_mul, hc, hd]
    exact cl4_diag_off _ _ i j hij
  -- 3. `gMagic`, `gMagicᴴ` passive on cols 0 and 1:
  have hgM_p0 : IsPassiveColSlice gMagic 0 := by
    rw [hgMagic_cl]; apply isPassiveColSlice_of_blocks_diag <;>
      simp only [(gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1] <;>
      apply hClGramDiag <;> simp only [star_zero, hStHalf, hStNIHalf] <;> ring
  have hgM_p1 : IsPassiveColSlice gMagic 1 := by
    rw [hgMagic_cl]; apply isPassiveColSlice_of_blocks_diag <;>
      simp only [(gBlk_block2x2C ..).2.1, (gBlk_block2x2C ..).2.2.2] <;>
      apply hClGramDiag <;> simp only [star_zero, hStHalf, hStNHalf, hStIHalf, hStNIHalf] <;> ring
  have hgMh_p0 : IsPassiveColSlice gMagicᴴ 0 := by
    rw [hgMagic_h_cl]; apply isPassiveColSlice_of_blocks_diag <;>
      simp only [(gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1] <;>
      apply hClGramDiag <;> simp only [star_zero, hStHalf, hStIHalf] <;> ring
  have hgMh_p1 : IsPassiveColSlice gMagicᴴ 1 := by
    rw [hgMagic_h_cl]; apply isPassiveColSlice_of_blocks_diag <;>
      simp only [(gBlk_block2x2C ..).2.1, (gBlk_block2x2C ..).2.2.2] <;>
      apply hClGramDiag <;> simp only [star_zero, hStHalf, hStNHalf, hStIHalf, hStNIHalf] <;> ring
  -- Helper for the 4 six-word products via `cl4`!
  have hBlockPass0 : ∀ (a0 b0 c0 d0 a1 b1 c1 d1 : ℂ) (X Y : CMatrix (Fin 4) (Fin 4)),
      star a0 * c0 + star c0 * a0 - star b0 * d0 + (-star d0) * b0 = 0 →
      star a0 * d0 + (-star d0) * a0 - star b0 * c0 + star c0 * b0 = 0 →
      star a0 * c1 + star c0 * a1 - star b0 * d1 + (-star d0) * b1 = 0 →
      star a0 * d1 + (-star d0) * a1 - star b0 * c1 + star c0 * b1 = 0 →
      star a1 * c0 + star c1 * a0 - star b1 * d0 + (-star d1) * b0 = 0 →
      star a1 * d0 + (-star d1) * a0 - star b1 * c0 + star c1 * b0 = 0 →
      star a1 * c1 + star c1 * a1 - star b1 * d1 + (-star d1) * b1 = 0 →
      star a1 * d1 + (-star d1) * a1 - star b1 * c1 + star c1 * b1 = 0 →
      IsPassiveColSlice (block2x2C (cl4 a0 b0 c0 d0) X (cl4 a1 b1 c1 d1) Y) 0 := by
    intro a0 b0 c0 d0 a1 b1 c1 d1 X Y h1 h2 h3 h4 h5 h6 h7 h8
    apply isPassiveColSlice_of_blocks_diag
    · rw [(gBlk_block2x2C ..).1]; exact hClGramDiag _ _ _ _ _ _ _ _ h1 h2
    · rw [(gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]; exact hClGramDiag _ _ _ _ _ _ _ _ h3 h4
    · rw [(gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]; exact hClGramDiag _ _ _ _ _ _ _ _ h5 h6
    · rw [(gBlk_block2x2C ..).2.2.1]; exact hClGramDiag _ _ _ _ _ _ _ _ h7 h8
  -- 4a. `gMagic * g0Magic` passive on col 0:
  have hgM_g0_p0 : IsPassiveColSlice (gMagic * g0Magic) 0 := by
    rw [hgMagic_cl, hg0_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    apply hBlockPass0 <;> (
      simp only [Complex.star_def, map_add, map_sub, map_mul, map_neg,
        map_div₀, map_zero, map_one, map_ofNat, Complex.conj_I]
      ring_nf
      try (rw [Complex.I_sq]; ring))
  -- 4b. `gMagicᴴ * g0Magic` passive on col 0:
  have hgMh_g0_p0 : IsPassiveColSlice (gMagicᴴ * g0Magic) 0 := by
    rw [hgMagic_h_cl, hg0_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    apply hBlockPass0 <;> (
      simp only [Complex.star_def, map_add, map_sub, map_mul, map_neg,
        map_div₀, map_zero, map_one, map_ofNat, Complex.conj_I]
      ring_nf
      try (rw [Complex.I_sq]; ring))
  -- 4c. `g0Magic * gMagic` passive on col 0:
  have hg0_gM_p0 : IsPassiveColSlice (g0Magic * gMagic) 0 := by
    rw [hg0_cl, hgMagic_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    apply hBlockPass0 <;> (
      simp only [Complex.star_def, map_add, map_sub, map_mul, map_neg,
        map_div₀, map_zero, map_one, map_ofNat, Complex.conj_I]
      ring)
  -- 4d. `g0Magic * gMagicᴴ` passive on col 0:
  have hg0_gMh_p0 : IsPassiveColSlice (g0Magic * gMagicᴴ) 0 := by
    rw [hg0_cl, hgMagic_h_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    apply hBlockPass0 <;> (
      simp only [Complex.star_def, map_add, map_sub, map_mul, map_neg,
        map_div₀, map_zero, map_one, map_ofNat, Complex.conj_I]
      ring)
  have hg0_herm : g0Magicᴴ = g0Magic := by
    rw [hg0_cl, block2x2C_conjTranspose]
    simp only [cl4_conjTranspose, star_zero, neg_zero, hStHalf, hStNHalf]
  have hNotSix : ¬ HasActiveSixWordClosure gMagic g0Magic := by
    rintro (h | h | h | h | h | h)
    · exact h hgM_g0_p0
    · exact h hg0_gM_p0
    · exact h hgMh_g0_p0
    · exact h hg0_gMh_p0
    · rw [Matrix.conjTranspose_mul, hg0_herm] at h; exact h hg0_gMh_p0
    · rw [Matrix.conjTranspose_mul, hg0_herm] at h; exact h hgMh_g0_p0
  -- 4e. `gMagic * gMagic = [[0, -i Hc], [-i Hc, 0]]`, so `gMagic * gMagic` is passive on col 0:
  have hgM_sq_cl : gMagic * gMagic =
      block2x2C (cl4 0 0 0 0) (cl4 0 0 (-Complex.I) 0)
                (cl4 0 0 (-Complex.I) 0) (cl4 0 0 0 0) := by
    rw [hgMagic_cl, block2x2C_mul]
    simp only [cl4_mul, cl4_add]
    congr 1
    · apply hClEq <;> (ring_nf; try simp [Complex.I_sq])
    · apply hClEq <;> ring
    · apply hClEq <;> ring
    · apply hClEq <;> (ring_nf; try simp [Complex.I_sq])
  have hgM_sq_p0 : IsPassiveColSlice (gMagic * gMagic) 0 := by
    rw [hgM_sq_cl]
    apply hBlockPass0 <;> simp only [star_zero, star_neg, hStI] <;> ring
  -- 5. `¬ PreservesZOnA gMagic` and `¬ IsProductLocalA gMagic`:
  have hNotPres : ¬ PreservesZOnA gMagic := by
    rintro ⟨π, hπ⟩
    have h00 : gMagic (0, 0) (0, 0) ≠ 0 := by
      rw [hgMagic_cl]; simp [block2x2C, cl4, magicZbip, weightedSignedC4Zbip, magicHc, weightedSignedC4H]
    have h10 : gMagic (1, 0) (0, 0) ≠ 0 := by
      rw [hgMagic_cl]; simp [block2x2C, cl4, magicZbip, weightedSignedC4Zbip, magicHc, weightedSignedC4H,
        Matrix.mul_apply, Fin.sum_univ_four]
    have hpi0 : (0 : Qubit) = π 0 := by
      by_contra hne; exact h00 (hπ 0 0 0 0 hne)
    have hpi1 : (1 : Qubit) = π 0 := by
      by_contra hne; exact h10 (hπ 1 0 0 0 hne)
    exact absurd (hpi0.trans hpi1.symm) (by decide)
  have hNotProd : ¬ IsProductLocalA gMagic := by
    rintro ⟨UA, UM, hEq⟩
    have h00_00 : gMagic (0, 0) (0, 0) = UA 0 0 * UM 0 0 := by
      simpa [Matrix.kroneckerMap] using congrFun (congrFun hEq (0, 0)) (0, 0)
    have h10_00 : gMagic (1, 0) (0, 0) = UA 1 0 * UM 0 0 := by
      simpa [Matrix.kroneckerMap] using congrFun (congrFun hEq (1, 0)) (0, 0)
    have h00_22 : gMagic (0, 2) (0, 2) = UA 0 0 * UM 2 2 := by
      simpa [Matrix.kroneckerMap] using congrFun (congrFun hEq (0, 2)) (0, 2)
    have h10_22 : gMagic (1, 2) (0, 2) = UA 1 0 * UM 2 2 := by
      simpa [Matrix.kroneckerMap] using congrFun (congrFun hEq (1, 2)) (0, 2)
    have hDet : gMagic (0, 0) (0, 0) * gMagic (1, 2) (0, 2) -
        gMagic (1, 0) (0, 0) * gMagic (0, 2) (0, 2) = 0 := by
      rw [h00_00, h10_00, h00_22, h10_22]; ring
    rw [hgMagic_cl] at hDet
    simp [block2x2C, cl4, magicZbip, weightedSignedC4Zbip, magicHc, weightedSignedC4H,
      Matrix.mul_apply, Fin.sum_univ_four] at hDet
    have hI0 : Complex.I = 0 := by linear_combination -2 * hDet
    exact Complex.I_ne_zero hI0
  -- 6. Not sector-monomial on `magicHc`:
  have hNotMono : invSectorP magicHc 0 * gBlk gMagic 0 0 * invSectorP magicHc 0 ≠ 0 ∧
      invSectorP magicHc 1 * gBlk gMagic 0 0 * invSectorP magicHc 0 ≠ 0 := by
    have hPp_cl : invSectorP magicHc 0 = cl4 (1 / 2) 0 (1 / 2) 0 := by
      ext i j; simp [invSectorP, cl4]; ring
    have hPm_cl : invSectorP magicHc 1 = cl4 (1 / 2) 0 (-(1 / 2)) 0 := by
      ext i j; simp [invSectorP, cl4]; ring
    have hB00_cl : gBlk gMagic 0 0 = cl4 0 (1 / 2) (1 / 2) 0 := by
      rw [hgMagic_cl, (gBlk_block2x2C ..).1]
    constructor
    · intro h0
      rw [hPp_cl, hB00_cl, cl4_mul, cl4_mul] at h0
      have hEq : cl4 ((1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0) * (1 / 2) +
            (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * 0 - 0 * (1 / 2)) * 0 +
            (1 / 2 * (1 / 2) + 1 / 2 * 0 - 0 * 0 + 0 * (1 / 2)) * (1 / 2) -
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + 1 / 2 * (1 / 2)) * 0)
          ((1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0) * 0 +
            (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * 0 - 0 * (1 / 2)) * (1 / 2) +
            (1 / 2 * (1 / 2) + 1 / 2 * 0 - 0 * 0 + 0 * (1 / 2)) * 0 -
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + 1 / 2 * (1 / 2)) * (1 / 2))
          ((1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0) * (1 / 2) +
            (1 / 2 * (1 / 2) + 1 / 2 * 0 - 0 * 0 + 0 * (1 / 2)) * (1 / 2) -
            (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * 0 - 0 * (1 / 2)) * 0 +
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + 1 / 2 * (1 / 2)) * 0)
          ((1 / 2 * 0 + 0 * (1 / 2) + 1 / 2 * (1 / 2) - 0 * 0) * 0 +
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + 1 / 2 * (1 / 2)) * (1 / 2) -
            (1 / 2 * (1 / 2) + 0 * 0 + 1 / 2 * 0 - 0 * (1 / 2)) * (1 / 2) +
            (1 / 2 * (1 / 2) + 1 / 2 * 0 - 0 * 0 + 0 * (1 / 2)) * 0) = cl4 (1 / 4) 0 (1 / 4) 0 := by
        apply hClEq <;> ring
      rw [hEq] at h0
      have h1 := congrFun (congrFun h0 0) 0
      simp [cl4, magicHc, weightedSignedC4H] at h1
    · intro h0
      rw [hPm_cl, hPp_cl, hB00_cl, cl4_mul, cl4_mul] at h0
      have hEq : cl4 ((1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0) * (1 / 2) +
            (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * 0 - 0 * (1 / 2)) * 0 +
            (1 / 2 * (1 / 2) + -(1 / 2) * 0 - 0 * 0 + 0 * (1 / 2)) * (1 / 2) -
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + -(1 / 2) * (1 / 2)) * 0)
          ((1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0) * 0 +
            (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * 0 - 0 * (1 / 2)) * (1 / 2) +
            (1 / 2 * (1 / 2) + -(1 / 2) * 0 - 0 * 0 + 0 * (1 / 2)) * 0 -
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + -(1 / 2) * (1 / 2)) * (1 / 2))
          ((1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0) * (1 / 2) +
            (1 / 2 * (1 / 2) + -(1 / 2) * 0 - 0 * 0 + 0 * (1 / 2)) * (1 / 2) -
            (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * 0 - 0 * (1 / 2)) * 0 +
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + -(1 / 2) * (1 / 2)) * 0)
          ((1 / 2 * 0 + 0 * (1 / 2) + -(1 / 2) * (1 / 2) - 0 * 0) * 0 +
            (1 / 2 * 0 + 0 * 0 - 0 * (1 / 2) + -(1 / 2) * (1 / 2)) * (1 / 2) -
            (1 / 2 * (1 / 2) + 0 * 0 + -(1 / 2) * 0 - 0 * (1 / 2)) * (1 / 2) +
            (1 / 2 * (1 / 2) + -(1 / 2) * 0 - 0 * 0 + 0 * (1 / 2)) * 0) =
          cl4 0 (1 / 4) 0 (-(1 / 4)) := by
        apply hClEq <;> ring
      rw [hEq] at h0
      have h1 := congrFun (congrFun h0 0) 0
      simp [cl4, magicZbip, weightedSignedC4Zbip, magicHc, weightedSignedC4H,
        Matrix.mul_apply, Fin.sum_univ_four] at h1
  -- 7. `gMagic * gMagic * g0Magic` IS ACTIVE!
  have hgSq_g0_act : ¬ IsPassiveColSlice (gMagic * gMagic * g0Magic) 0 := by
    intro hP
    have h02 := hP 0 0 0 2 (by decide)
    rw [hgM_sq_cl, hg0_cl, block2x2C_mul, (gBlk_block2x2C ..).1] at h02
    simp only [cl4_mul, cl4_add, cl4_conjTranspose] at h02
    have hEq : cl4 (0 * (1 / 2) + 0 * 0 + 0 * (1 / 2) - 0 * 0 +
          (0 * (1 / 2) + 0 * 0 + -Complex.I * -(1 / 2) - 0 * 0))
        (0 * 0 + 0 * (1 / 2) + 0 * 0 - 0 * (1 / 2) +
          (0 * 0 + 0 * (1 / 2) + -Complex.I * 0 - 0 * -(1 / 2)))
        (0 * (1 / 2) + 0 * (1 / 2) - 0 * 0 + 0 * 0 +
          (0 * -(1 / 2) + -Complex.I * (1 / 2) - 0 * 0 + 0 * 0))
        (0 * 0 + 0 * (1 / 2) - 0 * (1 / 2) + 0 * 0 +
          (0 * 0 + 0 * (1 / 2) - 0 * -(1 / 2) + -Complex.I * 0)) =
        cl4 (Complex.I / 2) 0 (-(Complex.I / 2)) 0 := by
      apply hClEq <;> ring
    have hGram : (cl4 (Complex.I / 2) 0 (-(Complex.I / 2)) 0)ᴴ *
        cl4 (Complex.I / 2) 0 (-(Complex.I / 2)) 0 = cl4 (1 / 2) 0 (-(1 / 2)) 0 := by
      rw [cl4_conjTranspose, cl4_mul]
      simp only [star_zero, neg_zero, hStIHalf, hStNIHalf]
      apply hClEq <;> (ring_nf; try (rw [Complex.I_sq]; ring))
    have hGram' := congrFun (congrFun hGram 0) 2
    rw [← hEq] at hGram'
    -- Re-check `h02` via `hEq` and `hGram`:
    have h02' : ((gBlk (gMagic * gMagic * g0Magic) 0 0)ᴴ * gBlk (gMagic * gMagic * g0Magic) 0 0) 0 2 = 0 :=
      hP 0 0 0 2 (by decide)
    rw [hgM_sq_cl, hg0_cl, block2x2C_mul, (gBlk_block2x2C ..).1] at h02'
    simp only [cl4_mul, cl4_add] at h02'
    rw [hEq, hGram] at h02'
    simp [cl4, magicHc, weightedSignedC4H] at h02'
  -- 8. `POP(gMagic, 0) ∉ InStrictB2L magicHc` for EVERY `p0 + p1 = 1` (non-edge `(2, 3)`!):
  have hPopNotL : ∀ p0 p1 : ℝ, p0 + p1 = 1 →
      ¬ InStrictB2L magicHc
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk gMagic 0 0 0 m)) (fun m => star (gBlk gMagic 0 0 0 m)) +
                     ketBra (fun m => star (gBlk gMagic 1 0 0 m)) (fun m => star (gBlk gMagic 1 0 0 m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk gMagic 0 1 0 m)) (fun m => star (gBlk gMagic 0 1 0 m)) +
                     ketBra (fun m => star (gBlk gMagic 1 1 0 m)) (fun m => star (gBlk gMagic 1 1 0 m)))) := by
    intro p0 p1 hpSum ⟨δ, c, hEq⟩
    have h23 := congrFun (congrFun hEq 2) 3
    have hRHS : (Matrix.diagonal δ + c • magicHc) 2 3 = 0 := by
      simp [magicHc, weightedSignedC4H]
    rw [hRHS] at h23
    rw [hgMagic_cl] at h23
    simp [ketBra_apply_f, gBlk, block2x2C, cl4, Matrix.mul_apply, Fin.sum_univ_four,
      magicZbip, weightedSignedC4Zbip, magicHc, weightedSignedC4H, map_ofNat] at h23
    have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
    have hZero : ((6 / 25 : ℂ)) = 0 := by
      have h23' : (p0 : ℂ) * (6 / 25 : ℂ) + (p1 : ℂ) * (6 / 25 : ℂ) = 0 := by
        linear_combination h23
          + (3 / 25 : ℂ) * (p0 : ℂ) * hI2 + (3 / 25 : ℂ) * (p1 : ℂ) * hI2
      linear_combination h23' - (6 / 25 : ℂ) * hpC
    norm_num at hZero
  exact ⟨hgMagic_l, hgMagic_r, hg0_l, hg0_r, hg0_act, hgM_p0, hgMh_p0, hgM_p1, hgMh_p1,
    hNotSix, hgM_sq_p0, hNotPres, hNotProd, hNotMono, hgSq_g0_act, hPopNotL⟩

end MagicSixWordCountermodel

/-! ### Section 4: Sharp All-Passive `PreservesZ` Entangling Countermodel (Certifies `hω_diag`!) -/

section AllPassiveSharpCountermodel

/-- Exact rational weighted signed-`C_4` Hamiltonian `(3/5, 4/5)` directly on `Qubit × Qubit`,
identifying `(0,0) ↔ 0, (0,1) ↔ 1, (1,0) ↔ 2, (1,1) ↔ 3`. -/
def bipH : CMatrix (Qubit × Qubit) (Qubit × Qubit) := fun i j =>
  match i, j with
  | (0, 0), (0, 1) | (0, 1), (0, 0) | (1, 0), (1, 1) | (1, 1), (1, 0) => ((3 / 5 : ℝ) : ℂ)
  | (0, 1), (1, 0) | (1, 0), (0, 1) => ((4 / 5 : ℝ) : ℂ)
  | (0, 0), (1, 1) | (1, 1), (0, 0) => (-(4 / 5 : ℝ) : ℂ)
  | _, _ => 0

/-- Bipartite parity involution `Z_bip = diag(1, -1, 1, -1)` on `Qubit × Qubit`: `(-1)^{m.2}`. -/
def bipZ : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  Matrix.diagonal fun m => if m.2 = 0 then (1 : ℂ) else -1

/-- Exact order-reversal permutation `P_rev : (a, b) ↦ (1 - a, 1 - b)` on `Qubit × Qubit`:
satisfies `P_rev^2 = 1`, `P_rev * bipH * P_revᴴ = bipH`, and `P_rev * bipZ = -bipZ * P_rev`! -/
def bipPrev : CMatrix (Qubit × Qubit) (Qubit × Qubit) := fun i j =>
  if i.1 ≠ j.1 ∧ i.2 ≠ j.2 then (1 : ℂ) else 0

/-- All-passive `PreservesZOnA` gate on site `A`: `|0><0|_A ⊗ 1 + |1><1|_A ⊗ P_rev`. -/
def gA_bipPass : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)) :=
  block2x2C 1 0 0 bipPrev

/-- All-passive `PreservesZOnA` gate on site `B`: `|0><0|_B ⊗ 1 + |1><1|_B ⊗ Z_bip`. -/
def gB_bipPass : CMatrix (Qubit × (Qubit × Qubit)) (Qubit × (Qubit × Qubit)) :=
  block2x2C 1 0 0 bipZ

/-- Separable pure product input state `ω_plus = |+><+|_A ⊗ |+><+|_B` on `Path = Qubit × Qubit`
(constant `1/4` matrix — NOT diagonal in the `Z`-basis!). -/
def omegaPlus : CMatrix Path Path := fun _ _ => ((1 / 4 : ℝ) : ℂ)

/-- Pure computational-basis mediator state `|0,0><0,0|` on `Qubit × Qubit`. -/
def rhoM00 : CMatrix (Qubit × Qubit) (Qubit × Qubit) := fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (1 : ℂ) else 0

/-- Exact `CZ_AB = diag(1, 1, 1, -1)` on `Path = Qubit × Qubit`. -/
def czAB : CMatrix Path Path :=
  Matrix.diagonal fun p => if p = (1, 1) then (-1 : ℂ) else 1

set_option maxHeartbeats 600000 in
/-- **Sharp Countermodel Certifying `hω_diag` Is Required for All-Passive `PreservesZ` Closure
(`countermodel_all_passive_preservesZ_entangles_plus_state`):**
On the connected 4-vertex bipartite involution `bipH` (`bipHᴴ = bipH`, `bipH^2 = 1`, zero diagonal),
the two `PreservesZOnA` all-passive local gates `gA_bipPass` and `gB_bipPass`:
1. Are unitary involutions (`gᴴ * g = 1`, `g * g = 1`), `PreservesZOnA`, and 100% passive on BOTH
   columns `0` and `1` (and their adjoints);
2. Preserve `InStrictB2L bipH` under conjugation (`P_rev * X * P_revᴴ ∈ L`, `Z_bip * X * Z_bipᴴ ∈ L`);
3. Generate `localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass]
   = czAB ⊗ₖ 1` (exact `CZ_AB ⊗ I_M`!);
4. Map the separable pure product state `ω_plus ⊗ₖ rhoM00` (`ω_plus = |+><+|_A ⊗ |+><+|_B`) to
   an **ENTANGLED** two-qubit Bell-equivalent state whose `Classification.partialTranspose` is
   **NOT `PosSemidef`** (explicit integer witness `v = (-1, 1, 1, 1)` giving quadratic form `-2 < 0`)! -/
theorem countermodel_all_passive_preservesZ_entangles_plus_state :
    bipH.IsHermitian ∧ (∀ i, bipH i i = 0) ∧ bipH * bipH = 1 ∧
    gA_bipPassᴴ * gA_bipPass = 1 ∧ gA_bipPass * gA_bipPassᴴ = 1 ∧
    gB_bipPassᴴ * gB_bipPass = 1 ∧ gB_bipPass * gB_bipPassᴴ = 1 ∧
    PreservesZOnA gA_bipPass ∧ PreservesZOnA gB_bipPass ∧
    IsPassiveColSlice gA_bipPass 0 ∧ IsPassiveColSlice gB_bipPass 0 ∧
    (∀ X, InStrictB2L bipH X → InStrictB2L bipH (bipPrev * X * bipPrevᴴ)) ∧
    (∀ X, InStrictB2L bipH X → InStrictB2L bipH (bipZ * X * bipZᴴ)) ∧
    omegaPlus.PosSemidef ∧ rhoM00.PosSemidef ∧
    localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass] =
      czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ∧
    ¬ (Classification.partialTranspose
        (partialTraceRight
          (localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass] *
           (omegaPlus ⊗ₖ rhoM00) *
           (localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass])ᴴ))).PosSemidef := by
  have hH_herm : bipH.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipH, Matrix.conjTranspose_apply]
  have hH_diag : ∀ i, bipH i i = 0 := by
    rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [bipH]
  have hH_sq : bipH * bipH = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipH, Fin.sum_univ_two] <;> norm_num
  have hP_h : bipPrevᴴ = bipPrev := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipPrev, Matrix.conjTranspose_apply]
  have hP_sq : bipPrev * bipPrev = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipPrev, Fin.sum_univ_two]
  have hZ_h : bipZᴴ = bipZ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipZ, Matrix.conjTranspose_apply]
  have hZ_sq : bipZ * bipZ = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [bipZ, Fin.sum_univ_two]
  have hP_H : bipPrev * bipH * bipPrevᴴ = bipH := by
    rw [hP_h]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp [bipPrev, bipH]
  have hZ_H : bipZ * bipH * bipZᴴ = -bipH := by
    rw [hZ_h]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp [bipZ, bipH]
  have hPZ_anti : bipPrev * bipZ * bipPrev * bipZ = -1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp [bipPrev, bipZ]
  have hGA_l : gA_bipPassᴴ * gA_bipPass = 1 := by
    change (block2x2C 1 0 0 bipPrev)ᴴ * block2x2C 1 0 0 bipPrev = 1
    rw [block2x2C_conjTranspose, block2x2C_mul, hP_h, hP_sq]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.one_apply]
  have hGA_r : gA_bipPass * gA_bipPassᴴ = 1 := mul_eq_one_comm.mp hGA_l
  have hGB_l : gB_bipPassᴴ * gB_bipPass = 1 := by
    change (block2x2C 1 0 0 bipZ)ᴴ * block2x2C 1 0 0 bipZ = 1
    rw [block2x2C_conjTranspose, block2x2C_mul, hZ_h, hZ_sq]
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [block2x2C, Matrix.one_apply]
  have hGB_r : gB_bipPass * gB_bipPassᴴ = 1 := mul_eq_one_comm.mp hGB_l
  have hPresA : PreservesZOnA gA_bipPass := ⟨Equiv.refl Qubit, fun a1 a2 m1 m2 hne => by
    fin_cases a1 <;> fin_cases a2 <;> simp_all [gA_bipPass, block2x2C]⟩
  have hPresB : PreservesZOnA gB_bipPass := ⟨Equiv.refl Qubit, fun a1 a2 m1 m2 hne => by
    fin_cases a1 <;> fin_cases a2 <;> simp_all [gB_bipPass, block2x2C]⟩
  have hPassA : IsPassiveColSlice gA_bipPass 0 := by
    apply isPassiveColSlice_of_blocks_diag <;> intro i j hij
    · simp [gA_bipPass, (gBlk_block2x2C ..).1, hij]
    · simp [gA_bipPass, (gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]
    · simp [gA_bipPass, (gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]
    · simp [gA_bipPass, (gBlk_block2x2C ..).2.2.1]
  have hPassB : IsPassiveColSlice gB_bipPass 0 := by
    apply isPassiveColSlice_of_blocks_diag <;> intro i j hij
    · simp [gB_bipPass, (gBlk_block2x2C ..).1, hij]
    · simp [gB_bipPass, (gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]
    · simp [gB_bipPass, (gBlk_block2x2C ..).1, (gBlk_block2x2C ..).2.2.1]
    · simp [gB_bipPass, (gBlk_block2x2C ..).2.2.1]
  have hFlipPrev : ∀ i j : Qubit × Qubit, bipPrev i j = if j = (1 - i.1, 1 - i.2) then 1 else 0 := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> simp [bipPrev]
  have hPresL_P : ∀ X, InStrictB2L bipH X → InStrictB2L bipH (bipPrev * X * bipPrevᴴ) := by
    rintro X ⟨δ, c, rfl⟩
    refine ⟨fun i => δ (1 - i.1, 1 - i.2), c, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hP_H]
    congr 1; rw [hP_h]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    simp_rw [hFlipPrev]
    rw [Finset.sum_eq_single (1 - i.1, 1 - i.2)]
    · have hRev : (1 - (1 - i.1), 1 - (1 - i.2)) = i := by
        rcases i with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
      rw [hRev]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPresL_Z : ∀ X, InStrictB2L bipH X → InStrictB2L bipH (bipZ * X * bipZᴴ) := by
    rintro X ⟨δ, c, rfl⟩
    refine ⟨δ, -c, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZ_H, smul_neg, ← neg_smul]
    congr 1; rw [hZ_h]
    simp only [bipZ, Matrix.diagonal_mul_diagonal]
    congr 1; ext ⟨a, b⟩; fin_cases b <;> simp
  have hOmPSD : omegaPlus.PosSemidef := by
    have hEq : omegaPlus = Matrix.vecMulVec (fun _ : Path => ((1 / 2 : ℝ) : ℂ))
        (star (fun _ : Path => ((1 / 2 : ℝ) : ℂ))) := by
      ext i j; simp [omegaPlus, Matrix.vecMulVec_apply]; norm_num
    rw [hEq]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hRhoPSD : rhoM00.PosSemidef := by
    have hEq : rhoM00 = Matrix.vecMulVec (fun m : Qubit × Qubit => if m = (0, 0) then (1 : ℂ) else 0)
        (star (fun m : Qubit × Qubit => if m = (0, 0) then (1 : ℂ) else 0)) := by
      ext i j; simp only [rhoM00, Matrix.vecMulVec_apply, Pi.star_apply]
      by_cases hi : i = (0, 0) <;> by_cases hj : j = (0, 0) <;> simp [hi, hj]
    rw [hEq]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hCirc : localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass] =
      czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) := by
    have hLiftA : ∀ (xa xb ya yb : Qubit) (xm ym : Qubit × Qubit),
        localLiftA gA_bipPass ((xa, xb), xm) ((ya, yb), ym) =
          if (xa, xb) = (ya, yb) then
            (if xa = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipPrev) xm ym
          else 0 := by
      intro xa xb ya yb xm ym
      fin_cases xa <;> fin_cases ya <;> fin_cases xb <;> fin_cases yb <;>
        simp [localLiftA, agLayout, gA_bipPass, block2x2C]
    have hLiftB : ∀ (xa xb ya yb : Qubit) (xm ym : Qubit × Qubit),
        localLiftB gB_bipPass ((xa, xb), xm) ((ya, yb), ym) =
          if (xa, xb) = (ya, yb) then
            (if xb = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipZ) xm ym
          else 0 := by
      intro xa xb ya yb xm ym
      fin_cases xa <;> fin_cases ya <;> fin_cases xb <;> fin_cases yb <;>
        simp [localLiftB, bgLayout, gB_bipPass, block2x2C]
    have hBA : ∀ (xa xb ya yb : Qubit) (xm ym : Qubit × Qubit),
        (localLiftB gB_bipPass * localLiftA gA_bipPass) ((xa, xb), xm) ((ya, yb), ym) =
          if (xa, xb) = (ya, yb) then
            ((if xb = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipZ) *
             (if xa = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipPrev)) xm ym
          else 0 := by
      intro xa xb ya yb xm ym
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (xa, xb)]
      · simp_rw [hLiftB, hLiftA]
        by_cases h : (xa, xb) = (ya, yb)
        · simp [h, Matrix.mul_apply]
        · simp [h]
      · rintro ⟨za, zb⟩ _ hne
        apply Finset.sum_eq_zero; intro zm _
        rw [hLiftB, if_neg (Ne.symm hne), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hZB : (bipZ * bipPrev) * (bipZ * bipPrev) = -1 := by
      have h1 : bipZ * (bipPrev * bipZ * bipPrev * bipZ) * bipZ = bipZ * (-1) * bipZ := by
        rw [hPZ_anti]
      calc (bipZ * bipPrev) * (bipZ * bipPrev)
          = (bipZ * bipPrev * bipZ * bipPrev) * (bipZ * bipZ) := by
              rw [hZ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = bipZ * (bipPrev * bipZ * bipPrev * bipZ) * bipZ := by
              simp only [Matrix.mul_assoc]
        _ = bipZ * (-1) * bipZ := h1
        _ = -1 := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hZ_sq]
    have hStep : localLiftB gB_bipPass * localLiftA gA_bipPass *
        (localLiftB gB_bipPass * localLiftA gA_bipPass) =
        czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a1, b1)]
      · simp_rw [hBA]
        by_cases h : (a1, b1) = (a2, b2)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp only [↓reduceIte]
          change (((if b1 = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipZ) *
                   (if a1 = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipPrev)) *
                  ((if b1 = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipZ) *
                   (if a1 = 0 then (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) else bipPrev))) m1 m2 =
            (czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) ((a1, b1), m1) ((a1, b1), m2)
          fin_cases a1 <;> fin_cases b1
          · simp [czAB, Matrix.kroneckerMap]
          · simp [czAB, Matrix.kroneckerMap, hZ_sq]
          · simp [czAB, Matrix.kroneckerMap, hP_sq]
          · simp [czAB, Matrix.kroneckerMap, hZB]
        · simp [h, czAB, Matrix.kroneckerMap]
      · rintro ⟨za, zb⟩ _ hne
        apply Finset.sum_eq_zero; intro zm _
        rw [hBA, if_neg (Ne.symm hne), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simpa [localCircuit, LocalLetter.toMatrix, Matrix.mul_assoc] using hStep
  have hNotPPT : ¬ (Classification.partialTranspose
      (partialTraceRight
        (localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass] *
         (omegaPlus ⊗ₖ rhoM00) *
         (localCircuit [.siteA gA_bipPass, .siteB gB_bipPass, .siteA gA_bipPass, .siteB gB_bipPass])ᴴ))).PosSemidef := by
    rw [hCirc]
    have hOut : partialTraceRight
        ((czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * (omegaPlus ⊗ₖ rhoM00) *
         (czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)))ᴴ) = czAB * omegaPlus * czABᴴ := by
      have hKadj : (czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)))ᴴ =
          czABᴴ ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap]
        by_cases hm : m2 = m1
        · subst hm; simp
        · simp [hm, Ne.symm hm]
      have hK1 : (czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))) * (omegaPlus ⊗ₖ rhoM00) *
          (czAB ⊗ₖ (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)))ᴴ =
          (czAB * omegaPlus * czABᴴ) ⊗ₖ rhoM00 := by
        rw [hKadj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hK1]
      ext p q
      simp only [partialTraceRight, Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_two,
        rhoM00]
      simp
    rw [hOut]
    intro hPSD
    let v : Path → ℂ := fun p => if p = (0, 0) then (-1 : ℂ) else 1
    have hNonneg := hPSD.2 (Finsupp.equivFunOnFinite.symm v)
    have hRewrite : ∀ (M : CMatrix Path Path),
        ((Finsupp.equivFunOnFinite.symm v).sum fun i xi =>
          (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
        ∑ i : Path, ∑ j : Path, star (v i) * M i j * v j := fun M => by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rfl
    rw [hRewrite] at hNonneg
    have hQuad : (∑ i : Path, ∑ j : Path,
        star (v i) * Classification.partialTranspose (czAB * omegaPlus * czABᴴ) i j * v j) =
        ((-2 : ℝ) : ℂ) := by
      simp only [Classification.partialTranspose, czAB, omegaPlus, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, v]
      norm_num
    rw [hQuad] at hNonneg
    have hNeg : ((-2 : ℝ) : ℂ).re ≥ 0 := by
      simpa using (Complex.le_def.mp hNonneg).1
    norm_num at hNeg
  exact ⟨hH_herm, hH_diag, hH_sq, hGA_l, hGA_r, hGB_l, hGB_r, hPresA, hPresB, hPassA, hPassB,
    hPresL_P, hPresL_Z, hOmPSD, hRhoPSD, hCirc, hNotPPT⟩

end AllPassiveSharpCountermodel

/-! ### Section 5: Final Upgraded Zero-Wrapper Masters (`v7`) -/

/-- Strictly weaker existential bootstrap trigger (`HasSymWOrSameTypeAdj`):
accepts `Wᴴ G0 W = ±G0`, OR `(non-diag, non-diag)` off-diagonal row Grams (discharged via `gᴴ`),
OR `(diag, diag)` off-diagonal row Grams (discharged via Section 2's 5-line Trace Miracle + rank-1
sector kill whenever non-antipodal or `c0 = 1/2 ∨ p0 = p1`)! -/
def HasSymWOrSameTypeAdj {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (p0 p1 : ℝ) (g : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  (∃ F : ActiveSliceFormGen G0 g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) ∨
  ((∃ i j : M, i ≠ j ∧ (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j ≠ 0) ∧
   (∃ i j : M, i ≠ j ∧ (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j ≠ 0)) ∨
  ((∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
   (∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0) ∧
   ∀ F : ActiveSliceFormGen G0 g, ‖vecIP F.u0p F.u0m‖ < 1 →
     ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2 →
     F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0 →
     ‖F.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1)

/-- Invariance of `‖F.u0p 0‖^2` and `‖F.u0m 0‖^2` across all `ActiveSliceFormGen G0 g` whenever
`Tr Pp ≥ 2` and `Tr Pm ≥ 2`. -/
private theorem activeSliceFormGen_u0_norms_unique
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
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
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
  have hEq : ((‖F₁.u0p 0‖ ^ 2 : ℝ) : ℂ) • Pp + ((‖F₁.u0m 0‖ ^ 2 : ℝ) : ℂ) • Pm =
      ((‖F₂.u0p 0‖ ^ 2 : ℝ) : ℂ) • Pp + ((‖F₂.u0m 0‖ ^ 2 : ℝ) : ℂ) • Pm :=
    (hGram F₁).symm.trans (hGram F₂)
  have hTrPp_ne : Matrix.trace Pp ≠ 0 := by intro h; rw [h] at hTrPp; norm_num at hTrPp
  have hTrPm_ne : Matrix.trace Pm ≠ 0 := by intro h; rw [h] at hTrPm; norm_num at hTrPm
  constructor
  · have h1 := congrArg (fun X => Matrix.trace (X * Pp)) hEq
    simp only [Matrix.add_mul, Matrix.smul_mul, hPp2, hPmPp, smul_zero, add_zero,
      Matrix.trace_smul, smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hTrPp_ne h1)
  · have h1 := congrArg (fun X => Matrix.trace (X * Pm)) hEq
    simp only [Matrix.add_mul, Matrix.smul_mul, hPm2, hPpPm, smul_zero, zero_add,
      Matrix.trace_smul, smul_eq_mul] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hTrPm_ne h1)

/-- **`(diag, diag)` Row-Gram Bootstrap (`nonbipartite_shifted_both_row_diag_supplies_symW`):**
If an active gate `g` on a connected non-bipartite shifted Hermitian involution `G0` has BOTH
off-diagonal row Grams diagonal (`hRow0_diag`, `hRow1_diag`) and satisfies the `(β)`-antipodal
condition `c0 = 1/2 ∨ p0 = p1`, then `g` AUTOMATICALLY supplies `Wᴴ G0 W = +G0`! -/
theorem nonbipartite_shifted_both_row_diag_supplies_symW
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0))
    (hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1))
    (hAdj00 : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 0)ᴴ))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hSq00_L : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))))
    (hAct0 : ¬ IsPassiveColSlice g 0)
    (hRow0_diag : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1_diag : ∀ i j : M, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (hAntiGuard : ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
      ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2 →
      F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0 → ‖F.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ∃ F : ActiveSliceFormGen G0 g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0 := by
  intro G0
  obtain ⟨F, hActIP, _⟩ := nonbipartite_shifted_active_slice_normal_form H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr hGram0 hGram1 hAct0
  by_cases hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2
  · rcases beta_both_row_grams_diag_forces_symW_or_antipodal G0 hG0_herm hG0_sq g hgl hgr F
        hActIP hBeta hRow0_diag hRow1_diag with hW | hAnti
    · exact ⟨F, 1, Or.inl rfl, by simpa using hW⟩
    · exfalso
      have hPopC : ∀ k : M, InStrictB2L H
          ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                       ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
           (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                       ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) :=
        fun k => let ⟨δ, c, hEq⟩ := hPop k; ⟨fun i => (δ i : ℂ), (c : ℂ), hEq⟩
      exact beta_both_row_grams_diag_antipodal_c_half_or_p_half_false H hDiag hConn d0 γ0 hγ0
        hG0_herm hG0_sq hTrPp hTrPm g hgl hgr F hActIP hBeta hAnti hRow0_diag hRow1_diag
        p0 p1 hpSum (hAntiGuard F hActIP hBeta hAnti) hPopC
  · have hNoBetaAll : ∀ F' : ActiveSliceFormGen G0 g, ‖F'.u0p 0‖ ^ 2 ≠ ‖F'.u0m 0‖ ^ 2 := by
      intro F'
      obtain ⟨hp, hm⟩ := activeSliceFormGen_u0_norms_unique G0 hG0_herm hG0_sq hTrPp hTrPm g F F'
      rw [← hp, ← hm]; exact hBeta
    obtain ⟨F', _, hP0, hP1, _, _⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr hGram0 hGram1 hAdj00
      hRow01_L hRow11_L hSq00_L p0 p1 hp0 hp1 hpSum hPop hAct0 hNoBetaAll
    have hSub : invSectorP G0 0 - invSectorP G0 1 = G0 := invSectorP_sub_eq G0
    have hC : F'.Wᴴ * G0 = G0 * F'.Wᴴ := by
      calc F'.Wᴴ * G0 = F'.Wᴴ * (invSectorP G0 0 - invSectorP G0 1) := congrArg (F'.Wᴴ * ·) hSub.symm
        _ = F'.Wᴴ * invSectorP G0 0 - F'.Wᴴ * invSectorP G0 1 := Matrix.mul_sub _ _ _
        _ = invSectorP G0 0 * F'.Wᴴ - invSectorP G0 1 * F'.Wᴴ := by rw [hP0, hP1]
        _ = (invSectorP G0 0 - invSectorP G0 1) * F'.Wᴴ := (Matrix.sub_mul _ _ _).symm
        _ = G0 * F'.Wᴴ := congrArg (· * F'.Wᴴ) hSub
    exact ⟨F', 1, Or.inl rfl, by rw [hC, Matrix.mul_assoc, F'.hW_l, Matrix.mul_one, Complex.ofReal_one, one_smul]⟩

/-- **Bipartite Weighted Signed-`C_4` `(β)` Row-Gram Miracle (`bipartite_weightedSignedC4_beta_both_row_grams_diag_symW_or_antipodal`):**
Direct instantiation of Sections 1–2 on ANY tilted involution `tiltedGt cs sn ct st` (`cs^2 + sn^2 = 1`,
`ct^2 + st^2 = 1`, `st ≠ 0`, `cs ≠ 0`, `sn ≠ 0`) of `weightedSignedC4H cs sn`:
if BOTH off-diagonal row Grams of an active `(β)` gate `g` are diagonal, then EITHER
`F.Wᴴ * tiltedGt * F.W = tiltedGt` OR antipodal, AND if antipodal with `c0 = 1/2 ∨ p0 = p1`,
`POP(g, k) ∈ InStrictB2L (weightedSignedC4H cs sn)` is **IMPOSSIBLE**! -/
theorem bipartite_weightedSignedC4_beta_both_row_grams_diag_symW_or_antipodal
    (cs sn ct st : ℝ) (hcs : cs ≠ 0) (hsn : sn ≠ 0) (hUnit : cs ^ 2 + sn ^ 2 = 1)
    (hst : st ≠ 0) (hTilt : ct ^ 2 + st ^ 2 = 1)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (F : ActiveSliceFormGen (tiltedGt cs sn ct st) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hRow0_diag : ∀ i j : Fin 4, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0)
    (hRow1_diag : ∀ i j : Fin 4, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hHalfOr : ‖F.u0p 0‖ ^ 2 = 1 / 2 ∨ p0 = p1)
    (hPop : ∀ k : Fin 4, InStrictB2L (weightedSignedC4H cs sn)
      ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                   ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
       (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                   ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    F.Wᴴ * tiltedGt cs sn ct st * F.W = tiltedGt cs sn ct st := by
  let H := weightedSignedC4H cs sn
  let d0 : Fin 4 → ℂ := fun i => (ct : ℂ) * (![1, 1, -1, -1] i : ℂ)
  have hGt_eq : tiltedGt cs sn ct st = Matrix.diagonal d0 + (st : ℂ) • H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tiltedGt, weightedSignedC4Zbip, H, weightedSignedC4H, d0]
  have hDiag : ∀ i : Fin 4, H i i = 0 := by intro i; fin_cases i <;> simp [H, weightedSignedC4H]
  have hConn : IsConnectedGraph H := by
    have h02 : H 0 2 ≠ 0 := by simp [H, weightedSignedC4H, Complex.ofReal_ne_zero.mpr hcs]
    have h03 : H 0 3 ≠ 0 := by simp [H, weightedSignedC4H, Complex.ofReal_ne_zero.mpr hsn]
    have h12 : H 1 2 ≠ 0 := by
      simp [H, weightedSignedC4H, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsn)]
    have h20 : H 2 0 ≠ 0 := by simp [H, weightedSignedC4H, Complex.ofReal_ne_zero.mpr hcs]
    have h21 : H 2 1 ≠ 0 := by
      simp [H, weightedSignedC4H, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hsn)]
    have h30 : H 3 0 ≠ 0 := by simp [H, weightedSignedC4H, Complex.ofReal_ne_zero.mpr hsn]
    have hStep : ∀ u v : Fin 4, H u v ≠ 0 → Relation.ReflTransGen (fun x y => x ≠ y ∧ H x y ≠ 0) u v :=
      fun u v huv => Relation.ReflTransGen.single ⟨fun h => huv (by rw [h]; exact hDiag v), huv⟩
    have h0to : ∀ v : Fin 4, Relation.ReflTransGen (fun x y => x ≠ y ∧ H x y ≠ 0) 0 v := by
      intro v; fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact (hStep 0 2 h02).trans (hStep 2 1 h21)
      · exact hStep 0 2 h02
      · exact hStep 0 3 h03
    have hto0 : ∀ u : Fin 4, Relation.ReflTransGen (fun x y => x ≠ y ∧ H x y ≠ 0) u 0 := by
      intro u; fin_cases u
      · exact Relation.ReflTransGen.refl
      · exact (hStep 1 2 h12).trans (hStep 2 0 h20)
      · exact hStep 2 0 h20
      · exact hStep 3 0 h30
    intro u v; exact (hto0 u).trans (h0to v)
  have hGt_herm : (tiltedGt cs sn ct st).IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.conjTranspose_apply]
  have hGt_sq : tiltedGt cs sn ct st * tiltedGt cs sn ct st = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four] <;>
      (have hU : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hUnit
       have hT : (ct : ℂ) ^ 2 + (st : ℂ) ^ 2 = 1 := by exact_mod_cast hTilt
       first | linear_combination hT + (st : ℂ) ^ 2 * hU | ring)
  have hTr0 : Matrix.trace (tiltedGt cs sn ct st) = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, tiltedGt, weightedSignedC4Zbip,
      weightedSignedC4H]
  have hTr1 : Matrix.trace (1 : CMatrix (Fin 4) (Fin 4)) = (4 : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  have hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (tiltedGt cs sn ct st) 0)).re := by
    simp [invSectorP, Matrix.trace_smul, Matrix.trace_add, hTr1, hTr0]; norm_num
  have hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (tiltedGt cs sn ct st) 1)).re := by
    simp [invSectorP, Matrix.trace_smul, Matrix.trace_sub, hTr1, hTr0]; norm_num
  rcases beta_both_row_grams_diag_forces_symW_or_antipodal (tiltedGt cs sn ct st) hGt_herm hGt_sq
      g hgl hgr F hAct hBeta hRow0_diag hRow1_diag with hW | hAnti
  · exact hW
  · exfalso
    rw [hGt_eq] at hGt_herm hGt_sq hTrPp hTrPm
    let F' : ActiveSliceFormGen (Matrix.diagonal d0 + (st : ℂ) • H) g :=
      { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
        W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
        u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
        hBlk0 := fun a => by rw [← hGt_eq]; exact F.hBlk0 a,
        hBlk1 := fun a => by rw [← hGt_eq]; exact F.hBlk1 a }
    exact beta_both_row_grams_diag_antipodal_c_half_or_p_half_false H hDiag hConn d0 (st : ℂ)
      (Complex.ofReal_ne_zero.mpr hst) hGt_herm hGt_sq hTrPp hTrPm g hgl hgr F' hAct hBeta hAnti
      hRow0_diag hRow1_diag p0 p1 hpSum hHalfOr hPop

set_option maxHeartbeats 1200000 in
/-- **Final Upgraded Shifted Non-Bipartite Master Separability `v7`
(`ctx_nonbipartite_shifted_involution_literal_sep_v7`):**
Combines ALL Sections 1–3 breakthroughs on top of `v5`:
1. **`HasSymWOrSameTypeAdj` Bootstrap:** AUTOMATICALLY discharges `Wᴴ G0 W = ±G0`,
   `(non-diag, non-diag)` via `gᴴ`, AND `(diag, diag)` via Section 2's 5-line Trace Miracle +
   rank-1-per-sector kill!
2. **Shrunk `hSixWordA`/`B`:** AUTOMATICALLY discharges `gᴴ`-active, `IsProductLocalA`,
   `PreservesZOnA`, constant col-0 norm `c0 ≠ 1/2`, AND at `c0 = 1/2` BOTH scalar `D1`
   (`(gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1`) AND scalar `adj01` (`gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1`)!
3. **Shrunk `hNoAntipodA`/`B`:** AUTOMATICALLY discharges `(diag, diag)` antipodal AND
   `Wᴴ G0 W = +G0` whenever `∃ i, d0 i ≠ 0` (genuinely shifted `G0`, e.g. Codex `G0`)! -/
theorem ctx_nonbipartite_shifted_involution_literal_sep_v7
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
    -- Razor-thin `hSixWordA`/`B`: ONLY invoked when `g, gᴴ` both passive, NOT product,
    -- NOT `PreservesZ`, NOT constant col-0 norm `c0 ≠ 1/2`, AND NOT scalar `D1` or scalar `adj01` at `c0 = 1/2`!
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
    -- Strictly weaker bootstrap trigger: `Wᴴ G0 W = ±G0`, OR `(non-diag, non-diag)`, OR `(diag, diag)`!
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H) p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H)
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    -- Razor-thin antipodal guards (VACUOUS when `q0 ≠ q1` resp. `p0 ≠ p1`, AND now ALSO discharging
    -- `(diag, diag)` unconditionally and `Wᴴ G0 W = +G0` whenever `∃ i, d0 i ≠ 0`!):
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let P := invSectorP G0
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hG0_ab : G0 a b ≠ 0 := by
    simp only [G0, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab_ne, Matrix.smul_apply,
      smul_eq_mul, zero_add]
    exact mul_ne_zero hγ0 hab
  by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
  · exact oneSitePassiveSepClosureA_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassA hAllPassA)
  · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
    · exact oneSitePassiveSepClosureB_sep ctx w hw hω_diag word hMem ρM hρM (hOneSitePassB hAllPassB)
    · push_neg at hAllPassA hAllPassB
      obtain ⟨g0, hg0_mem, hg0_act⟩ := hAllPassA
      obtain ⟨h0, hh0_mem, hh0_act⟩ := hAllPassB
      obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
        r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
      let A0B := Matrix.diagonal fun a => (w (a, 0) : ℂ)
      let A1B := Matrix.diagonal fun a => (w (a, 1) : ℂ)
      -- 1. Convert `HasSymWOrSameTypeAdj` into `HasSymWOrAdjNonDiag`!
      have hExistsV5 :
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
          (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrAdjNonDiag G0 g) ∨
          (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧ HasSymWOrAdjNonDiag G0 h) := by
        intro hEA hEB
        rcases hExistsSymW hEA hEB with
          ⟨g, hg, hAct, hSym | hND | ⟨hR0, hR1, hAG⟩⟩ |
          ⟨h, hh, hAct, hSym | hND | ⟨hR0, hR1, hAG⟩⟩
        · exact Or.inl ⟨g, hg, hAct, Or.inl hSym⟩
        · exact Or.inl ⟨g, hg, hAct, Or.inr hND⟩
        · have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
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
          exact Or.inl ⟨g, hg, hAct, Or.inl (nonbipartite_shifted_both_row_diag_supplies_symW
            H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr
            hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L p0 p1 hp0 hp1 hpSum hPop hAct hR0 hR1 hAG)⟩
        · exact Or.inr ⟨h, hh, hAct, Or.inl hSym⟩
        · exact Or.inr ⟨h, hh, hAct, Or.inr hND⟩
        · have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
          have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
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
          exact Or.inr ⟨h, hh, hAct, Or.inl (nonbipartite_shifted_both_row_diag_supplies_symW
            H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm h hhl hhr
            hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L (w (0, 0) + w (1, 0))
            (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPop hAct hR0 hR1 hAG)⟩
      -- 2. Discharge the shrunk `hNoAntipodA`/`B` into `v5`'s `hNoAntipodA`/`B` using Sections 1–2!
      have hNoAntipodA_v5 : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
          ∀ Fg : ActiveSliceFormGen G0 g,
            ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
            ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
            Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 → False := by
        intro g hg hAct Fg hIP hBeta hHalf hqEq hAnti
        have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        have hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ) :=
          (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).1
        have hPopC : ∀ k : Qubit × B, InStrictB2L H
            ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                         ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
             (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                         ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
          intro k
          obtain ⟨hEq, δ, c, hL⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
          rw [hEq] at hL; exact ⟨fun i => (δ i : ℂ), (c : ℂ), hL⟩
        apply hNoAntipodA g hg hAct Fg hIP hBeta hHalf hqEq hAnti
        · rintro ⟨hR0, hR1⟩
          exact beta_both_row_grams_diag_antipodal_c_half_or_p_half_false H hDiag hConn d0 γ0 hγ0
            hG0_herm hG0_sq hTrPp hTrPm g hgl hgr Fg hIP hBeta hAnti hR0 hR1 p0 p1 hpSum
            (Or.inl hHalf) hPopC
        · intro hShift hWsym
          exact beta_antipodal_c_half_symW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
            d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift g hgl hgr Fg hIP hBeta hHalf hAnti
            hWsym hRow01_L p0 p1 hp0 hp1 hpSum hPopC
      have hNoAntipodB_v5 : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
          ∀ Fh : ActiveSliceFormGen G0 h,
            ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
            ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
            Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 → False := by
        intro h hh hAct Fh hIP hBeta hHalf hpEq hAnti
        have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
        have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
        have hRow01_L : InStrictB2L H (gBlk h 0 0 * (gBlk h 0 1)ᴴ) :=
          (localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 1 0).1
        have hPopC : ∀ k : Qubit × B, InStrictB2L H
            (((w (0, 0) + w (1, 0) : ℝ) : ℂ) •
              (ketBra (fun m => star (gBlk h 0 0 k m)) (fun m => star (gBlk h 0 0 k m)) +
               ketBra (fun m => star (gBlk h 1 0 k m)) (fun m => star (gBlk h 1 0 k m))) +
             ((w (0, 1) + w (1, 1) : ℝ) : ℂ) •
              (ketBra (fun m => star (gBlk h 0 1 k m)) (fun m => star (gBlk h 0 1 k m)) +
               ketBra (fun m => star (gBlk h 1 1 k m)) (fun m => star (gBlk h 1 1 k m)))) := by
          intro k
          obtain ⟨hEq, δ, c, hL⟩ := localB_mixed_diagB_pop_in_L_real ctx H hH hDiag hNe hKern
            (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hMargB h hh k
          rw [hEq] at hL; exact ⟨fun i => (δ i : ℂ), (c : ℂ), hL⟩
        apply hNoAntipodB h hh hAct Fh hIP hBeta hHalf hpEq hAnti
        · rintro ⟨hR0, hR1⟩
          exact beta_both_row_grams_diag_antipodal_c_half_or_p_half_false H hDiag hConn d0 γ0 hγ0
            hG0_herm hG0_sq hTrPp hTrPm h hhl hhr Fh hIP hBeta hAnti hR0 hR1
            (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hqSum (Or.inl hHalf) hPopC
        · intro hShift hWsym
          exact beta_antipodal_c_half_symW_pop_kills_shifted H hH hDiag hConn a b c hab hbc hca
            d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hShift h hhl hhr Fh hIP hBeta hHalf hAnti
            hWsym hRow01_L (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPopC
      -- 3. Bootstrap active `(α)` forms on BOTH sites so `hSixWordA`/`B` ALSO automatically
      -- discharges scalar `D1` and scalar `adj01` at `c0 = 1/2`!
      have hSymTrigger :
          (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
            ∃ F : ActiveSliceFormGen G0 g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) ∨
          (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
            ∃ F : ActiveSliceFormGen G0 h, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * G0 * F.W = (σ : ℂ) • G0) := by
        rcases hExistsV5 ⟨g0, hg0_mem, hg0_act⟩ ⟨h0, hh0_mem, hh0_act⟩ with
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
          have hG0B : ∀ r s : Qubit, InStrictB2L H ((gBlk hᴴ r 0)ᴴ * gBlk hᴴ s 0) := fun r s =>
            (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B hᴴ hhH_mem s r).1
          have hG1B : ∀ r s : Qubit, InStrictB2L H ((gBlk hᴴ r 1)ᴴ * gBlk hᴴ s 1) := fun r s =>
            (localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B hᴴ hhH_mem s r).2
          obtain ⟨hActAdj, F', σ, hσ, hW'⟩ :=
            nonbipartite_shifted_adj_nondiag_supplies_symW H hH hDiag hConn a b c hab hbc hca
              d0 γ0 hγ0 hG0_herm hG0_sq h hhl hhr hG0B hG1B hU01 hU11
          exact Or.inr ⟨hᴴ, hhH_mem, hActAdj, F', σ, hσ, hW'⟩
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
          · exact hNoAntipodA_v5 g hg hAct0 Fg hActIP hBeta hc_half (by linarith) hAnti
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
          · exact hNoAntipodB_v5 h hh hAct0 Fh hActIP hBeta hc_half (by linarith) hAnti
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
      -- Feed upgraded `hSixWordA_v5`/`B_v5` (using Section 3's 5-line Book Proof!) into `v5`!
      have hSixWordA_v5 : ∀ g0', localLiftA g0' ∈ ctx.G → ¬ IsPassiveColSlice g0' 0 →
          ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
            ¬ PreservesZOnA g → ¬ IsProductLocalA g →
            (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • 1) →
            HasActiveSixWordClosure g g0' := by
        intro g0' hg0' hAct0' g hg hPass hPassH hNotPres hNotProd hNotConst
        have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        obtain ⟨Fg0', _, _, _, hAp', hAm'⟩ := hBothForms.1 g0' hg0' hAct0'
        have hIP' : ‖vecIP Fg0'.u0p Fg0'.u0m‖ < 1 :=
          activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq g0' hAct0' Fg0'
        by_cases hHalf : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1
        · by_cases hD1 : ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1
          · rcases hD1 with ⟨z, hz⟩
            exact Or.inl (passive_const_norm_c_half_scalar_D1_mul_active_isActive G0 hG0_herm hG0_sq
              a b hab_ne hG0_ab g hgl hgr hHalf z hz g0' Fg0' hIP' hAp' hAm')
          · by_cases hAdj : ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1
            · rcases hAdj with ⟨z, hz⟩
              exact Or.inr (Or.inr (Or.inl (passive_const_norm_c_half_scalar_adj01_mul_active_isActive
                G0 hG0_herm hG0_sq a b hab_ne hG0_ab g hgl hgr hHalf z hz g0' Fg0' hIP' hAp' hAm')))
            · exact hSixWordA g0' hg0' hAct0' g hg hPass hPassH hNotPres hNotProd hNotConst
                (fun _ => ⟨hD1, hAdj⟩)
        · exact hSixWordA g0' hg0' hAct0' g hg hPass hPassH hNotPres hNotProd hNotConst
            (fun h => absurd h hHalf)
      have hSixWordB_v5 : ∀ h0', localLiftB h0' ∈ ctx.G → ¬ IsPassiveColSlice h0' 0 →
          ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
            ¬ PreservesZOnA h → ¬ IsProductLocalA h →
            (¬ ∃ c0 : ℝ, c0 ≠ 1 / 2 ∧ (gBlk h 0 0)ᴴ * gBlk h 0 0 = (c0 : ℂ) • 1) →
            HasActiveSixWordClosure h h0' := by
        intro h0' hh0' hAct0' h hh hPass hPassH hNotPres hNotProd hNotConst
        have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
        have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
        obtain ⟨Fh0', _, _, _, hAp', hAm'⟩ := hBothForms.2 h0' hh0' hAct0'
        have hIP' : ‖vecIP Fh0'.u0p Fh0'.u0m‖ < 1 :=
          activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq h0' hAct0' Fh0'
        by_cases hHalf : (gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1
        · by_cases hD1 : ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1
          · rcases hD1 with ⟨z, hz⟩
            exact Or.inl (passive_const_norm_c_half_scalar_D1_mul_active_isActive G0 hG0_herm hG0_sq
              a b hab_ne hG0_ab h hhl hhr hHalf z hz h0' Fh0' hIP' hAp' hAm')
          · by_cases hAdj : ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1
            · rcases hAdj with ⟨z, hz⟩
              exact Or.inr (Or.inr (Or.inl (passive_const_norm_c_half_scalar_adj01_mul_active_isActive
                G0 hG0_herm hG0_sq a b hab_ne hG0_ab h hhl hhr hHalf z hz h0' Fh0' hIP' hAp' hAm')))
            · exact hSixWordB h0' hh0' hAct0' h hh hPass hPassH hNotPres hNotProd hNotConst
                (fun _ => ⟨hD1, hAdj⟩)
        · exact hSixWordB h0' hh0' hAct0' h hh hPass hPassH hNotPres hNotProd hNotConst
            (fun h => absurd h hHalf)
      exact ctx_nonbipartite_shifted_involution_literal_sep_v5 ctx H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
        hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA_v5 hSixWordB_v5
        hExistsV5 hNoAntipodA_v5 hNoAntipodB_v5

/-- **Zero-`(β)`-Guard Asymmetric-`ω` Shifted Non-Bipartite Master Separability `v7`
(`ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v7`):**
When `p0 ≠ p1` AND `q0 ≠ q1`, BOTH antipodal guards in `v7` are 100% VACUOUS! -/
theorem ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v7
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
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H) p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H)
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h)) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) :=
  ctx_nonbipartite_shifted_involution_literal_sep_v7 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    (fun _ _ _ _ _ _ _ hEq _ _ _ => hqNe hEq)
    (fun _ _ _ _ _ _ _ hEq _ _ _ => hpNe hEq)

/-- Direct PPT corollary of `ctx_nonbipartite_shifted_involution_literal_sep_v7`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v7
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
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H) p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H)
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (ctx_nonbipartite_shifted_involution_literal_sep_v7 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep
    hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA
    hSixWordB hExistsSymW hNoAntipodA hNoAntipodB)

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v7`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v7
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
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H) p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj (Matrix.diagonal d0 + γ0 • H)
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    (hNoAntipodA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False)
    (hNoAntipodB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        ((∃ i, d0 i ≠ 0) →
          Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W ≠ Matrix.diagonal d0 + γ0 • H) →
        False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v7 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    hNoAntipodA hNoAntipodB

set_option maxHeartbeats 1200000 in
/-- **Final Connected 4-Vertex Involution Master Separability `v7`
(`ctx_connected_4vertex_involution_r2_typeI_sep_v7`):**
Upgrades `v6` on BOTH branches:
- **Triangle branch:** calls `ctx_nonbipartite_shifted_involution_literal_sep_v7` directly
  (`HasSymWOrSameTypeAdj H`, shrunk `hSixWordA/B`, shrunk `hNoAntipodA/B`).
- **Bipartite weighted signed-`C_4` branch:** ALSO discharges scalar `D1` and scalar `adj01` at
  `c0 = 1/2` via Section 3's 5-line Book Proof! -/
theorem ctx_connected_4vertex_involution_r2_typeI_sep_v7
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
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrSameTypeAdj H p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj H (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        False)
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
  · -- Bipartite branch: convert `hSixWordA`/`B` using Section 3's 5-line Book Proof on `tiltedGt`!
    have hSixA_v6 : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
        ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → IsPassiveColSlice gᴴ 0 →
          ¬ PreservesZOnA g → ¬ IsProductLocalA g → HasActiveSixWordClosure g g0 := by
      intro g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd
      by_cases hHalf : (gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1
      · obtain ⟨ct0, st0, Fg0, hct0, hst0_ne, hGt0, _, _, _, hu0p_m, hu0m_m, _, _⟩ :=
          ctx_weightedSignedC4_activeA_tilted_monomial ctx H hHerm hDiag hNe G hKern B0 B1 hIndep
            hω_r2 p0 p1 hp0 hp1 hpSum hMargA g0 hg0 hAct0 (hNoBetaActiveA_G G g0 hg0 hAct0)
        have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
        have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
        have hToCanonOne : G.toCanonLocal 1 = 1 := by
          ext ⟨a, i⟩ ⟨b, j⟩
          simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq]
          by_cases hab : a = b <;> by_cases hij : i = j
          · subst hab; subst hij
            have hφ : star (G.φ i) * G.φ i = 1 := by rw [mul_comm]; exact G.hφ i
            simpa [mul_one] using hφ
          · simp [hij, G.e.injective.ne hij]
          · simp [hab]
          · simp [hab]
        have hglC : (G.toCanonLocal g)ᴴ * G.toCanonLocal g = 1 := by
          rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hgl, hToCanonOne]
        have hgrC : G.toCanonLocal g * (G.toCanonLocal g)ᴴ = 1 := by
          rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hgr, hToCanonOne]
        have hPullConj : ∀ (X : CMatrix (Qubit × B) (Qubit × B)) (α : ℂ),
            X = α • 1 →
            ((fun i j : Fin 4 => star (G.φ i) * X (G.e i) (G.e j) * G.φ j) : CMatrix (Fin 4) (Fin 4)) =
              α • (1 : CMatrix (Fin 4) (Fin 4)) := by
          intro X α hX; subst hX; ext i j
          by_cases hij : i = j
          · subst hij
            have hφ : star (G.φ i) * G.φ i = 1 := by rw [mul_comm]; exact G.hφ i
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            linear_combination α * hφ
          · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij,
              Matrix.one_apply_ne (G.e.injective.ne hij), smul_eq_mul, mul_zero, zero_mul]
        have hBlkCanon : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
            (r s c1 c2 : Qubit),
            ((gBlk (G.toCanonLocal x) r c1)ᴴ * gBlk (G.toCanonLocal x) s c2) =
              fun i j : Fin 4 =>
                star (G.φ i) * ((gBlk x r c1)ᴴ * gBlk x s c2) (G.e i) (G.e j) * G.φ j := by
          intro x r s c1 c2; ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
            WeightedSignedC4Gauge.toCanonLocal, Finset.mul_sum, Finset.sum_mul]
          rw [← Equiv.sum_comp G.e]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hφk : G.φ k * star (G.φ k) = 1 := G.hφ k
          simp only [star_mul', star_star]
          linear_combination (star (G.φ i) * star (x (r, G.e k) (c1, G.e i)) *
            x (s, G.e k) (c2, G.e j) * G.φ j) * hφk
        have hAdjCanon : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
            (r s c1 c2 : Qubit),
            (gBlk (G.toCanonLocal x) r c1 * (gBlk (G.toCanonLocal x) s c2)ᴴ) =
              fun i j : Fin 4 =>
                star (G.φ i) * (gBlk x r c1 * (gBlk x s c2)ᴴ) (G.e i) (G.e j) * G.φ j := by
          intro x r s c1 c2; ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
            WeightedSignedC4Gauge.toCanonLocal, Finset.mul_sum, Finset.sum_mul]
          rw [← Equiv.sum_comp G.e]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hφk : G.φ k * star (G.φ k) = 1 := G.hφ k
          simp only [star_mul', star_star]
          linear_combination (star (G.φ i) * x (r, G.e i) (c1, G.e k) *
            star (x (s, G.e j) (c2, G.e k)) * G.φ j) * hφk
        have hHalfC : (gBlk (G.toCanonLocal g) 0 0)ᴴ * gBlk (G.toCanonLocal g) 0 0 =
            ((1 / 2 : ℝ) : ℂ) • 1 := by
          rw [hBlkCanon]; exact hPullConj _ _ hHalf
        let Fgen : ActiveSliceFormGen (tiltedGt G.cs G.sn ct0 st0) (G.toCanonLocal g0) :=
          { V0 := Fg0.V0, hV0_l := Fg0.hV0_l, hV0_r := Fg0.hV0_r,
            W := Fg0.W, hW_l := Fg0.hW_l, hW_r := Fg0.hW_r,
            u0p := Fg0.u0p, u0m := Fg0.u0m, hu0p := Fg0.hu0p, hu0m := Fg0.hu0m,
            hBlk0 := fun a' => by simpa only [invSectorP, hGt0] using Fg0.hBlk0 a',
            hBlk1 := fun a' => by simpa only [invSectorP, hGt0] using Fg0.hBlk1 a' }
        have hGt0_herm : (tiltedGt G.cs G.sn ct0 st0).IsHermitian := by
          rw [← hGt0]; exact Fg0.hGtilde_herm
        have hGt0_sq : tiltedGt G.cs G.sn ct0 st0 * tiltedGt G.cs G.sn ct0 st0 = 1 := by
          rw [← hGt0]; exact Fg0.hGtilde_sq
        have hGt0_02 : tiltedGt G.cs G.sn ct0 st0 0 2 ≠ 0 := by
          simp only [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.add_apply,
            Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, mul_zero, zero_add]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hst0_ne) (Complex.ofReal_ne_zero.mpr G.hcs_ne)
        have hPassPull : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
            IsPassiveColSlice x 0 → IsPassiveColSlice (G.toCanonLocal x) 0 := by
          intro x hx r s i j hij
          rw [hBlkCanon]
          simp [hx r s (G.e i) (G.e j) (G.e.injective.ne hij)]
        by_cases hD1 : ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1
        · rcases hD1 with ⟨z, hz⟩
          have hD1C : (gBlk (G.toCanonLocal g) 0 0)ᴴ * gBlk (G.toCanonLocal g) 1 0 = z • 1 := by
            rw [hBlkCanon]; exact hPullConj _ _ hz
          have hActC := passive_const_norm_c_half_scalar_D1_mul_active_isActive
            (tiltedGt G.cs G.sn ct0 st0) hGt0_herm hGt0_sq 0 2 (by decide) hGt0_02
            (G.toCanonLocal g) hglC hgrC hHalfC z hD1C (G.toCanonLocal g0) Fgen Fg0.hip_lt
            hu0p_m hu0m_m
          exact Or.inl (fun hP => hActC (by rw [← G.toCanonLocal_mul]; exact hPassPull _ hP))
        · by_cases hAdj : ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1
          · rcases hAdj with ⟨z, hz⟩
            have hAdjC : gBlk (G.toCanonLocal g) 0 0 * (gBlk (G.toCanonLocal g) 0 1)ᴴ = z • 1 := by
              rw [hAdjCanon]; exact hPullConj _ _ hz
            have hActC := passive_const_norm_c_half_scalar_adj01_mul_active_isActive
              (tiltedGt G.cs G.sn ct0 st0) hGt0_herm hGt0_sq 0 2 (by decide) hGt0_02
              (G.toCanonLocal g) hglC hgrC hHalfC z hAdjC (G.toCanonLocal g0) Fgen Fg0.hip_lt
              hu0p_m hu0m_m
            exact Or.inr (Or.inr (Or.inl (fun hP => hActC (by
              rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul]; exact hPassPull _ hP))))
          · exact hSixWordA g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd (fun _ => ⟨hD1, hAdj⟩)
      · exact hSixWordA g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd (fun h => absurd h hHalf)
    have hSixB_v6 : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
        ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
          ¬ PreservesZOnA h → ¬ IsProductLocalA h → HasActiveSixWordClosure h h0 := by
      intro h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd
      by_cases hHalf : (gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1
      · obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
          r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
        obtain ⟨ct0, st0, Fh0, _, hst0_ne, hGt0, _, _, _, hu0p_m, hu0m_m, _, _⟩ :=
          ctx_weightedSignedC4_activeB_tilted_monomial ctx H hHerm hDiag hNe G hKern
            (Matrix.diagonal fun a => (w (a, 0) : ℂ)) (Matrix.diagonal fun a => (w (a, 1) : ℂ))
            hIndepB hω_r2B (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hMargB
            h0 hh0 hAct0 (hNoBetaActiveB_G G h0 hh0 hAct0)
        have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
        have hhr : h * hᴴ = 1 := localLiftB_unitary_right h (ctx.hG_unit _ hh).2
        have hToCanonOne : G.toCanonLocal 1 = 1 := by
          ext ⟨a, i⟩ ⟨b, j⟩
          simp only [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq]
          by_cases hab : a = b <;> by_cases hij : i = j
          · subst hab; subst hij
            have hφ : star (G.φ i) * G.φ i = 1 := by rw [mul_comm]; exact G.hφ i
            simpa [mul_one] using hφ
          · simp [hij, G.e.injective.ne hij]
          · simp [hab]
          · simp [hab]
        have hhlC : (G.toCanonLocal h)ᴴ * G.toCanonLocal h = 1 := by
          rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hhl, hToCanonOne]
        have hhrC : G.toCanonLocal h * (G.toCanonLocal h)ᴴ = 1 := by
          rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul, hhr, hToCanonOne]
        have hPullConj : ∀ (X : CMatrix (Qubit × B) (Qubit × B)) (α : ℂ),
            X = α • 1 →
            ((fun i j : Fin 4 => star (G.φ i) * X (G.e i) (G.e j) * G.φ j) : CMatrix (Fin 4) (Fin 4)) =
              α • (1 : CMatrix (Fin 4) (Fin 4)) := by
          intro X α hX; subst hX; ext i j
          by_cases hij : i = j
          · subst hij
            have hφ : star (G.φ i) * G.φ i = 1 := by rw [mul_comm]; exact G.hφ i
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
            linear_combination α * hφ
          · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij,
              Matrix.one_apply_ne (G.e.injective.ne hij), smul_eq_mul, mul_zero, zero_mul]
        have hBlkCanon : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
            (r s c1 c2 : Qubit),
            ((gBlk (G.toCanonLocal x) r c1)ᴴ * gBlk (G.toCanonLocal x) s c2) =
              fun i j : Fin 4 =>
                star (G.φ i) * ((gBlk x r c1)ᴴ * gBlk x s c2) (G.e i) (G.e j) * G.φ j := by
          intro x r s c1 c2; ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
            WeightedSignedC4Gauge.toCanonLocal, Finset.mul_sum, Finset.sum_mul]
          rw [← Equiv.sum_comp G.e]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hφk : G.φ k * star (G.φ k) = 1 := G.hφ k
          simp only [star_mul', star_star]
          linear_combination (star (G.φ i) * star (x (r, G.e k) (c1, G.e i)) *
            x (s, G.e k) (c2, G.e j) * G.φ j) * hφk
        have hAdjCanon : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
            (r s c1 c2 : Qubit),
            (gBlk (G.toCanonLocal x) r c1 * (gBlk (G.toCanonLocal x) s c2)ᴴ) =
              fun i j : Fin 4 =>
                star (G.φ i) * (gBlk x r c1 * (gBlk x s c2)ᴴ) (G.e i) (G.e j) * G.φ j := by
          intro x r s c1 c2; ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk,
            WeightedSignedC4Gauge.toCanonLocal, Finset.mul_sum, Finset.sum_mul]
          rw [← Equiv.sum_comp G.e]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hφk : G.φ k * star (G.φ k) = 1 := G.hφ k
          simp only [star_mul', star_star]
          linear_combination (star (G.φ i) * x (r, G.e i) (c1, G.e k) *
            star (x (s, G.e j) (c2, G.e k)) * G.φ j) * hφk
        have hHalfC : (gBlk (G.toCanonLocal h) 0 0)ᴴ * gBlk (G.toCanonLocal h) 0 0 =
            ((1 / 2 : ℝ) : ℂ) • 1 := by
          rw [hBlkCanon]; exact hPullConj _ _ hHalf
        let Fgen : ActiveSliceFormGen (tiltedGt G.cs G.sn ct0 st0) (G.toCanonLocal h0) :=
          { V0 := Fh0.V0, hV0_l := Fh0.hV0_l, hV0_r := Fh0.hV0_r,
            W := Fh0.W, hW_l := Fh0.hW_l, hW_r := Fh0.hW_r,
            u0p := Fh0.u0p, u0m := Fh0.u0m, hu0p := Fh0.hu0p, hu0m := Fh0.hu0m,
            hBlk0 := fun a' => by simpa only [invSectorP, hGt0] using Fh0.hBlk0 a',
            hBlk1 := fun a' => by simpa only [invSectorP, hGt0] using Fh0.hBlk1 a' }
        have hGt0_herm : (tiltedGt G.cs G.sn ct0 st0).IsHermitian := by
          rw [← hGt0]; exact Fh0.hGtilde_herm
        have hGt0_sq : tiltedGt G.cs G.sn ct0 st0 * tiltedGt G.cs G.sn ct0 st0 = 1 := by
          rw [← hGt0]; exact Fh0.hGtilde_sq
        have hGt0_02 : tiltedGt G.cs G.sn ct0 st0 0 2 ≠ 0 := by
          simp only [tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.add_apply,
            Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, mul_zero, zero_add]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hst0_ne) (Complex.ofReal_ne_zero.mpr G.hcs_ne)
        have hPassPull : ∀ (x : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
            IsPassiveColSlice x 0 → IsPassiveColSlice (G.toCanonLocal x) 0 := by
          intro x hx r s i j hij
          rw [hBlkCanon]
          simp [hx r s (G.e i) (G.e j) (G.e.injective.ne hij)]
        by_cases hD1 : ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1
        · rcases hD1 with ⟨z, hz⟩
          have hD1C : (gBlk (G.toCanonLocal h) 0 0)ᴴ * gBlk (G.toCanonLocal h) 1 0 = z • 1 := by
            rw [hBlkCanon]; exact hPullConj _ _ hz
          have hActC := passive_const_norm_c_half_scalar_D1_mul_active_isActive
            (tiltedGt G.cs G.sn ct0 st0) hGt0_herm hGt0_sq 0 2 (by decide) hGt0_02
            (G.toCanonLocal h) hhlC hhrC hHalfC z hD1C (G.toCanonLocal h0) Fgen Fh0.hip_lt
            hu0p_m hu0m_m
          exact Or.inl (fun hP => hActC (by rw [← G.toCanonLocal_mul]; exact hPassPull _ hP))
        · by_cases hAdj : ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1
          · rcases hAdj with ⟨z, hz⟩
            have hAdjC : gBlk (G.toCanonLocal h) 0 0 * (gBlk (G.toCanonLocal h) 0 1)ᴴ = z • 1 := by
              rw [hAdjCanon]; exact hPullConj _ _ hz
            have hActC := passive_const_norm_c_half_scalar_adj01_mul_active_isActive
              (tiltedGt G.cs G.sn ct0 st0) hGt0_herm hGt0_sq 0 2 (by decide) hGt0_02
              (G.toCanonLocal h) hhlC hhrC hHalfC z hAdjC (G.toCanonLocal h0) Fgen Fh0.hip_lt
              hu0p_m hu0m_m
            exact Or.inr (Or.inr (Or.inl (fun hP => hActC (by
              rw [← G.toCanonLocal_conjTranspose, ← G.toCanonLocal_mul]; exact hPassPull _ hP))))
          · exact hSixWordB h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd (fun _ => ⟨hD1, hAdj⟩)
      · exact hSixWordB h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd (fun h => absurd h hHalf)
    -- Bipartite branch: handle directly via `weightedSignedC4` theorems + Section 2's both-row-diag kill.
    by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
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
          rcases alpha_coords_opposite_zero_f Fx.u0p Fx.u0m Fx.hu0p Fx.hu0m Fx.hip_lt hAp hAm with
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
                ext a' b'; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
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
              smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, zero_sub] at hPull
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
                ext a' b'; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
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
              smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add] at hPull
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
                · exact hSixA_v6 g0 hg0_mem hg0_act g hg hPass hPassH hPres hProd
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
                · exact hSixB_v6 h0 hh0_mem hh0_act h hh hPass hPassH hPres hProd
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
  · -- Triangle branch: invoke `ctx_nonbipartite_shifted_involution_literal_sep_v7`!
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
    exact ctx_nonbipartite_shifted_involution_literal_sep_v7 ctx H hHerm hDiag hConn a b c
      hab hbc hca (fun _ => 0) 1 one_ne_zero (by rwa [hG0_eq]) (by rwa [hG0_eq]) hTrPp hTrPm
      hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      hOneSitePassA hOneSitePassB
      (fun g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd _ hNotScal =>
        hSixWordA g0 hg0 hAct0 g hg hPass hPassH hNotPres hNotProd hNotScal)
      (fun h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd _ hNotScal =>
        hSixWordB h0 hh0 hAct0 h hh hPass hPassH hNotPres hNotProd hNotScal)
      (fun hEA hEB =>
        (hExistsSymW_tri hEA hEB).elim
          (fun ⟨g, hg, hAct, hSym⟩ => Or.inl ⟨g, hg, hAct,
            hSym.elim
              (fun ⟨F, σ, hσ, hW⟩ => Or.inl ⟨unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩)
              (fun hRest => hRest.elim (fun hND => Or.inr (Or.inl hND))
                (fun ⟨hR0, hR1, hAG⟩ => Or.inr (Or.inr ⟨hR0, hR1,
                  fun F hIP hB hA => hAG (liftForm F) hIP hB hA⟩)))⟩)
          (fun ⟨h, hh, hAct, hSym⟩ => Or.inr ⟨h, hh, hAct,
            hSym.elim
              (fun ⟨F, σ, hσ, hW⟩ => Or.inl ⟨unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩)
              (fun hRest => hRest.elim (fun hND => Or.inr (Or.inl hND))
                (fun ⟨hR0, hR1, hAG⟩ => Or.inr (Or.inr ⟨hR0, hR1,
                  fun F hIP hB hA => hAG (liftForm F) hIP hB hA⟩)))⟩))
      (fun g hg hAct Fg hIP hBeta hc hq hAnti hNotDiag _ =>
        hNoAntipodA_tri g hg hAct (liftForm Fg) hIP hBeta hc hq hAnti hNotDiag)
      (fun h hh hAct Fh hIP hBeta hc hp hAnti hNotDiag _ =>
        hNoAntipodB_tri h hh hAct (liftForm Fh) hIP hBeta hc hp hAnti hNotDiag)

/-- Direct PPT corollary of `ctx_connected_4vertex_involution_r2_typeI_sep_v7`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_v7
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
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrSameTypeAdj H p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj H (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        False)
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
  isPSDProductSum_ppt (ctx_connected_4vertex_involution_r2_typeI_sep_v7 ctx H hCard hHerm hDiag
    hSq hConn hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G)

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_v7`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_v7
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
        ¬ PreservesZOnA g → ¬ IsProductLocalA g →
        ((gBlk g 0 0)ᴴ * gBlk g 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk g 0 0)ᴴ * gBlk g 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk g 0 0 * (gBlk g 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → IsPassiveColSlice hᴴ 0 →
        ¬ PreservesZOnA h → ¬ IsProductLocalA h →
        ((gBlk h 0 0)ᴴ * gBlk h 0 0 = ((1 / 2 : ℝ) : ℂ) • 1 →
          (¬ ∃ z : ℂ, (gBlk h 0 0)ᴴ * gBlk h 1 0 = z • 1) ∧
          (¬ ∃ z : ℂ, gBlk h 0 0 * (gBlk h 0 1)ᴴ = z • 1)) →
        HasActiveSixWordClosure h h0)
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧ HasSymWOrSameTypeAdj H p0 p1 g) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        HasSymWOrSameTypeAdj H (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) h))
    (hNoAntipodA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (1, 0)) = (w (0, 1) + w (1, 1)) →
        Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk g 1 0 * (gBlk g 1 1)ᴴ) i j = 0)) →
        False)
    (hNoAntipodB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ Fh : ActiveSliceFormGen H h,
        ‖vecIP Fh.u0p Fh.u0m‖ < 1 → ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2 →
        ‖Fh.u0p 0‖ ^ 2 = 1 / 2 → (w (0, 0) + w (0, 1)) = (w (1, 0) + w (1, 1)) →
        Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0 →
        ¬ ((∀ i j, i ≠ j → (gBlk h 0 0 * (gBlk h 0 1)ᴴ) i j = 0) ∧
           (∀ i j, i ≠ j → (gBlk h 1 0 * (gBlk h 1 1)ᴴ) i j = 0)) →
        False)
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
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_v7 ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA
    hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Final
