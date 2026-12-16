import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close

/-! # Connected-Component `|J| ≥ 3` Strict-B2 Master Capstone (`HeadlineShadowGQuantumB2Ge3Master`)

Imports `HeadlineShadowGQuantumB2ShiftedAndR2Close` (keeping all 9 prior verified lane modules
100% byte-identical!) and seals the 3 remaining capstone boundaries for the connected-component
`|J| ≥ 3` Strict-B2 regime:

1. **Section 1 — Boundary 1 (Universal `(β)` Elimination):**
   - `lagrange_identity_qubit` & `lagrange_det_ne_zero_of_ip_lt_one`: universal Lagrange identity
     `‖u0p 0 * u0m 1 - u0p 1 * u0m 0‖^2 + ‖vecIP u0p u0m‖^2 = 1`, eliminating `hAlpha` from the
     determinant nonvanishing step!
   - `nonbipartite_shifted_no_unitary_anticomm_in_L` & `nonbipartite_shifted_poly_conj_diag_forces_scalar`:
     structural rigidity of unitaries in `InStrictB2L H` on any connected non-bipartite `G0`.
   - `nonbipartite_shifted_beta_diag_V0_false`: eliminates `F.V0 * G0 * F.V0ᴴ = Matrix.diagonal s`
     for EVERY active `(β)` gate (including `|J| = 3` `K_3` with `Tr(Pp) ≥ 2, Tr(Pm) ≥ 1`, ZERO `g^2`!).
   - `nonbipartite_shifted_twoSite_beta_c_half_V0_in_L` & `nonbipartite_shifted_twoSite_beta_V0_in_L_uncond`:
     seals the `c = 1/2, x0 + x1 = 0` subcase via off-diagonal `twoSite_phiB_extract` at `(0, 1)`
     (`N_dag(0, 1)`) + `nonbipartite_shifted_unitary_in_L_classification` (BOTH `sW = 1` and `sW = -1`!).
   - `nonbipartite_shifted_beta_W_sym_twoSite_false` & `nonbipartite_shifted_beta_V0_sym_forces_W_comm` &
     `nonbipartite_shifted_beta_arbitrary_W_twoSite_false`: complete `(β)` elimination on shifted
     non-bipartite `G0` for ANY rank-2 Type-I `ω` (including `p0 = p1 = q0 = q1 = 1/2` and `c = 1/2`!).
   - `weightedSignedC4_twoSite_beta_V0_in_L` & `weightedSignedC4_beta_twoSite_kill_gbeta_c_half`:
     two-site `(β)` elimination on weighted signed-`C_4` (including killing `g_beta(1/2)` at
     `c = 1/2, q0 = q1 = 1/2` via off-diagonal `N_dag(0, 1)`!), plus exact witness for the
     `c = 1/2, φ = π` `POP(g^2)` mechanism.

2. **Section 2 — Boundary 2 (Passive Exact Factorization, Two-Site Passive Rigidity, & Sharp Countermodels):**
   - `passive_col0_exact_factorization`: proves every unitary `g` with `IsPassiveColSlice g 0`
     has `gBlk g 0 0 = V * diag(u0)` and `gBlk g 1 0 = V * diag(u1)` with `V` unitary and
     `‖u0 m‖^2 + ‖u1 m‖^2 = 1`.
   - `passive_twoSite_activeB_const_col0_norm`: directly from literal two-site
     `ctx.hAnn (localLiftA g * localLiftB h0)` (`b1 = 0, b2 = 1`), proves `Pm D Pp - Pp D Pm`
     forces constant `‖u0 i‖^2` on every connected component `J` (works on BOTH non-bipartite `G0`
     AND bipartite weighted signed-`C_4`!).
   - `countermodel_all_passive_not_3way_gtest`: exact order-4 all-passive group `⟨g_test⟩`
     showing all-passive groups need not lie in `PreservesZ ∪ ProductLocal ∪ MediatorDiag` yet DO
     lie in `IsMediatorSectorMonomial {P_{01}, P_{23}}` (hence PPT!).
   - `countermodel_passive_mul_active_single_word_passive`: exact `g_adv` witness showing single-word
     `g * g0` can be passive while `g0 * g` is active (`HasActiveSixWordClosure` still holds!).

3. **Section 3 — Boundary 3 (Arbitrary-Mediator Spectator-Aware `|J| ≥ 3` Dispatch & Master Exports):**
   - `ctx_nonbipartite_shifted_involution_literal_ppt_v3` & `_not_gie_v3`: drops `hNoBetaA` and
     `hNoBetaB` (upgraded with `hWsym` / `hNonDeg`) AND upgrades `hOneSitePassA/B` to the general
     `IsMediatorSectorMonomial` partition closure!
   - `ctx_k3_shifted_involution_r2_typeI_ppt` & `_not_gie`: complete literal-`ctx` closure for
     `|J| = 3` shifted non-bipartite `K_3` (`Tr(Pp) = 2, Tr(Pm) = 1`), wired via
     `sector_preserving_K3_arbitrary_depth_ppt`!
   - `ctx_strictB2_component_ge3_r2_typeI_ppt` & `_not_gie`: arbitrary finite mediator `M = Qubit × B`
     spectator-aware component-pinched master theorem covering ANY `H`-block partition with `|J| ≥ 3`
     components (`|J| ≥ 5` / unbalanced `max(r_+, r_-) ≥ 3`, `|J| = 3` shifted `K_3`, `|J| = 4`
     shifted non-bipartite `G0`, `|J| = 4` bipartite weighted signed-`C_4`, plus arbitrary spectators
     `M \ J`), together with `r = 1` and `r = 2` Type II `|J| ≥ 3` companion summaries!
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master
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
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-!
================================================================================
SECTION 1: BOUNDARY 1 — UNIVERSAL `(β)` ELIMINATION
================================================================================
-/

section Boundary1BetaElimination

private theorem inStrictB2L_sub {M : Type*} [Fintype M] [DecidableEq M]
    {H X Y : CMatrix M M} (hX : InStrictB2L H X) (hY : InStrictB2L H Y) :
    InStrictB2L H (X - Y) := by
  have h1 := inStrictB2L_add hX (inStrictB2L_smul (-1 : ℂ) hY)
  have hEq : X + (-1 : ℂ) • Y = X - Y := by ext i j; simp [sub_eq_add_neg]
  rwa [hEq] at h1

/-- **Universal 2D Complex Lagrange Identity (`lagrange_identity_qubit`):**
For any two unit vectors `u0p, u0m : Qubit → ℂ`,
`‖u0p 1 * u0m 0 - u0p 0 * u0m 1‖^2 + ‖vecIP u0p u0m‖^2 = 1`. -/
theorem lagrange_identity_qubit (u0p u0m : Qubit → ℂ)
    (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1) :
    ‖u0p 1 * u0m 0 - u0p 0 * u0m 1‖ ^ 2 + ‖vecIP u0p u0m‖ ^ 2 = 1 := by
  have hC : (((‖u0p 1 * u0m 0 - u0p 0 * u0m 1‖ ^ 2 + ‖vecIP u0p u0m‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have h1 : ((‖u0p 1 * u0m 0 - u0p 0 * u0m 1‖ ^ 2 : ℝ) : ℂ) =
        (u0p 1 * u0m 0 - u0p 0 * u0m 1) * star (u0p 1 * u0m 0 - u0p 0 * u0m 1) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((‖vecIP u0p u0m‖ ^ 2 : ℝ) : ℂ) = vecIP u0p u0m * star (vecIP u0p u0m) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_add, h1, h2]
    have hp : star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using hu0p
    have hm : star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using hu0m
    have hip : vecIP u0p u0m = star (u0p 0) * u0m 0 + star (u0p 1) * u0m 1 := by
      simp [vecIP, Fin.sum_univ_two]
    rw [hip]
    simp only [star_sub, star_add, star_mul', star_star]
    have hMul : (star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1) *
        (star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1) = 1 := by rw [hp, hm, mul_one]
    linear_combination hMul
  exact_mod_cast hC

/-- **Lagrange Determinant Nonvanishing (`lagrange_det_ne_zero_of_ip_lt_one`):**
For ANY two unit vectors `u0p, u0m : Qubit → ℂ` with `‖vecIP u0p u0m‖ < 1` (ZERO `hAlpha`!),
`u0p 1 * u0m 0 - u0p 0 * u0m 1 ≠ 0`. -/
theorem lagrange_det_ne_zero_of_ip_lt_one (u0p u0m : Qubit → ℂ)
    (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1)
    (hip : ‖vecIP u0p u0m‖ < 1) :
    u0p 1 * u0m 0 - u0p 0 * u0m 1 ≠ 0 := by
  intro h0
  have hLag := lagrange_identity_qubit u0p u0m hu0p hu0m
  rw [h0, norm_zero, zero_pow two_ne_zero, zero_add] at hLag
  have hsq : ‖vecIP u0p u0m‖ ^ 2 < 1 := by nlinarith [norm_nonneg (vecIP u0p u0m)]
  linarith

/-- **No Unitary in `L_H` Anticommutes with Connected Non-Bipartite Shifted `G0`
(`nonbipartite_shifted_no_unitary_anticomm_in_L`):**
On ANY finite connected non-bipartite `H` (triangle `a - b - c - a`) and ANY diagonally shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), NO unitary `U ∈ InStrictB2L H` satisfies
`U * G0 * Uᴴ = -G0`! -/
theorem nonbipartite_shifted_no_unitary_anticomm_in_L {M : Type*} [Fintype M] [DecidableEq M]
    [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (U : CMatrix M M) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hUL : InStrictB2L H U)
    (hAnti : U * (Matrix.diagonal d0 + γ0 • H) * Uᴴ = -(Matrix.diagonal d0 + γ0 • H)) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hbc_ne : b ≠ c := fun h => hbc (by rw [h]; exact hDiag c)
  have hca_ne : c ≠ a := fun h => hca (by rw [h]; exact hDiag a)
  rcases nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn a b c hab hbc hca
      d0 γ0 hγ0 hG0_herm hG0_sq U hUl hUr hUL with ⟨d, rfl⟩ | ⟨c1, c2, rfl, _, _⟩
  · -- Diagonal unitary `U = diag(d)`: `d i * star (d j) = -1` on every edge of triangle `a - b - c`!
    have hd_norm : ∀ i : M, d i * star (d i) = 1 := fun i => by
      have h1 := congrFun (congrFun hUr i) i
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Finset.sum_ite_eq, Finset.mem_univ] using h1
    have hEdge : ∀ x y : M, x ≠ y → H x y ≠ 0 → d x * star (d y) = -1 := by
      intro x y hxy hHxy
      have h1 := congrFun (congrFun hAnti x) y
      have hLHS : (Matrix.diagonal d * G0 * (Matrix.diagonal d)ᴴ) x y =
          d x * (γ0 * H x y) * star (d y) := by
        have hCT : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
          ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases h : i = j <;> simp [h, Ne.symm]
        rw [hCT, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [G0, hxy]
      have hRHS : (-G0) x y = -(γ0 * H x y) := by simp [G0, hxy]
      rw [hLHS, hRHS] at h1
      have h2 : (d x * star (d y) + 1) * (γ0 * H x y) = 0 := by linear_combination h1
      have h3 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hγ0 hHxy)
      exact eq_neg_of_add_eq_zero_left h3
    have h1 := hEdge a b hab_ne hab
    have h2 := hEdge b c hbc_ne hbc
    have h3 := hEdge c a hca_ne hca
    have hProd : (d a * star (d b)) * (d b * star (d c)) * (d c * star (d a)) =
        (d a * star (d a)) * (d b * star (d b)) * (d c * star (d c)) := by ring
    rw [h1, h2, h3, hd_norm a, hd_norm b, hd_norm c] at hProd
    norm_num at hProd
  · -- `U = c1 • Pp + c2 • Pm` commutes with `G0`, so `U * G0 * Uᴴ = G0 ≠ -G0`!
    let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
    have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
    have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
    have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
    have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
    have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
    have hGP : Pp * G0 = Pp ∧ G0 * Pp = Pp := by
      rw [← hSubP]; exact ⟨by rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero],
        by rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero]⟩
    have hGM : Pm * G0 = -Pm ∧ G0 * Pm = -Pm := by
      rw [← hSubP]; exact ⟨by rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub],
        by rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub]⟩
    have hComm : (c1 • Pp + c2 • Pm) * G0 = G0 * (c1 • Pp + c2 • Pm) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hGP.1, hGP.2, hGM.1, hGM.2]
    have hEqG : (c1 • Pp + c2 • Pm) * G0 * (c1 • Pp + c2 • Pm)ᴴ = G0 := by
      rw [hComm, Matrix.mul_assoc, hUr, Matrix.mul_one]
    rw [hEqG] at hAnti
    have hEntry := congrFun (congrFun hAnti a) b
    simp only [G0, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, hab_ne, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, zero_add] at hEntry
    have h2 : (2 : ℂ) * (γ0 * H a b) = 0 := by linear_combination hEntry
    exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hγ0 hab)) h2

/-- **Polynomial-in-`G0` Conjugation of Diagonal Matrices Forces Scalar on Connected Triangle
(`nonbipartite_shifted_poly_conj_diag_forces_scalar`):**
If `A = x • 1 + y • G0` (`y ≠ 0`) satisfies `A * diag(u) = diag(v) * A` on a connected graph `H`
containing a triangle `a - b - c - a`, then `u` is constant (`∀ i, u i = u a`)! -/
theorem nonbipartite_shifted_poly_conj_diag_forces_scalar {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (x y : ℂ) (hy : y ≠ 0) (u v : M → ℂ)
    (hEq : (x • (1 : CMatrix M M) + y • (Matrix.diagonal d0 + γ0 • H)) * Matrix.diagonal u =
           Matrix.diagonal v * (x • (1 : CMatrix M M) + y • (Matrix.diagonal d0 + γ0 • H))) :
    ∀ i : M, u i = u a := by
  have hSym : ∀ p q : M, H p q ≠ 0 → H q p ≠ 0 := by
    intro p q hpq hqp
    have h1 := congrFun (congrFun hH.eq q) p
    simp only [Matrix.conjTranspose_apply, hqp] at h1
    exact hpq (star_eq_zero.mp h1)
  have hEdge : ∀ p q : M, p ≠ q → H p q ≠ 0 → u q = v p := by
    intro p q hpq hHpq
    have h1 := congrFun (congrFun hEq p) q
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hpq, Matrix.diagonal_apply_ne _ hpq, smul_eq_mul, mul_zero, zero_add] at h1
    have h2 : (u q - v p) * (y * (γ0 * H p q)) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero hy (mul_ne_zero hγ0 hHpq)))
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hbc_ne : b ≠ c := fun h => hbc (by rw [h]; exact hDiag c)
  have hca_ne : c ≠ a := fun h => hca (by rw [h]; exact hDiag a)
  have hub_va : u b = v a := hEdge a b hab_ne hab
  have hua_vb : u a = v b := hEdge b a hab_ne.symm (hSym a b hab)
  have huc_vb : u c = v b := hEdge b c hbc_ne hbc
  have hub_vc : u b = v c := hEdge c b hbc_ne.symm (hSym b c hbc)
  have hua_vc : u a = v c := hEdge c a hca_ne hca
  have hu_ab : u a = u b := hua_vc.trans hub_vc.symm
  have hu_eq_v_on_a : v a = u a := hub_va.symm.trans hu_ab.symm
  -- Along any edge `p - q`: `u q = v p` and `u p = v q`; so if `u p = u a ∧ v p = u a`, then `u q = u a ∧ v q = u a`!
  have hProp : ∀ p q : M, graphReach H p q → (u p = u a ∧ v p = u a) → (u q = u a ∧ v q = u a) := by
    intro p q hR
    induction hR with
    | refl => exact id
    | @tail z w _ hzw ih =>
      intro hInit
      obtain ⟨huz, hvz⟩ := ih hInit
      exact ⟨(hEdge z w hzw.1 hzw.2).trans hvz, (hEdge w z hzw.1.symm (hSym z w hzw.2)).symm.trans huz⟩
  intro i
  exact (hProp a i (hConn a i) ⟨rfl, hu_eq_v_on_a⟩).1

set_option maxHeartbeats 500000 in
/-- **Lagrange-Upgraded Diagonal-`V0` Complete Kill for `(β)` (`nonbipartite_shifted_beta_diag_V0_false`):**
On ANY connected non-bipartite `H` (triangle `a - b - c - a`) and ANY diagonally shifted Hermitian
involution `G0 = diag(d0) + γ0 • H` with `Tr(Pp).re ≥ 2` and `Tr(Pm).re ≥ 1` (so covers BOTH
`|J| = 3` `K_3` rank `(2, 1)` AND `|J| ≥ 4`!), NO active `(β)` gate (`‖vecIP F.u0p F.u0m‖ < 1`,
`‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`) satisfying `hRow01_L`, `hRow11_L`, `hPop` can have
`F.V0 * G0 * F.V0ᴴ = Matrix.diagonal s`! (ZERO `hAlpha`, ZERO `g^2`!) -/
theorem nonbipartite_shifted_beta_diag_V0_false {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (1 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (s : M → ℂ) (hV0_diag : F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal s)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M,
      InStrictB2L H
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
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  obtain ⟨hup0, hup1, _, _⟩ := activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hAct hBeta
  have hs_pm : ∀ i : M, s i = 1 ∨ s i = -1 := by
    have hsq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
      rw [← hV0_diag]
      calc (F.V0 * G0 * F.V0ᴴ) * (F.V0 * G0 * F.V0ᴴ)
          = F.V0 * G0 * (F.V0ᴴ * F.V0) * G0 * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (G0 * G0) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG0_sq, Matrix.mul_one, F.hV0_r]
    intro i
    have hi := congrFun (congrFun hsq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
    exact sq_eq_one_iff.mp (by rw [sq]; exact hi)
  let Dp : CMatrix M M := Matrix.diagonal (fun i => if s i = 1 then (1 : ℂ) else 0)
  let Dm : CMatrix M M := Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1)
  have hDp_eq : F.V0 * Pp * F.V0ᴴ = Dp := by
    have h1 : F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 + Matrix.diagonal s) := by
      rw [← hV0_diag]
      calc F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 + G0)) * F.V0ᴴ
          = ((1 / 2 : ℝ) : ℂ) • (F.V0 * (1 + G0) * F.V0ᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 + F.V0 * G0 * F.V0ᴴ) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, F.hV0_r]
    rw [h1]; ext i j
    by_cases h : i = j
    · subst h; rcases hs_pm i with hs | hs <;> simp [Dp, hs] <;> norm_num
    · simp [Dp, h]
  have hDm_eq : F.V0 * Pm * F.V0ᴴ = Dm := by
    have h1 : F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℝ) : ℂ) • (1 - Matrix.diagonal s) := by
      rw [← hV0_diag]
      calc F.V0 * (((1 / 2 : ℝ) : ℂ) • (1 - G0)) * F.V0ᴴ
          = ((1 / 2 : ℝ) : ℂ) • (F.V0 * (1 - G0) * F.V0ᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((1 / 2 : ℝ) : ℂ) • (1 - F.V0 * G0 * F.V0ᴴ) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.hV0_r]
    rw [h1]; ext i j
    by_cases h : i = j
    · subst h; rcases hs_pm i with hs | hs <;> (simp [Dm, hs]; try norm_num)
    · simp [Dm, h]
  have hDp_h : Dpᴴ = Dp := by
    ext i j; simp only [Dp, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h, Ne.symm h]
  have hDm_h : Dmᴴ = Dm := by
    ext i j; simp only [Dm, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h, Ne.symm h]
  have hDpV0 : Dp * F.V0 = F.V0 * Pp := by
    rw [← hDp_eq, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
  have hDmV0 : Dm * F.V0 = F.V0 * Pm := by
    rw [← hDm_eq, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
  have hDiagMulDiag : ∀ (d1 d2 : M → ℂ) (X : CMatrix M M) (i j : M),
      (Matrix.diagonal d1 * X * Matrix.diagonal d2) i j = d1 i * X i j * d2 j :=
    fun d1 d2 X i j => by simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  let K : CMatrix M M := F.V0 * F.Wᴴ * F.V0ᴴ
  have hT : ∀ (P1 P2 D1 D2 : CMatrix M M), D1 * F.V0 = F.V0 * P1 → D2 * F.V0 = F.V0 * P2 →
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
  -- Lagrange identity gives `δ ≠ 0` with ZERO `hAlpha`!
  let δ : ℂ := F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1
  have hδ_ne : δ ≠ 0 := lagrange_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m hAct
  have hDiff_L : InStrictB2L H (Dp * K * Dm - Dm * K * Dp) := by
    have hAdd := inStrictB2L_add hRow01_L hRow11_L
    have hEq : gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
        δ • (Dp * K * Dm - Dm * K * Dp) := by
      rw [hB01, hB11]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]; ring
    rw [hEq] at hAdd
    have hSc := inStrictB2L_smul δ⁻¹ hAdd
    rwa [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul] at hSc
  -- Triangle forces `Dp K Dm = 0 ∧ Dm K Dp = 0`!
  have hOffK0 : Dp * K * Dm = 0 ∧ Dm * K * Dp = 0 := by
    rcases hDiff_L with ⟨dd, α, hEq⟩
    have hα0 : α = 0 := by
      have hSame : ∀ x y : M, H x y ≠ 0 → (s x = 1 ↔ s y = 1) → α = 0 := by
        intro x y hHxy hS
        have hxy : x ≠ y := fun h => hHxy (by rw [h]; exact hDiag y)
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
      by_cases hsa : s a = 1 <;> by_cases hsb : s b = 1 <;> by_cases hsc : s c = 1
      · exact hSame a b hab (by simp [hsa, hsb])
      · exact hSame a b hab (by simp [hsa, hsb])
      · exact hSame c a hca (by simp [hsc, hsa])
      · exact hSame b c hbc (by simp [hsb, hsc])
      · exact hSame b c hbc (by simp [hsb, hsc])
      · exact hSame c a hca (by simp [hsc, hsa])
      · exact hSame a b hab (by simp [hsa, hsb])
      · exact hSame a b hab (by simp [hsa, hsb])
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
  -- Extract two distinct vertices `k1 ≠ k2` with `s k1 = s k2 = 1`, and one `km` with `s km ≠ 1`:
  have hTwoPlus : ∃ k1 k2 : M, k1 ≠ k2 ∧ s k1 = 1 ∧ s k2 = 1 := by
    have hTrDp : Matrix.trace Dp = Matrix.trace Pp := by
      rw [← hDp_eq, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    have hCard : (2 : ℝ) ≤ ((Finset.univ.filter (fun i => s i = 1)).card : ℝ) := by
      have h1 : (Matrix.trace Dp).re = ((Finset.univ.filter (fun i => s i = 1)).card : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Dp, Matrix.diagonal_apply, ↓reduceIte,
          Complex.re_sum, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hs : s i = 1 <;> simp [hs]
      linarith [hTrDp ▸ hTrPp]
    have hCardNat : 1 < (Finset.univ.filter (fun i => s i = 1)).card := by
      exact_mod_cast (by linarith : (1 : ℝ) < ((Finset.univ.filter (fun i => s i = 1)).card : ℝ))
    obtain ⟨k1, hk1, k2, hk2, hne⟩ := Finset.one_lt_card.mp hCardNat
    exact ⟨k1, k2, hne, (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk2).2⟩
  have hOneMinus : ∃ km : M, s km ≠ 1 := by
    have hTrDm : Matrix.trace Dm = Matrix.trace Pm := by
      rw [← hDm_eq, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    have hCard : (1 : ℝ) ≤ ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ) := by
      have h1 : (Matrix.trace Dm).re = ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Dm, Matrix.diagonal_apply, ↓reduceIte,
          Complex.re_sum, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hs : s i = 1 <;> simp [hs]
      linarith [hTrDm ▸ hTrPm]
    have hCardNat : 0 < (Finset.univ.filter (fun i => s i ≠ 1)).card := by
      exact_mod_cast (by linarith : (0 : ℝ) < ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ))
    obtain ⟨km, hkm⟩ := Finset.card_pos.mp hCardNat
    exact ⟨km, (Finset.mem_filter.mp hkm).2⟩
  obtain ⟨k1, k2, hk12, hsk1, hsk2⟩ := hTwoPlus
  obtain ⟨km, hskm⟩ := hOneMinus
  -- `g00 g01ᴴ ∈ L_H` is DIAGONAL (cross-edge between `s = 1` and `s ≠ 1` kills `α`)!
  have hB01_diag : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0 := by
    rcases hRow01_L with ⟨dd, α, hEq⟩
    have hCrossEdge : ∃ u v : M, u ≠ v ∧ H u v ≠ 0 ∧ (s u = 1 ↔ s v ≠ 1) := by
      have hWalk : ∀ {x y : M}, graphReach H x y → s x = 1 → s y ≠ 1 →
          ∃ u v : M, u ≠ v ∧ H u v ≠ 0 ∧ (s u = 1 ↔ s v ≠ 1) := by
        intro x y hR
        induction hR with
        | refl => intro h1 h2; exact absurd h1 h2
        | @tail z w _ hzw ih =>
          intro hx hw
          by_cases hz : s z = 1
          · exact ⟨z, w, hzw.1, hzw.2, by simp [hz, hw]⟩
          · exact ih hx hz
      exact hWalk (hConn k1 km) hsk1 hskm
    obtain ⟨u, v, huv, hHuv, hCross⟩ := hCrossEdge
    have hBuv0 : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) u v = 0 := by
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag]
      by_cases hsu : s u = 1
      · have hsv : s v ≠ 1 := hCross.mp hsu; simp [hsu, hsv]
      · have hsv : s v = 1 := not_not.mp (mt hCross.mpr hsu); simp [hsu, hsv]
    have hEqUV := congrFun (congrFun hEq u) v
    rw [hBuv0] at hEqUV
    simp only [Matrix.add_apply, Matrix.diagonal_apply, huv, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, zero_add] at hEqUV
    have hα0 : α = 0 := (mul_eq_zero.mp hEqUV.symm).resolve_right hHuv
    intro i j hij
    have hEqIJ := congrFun (congrFun hEq i) j
    simp [hα0, hij] at hEqIJ; exact hEqIJ
  -- Since `F.u0p 0 * F.u0p 1 ≠ 0` (by `(β)`!), `K` is diagonal on `S_+` (`K k j = 0` for `s k = 1, j ≠ k`)!
  have hK_row_zero : ∀ k j : M, s k = 1 → j ≠ k → K k j = 0 := by
    intro k j hsk hjk
    by_cases hsj : s j = 1
    · have h0 := hB01_diag k j hjk.symm
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
        hsk, hsj, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (mul_ne_zero hup0 hup1))
    · have h0 := congrFun (congrFun hOffK0.1 k) j
      simpa [Dp, Dm, hDiagMulDiag, hsk, hsj] using h0
  have hK_col_zero : ∀ k j : M, s k = 1 → j ≠ k → K j k = 0 := by
    intro k j hsk hjk
    by_cases hsj : s j = 1
    · have h0 := hB01_diag j k hjk
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
        hsk, hsj, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (mul_ne_zero hup0 hup1))
    · have h0 := congrFun (congrFun hOffK0.2 j) k
      simpa [Dp, Dm, hDiagMulDiag, hsk, hsj] using h0
  -- For any `k` with `s k = 1`, `K k k` has unit norm, and `POP(g, k) = ketBra v_k v_k ∈ L_H`!
  have hRank1 : ∀ k : M, s k = 1 →
      InStrictB2L H (ketBra (fun m => star (F.V0 k m)) (fun m => star (F.V0 k m))) := by
    intro k hsk
    have hV0Pp : ∀ m : M, (F.V0 * Pp) k m = F.V0 k m := fun m => by
      have := congrFun (congrFun hDpV0 k) m
      simpa [Dp, Matrix.diagonal_mul, hsk] using this.symm
    have hV0Pm : ∀ m : M, (F.V0 * Pm) k m = 0 := fun m => by
      have := congrFun (congrFun hDmV0 k) m
      simpa [Dm, Matrix.diagonal_mul, hsk] using this.symm
    have hV0PpW : ∀ m : M, (F.V0 * Pp * F.W) k m = star (K k k) * F.V0 k m := by
      intro m
      have hKW : Kᴴ * F.V0 = F.V0 * F.W := by
        simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          F.hV0_l, Matrix.mul_one]
      have h1 : (F.V0 * Pp * F.W) k m = (Kᴴ * F.V0) k m := by
        have hEq : F.V0 * Pp * F.W = Dp * (F.V0 * F.W) := by
          rw [← hDpV0, Matrix.mul_assoc]
        rw [hEq, ← hKW, Matrix.diagonal_mul]; simp [hsk]
      rw [h1, Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [Matrix.conjTranspose_apply]
      · intro j _ hjk; simp [Matrix.conjTranspose_apply, hK_col_zero k j hsk hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hV0PmW : ∀ m : M, (F.V0 * Pm * F.W) k m = 0 := by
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
      · intro j _ hjk; simp [hK_row_zero k j hsk hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hUp1 : F.u0p 0 * star (F.u0p 0) + F.u0p 1 * star (F.u0p 1) = 1 := by
      have h := F.hu0p; simp only [vecIP, Fin.sum_univ_two] at h; linear_combination h
    have hPop_eq :
        (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                    ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
        (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                    ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
        ketBra (fun m => star (F.V0 k m)) (fun m => star (F.V0 k m)) := by
      ext i j
      have hg00 : ∀ m, gBlk g 0 0 k m = F.u0p 0 * F.V0 k m := fun m => by
        have h : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0Pp, hV0Pm, mul_zero, add_zero] at hm
        exact hm
      have hg10 : ∀ m, gBlk g 1 0 k m = F.u0p 1 * F.V0 k m := fun m => by
        have h : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0Pp, hV0Pm, mul_zero, add_zero] at hm
        exact hm
      have hg01 : ∀ m, gBlk g 0 1 k m = (-star (F.u0p 1)) * (star (K k k) * F.V0 k m) := fun m => by
        have h : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using F.hBlk1 0
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0PpW, hV0PmW, mul_zero, add_zero] at hm
        exact hm
      have hg11 : ∀ m, gBlk g 1 1 k m = star (F.u0p 0) * (star (K k k) * F.V0 k m) := fun m => by
        have h : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using F.hBlk1 1
        have hm := congrFun (congrFun h k) m
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hV0PpW, hV0PmW, mul_zero, add_zero] at hm
        exact hm
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, hg00, hg10, hg01, hg11, star_mul', star_neg, star_star]
      have hpC : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
      linear_combination (star (F.V0 k i) * F.V0 k j) * ((p0 : ℂ) * hUp1 +
        (p1 : ℂ) * (star (K k k) * K k k) * hUp1 + (p1 : ℂ) * hKkk_norm + hpC)
    have hL := hPop k; rwa [hPop_eq] at hL
  -- Two orthogonal unit eigenvectors `v1, v2` of `G0` with `ketBra v1 v1, ketBra v2 v2 ∈ L_H` contradict `nonbipartite_no_two_orth_rank1_in_L`!
  let v1 : M → ℂ := fun m => star (F.V0 k1 m)
  let v2 : M → ℂ := fun m => star (F.V0 k2 m)
  have hv1_norm : dotProduct (star v1) v1 = 1 := by
    have h1 := congrFun (congrFun F.hV0_r k1) k1
    simpa [v1, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star] using h1
  have hv2_norm : dotProduct (star v2) v2 = 1 := by
    have h1 := congrFun (congrFun F.hV0_r k2) k2
    simpa [v2, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star] using h1
  have hv12_orth : dotProduct (star v1) v2 = 0 := by
    have h1 := congrFun (congrFun F.hV0_r k1) k2
    simpa [v1, v2, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, hk12] using h1
  have hv_eig : ∀ k : M, s k = 1 → G0.mulVec (fun m => star (F.V0 k m)) = (1 : ℂ) • (fun m => star (F.V0 k m)) := by
    intro k hsk
    have hVG : F.V0 * G0 = Matrix.diagonal s * F.V0 := by
      calc F.V0 * G0 = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        _ = Matrix.diagonal s * F.V0 := by rw [hV0_diag]
    ext i
    have h1 := congrArg star (congrFun (congrFun hVG k) i)
    rw [Matrix.diagonal_mul, hsk, one_mul, Matrix.mul_apply, star_sum] at h1
    simp only [star_mul'] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hGij : G0 i j = star (G0 j i) := by
      have h0 := (congrFun (congrFun hG0_herm.eq i) j).symm
      simpa [G0, Matrix.conjTranspose_apply] using h0
    rw [hGij, mul_comm]
  exact nonbipartite_no_two_orth_rank1_in_L H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 1 1 v1 v2 hv1_norm hv2_norm hv12_orth (hv_eig k1 hsk1) (hv_eig k2 hsk2)
    (hRank1 k1 hsk1) (hRank1 k2 hsk2)

/-- Helper: if `U1, U2 ∈ InStrictB2L H` are unitaries on a connected non-bipartite shifted `G0`
such that `U1ᴴ * U2` is Hermitian, then `U1ᴴ * U2 ∈ InStrictB2L H`! -/
theorem nonbipartite_shifted_unitary_pair_herm_prod_in_L {M : Type*} [Fintype M] [DecidableEq M]
    [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (U1 U2 : CMatrix M M)
    (hU1l : U1ᴴ * U1 = 1) (hU1r : U1 * U1ᴴ = 1) (hU1L : InStrictB2L H U1)
    (hU2l : U2ᴴ * U2 = 1) (hU2r : U2 * U2ᴴ = 1) (hU2L : InStrictB2L H U2)
    (hHerm : (U1ᴴ * U2)ᴴ = U1ᴴ * U2) :
    InStrictB2L H (U1ᴴ * U2) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSpanL : ∀ α β : ℂ, InStrictB2L H (α • Pp + β • Pm) := fun α β => by
    refine ⟨fun i => ((α + β) / 2) + ((α - β) / 2) * d0 i, ((α - β) / 2) * γ0, ?_⟩
    ext i j
    simp only [Pp, Pm, invSectorP, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, G0]
    by_cases h : i = j <;> simp [h] <;> ring
  have hDiagSpanHerm : ∀ (d : M → ℂ) (c1 c2 : ℂ),
      (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 →
      ((Matrix.diagonal d)ᴴ * (c1 • Pp + c2 • Pm))ᴴ = (Matrix.diagonal d)ᴴ * (c1 • Pp + c2 • Pm) →
      InStrictB2L H ((Matrix.diagonal d)ᴴ * (c1 • Pp + c2 • Pm)) := by
    intro d c1 c2 hdl hHprod
    by_cases hc : c1 = c2
    · subst hc
      have hSum : c1 • Pp + c1 • Pm = c1 • (1 : CMatrix M M) := by
        rw [← smul_add, invSectorP_sum]
      rw [hSum, Matrix.mul_smul, Matrix.mul_one]
      refine ⟨fun i => c1 * star (d i), 0, ?_⟩
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h]
    · -- `c1 ≠ c2`: `U_d * U_gᴴ * U_d = U_g` ⇒ `d i * d j = const` on triangle ⇒ `d` constant!
      have hCT_d : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : i = j <;> simp [h, Ne.symm]
      have hd_ne : ∀ i : M, d i ≠ 0 := fun i h0 => by
        have h1 := congrFun (congrFun hdl i) i
        rw [hCT_d] at h1; simp [h0] at h1
      have hQuad : Matrix.diagonal d * (c1 • Pp + c2 • Pm)ᴴ * Matrix.diagonal d = c1 • Pp + c2 • Pm := by
        have h1 : (c1 • Pp + c2 • Pm)ᴴ * Matrix.diagonal d = (Matrix.diagonal d)ᴴ * (c1 • Pp + c2 • Pm) := by
          simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hHprod
        have hDr : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
          rw [hCT_d]; rw [hCT_d] at hdl
          ext i j; have h1 := congrFun (congrFun hdl i) j
          by_cases h : i = j
          · subst h; simpa [mul_comm] using h1
          · simp [h]
        calc Matrix.diagonal d * (c1 • Pp + c2 • Pm)ᴴ * Matrix.diagonal d
            = Matrix.diagonal d * ((c1 • Pp + c2 • Pm)ᴴ * Matrix.diagonal d) := by rw [Matrix.mul_assoc]
          _ = Matrix.diagonal d * ((Matrix.diagonal d)ᴴ * (c1 • Pp + c2 • Pm)) := by rw [h1]
          _ = (Matrix.diagonal d * (Matrix.diagonal d)ᴴ) * (c1 • Pp + c2 • Pm) := by rw [← Matrix.mul_assoc]
          _ = c1 • Pp + c2 • Pm := by rw [hDr, Matrix.one_mul]
      have hG0_coeff : ∀ i j : M, i ≠ j →
          (c1 • Pp + c2 • Pm) i j = ((c1 - c2) / 2 * γ0) * H i j := by
        intro i j hij
        simp only [Pp, Pm, invSectorP, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, G0, zero_add, zero_sub]
        push_cast; ring
      have hG0_coeff_adj : ∀ i j : M, i ≠ j →
          (c1 • Pp + c2 • Pm)ᴴ i j = (star ((c1 - c2) / 2 * γ0)) * H i j := by
        intro i j hij
        have hHji : H j i = star (H i j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
        rw [Matrix.conjTranspose_apply, hG0_coeff j i hij.symm, hHji, star_mul', star_star]
      have hβ_ne : (c1 - c2) / 2 * γ0 ≠ 0 :=
        mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hc) (by norm_num)) hγ0
      have hβs_ne : star ((c1 - c2) / 2 * γ0) ≠ 0 := star_ne_zero.mpr hβ_ne
      let lam0 : ℂ := ((c1 - c2) / 2 * γ0) / star ((c1 - c2) / 2 * γ0)
      have hEdgeProd : ∀ x y : M, x ≠ y → H x y ≠ 0 → d x * d y = lam0 := by
        intro x y hxy hHxy
        have h1 := congrFun (congrFun hQuad x) y
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hG0_coeff_adj x y hxy, hG0_coeff x y hxy] at h1
        have h2 : (d x * d y * star ((c1 - c2) / 2 * γ0) - (c1 - c2) / 2 * γ0) * H x y = 0 := by
          linear_combination h1
        have h3 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hHxy)
        dsimp [lam0]; exact (eq_div_iff hβs_ne).mpr h3
      have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
      have hbc_ne : b ≠ c := fun h => hbc (by rw [h]; exact hDiag c)
      have hca_ne : c ≠ a := fun h => hca (by rw [h]; exact hDiag a)
      have h1 := hEdgeProd a b hab_ne hab
      have h2 := hEdgeProd b c hbc_ne hbc
      have h3 := hEdgeProd c a hca_ne hca
      have hda_dc : d a = d c := mul_right_cancel₀ (hd_ne b) (by rw [h1, mul_comm (d c), h2])
      have hdb_dc : d b = d c := mul_left_cancel₀ (hd_ne a) (by rw [h1, mul_comm (d a), h3])
      have hd_sq : d a * d a = lam0 := by rw [← hda_dc] at h3; exact h3
      have hConst : ∀ i : M, d i = d a := by
        have hWalk : ∀ x y : M, graphReach H x y → d x = d a → d y = d a := by
          intro x y hR
          induction hR with
          | refl => exact id
          | @tail z w _ hzw ih =>
            intro hx
            have hdz : d z = d a := ih hx
            have hzwP := hEdgeProd z w hzw.1 hzw.2
            rw [hdz, ← hd_sq] at hzwP
            exact mul_left_cancel₀ (hd_ne a) hzwP
        intro i; exact hWalk a i (hConn a i) rfl
      have hDiagEq : (Matrix.diagonal d)ᴴ = star (d a) • (1 : CMatrix M M) := by
        rw [hCT_d]; ext i j; by_cases h : i = j <;> simp [h, hConst]
      rw [hDiagEq, Matrix.smul_mul, Matrix.one_mul]
      exact inStrictB2L_smul (star (d a)) (hSpanL c1 c2)
  rcases nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn a b c hab hbc hca
      d0 γ0 hγ0 hG0_herm hG0_sq U1 hU1l hU1r hU1L with ⟨d1, rfl⟩ | ⟨c1, c2, rfl, _, _⟩
  · rcases nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq U2 hU2l hU2r hU2L with ⟨d2, rfl⟩ | ⟨e1, e2, rfl, _, _⟩
    · refine ⟨fun i => star (d1 i) * d2 i, 0, ?_⟩
      ext i j; by_cases h : i = j
      · subst h; simp [Matrix.mul_apply, Matrix.diagonal_apply]
      · simp [h, Matrix.mul_apply, Matrix.diagonal_apply]
    · exact hDiagSpanHerm d1 e1 e2 hU1l hHerm
  · rcases nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq U2 hU2l hU2r hU2L with ⟨d2, rfl⟩ | ⟨e1, e2, rfl, _, _⟩
    · -- Symmetric case: `(U1ᴴ * U2)ᴴ = U2ᴴ * U1 = U1ᴴ * U2`, apply `hDiagSpanHerm` to `U2ᴴ * U1`!
      rw [← hHerm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact hDiagSpanHerm d2 c1 c2 hU2l (by
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hHerm.symm)
    · have hProd : (c1 • Pp + c2 • Pm)ᴴ * (e1 • Pp + e2 • Pm) =
          (star c1 * e1) • Pp + (star c2 * e2) • Pm := by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hPp_h, hPm_h,
          Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hProd]; exact hSpanL (star c1 * e1) (star c2 * e2)

set_option maxHeartbeats 500000 in
/-- **Sealing the `c = 1/2, x0 + x1 = 0` `(β)` Subcase on Shifted Non-Bipartite `G0`
(`nonbipartite_shifted_twoSite_beta_c_half_V0_in_L`):**
Uses off-diagonal `twoSite_phiB_extract` at `(r, s) = (0, 1)` (`N_dag(0, 1)`) together with
single-site `g00 * g01ᴴ, g10 * g11ᴴ ∈ L_H` and `nonbipartite_shifted_unitary_pair_herm_prod_in_L`
to prove `InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ)` EVEN AT `c = 1/2` AND `x0 + x1 = 0`
(BOTH `sW = 1` AND `sW = -1`!)! -/
theorem nonbipartite_shifted_twoSite_beta_c_half_V0_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (sW : ℝ) (hsW : sW = 1 ∨ sW = -1)
    (hFgW : Fg.W * (Matrix.diagonal d0 + γ0 • H) * Fg.Wᴴ = (sW : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hSum0 : (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) = 0)
    (hsW_or : sW = 1 ∨ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 ≠ 0) :
    InStrictB2L H (Fg.V0 * (Matrix.diagonal d0 + γ0 • H) * Fg.V0ᴴ) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hGP : G0 * Pp = Pp ∧ Pp * G0 = Pp := by
    rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero],
      by rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero]⟩
  have hGM : G0 * Pm = -Pm ∧ Pm * G0 = -Pm := by
    rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub],
      by rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub]⟩
  obtain ⟨hup0, hup1, hum0, hum1⟩ := activeSliceFormGen_beta_coords_ne_zero Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAct hBeta
  let x0 : ℝ := w (0, 0) - σ * w (0, 1)
  let x1 : ℝ := w (1, 0) - σ * w (1, 1)
  have hx1_eq : x1 = -x0 := by dsimp [x0, x1]; linarith
  have hx0_ne : x0 ≠ 0 := by
    intro hx0
    have hx1 : x1 = 0 := by rw [hx1_eq, hx0, neg_zero]
    rcases hσ with rfl | rfl
    · have h0 : w (0, 0) = w (0, 1) := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) = w (1, 1) := by dsimp [x1] at hx1; linarith
      have hB0_eq : B0 = (w (0, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 0 b1 0 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h0] at this ⊢ <;> exact this.symm
        · have hne : ((0 : Qubit), b1) ≠ ((0 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      have hB1_eq : B1 = (w (1, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 1 b1 1 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h1] at this ⊢ <;> exact this.symm
        · have hne : ((1 : Qubit), b1) ≠ ((1 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      by_cases hw0 : w (0, 0) = 0
      · have hB0z : B0 = 0 := by rw [hB0_eq, hw0, Complex.ofReal_zero, zero_smul]
        exact one_ne_zero (hIndep 1 0 (by rw [hB0z, smul_zero, zero_smul, add_zero])).1
      · have hDep := hIndep (w (1, 0) : ℂ) (-(w (0, 0) : ℂ)) (by
          rw [hB0_eq, hB1_eq, smul_smul, smul_smul, ← add_smul]
          have : (w (1, 0) : ℂ) * (w (0, 0) : ℂ) + -(w (0, 0) : ℂ) * (w (1, 0) : ℂ) = 0 := by ring
          rw [this, zero_smul])
        exact hw0 (by exact_mod_cast neg_eq_zero.mp hDep.2)
    · have h0 : w (0, 0) + w (0, 1) = 0 := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) + w (1, 1) = 0 := by dsimp [x1] at hx1; linarith
      have hp0_eq : (p0 : ℂ) = (w (0, 0) : ℂ) + (w (0, 1) : ℂ) := by
        have := hMargA 0 0; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp1_eq : (p1 : ℂ) = (w (1, 0) : ℂ) + (w (1, 1) : ℂ) := by
        have := hMargA 1 1; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp0z : p0 = 0 := by exact_mod_cast (by rw [hp0_eq]; exact_mod_cast h0 : (p0 : ℂ) = 0)
      have hp1z : p1 = 0 := by exact_mod_cast (by rw [hp1_eq]; exact_mod_cast h1 : (p1 : ℂ) = 0)
      linarith
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hX0 : (w (0, 0) : ℂ) • G0 - (w (0, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x0 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • G0 - (w (1, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (-(x0 : ℂ)) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1
    have hR : (w (1, 0) : ℝ) - w (1, 1) * σ = -x0 := by dsimp [x0]; linarith
    exact_mod_cast hR
  -- Off-diagonal two-site `N_dag(0, 1)` on `(gᴴ, h)`:
  have hN01_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 1 0
  dsimp only at hN01_L
  rw [hX0, hX1] at hN01_L
  have hN01_simp : (gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • G0) * gBlk gᴴ 1 0 +
      (gBlk gᴴ 0 1)ᴴ * ((-(x0 : ℂ)) • G0) * gBlk gᴴ 1 1 =
      (x0 : ℂ) • (gBlk g 0 0 * G0 * (gBlk g 0 1)ᴴ - gBlk g 1 0 * G0 * (gBlk g 1 1)ᴴ) := by
    ext i j
    simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hN01_simp] at hN01_L
  have hDiffG0_L : InStrictB2L H (gBlk g 0 0 * G0 * (gBlk g 0 1)ᴴ - gBlk g 1 0 * G0 * (gBlk g 1 1)ᴴ) := by
    have h1 := inStrictB2L_smul ((x0 : ℂ)⁻¹) hN01_L
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hx0_ne), one_smul] at h1
  -- Unitary matrices `U1 := Fg.V0 * Fg.Wᴴ * Fg.V0ᴴ` and `U2 := Fg.V0 * (G0 * Fg.Wᴴ) * Fg.V0ᴴ`:
  let U1 : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * Fg.Wᴴ * Fg.V0ᴴ
  let U2 : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (G0 * Fg.Wᴴ) * Fg.V0ᴴ
  have hG0h : G0ᴴ = G0 := hG0_herm.eq
  have hU1l : U1ᴴ * U1 = 1 := by
    simp only [U1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
      ← Matrix.mul_assoc Fg.W Fg.Wᴴ, Fg.hW_r, Matrix.one_mul, Fg.hV0_r]
  have hU1r : U1 * U1ᴴ = 1 := by
    simp only [U1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
      ← Matrix.mul_assoc Fg.Wᴴ Fg.W, Fg.hW_l, Matrix.one_mul, Fg.hV0_r]
  have hU2l : U2ᴴ * U2 = 1 := by
    simp only [U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG0h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
      ← Matrix.mul_assoc G0 G0, hG0_sq, Matrix.one_mul,
      ← Matrix.mul_assoc Fg.W Fg.Wᴴ, Fg.hW_r, Matrix.one_mul, Fg.hV0_r]
  have hU2r : U2 * U2ᴴ = 1 := by
    simp only [U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG0h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
      ← Matrix.mul_assoc Fg.Wᴴ Fg.W, Fg.hW_l, Matrix.one_mul,
      ← Matrix.mul_assoc G0 G0, hG0_sq, Matrix.one_mul, Fg.hV0_r]
  have hU1hU2 : U1ᴴ * U2 = (sW : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    calc U1ᴴ * U2 = Fg.V0 * Fg.W * (Fg.V0ᴴ * Fg.V0) * G0 * Fg.Wᴴ * Fg.V0ᴴ := by
          simp only [U1, U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Fg.V0 * (Fg.W * G0 * Fg.Wᴴ) * Fg.V0ᴴ := by rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (sW : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
          have hW : Fg.W * G0 * Fg.Wᴴ = (sW : ℂ) • G0 := hFgW
          rw [hW]; simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hU1hU2_herm : (U1ᴴ * U2)ᴴ = U1ᴴ * U2 := by
    rw [hU1hU2, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG0_herm.eq, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  -- Show BOTH `U1 ∈ L_H` AND `U2 ∈ L_H` in BOTH cases `sW = 1` and `sW = -1`, then conclude!
  have hBoth : InStrictB2L H U1 ∧ InStrictB2L H U2 := by
    rcases hsW with rfl | rfl
    · -- `sW = 1`: `Fg.Wᴴ` commutes with `Pp, Pm`!
      have hWhG0 : Fg.Wᴴ * G0 = G0 * Fg.Wᴴ := by
        have h1 : Fg.W * G0 * Fg.Wᴴ = G0 := by simpa using hFgW
        calc Fg.Wᴴ * G0 = Fg.Wᴴ * (Fg.W * G0 * Fg.Wᴴ) := by rw [h1]
          _ = (Fg.Wᴴ * Fg.W) * (G0 * Fg.Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = G0 * Fg.Wᴴ := by rw [Fg.hW_l, Matrix.one_mul]
      have hWh_Pp : Fg.Wᴴ * Pp = Pp * Fg.Wᴴ := by
        simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hWhG0]
      have hWh_Pm : Fg.Wᴴ * Pm = Pm * Fg.Wᴴ := by
        simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, hWhG0]
      let Mp : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (Pp * Fg.Wᴴ * Pp) * Fg.V0ᴴ
      let Mm : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (Pm * Fg.Wᴴ * Pm) * Fg.V0ᴴ
      have hT : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
          (Fg.V0 * P1) * (Fg.Wᴴ * (P2 * Fg.V0ᴴ)) = Fg.V0 * (P1 * Fg.Wᴴ * P2) * Fg.V0ᴴ :=
        fun _ _ => by simp only [Matrix.mul_assoc]
      have hTG : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
          (Fg.V0 * P1) * G0 * (Fg.Wᴴ * (P2 * Fg.V0ᴴ)) = Fg.V0 * (P1 * G0 * Fg.Wᴴ * P2) * Fg.V0ᴴ :=
        fun _ _ => by simp only [Matrix.mul_assoc]
      have hZ1 : Pp * Fg.Wᴴ * Pm = 0 := by rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
      have hZ2 : Pm * Fg.Wᴴ * Pp = 0 := by rw [Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
      have hR01_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
          (-(Fg.u0p 0 * Fg.u0p 1)) • Mp + (-(Fg.u0m 0 * Fg.u0m 1)) • Mm := by
        have h00 : gBlk g 0 0 = Fg.u0p 0 • (Fg.V0 * Pp) + Fg.u0m 0 • (Fg.V0 * Pm) := Fg.hBlk0 0
        have h01 : gBlk g 0 1 = (-star (Fg.u0p 1)) • (Fg.V0 * Pp * Fg.W) + (-star (Fg.u0m 1)) • (Fg.V0 * Pm * Fg.W) := by
          simpa [orthQubitVec] using Fg.hBlk1 0
        rw [h00, h01]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hZ1, hZ2]
        simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
        ext i j; simp only [Mp, Mm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hDG0_eq : gBlk g 0 0 * G0 * (gBlk g 0 1)ᴴ - gBlk g 1 0 * G0 * (gBlk g 1 1)ᴴ =
          (-2 * (Fg.u0p 0 * Fg.u0p 1)) • Mp + (2 * (Fg.u0m 0 * Fg.u0m 1)) • Mm := by
        have h00 : gBlk g 0 0 = Fg.u0p 0 • (Fg.V0 * Pp) + Fg.u0m 0 • (Fg.V0 * Pm) := Fg.hBlk0 0
        have h10 : gBlk g 1 0 = Fg.u0p 1 • (Fg.V0 * Pp) + Fg.u0m 1 • (Fg.V0 * Pm) := Fg.hBlk0 1
        have h01 : gBlk g 0 1 = (-star (Fg.u0p 1)) • (Fg.V0 * Pp * Fg.W) + (-star (Fg.u0m 1)) • (Fg.V0 * Pm * Fg.W) := by
          simpa [orthQubitVec] using Fg.hBlk1 0
        have h11 : gBlk g 1 1 = star (Fg.u0p 0) • (Fg.V0 * Pp * Fg.W) + star (Fg.u0m 0) • (Fg.V0 * Pm * Fg.W) := by
          simpa [orthQubitVec] using Fg.hBlk1 1
        rw [h00, h10, h01, h11]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        rw [hTG Pp Pp, hTG Pm Pm, hTG Pp Pm, hTG Pm Pp, hGP.2, hGM.2, Matrix.neg_mul, Matrix.neg_mul,
          hZ1, hZ2, neg_zero]
        simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, smul_zero,
          add_zero, zero_add]
        ext i j; simp only [Mp, Mm, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hR01_eq] at hRow01_L
      rw [hDG0_eq] at hDiffG0_L
      have hMp_L : InStrictB2L H Mp := by
        have h1 := inStrictB2L_add (inStrictB2L_smul (2 : ℂ) hRow01_L) hDiffG0_L
        have hEq : (2 : ℂ) • ((-(Fg.u0p 0 * Fg.u0p 1)) • Mp + (-(Fg.u0m 0 * Fg.u0m 1)) • Mm) +
            ((-2 * (Fg.u0p 0 * Fg.u0p 1)) • Mp + (2 * (Fg.u0m 0 * Fg.u0m 1)) • Mm) =
            (-4 * (Fg.u0p 0 * Fg.u0p 1)) • Mp := by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hEq] at h1
        let cp : ℂ := -4 * (Fg.u0p 0 * Fg.u0p 1)
        have hc_ne : cp ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hup0 hup1)
        have h2 := inStrictB2L_smul cp⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
      have hMm_L : InStrictB2L H Mm := by
        have h1 := inStrictB2L_sub hDiffG0_L (inStrictB2L_smul (2 : ℂ) hRow01_L)
        have hEq : ((-2 * (Fg.u0p 0 * Fg.u0p 1)) • Mp + (2 * (Fg.u0m 0 * Fg.u0m 1)) • Mm) -
            (2 : ℂ) • ((-(Fg.u0p 0 * Fg.u0p 1)) • Mp + (-(Fg.u0m 0 * Fg.u0m 1)) • Mm) =
            (4 * (Fg.u0m 0 * Fg.u0m 1)) • Mm := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hEq] at h1
        let cm : ℂ := 4 * (Fg.u0m 0 * Fg.u0m 1)
        have hc_ne : cm ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hum0 hum1)
        have h2 := inStrictB2L_smul cm⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
      have hU1_eq : U1 = Mp + Mm := by
        have hMid : Pp * Fg.Wᴴ * Pp + Pm * Fg.Wᴴ * Pm = Fg.Wᴴ := by
          rw [← hWh_Pp, ← hWh_Pm, Matrix.mul_assoc, hPp2, Matrix.mul_assoc, hPm2,
            ← Matrix.mul_add, hSumP, Matrix.mul_one]
        simp only [U1, Mp, Mm, ← Matrix.mul_add, ← Matrix.add_mul, hMid]
      have hU2_eq : U2 = Mp - Mm := by
        have hMid : Pp * Fg.Wᴴ * Pp - Pm * Fg.Wᴴ * Pm = G0 * Fg.Wᴴ := by
          rw [Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPp2,
              Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPm2,
              ← Matrix.sub_mul, hSubP]
        simp only [U2, Mp, Mm, ← Matrix.mul_sub, ← Matrix.sub_mul, hMid]
      rw [hU1_eq, hU2_eq]
      exact ⟨inStrictB2L_add hMp_L hMm_L, inStrictB2L_sub hMp_L hMm_L⟩
    · -- `sW = -1`: `Fg.Wᴴ` swaps `Pp ↔ Pm`!
      have hWhG0 : Fg.Wᴴ * G0 = -(G0 * Fg.Wᴴ) := by
        have h1 : Fg.W * G0 * Fg.Wᴴ = -G0 := by
          have hW : Fg.W * G0 * Fg.Wᴴ = ((-1 : ℝ) : ℂ) • G0 := hFgW
          simpa using hW
        have h2 : -(Fg.W * G0 * Fg.Wᴴ) = G0 := by rw [h1, neg_neg]
        calc Fg.Wᴴ * G0 = Fg.Wᴴ * (-(Fg.W * G0 * Fg.Wᴴ)) := by rw [h2]
          _ = -((Fg.Wᴴ * Fg.W) * (G0 * Fg.Wᴴ)) := by rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
          _ = -(G0 * Fg.Wᴴ) := by rw [Fg.hW_l, Matrix.one_mul]
      have hWh_Pp : Fg.Wᴴ * Pp = Pm * Fg.Wᴴ := by
        simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
          Matrix.mul_one, hWhG0, Matrix.sub_mul, Matrix.one_mul]
        rw [sub_eq_add_neg]
      have hWh_Pm : Fg.Wᴴ * Pm = Pp * Fg.Wᴴ := by
        simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
          Matrix.mul_one, hWhG0, Matrix.add_mul, Matrix.one_mul, sub_neg_eq_add]
      let Mpm : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (Pp * Fg.Wᴴ * Pm) * Fg.V0ᴴ
      let Mmp : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (Pm * Fg.Wᴴ * Pp) * Fg.V0ᴴ
      have hT : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
          (Fg.V0 * P1) * (Fg.Wᴴ * (P2 * Fg.V0ᴴ)) = Fg.V0 * (P1 * Fg.Wᴴ * P2) * Fg.V0ᴴ :=
        fun _ _ => by simp only [Matrix.mul_assoc]
      have hZ1 : Pp * Fg.Wᴴ * Pp = 0 := by rw [Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
      have hZ2 : Pm * Fg.Wᴴ * Pm = 0 := by rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
      have hR01_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
          (-(Fg.u0p 0 * Fg.u0m 1)) • Mpm + (-(Fg.u0m 0 * Fg.u0p 1)) • Mmp := by
        have h00 : gBlk g 0 0 = Fg.u0p 0 • (Fg.V0 * Pp) + Fg.u0m 0 • (Fg.V0 * Pm) := Fg.hBlk0 0
        have h01 : gBlk g 0 1 = (-star (Fg.u0p 1)) • (Fg.V0 * Pp * Fg.W) + (-star (Fg.u0m 1)) • (Fg.V0 * Pm * Fg.W) := by
          simpa [orthQubitVec] using Fg.hBlk1 0
        rw [h00, h01]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hZ1, hZ2]
        simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
        ext i j; simp only [Mpm, Mmp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hR11_eq : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
          (Fg.u0p 1 * Fg.u0m 0) • Mpm + (Fg.u0m 1 * Fg.u0p 0) • Mmp := by
        have h10 : gBlk g 1 0 = Fg.u0p 1 • (Fg.V0 * Pp) + Fg.u0m 1 • (Fg.V0 * Pm) := Fg.hBlk0 1
        have h11 : gBlk g 1 1 = star (Fg.u0p 0) • (Fg.V0 * Pp * Fg.W) + star (Fg.u0m 0) • (Fg.V0 * Pm * Fg.W) := by
          simpa [orthQubitVec] using Fg.hBlk1 1
        rw [h10, h11]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
        rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hZ1, hZ2]
        simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
        ext i j; simp only [Mpm, Mmp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hR01_eq] at hRow01_L
      rw [hR11_eq] at hRow11_L
      have hU1_eq : U1 = Mpm + Mmp := by
        have hMid : Pp * Fg.Wᴴ * Pm + Pm * Fg.Wᴴ * Pp = Fg.Wᴴ := by
          rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPp2,
              Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPm2,
              ← Matrix.add_mul, hSumP, Matrix.one_mul]
        simp only [U1, Mpm, Mmp, ← Matrix.mul_add, ← Matrix.add_mul, hMid]
      have hU2_eq : U2 = Mpm - Mmp := by
        have hMid : Pp * Fg.Wᴴ * Pm - Pm * Fg.Wᴴ * Pp = G0 * Fg.Wᴴ := by
          rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPp2,
              Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPm2,
              ← Matrix.sub_mul, hSubP]
        simp only [U2, Mpm, Mmp, ← Matrix.mul_sub, ← Matrix.sub_mul, hMid]
      let δ : ℂ := Fg.u0p 1 * Fg.u0m 0 - Fg.u0p 0 * Fg.u0m 1
      have hδ_ne : δ ≠ 0 := lagrange_det_ne_zero_of_ip_lt_one Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAct
      have hU2_L : InStrictB2L H U2 := by
        have h1 := inStrictB2L_add hRow01_L hRow11_L
        have hEq : ((-(Fg.u0p 0 * Fg.u0m 1)) • Mpm + (-(Fg.u0m 0 * Fg.u0p 1)) • Mmp) +
            ((Fg.u0p 1 * Fg.u0m 0) • Mpm + (Fg.u0m 1 * Fg.u0p 0) • Mmp) = δ • U2 := by
          rw [hU2_eq]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]; ring
        rw [hEq] at h1
        have h2 := inStrictB2L_smul δ⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul] at h2
      let σU : ℂ := Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1
      have hSumU : σU ≠ 0 := hsW_or.resolve_left (by norm_num)
      have hU1_L : InStrictB2L H U1 := by
        have h1 := inStrictB2L_sub hRow11_L hRow01_L
        have hEq : ((Fg.u0p 1 * Fg.u0m 0) • Mpm + (Fg.u0m 1 * Fg.u0p 0) • Mmp) -
            ((-(Fg.u0p 0 * Fg.u0m 1)) • Mpm + (-(Fg.u0m 0 * Fg.u0p 1)) • Mmp) = σU • U1 := by
          rw [hU1_eq]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, σU]; ring
        rw [hEq] at h1
        have h2 := inStrictB2L_smul σU⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hSumU, one_smul] at h2
      exact ⟨hU1_L, hU2_L⟩
  have hProd_L := nonbipartite_shifted_unitary_pair_herm_prod_in_L H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq U1 U2 hU1l hU1r hBoth.1 hU2l hU2r hBoth.2 hU1hU2_herm
  rw [hU1hU2] at hProd_L
  rcases hsW with rfl | rfl
  · simpa using hProd_L
  · have h1 := inStrictB2L_smul (-1 : ℂ) hProd_L
    simpa [smul_smul] using h1

/-- **Complete Unconditional Two-Site `(β)` Elimination for `W * G0 * Wᴴ = ±G0` on Shifted
Non-Bipartite `G0` (`nonbipartite_shifted_beta_W_sym_twoSite_false`):**
Eliminates ALL active `(β)` gates on ANY connected non-bipartite shifted involution
`G0 = diag(d0) + γ0 • H` (`Tr(Pp).re ≥ 2, Tr(Pm).re ≥ 2`) with `Fg.W * G0 * Fg.Wᴴ = sW • G0`
(`sW ∈ {1, -1}`, with `sW = 1 ∨ u0p 1 * u0m 0 + u0p 0 * u0m 1 ≠ 0` at `c = 1/2, x0 + x1 = 0`),
for **EVERY** rank-2 Type-I `ω` (including `p0 = p1 = q0 = q1 = 1/2` and `c = 1/2`!)! -/
theorem nonbipartite_shifted_beta_W_sym_twoSite_false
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
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (sW : ℝ) (hsW : sW = 1 ∨ sW = -1)
    (hFgW : Fg.W * (Matrix.diagonal d0 + γ0 • H) * Fg.Wᴴ = (sW : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (hsW_or : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨ (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) ≠ 0 ∨
              sW = 1 ∨ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 ≠ 0) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ) :=
    (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).1
  have hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ) :=
    (localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0).2
  have hPopR : ∀ k : Qubit × B,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, hL⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
    rwa [hEq] at hL
  have hPopC : ∀ k : Qubit × B,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := fun k => by
    obtain ⟨dR, αR, hEq⟩ := hPopR k
    exact ⟨fun i => (dR i : ℂ), (αR : ℂ), hEq⟩
  -- Step 1: Derive `InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ)` unconditionally!
  have hV0_in_L : InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ) := by
    by_cases hND : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨ (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) ≠ 0
    · exact nonbipartite_shifted_twoSite_beta_V0_in_L ctx H hDiag hNe hKern w hω_diag B0 B1 hIndep hω_r2
        p0 p1 hpSum hMargA G0 hG0_herm hG0_sq g h hg hh Fg hBeta sW hsW hFgW Fh hipB σ hσ hFhW hND
    · push_neg at hND
      have hsW' : sW = 1 ∨ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 ≠ 0 := by
        rcases hsW_or with h1 | h2 | h3 | h4
        · exact absurd hND.1 h1
        · exact absurd hND.2 h2
        · exact Or.inl h3
        · exact Or.inr h4
      exact nonbipartite_shifted_twoSite_beta_c_half_V0_in_L ctx H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq hKern w hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
        g h hg hh Fg hAct hBeta sW hsW hFgW Fh hipB σ hσ hFhW hRow01_L hRow11_L hND.2 hsW'
  -- Step 2: Classify `Fg.V0 * G0 * Fg.V0ᴴ` (Hermitian involution in `L_H`) as `diag(s)` or `±G0`!
  have hV0_sq : (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ) = 1 := by
    calc (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ)
        = Fg.V0 * G0 * (Fg.V0ᴴ * Fg.V0) * G0 * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
      _ = Fg.V0 * (G0 * G0) * Fg.V0ᴴ := by rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hG0_sq, Matrix.mul_one, Fg.hV0_r]
  rcases hV0_in_L with ⟨dV, γV, hV_eq⟩
  by_cases hγV : γV = 0
  · -- Diagonal `V0 * G0 * V0ᴴ = diag(dV)` → killed by Lagrange-upgraded `nonbipartite_shifted_beta_diag_V0_false`!
    rw [hγV, zero_smul, add_zero] at hV_eq
    exact nonbipartite_shifted_beta_diag_V0_false H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq hTrPp (by linarith) g Fg hAct hBeta dV hV_eq hRow01_L hRow11_L p0 p1 hpSum hPopC
  · -- Non-diagonal involution in `L_H` → `±G0` by `nonbipartite_comp_involution_unique_on_J`!
    have hV0_sym : Fg.V0 * G0 * Fg.V0ᴴ = G0 ∨ Fg.V0 * G0 * Fg.V0ᴴ = -G0 := by
      have hSq1 : (Matrix.diagonal dV + γV • H) * (Matrix.diagonal dV + γV • H) = 1 := by
        rw [← hV_eq]; exact hV0_sq
      rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
          (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 dV γ0 γV hγ0 hγV hG0_sq hSq1 with
        ⟨hγE, hdE⟩ | ⟨hγE, hdE⟩
      · left; rw [hV_eq, hγE]; ext i j
        by_cases h : i = j
        · subst h; simp [G0, hdE i trivial]
        · simp [G0, h]
      · right; rw [hV_eq, hγE]; ext i j
        by_cases h : i = j
        · subst h; simp [G0, hdE i trivial, hDiag i]
        · simp [G0, h]
    -- Step 3: If `sW = 1`, `nonbipartite_shifted_beta_V0_sym_false` kills it; if `sW = -1`,
    -- `U2 = Fg.V0 * G0 * Fg.Wᴴ * Fg.V0ᴴ ∈ L_H` is a unitary anticommuting with `G0`, impossible!
    rcases hsW with rfl | rfl
    · have hWhG0 : Fg.Wᴴ * G0 = G0 * Fg.Wᴴ := by
        have h1 : Fg.W * G0 * Fg.Wᴴ = G0 := by simpa using hFgW
        calc Fg.Wᴴ * G0 = Fg.Wᴴ * (Fg.W * G0 * Fg.Wᴴ) := by rw [h1]
          _ = (Fg.Wᴴ * Fg.W) * (G0 * Fg.Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = G0 * Fg.Wᴴ := by rw [Fg.hW_l, Matrix.one_mul]
      have hWh_Pp : Fg.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * Fg.Wᴴ := by
        simp only [invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, hWhG0]
      have hWh_Pm : Fg.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * Fg.Wᴴ := by
        simp only [invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, hWhG0]
      exact nonbipartite_shifted_beta_V0_sym_false H hH hDiag hConn a b hab d0 γ0 hγ0
        hG0_herm hG0_sq hTrPp hTrPm g hgl Fg hAct hBeta hV0_sym hWh_Pp hWh_Pm hRow01_L
        p0 p1 hp0 hp1 hpSum hPopR
    · -- `sW = -1`: `U2 := Fg.V0 * (G0 * Fg.Wᴴ) * Fg.V0ᴴ` is unitary, in `L_H` (via `hRow01_L + hRow11_L`!),
      -- AND satisfies `U2 * G0 * U2ᴴ = -G0` — contradicting `nonbipartite_shifted_no_unitary_anticomm_in_L`!
      let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
      have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
      have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
      have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
      have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
      have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
      have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
      have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
      have hWhG0 : Fg.Wᴴ * G0 = -(G0 * Fg.Wᴴ) := by
        have h1 : Fg.W * G0 * Fg.Wᴴ = -G0 := by
          have hW : Fg.W * G0 * Fg.Wᴴ = ((-1 : ℝ) : ℂ) • G0 := hFgW; simpa using hW
        have h2 : -(Fg.W * G0 * Fg.Wᴴ) = G0 := by rw [h1, neg_neg]
        calc Fg.Wᴴ * G0 = Fg.Wᴴ * (-(Fg.W * G0 * Fg.Wᴴ)) := by rw [h2]
          _ = -((Fg.Wᴴ * Fg.W) * (G0 * Fg.Wᴴ)) := by rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
          _ = -(G0 * Fg.Wᴴ) := by rw [Fg.hW_l, Matrix.one_mul]
      have hWh_Pp : Fg.Wᴴ * Pp = Pm * Fg.Wᴴ := by
        simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
          Matrix.mul_one, hWhG0, Matrix.sub_mul, Matrix.one_mul]; rw [sub_eq_add_neg]
      have hWh_Pm : Fg.Wᴴ * Pm = Pp * Fg.Wᴴ := by
        simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
          Matrix.mul_one, hWhG0, Matrix.add_mul, Matrix.one_mul, sub_neg_eq_add]
      let U2 : CMatrix (Qubit × B) (Qubit × B) := Fg.V0 * (G0 * Fg.Wᴴ) * Fg.V0ᴴ
      have hG0h : G0ᴴ = G0 := hG0_herm.eq
      have hU2l : U2ᴴ * U2 = 1 := by
        simp only [U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG0h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc G0 G0, hG0_sq, Matrix.one_mul,
          ← Matrix.mul_assoc Fg.W Fg.Wᴴ, Fg.hW_r, Matrix.one_mul, Fg.hV0_r]
      have hU2r : U2 * U2ᴴ = 1 := by
        simp only [U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG0h, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Fg.V0ᴴ Fg.V0, Fg.hV0_l, Matrix.one_mul,
          ← Matrix.mul_assoc Fg.Wᴴ Fg.W, Fg.hW_l, Matrix.one_mul,
          ← Matrix.mul_assoc G0 G0, hG0_sq, Matrix.one_mul, Fg.hV0_r]
      have hU2_L : InStrictB2L H U2 := by
        let Mpm := Fg.V0 * (Pp * Fg.Wᴴ * Pm) * Fg.V0ᴴ
        let Mmp := Fg.V0 * (Pm * Fg.Wᴴ * Pp) * Fg.V0ᴴ
        have hT : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
            (Fg.V0 * P1) * (Fg.Wᴴ * (P2 * Fg.V0ᴴ)) = Fg.V0 * (P1 * Fg.Wᴴ * P2) * Fg.V0ᴴ :=
          fun _ _ => by simp only [Matrix.mul_assoc]
        have hZ1 : Pp * Fg.Wᴴ * Pp = 0 := by rw [Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
        have hZ2 : Pm * Fg.Wᴴ * Pm = 0 := by rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
        have hR01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
            (-(Fg.u0p 0 * Fg.u0m 1)) • Mpm + (-(Fg.u0m 0 * Fg.u0p 1)) • Mmp := by
          have h00 : gBlk g 0 0 = Fg.u0p 0 • (Fg.V0 * Pp) + Fg.u0m 0 • (Fg.V0 * Pm) := Fg.hBlk0 0
          have h01 : gBlk g 0 1 = (-star (Fg.u0p 1)) • (Fg.V0 * Pp * Fg.W) + (-star (Fg.u0m 1)) • (Fg.V0 * Pm * Fg.W) := by
            simpa [orthQubitVec] using Fg.hBlk1 0
          rw [h00, h01]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
          rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hZ1, hZ2]
          simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
          ext i j; simp only [Mpm, Mmp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hR11 : gBlk g 1 0 * (gBlk g 1 1)ᴴ =
            (Fg.u0p 1 * Fg.u0m 0) • Mpm + (Fg.u0m 1 * Fg.u0p 0) • Mmp := by
          have h10 : gBlk g 1 0 = Fg.u0p 1 • (Fg.V0 * Pp) + Fg.u0m 1 • (Fg.V0 * Pm) := Fg.hBlk0 1
          have h11 : gBlk g 1 1 = star (Fg.u0p 0) • (Fg.V0 * Pp * Fg.W) + star (Fg.u0m 0) • (Fg.V0 * Pm * Fg.W) := by
            simpa [orthQubitVec] using Fg.hBlk1 1
          rw [h10, h11]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            hPp_h, hPm_h, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
          rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hZ1, hZ2]
          simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
          ext i j; simp only [Mpm, Mmp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hU2_eq : U2 = Mpm - Mmp := by
          have hMid : Pp * Fg.Wᴴ * Pm - Pm * Fg.Wᴴ * Pp = G0 * Fg.Wᴴ := by
            rw [Matrix.mul_assoc, hWh_Pm, ← Matrix.mul_assoc, hPp2,
                Matrix.mul_assoc, hWh_Pp, ← Matrix.mul_assoc, hPm2, ← Matrix.sub_mul, hSubP]
          simp only [U2, Mpm, Mmp, ← Matrix.mul_sub, ← Matrix.sub_mul, hMid]
        let δ : ℂ := Fg.u0p 1 * Fg.u0m 0 - Fg.u0p 0 * Fg.u0m 1
        have hδ_ne : δ ≠ 0 := lagrange_det_ne_zero_of_ip_lt_one Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAct
        have h1 := inStrictB2L_add hRow01_L hRow11_L
        rw [hR01, hR11] at h1
        have hEq : ((-(Fg.u0p 0 * Fg.u0m 1)) • Mpm + (-(Fg.u0m 0 * Fg.u0p 1)) • Mmp) +
            ((Fg.u0p 1 * Fg.u0m 0) • Mpm + (Fg.u0m 1 * Fg.u0p 0) • Mmp) = δ • U2 := by
          rw [hU2_eq]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]; ring
        rw [hEq] at h1
        have h2 := inStrictB2L_smul δ⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul] at h2
      have hU2_anti : U2 * G0 * U2ᴴ = -G0 := by
        have hVhGV : Fg.V0ᴴ * G0 * Fg.V0 = G0 ∨ Fg.V0ᴴ * G0 * Fg.V0 = -G0 := by
          rcases hV0_sym with hs | hs
          · left
            calc Fg.V0ᴴ * G0 * Fg.V0 = Fg.V0ᴴ * (Fg.V0 * G0 * Fg.V0ᴴ) * Fg.V0 := by rw [show Fg.V0 * G0 * Fg.V0ᴴ = G0 from hs]
              _ = (Fg.V0ᴴ * Fg.V0) * G0 * (Fg.V0ᴴ * Fg.V0) := by simp only [Matrix.mul_assoc]
              _ = G0 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
          · right
            have hns : -(Fg.V0 * G0 * Fg.V0ᴴ) = G0 := by rw [show Fg.V0 * G0 * Fg.V0ᴴ = -G0 from hs, neg_neg]
            calc Fg.V0ᴴ * G0 * Fg.V0 = Fg.V0ᴴ * (-(Fg.V0 * G0 * Fg.V0ᴴ)) * Fg.V0 := by rw [hns]
              _ = -((Fg.V0ᴴ * Fg.V0) * G0 * (Fg.V0ᴴ * Fg.V0)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = -G0 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
        have hWg : Fg.Wᴴ * G0 * Fg.W = -G0 := by
          rw [hWhG0, Matrix.neg_mul, Matrix.mul_assoc, Fg.hW_l, Matrix.mul_one]
        have hCore : U2 * G0 * U2ᴴ = Fg.V0 * G0 * (Fg.Wᴴ * (Fg.V0ᴴ * G0 * Fg.V0) * Fg.W) * G0 * Fg.V0ᴴ := by
          simp only [U2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG0h, Matrix.mul_assoc]
        rw [hCore]
        rcases hV0_sym with hs | hs <;> rcases hVhGV with hsi | hsi
        · rw [hsi, hWg]
          calc Fg.V0 * G0 * (-G0) * G0 * Fg.V0ᴴ
              = -(Fg.V0 * (G0 * G0) * G0 * Fg.V0ᴴ) := by
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(Fg.V0 * G0 * Fg.V0ᴴ) := by rw [hG0_sq, Matrix.mul_one]
            _ = -G0 := congrArg Neg.neg hs
        · exfalso
          have h1 : Fg.V0ᴴ * G0 * Fg.V0 = G0 := by
            calc Fg.V0ᴴ * G0 * Fg.V0 = Fg.V0ᴴ * (Fg.V0 * G0 * Fg.V0ᴴ) * Fg.V0 := by rw [show Fg.V0 * G0 * Fg.V0ᴴ = G0 from hs]
              _ = (Fg.V0ᴴ * Fg.V0) * G0 * (Fg.V0ᴴ * Fg.V0) := by simp only [Matrix.mul_assoc]
              _ = G0 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
          have h2 : G0 = -G0 := h1.symm.trans hsi
          have hE := congrFun (congrFun h2 a) b
          have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
          simp only [G0, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, hab_ne, ↓reduceIte,
            Matrix.smul_apply, smul_eq_mul, zero_add] at hE
          exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hγ0 hab)) (by linear_combination hE)
        · exfalso
          have hns : -(Fg.V0 * G0 * Fg.V0ᴴ) = G0 := by rw [show Fg.V0 * G0 * Fg.V0ᴴ = -G0 from hs, neg_neg]
          have h1 : Fg.V0ᴴ * G0 * Fg.V0 = -G0 := by
            calc Fg.V0ᴴ * G0 * Fg.V0 = Fg.V0ᴴ * (-(Fg.V0 * G0 * Fg.V0ᴴ)) * Fg.V0 := by rw [hns]
              _ = -((Fg.V0ᴴ * Fg.V0) * G0 * (Fg.V0ᴴ * Fg.V0)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = -G0 := by rw [Fg.hV0_l, Matrix.one_mul, Matrix.mul_one]
          have h2 : G0 = -G0 := hsi.symm.trans h1
          have hE := congrFun (congrFun h2 a) b
          have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
          simp only [G0, Matrix.neg_apply, Matrix.add_apply, Matrix.diagonal_apply, hab_ne, ↓reduceIte,
            Matrix.smul_apply, smul_eq_mul, zero_add] at hE
          exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hγ0 hab)) (by linear_combination hE)
        · rw [hsi, Matrix.mul_neg, Matrix.neg_mul, hWg, neg_neg]
          calc Fg.V0 * G0 * G0 * G0 * Fg.V0ᴴ
              = Fg.V0 * (G0 * G0) * G0 * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
            _ = Fg.V0 * G0 * Fg.V0ᴴ := by rw [hG0_sq, Matrix.mul_one]
            _ = -G0 := hs
      exact nonbipartite_shifted_no_unitary_anticomm_in_L H hH hDiag hConn a b c hab hbc hca
        d0 γ0 hγ0 hG0_herm hG0_sq U2 hU2l hU2r hU2_L hU2_anti

set_option maxHeartbeats 500000 in
/-- **Weighted Signed-`C_4` Two-Site `g_beta(1/2)` Kill at `c = 1/2, q0 = q1 = 1/2`
(`weightedSignedC4_beta_twoSite_kill_gbeta_c_half`):**
Seals the exact `c = 1/2, x0 + x1 = 0` (`q0 = q1 = 1/2`) subcase on `Hc = weightedSignedC4H (3/5) (4/5)`
for the equal-weight `(β)` witness `g_beta(1/2)` (`V0 = blockDiag2(1, Y), W = blockDiag2(Y, Y)`)
against ANY active site-`B` gate `h` with `Fh.Wᴴ * Hc * Fh.W = σ • Hc` via off-diagonal `N_dag(0, 1)`,
which evaluates to `-x0 • W` with `(0, 1)` entry `i * x0 ≠ 0` while `Hc 0 1 = 0`! -/
theorem weightedSignedC4_beta_twoSite_kill_gbeta_c_half
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (e : Fin 4 ≃ (Qubit × B))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_eq : H.submatrix e e = weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ))
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (s2 : ℝ) (hs2 : s2 ^ 2 = 1 / 2)
    (hB00 : (gBlk g 0 0).submatrix e e = (s2 : ℂ) • blockDiag2 1 matY2)
    (hB10 : (gBlk g 1 0).submatrix e e = (s2 : ℂ) • (blockDiag2 1 matY2 * weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)))
    (hB01 : (gBlk g 0 1).submatrix e e = (-(s2 : ℂ)) • (blockDiag2 1 matY2 * weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ) * blockDiag2 matY2 matY2))
    (hB11 : (gBlk g 1 1).submatrix e e = (s2 : ℂ) • (blockDiag2 1 matY2 * blockDiag2 matY2 matY2))
    (Fh : ActiveSliceFormGen H h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hFhW : Fh.Wᴴ * H * Fh.W = (σ : ℂ) • H) :
    False := by
  let Hc := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
  have hNe : H ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun hH_eq 0) 2
    simp only [h0, Matrix.submatrix_apply, Matrix.zero_apply, weightedSignedC4H] at h1
    norm_num at h1
  have hHc_herm : Hc.IsHermitian := weightedSignedC4H_herm (3 / 5) (4 / 5)
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have h1 := congrFun (congrFun hHc_herm.eq (e.symm i)) (e.symm j)
    dsimp only [Hc] at h1
    rw [← hH_eq] at h1
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h1
  have hH_sq : H * H = 1 := by
    ext i j
    have h1 := congrFun (congrFun hHc_sq (e.symm i)) (e.symm j)
    dsimp only [Hc] at h1
    rw [← hH_eq] at h1
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq] at h1
    have hSum : ∑ k : Fin 4, H i (e k) * H (e k) j = ∑ k : Qubit × B, H i k * H k j :=
      Equiv.sum_comp e (fun k => H i k * H k j)
    rw [hSum] at h1
    simpa [Matrix.one_apply] using h1
  let x0 : ℝ := w (0, 0) - σ * w (0, 1)
  let x1 : ℝ := w (1, 0) - σ * w (1, 1)
  have hx_ne : x0 ≠ 0 ∨ x1 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    rcases hAll0 with ⟨hx0, hx1⟩
    rcases hσ with rfl | rfl
    · have h0 : w (0, 0) = w (0, 1) := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) = w (1, 1) := by dsimp [x1] at hx1; linarith
      have hB0_eq : B0 = (w (0, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 0 b1 0 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h0] at this ⊢ <;> exact this.symm
        · have hne : ((0 : Qubit), b1) ≠ ((0 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      have hB1_eq : B1 = (w (1, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 1 b1 1 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h1] at this ⊢ <;> exact this.symm
        · have hne : ((1 : Qubit), b1) ≠ ((1 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      by_cases hw0 : w (0, 0) = 0
      · have hB0z : B0 = 0 := by rw [hB0_eq, hw0, Complex.ofReal_zero, zero_smul]
        exact one_ne_zero (hIndep 1 0 (by rw [hB0z, smul_zero, zero_smul, add_zero])).1
      · have hDep := hIndep (w (1, 0) : ℂ) (-(w (0, 0) : ℂ)) (by
          rw [hB0_eq, hB1_eq, smul_smul, smul_smul, ← add_smul]
          have : (w (1, 0) : ℂ) * (w (0, 0) : ℂ) + -(w (0, 0) : ℂ) * (w (1, 0) : ℂ) = 0 := by ring
          rw [this, zero_smul])
        exact hw0 (by exact_mod_cast neg_eq_zero.mp hDep.2)
    · have h0 : w (0, 0) + w (0, 1) = 0 := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) + w (1, 1) = 0 := by dsimp [x1] at hx1; linarith
      have hp0_eq : (p0 : ℂ) = (w (0, 0) : ℂ) + (w (0, 1) : ℂ) := by
        have := hMargA 0 0; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp1_eq : (p1 : ℂ) = (w (1, 0) : ℂ) + (w (1, 1) : ℂ) := by
        have := hMargA 1 1; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp0z : p0 = 0 := by exact_mod_cast (by rw [hp0_eq]; exact_mod_cast h0 : (p0 : ℂ) = 0)
      have hp1z : p1 = 0 := by exact_mod_cast (by rw [hp1_eq]; exact_mod_cast h1 : (p1 : ℂ) = 0)
      linarith
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2ShiftedAndR2Close.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hX0 : (w (0, 0) : ℂ) • H - (w (0, 1) : ℂ) • (Fh.Wᴴ * H * Fh.W) = (x0 : ℂ) • H := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • H - (w (1, 1) : ℂ) • (Fh.Wᴴ * H * Fh.W) = (x1 : ℂ) • H := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hSubAdd : ∀ X Y : CMatrix (Qubit × B) (Qubit × B),
      (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := fun _ _ => rfl
  have hSubSmul : ∀ (c : ℂ) (X : CMatrix (Qubit × B) (Qubit × B)),
      (c • X).submatrix e e = c • X.submatrix e e := fun _ _ => rfl
  have hSubMul : ∀ X Y : CMatrix (Qubit × B) (Qubit × B),
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e := fun X Y => by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e (fun k => X (e i) k * Y k (e j))).symm
  have hSubCT : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (Xᴴ).submatrix e e = (X.submatrix e e)ᴴ := fun X => by
    ext i j; simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hSubL : ∀ X : CMatrix (Qubit × B) (Qubit × B), InStrictB2L H X → InStrictB2L Hc (X.submatrix e e) := by
    intro X ⟨d, α, hEq⟩
    refine ⟨d ∘ e, α, ?_⟩
    dsimp only [Hc]; rw [← hH_eq, hEq]; ext i j
    by_cases h : i = j <;> simp [h]
  -- Extract BOTH `N_dag(0, 0)` (kills `x0 + x1 ≠ 0`) AND `N_dag(0, 1)` (kills `x0 - x1 ≠ 0`, i.e., `x0 + x1 = 0`!)
  have hN00_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh H hH_herm hH_sq Fh hipB 0 0
  have hN01_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh H hH_herm hH_sq Fh hipB 1 0
  dsimp only at hN00_L hN01_L
  rw [hX0, hX1] at hN00_L hN01_L
  have hN00_c := hSubL _ hN00_L
  have hN01_c := hSubL _ hN01_L
  have hs2C : ((s2 : ℂ) * (s2 : ℂ)) = (1 / 2 : ℂ) := by
    have : ((s2 ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hs2
    push_cast at this; simpa [sq] using this
  let V0c := blockDiag2 (1 : CMatrix Qubit Qubit) matY2
  let Wc := blockDiag2 matY2 matY2
  have hN00_mat : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 0 0 +
      (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 0 1).submatrix e e =
      (((x0 + x1 : ℝ) : ℂ) / 2) • (V0c * Hc * V0cᴴ) := by
    have h1 : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 0 0 +
        (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 0 1).submatrix e e =
        (x0 : ℂ) • (((s2 : ℂ) • V0c) * Hc * ((s2 : ℂ) • V0c)ᴴ) +
        (x1 : ℂ) • (((s2 : ℂ) • (V0c * Hc)) * Hc * ((s2 : ℂ) • (V0c * Hc))ᴴ) := by
      simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, hSubAdd, hSubSmul, hSubMul, hSubCT, hB00, hB10, hH_eq, V0c, Hc]
    have hE2 : (V0c * Hc) * Hc * (V0c * Hc)ᴴ = V0c * Hc * V0cᴴ := by
      simp only [Matrix.conjTranspose_mul, hHc_herm.eq, Matrix.mul_assoc, hHc_sq, Matrix.mul_one]
    rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
      Complex.conj_ofReal, hE2]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination ((V0c * Hc * V0cᴴ) i j * ((x0 : ℂ) + (x1 : ℂ))) * hs2C
  by_cases hSum : x0 + x1 ≠ 0
  · -- `N_dag(0, 0) ∈ L_Hc` compares `(0, 2)` and `(0, 3)`:
    -- `(V0c * Hc * V0cᴴ) 0 2 = (4/5) * I`, `(0, 3) = -(3/5) * I`, while `Hc 0 2 = 3/5, Hc 0 3 = 4/5`!
    have hV02 : (V0c * Hc * V0cᴴ) 0 2 = (4 / 5 : ℂ) * Complex.I := by
      simp [V0c, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    have hV03 : (V0c * Hc * V0cᴴ) 0 3 = -(3 / 5 : ℂ) * Complex.I := by
      simp [V0c, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    rcases hN00_c with ⟨dd, α, hEq⟩
    rw [hN00_mat] at hEq
    have h02 := congrFun (congrFun hEq 0) 2
    have h03 := congrFun (congrFun hEq 0) 3
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      hV02, hV03, Hc, weightedSignedC4H, Fin.isValue] at h02 h03
    have hCont : (((x0 + x1 : ℝ) : ℂ) * Complex.I) = 0 := by
      have h02' : ((x0 + x1 : ℝ) : ℂ) / 2 * ((4 / 5 : ℂ) * Complex.I) = α * (3 / 5 : ℂ) := by
        simpa using h02
      have h03' : ((x0 + x1 : ℝ) : ℂ) / 2 * (-(3 / 5 : ℂ) * Complex.I) = α * (4 / 5 : ℂ) := by
        simpa using h03
      linear_combination (8 / 5 : ℂ) * h02' - (6 / 5 : ℂ) * h03'
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hSum) Complex.I_ne_zero) hCont
  · -- `x0 + x1 = 0` (`x1 = -x0, x0 ≠ 0`): `N_dag(0, 1)` entry `(0, 1)` is `(x0 - x1) * I / 2 ≠ 0` while `Hc 0 1 = 0`!
    push_neg at hSum
    have hx0_ne : x0 ≠ 0 := by rcases hx_ne with h | h; exact h; intro h0; apply h; linarith
    have hN01_mat : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 1 0 +
        (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 1 1).submatrix e e =
        (-((x0 : ℂ) / 2)) • (V0c * Hc * (V0c * Hc * Wc)ᴴ) +
        ((x1 : ℂ) / 2) • ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) := by
      have h1 : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 1 0 +
          (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 1 1).submatrix e e =
          (x0 : ℂ) • (((s2 : ℂ) • V0c) * Hc * ((-(s2 : ℂ)) • (V0c * Hc * Wc))ᴴ) +
          (x1 : ℂ) • (((s2 : ℂ) • (V0c * Hc)) * Hc * ((s2 : ℂ) • (V0c * Wc))ᴴ) := by
        simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
          Matrix.smul_mul, hSubAdd, hSubSmul, hSubMul, hSubCT, hB00, hB10, hB01, hB11, hH_eq, V0c, Wc, Hc]
      rw [h1]
      simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
        star_neg, Complex.conj_ofReal]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (-(x0 : ℂ) * (V0c * Hc * (V0c * Hc * Wc)ᴴ) i j +
        (x1 : ℂ) * ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) i j) * hs2C
    have hE1 : (V0c * Hc * (V0c * Hc * Wc)ᴴ) 0 1 = -Complex.I := by
      simp [V0c, Wc, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four,
        map_div₀, map_ofNat]
      apply Complex.ext <;> (simp; try norm_num)
    have hE2 : ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) 0 1 = -Complex.I := by
      have hSq : (V0c * Hc) * Hc * (V0c * Wc)ᴴ = V0c * (V0c * Wc)ᴴ := by
        rw [Matrix.mul_assoc V0c Hc Hc, hHc_sq, Matrix.mul_one]
      rw [hSq]
      simp [V0c, Wc, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]
    rcases hN01_c with ⟨dd, α, hEq⟩
    rw [hN01_mat] at hEq
    have h01 := congrFun (congrFun hEq 0) 1
    have hHc01 : Hc 0 1 = 0 := by simp [Hc, weightedSignedC4H]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      hE1, hE2, hHc01, mul_zero, add_zero] at h01
    have hZero : ((x0 - x1 : ℝ) : ℂ) * (Complex.I / 2) = 0 := by
      have h01' : -((x0 : ℂ) / 2) * -Complex.I + (x1 : ℂ) / 2 * -Complex.I = 0 := by simpa using h01
      push_cast; linear_combination h01'
    have hDiffNe : (x0 - x1 : ℝ) ≠ 0 := by intro h0; apply hx0_ne; linarith
    have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hDiffNe) hI2) hZero

set_option maxHeartbeats 800000 in
/-- **Arbitrary-`W` `(β)` Commutation Law (`nonbipartite_shifted_beta_V0_sym_forces_W_comm`):**
On ANY finite connected non-bipartite `H` (triangle `a - b - c - a`) and ANY diagonally shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), if an active `(β)` gate `g` satisfies
`F.V0 * G0 * F.V0ᴴ = ± G0` and `MAT(gᴴ)` (`g00 * g01ᴴ, g10 * g11ᴴ ∈ L_H`), then with **ZERO
prior assumption on `F.W`** (`F.W` need NOT commute or anticommute with `G0`), `F.Wᴴ` is **FORCED
to commute with `G0`** (`F.Wᴴ * G0 = G0 * F.Wᴴ`)!
Proof: Both `U01 = (c(1-c))^{-1/2} (g00 * g01ᴴ)` and `U11 = (c(1-c))^{-1/2} (g10 * g11ᴴ)` are
unitary elements of `L_H`, and satisfy `A * U01 * Aᴴ = -U11` where `A ∈ span{1, G0}` is a
non-scalar unitary (by `lagrange_det_ne_zero_of_ip_lt_one`). Classifying `U01, U11 ∈ L_H` and
applying `nonbipartite_shifted_poly_conj_diag_forces_scalar` forces `U01 ∈ span{1, G0}`, whence
`F.V0 * F.Wᴴ * F.V0ᴴ ∈ span{1, G0}`, so `F.Wᴴ * G0 = G0 * F.Wᴴ`! -/
theorem nonbipartite_shifted_beta_V0_sym_forces_W_comm
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hV0_sym : F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
               F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ)) :
    F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) = (Matrix.diagonal d0 + γ0 • H) * F.Wᴴ := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hBlk0 : ∀ a' : Qubit, gBlk g a' 0 = F.u0p a' • (F.V0 * Pp) + F.u0m a' • (F.V0 * Pm) := F.hBlk0
  have hBlk1 : ∀ a' : Qubit, gBlk g a' 1 =
      orthQubitVec F.u0p a' • (F.V0 * Pp * F.W) + orthQubitVec F.u0m a' • (F.V0 * Pm * F.W) := F.hBlk1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- Step 1: `c0 := ‖F.u0p 0‖^2 ∈ (0, 1)`, so all 4 amplitudes are nonzero.
  let c0 : ℝ := ‖F.u0p 0‖ ^ 2
  have hNormP : ‖F.u0p 0‖ ^ 2 + ‖F.u0p 1‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re F.hu0p
    simpa [vecIP, Fin.sum_univ_two, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using h1
  have hNormM : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re F.hu0m
    simpa [vecIP, Fin.sum_univ_two, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using h1
  have hBeta1 : ‖F.u0p 1‖ ^ 2 = ‖F.u0m 1‖ ^ 2 := by linarith
  have hc0_pos : 0 < c0 := by
    by_contra hle; push_neg at hle
    have hc0z : ‖F.u0p 0‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hp0z : F.u0p 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc0z)
    have hm0z : F.u0m 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hBeta.symm.trans hc0z))
    have hp1 : ‖F.u0p 1‖ = 1 := by
      have : ‖F.u0p 1‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (F.u0p 1)]
    have hm1 : ‖F.u0m 1‖ = 1 := by
      have : ‖F.u0m 1‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (F.u0m 1)]
    have hIP1 : ‖vecIP F.u0p F.u0m‖ = 1 := by
      simp [vecIP, Fin.sum_univ_two, hp0z, hm0z, hp1, hm1]
    linarith
  have hc1_pos : 0 < 1 - c0 := by
    by_contra hle; push_neg at hle
    have hc1z : ‖F.u0p 1‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have hp1z : F.u0p 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc1z)
    have hm1z : F.u0m 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hBeta1.symm.trans hc1z))
    have hp0 : ‖F.u0p 0‖ = 1 := by
      have : ‖F.u0p 0‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (F.u0p 0)]
    have hm0 : ‖F.u0m 0‖ = 1 := by
      have : ‖F.u0m 0‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (F.u0m 0)]
    have hIP1 : ‖vecIP F.u0p F.u0m‖ = 1 := by
      simp [vecIP, Fin.sum_univ_two, hp1z, hm1z, hp0, hm0]
    linarith
  have hp0_ne : F.u0p 0 ≠ 0 := fun h0 => by simp [c0, h0] at hc0_pos
  have hm0_ne : F.u0m 0 ≠ 0 := fun h0 => by
    have : c0 = 0 := by simp [c0, hBeta, h0]
    linarith
  have hp1_ne : F.u0p 1 ≠ 0 := fun h0 => by
    have : ‖F.u0p 1‖ ^ 2 = 0 := by simp [h0]
    linarith
  have hm1_ne : F.u0m 1 ≠ 0 := fun h0 => by
    have : ‖F.u0m 1‖ ^ 2 = 0 := by simp [h0]
    linarith
  -- Step 2: `U01 := s⁻¹ • (g00 * g01ᴴ)` and `U11 := s⁻¹ • (g10 * g11ᴴ)` are unitary in `L_H`.
  let s : ℝ := Real.sqrt (c0 * (1 - c0))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hc0_pos hc1_pos)
  have hs_sq : s * s = c0 * (1 - c0) := Real.mul_self_sqrt (le_of_lt (mul_pos hc0_pos hc1_pos))
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
  have hup0_sq : F.u0p 0 * star (F.u0p 0) = (c0 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hum0_sq : F.u0m 0 * star (F.u0m 0) = (c0 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hBeta]
  have hup1_sq : F.u0p 1 * star (F.u0p 1) = ((1 - c0 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖F.u0p 1‖ ^ 2 = 1 - c0 := by linarith
    rw [this]
  have hum1_sq : F.u0m 1 * star (F.u0m 1) = ((1 - c0 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖F.u0m 1‖ ^ 2 = 1 - c0 := by linarith
    rw [this]
  -- Clean quadratic helpers for `a • (V0 * Pp) + b • (V0 * Pm)` and `a • (V0 * Pp * W) + b • (V0 * Pm * W)`:
  have hQuadR : ∀ (a1 b1 : ℂ),
      (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ =
      (a1 * star a1) • (F.V0 * Pp * F.V0ᴴ) + (b1 * star b1) • (F.V0 * Pm * F.V0ᴴ) := fun a1 b1 => by
    have h1 : (F.V0 * Pp) * (F.V0 * Pp)ᴴ = F.V0 * Pp * F.V0ᴴ := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp Pp, hPp2]
    have h2 : (F.V0 * Pm) * (F.V0 * Pm)ᴴ = F.V0 * Pm * F.V0ᴴ := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm Pm, hPm2]
    have h3 : (F.V0 * Pp) * (F.V0 * Pm)ᴴ = 0 := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : (F.V0 * Pm) * (F.V0 * Pp)ᴴ = 0 := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm Pp, hPmPp, Matrix.zero_mul, Matrix.mul_zero]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3, h4, smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_comm (star a1) a1, mul_comm (star b1) b1]
  have hQuadL : ∀ (a1 b1 : ℂ),
      (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) =
      (a1 * star a1) • Pp + (b1 * star b1) • Pm := fun a1 b1 => by
    have h1 : (F.V0 * Pp)ᴴ * (F.V0 * Pp) = Pp := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPp2]
    have h2 : (F.V0 * Pm)ᴴ * (F.V0 * Pm) = Pm := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPm2]
    have h3 : (F.V0 * Pp)ᴴ * (F.V0 * Pm) = 0 := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPpPm]
    have h4 : (F.V0 * Pm)ᴴ * (F.V0 * Pp) = 0 := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPmPp]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3, h4, smul_zero, add_zero, zero_add, smul_smul]
  have hQuadWR : ∀ (a1 b1 : ℂ),
      (a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W)) * (a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W))ᴴ =
      (a1 * star a1) • (F.V0 * Pp * F.V0ᴴ) + (b1 * star b1) • (F.V0 * Pm * F.V0ᴴ) := fun a1 b1 => by
    have hF : a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W) =
        (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * F.W := by
      simp only [Matrix.add_mul, Matrix.smul_mul]
    rw [hF, Matrix.conjTranspose_mul]
    calc (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * F.W * (F.Wᴴ * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ)
        = (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * (F.W * F.Wᴴ) * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ := by
            rw [F.hW_r, Matrix.mul_one]
      _ = (a1 * star a1) • (F.V0 * Pp * F.V0ᴴ) + (b1 * star b1) • (F.V0 * Pm * F.V0ᴴ) := hQuadR a1 b1
  have hQuadWL : ∀ (a1 b1 : ℂ),
      (a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W))ᴴ * (a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W)) =
      F.Wᴴ * ((a1 * star a1) • Pp + (b1 * star b1) • Pm) * F.W := fun a1 b1 => by
    have hF : a1 • (F.V0 * Pp * F.W) + b1 • (F.V0 * Pm * F.W) =
        (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * F.W := by
      simp only [Matrix.add_mul, Matrix.smul_mul]
    rw [hF, Matrix.conjTranspose_mul]
    calc F.Wᴴ * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ * ((a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm)) * F.W)
        = F.Wᴴ * ((a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))ᴴ * (a1 • (F.V0 * Pp) + b1 • (F.V0 * Pm))) * F.W := by
            simp only [Matrix.mul_assoc]
      _ = F.Wᴴ * ((a1 * star a1) • Pp + (b1 * star b1) • Pm) * F.W := by rw [hQuadL a1 b1]
  have hVPpPm : F.V0 * Pp * F.V0ᴴ + F.V0 * Pm * F.V0ᴴ = 1 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hSumP, Matrix.mul_one, F.hV0_r]
  have hg00_r : gBlk g 0 0 * (gBlk g 0 0)ᴴ = (c0 : ℂ) • (1 : CMatrix M M) := by
    rw [hBlk0 0, hQuadR, hup0_sq, hum0_sq, ← smul_add, hVPpPm]
  have hg00_l : (gBlk g 0 0)ᴴ * gBlk g 0 0 = (c0 : ℂ) • (1 : CMatrix M M) := by
    rw [hBlk0 0, hQuadL, hup0_sq, hum0_sq, ← smul_add, hSumP]
  have hg10_r : gBlk g 1 0 * (gBlk g 1 0)ᴴ = ((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [hBlk0 1, hQuadR, hup1_sq, hum1_sq, ← smul_add, hVPpPm]
  have hg10_l : (gBlk g 1 0)ᴴ * gBlk g 1 0 = ((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [hBlk0 1, hQuadL, hup1_sq, hum1_sq, ← smul_add, hSumP]
  have hg01_l : (gBlk g 0 1)ᴴ * gBlk g 0 1 = ((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using hBlk1 0
    rw [h01, hQuadWL]
    have hp : -star (F.u0p 1) * star (-star (F.u0p 1)) = ((1 - c0 : ℝ) : ℂ) := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm (star (F.u0p 1)), hup1_sq]
    have hm : -star (F.u0m 1) * star (-star (F.u0m 1)) = ((1 - c0 : ℝ) : ℂ) := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm (star (F.u0m 1)), hum1_sq]
    rw [hp, hm, ← smul_add, hSumP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.hW_l]
  have hg01_r : gBlk g 0 1 * (gBlk g 0 1)ᴴ = ((1 - c0 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using hBlk1 0
    rw [h01, hQuadWR]
    have hp : -star (F.u0p 1) * star (-star (F.u0p 1)) = ((1 - c0 : ℝ) : ℂ) := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm (star (F.u0p 1)), hup1_sq]
    have hm : -star (F.u0m 1) * star (-star (F.u0m 1)) = ((1 - c0 : ℝ) : ℂ) := by
      simp only [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm (star (F.u0m 1)), hum1_sq]
    rw [hp, hm, ← smul_add, hVPpPm]
  have hg11_l : (gBlk g 1 1)ᴴ * gBlk g 1 1 = (c0 : ℂ) • (1 : CMatrix M M) := by
    have h11 : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using hBlk1 1
    rw [h11, hQuadWL]
    have hp : star (F.u0p 0) * star (star (F.u0p 0)) = (c0 : ℂ) := by
      rw [star_star, mul_comm, hup0_sq]
    have hm : star (F.u0m 0) * star (star (F.u0m 0)) = (c0 : ℂ) := by
      rw [star_star, mul_comm, hum0_sq]
    rw [hp, hm, ← smul_add, hSumP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, F.hW_l]
  have hg11_r : gBlk g 1 1 * (gBlk g 1 1)ᴴ = (c0 : ℂ) • (1 : CMatrix M M) := by
    have h11 : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using hBlk1 1
    rw [h11, hQuadWR]
    have hp : star (F.u0p 0) * star (star (F.u0p 0)) = (c0 : ℂ) := by
      rw [star_star, mul_comm, hup0_sq]
    have hm : star (F.u0m 0) * star (star (F.u0m 0)) = (c0 : ℂ) := by
      rw [star_star, mul_comm, hum0_sq]
    rw [hp, hm, ← smul_add, hVPpPm]
  let U01 : CMatrix M M := ((s : ℂ)⁻¹) • (gBlk g 0 0 * (gBlk g 0 1)ᴴ)
  let U11 : CMatrix M M := ((s : ℂ)⁻¹) • (gBlk g 1 0 * (gBlk g 1 1)ᴴ)
  have hU01_L : InStrictB2L H U01 := inStrictB2L_smul _ hRow01_L
  have hU11_L : InStrictB2L H U11 := inStrictB2L_smul _ hRow11_L
  have hScalarCancel : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((c0 : ℂ) * ((1 - c0 : ℝ) : ℂ)) = 1 := by
    have h1 : (s : ℂ) * (s : ℂ) = (c0 : ℂ) * ((1 - c0 : ℝ) : ℂ) := by exact_mod_cast hs_sq
    rw [← h1]; field_simp [hsC_ne]
  have hU01_l : U01ᴴ * U01 = 1 := by
    simp only [U01, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gBlk g 0 0)ᴴ (gBlk g 0 0), hg00_l, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hg01_r, smul_smul, smul_smul]
    have h1 : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (c0 : ℂ) * ((1 - c0 : ℝ) : ℂ) = 1 := by
      linear_combination hScalarCancel
    rw [h1, one_smul]
  have hU01_r : U01 * U01ᴴ = 1 := by
    simp only [U01, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gBlk g 0 1)ᴴ (gBlk g 0 1), hg01_l, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hg00_r, smul_smul, smul_smul]
    have h1 : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((1 - c0 : ℝ) : ℂ) * (c0 : ℂ) = 1 := by
      linear_combination hScalarCancel
    rw [h1, one_smul]
  have hU11_l : U11ᴴ * U11 = 1 := by
    simp only [U11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gBlk g 1 0)ᴴ (gBlk g 1 0), hg10_l, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hg11_r, smul_smul, smul_smul]
    have h1 : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((1 - c0 : ℝ) : ℂ) * (c0 : ℂ) = 1 := by
      linear_combination hScalarCancel
    rw [h1, one_smul]
  have hU11_r : U11 * U11ᴴ = 1 := by
    simp only [U11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gBlk g 1 1)ᴴ (gBlk g 1 1), hg11_l, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hg10_r, smul_smul, smul_smul]
    have h1 : (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * (c0 : ℂ) * ((1 - c0 : ℝ) : ℂ) = 1 := by
      linear_combination hScalarCancel
    rw [h1, one_smul]
  -- Step 3: Using `F.V0 * G0 * F.V0ᴴ = sV • G0`, relate `U11 = -A * U01 * Aᴴ` for non-scalar unitary `A ∈ span{1, G0}`!
  have hMain : ∀ (sV : ℂ), (sV = 1 ∨ sV = -1) → F.V0 * G0 * F.V0ᴴ = sV • G0 → F.Wᴴ * G0 = G0 * F.Wᴴ := by
    intro sV hsV hV0G
    let Q0 : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 + sV • G0)
    let Q1 : CMatrix M M := ((1 / 2 : ℝ) : ℂ) • (1 - sV • G0)
    have hsV_sq : sV * sV = 1 := by rcases hsV with rfl | rfl <;> norm_num
    have hQ0_case : (sV = 1 ∧ Q0 = Pp ∧ Q1 = Pm) ∨ (sV = -1 ∧ Q0 = Pm ∧ Q1 = Pp) := by
      rcases hsV with rfl | rfl
      · left; refine ⟨rfl, ?_, ?_⟩ <;> (ext i j; simp [Q0, Q1, Pp, Pm, invSectorP])
      · right; refine ⟨rfl, ?_, ?_⟩
        · ext i j; simp [Q0, Pm, invSectorP, sub_eq_add_neg]
        · ext i j; simp [Q1, Pp, invSectorP, sub_neg_eq_add]
    have hQ0_h : Q0ᴴ = Q0 := by rcases hQ0_case with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> rw [h0] <;> assumption
    have hQ1_h : Q1ᴴ = Q1 := by rcases hQ0_case with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [h1] <;> assumption
    have hQ0_2 : Q0 * Q0 = Q0 := by rcases hQ0_case with ⟨_, h0, _⟩ | ⟨_, h0, _⟩ <;> rw [h0] <;> assumption
    have hQ1_2 : Q1 * Q1 = Q1 := by rcases hQ0_case with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> rw [h1] <;> assumption
    have hQ01 : Q0 * Q1 = 0 := by rcases hQ0_case with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> rw [h0, h1] <;> assumption
    have hQ10 : Q1 * Q0 = 0 := by rcases hQ0_case with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> rw [h0, h1] <;> assumption
    have hQSum : Q0 + Q1 = 1 := by
      rcases hQ0_case with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
      · rw [h0, h1]; exact hSumP
      · rw [h0, h1, add_comm]; exact hSumP
    have hVQ0 : F.V0 * Pp = Q0 * F.V0 := by
      have h1 : F.V0 * G0 = sV • G0 * F.V0 := by
        calc F.V0 * G0 = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          _ = sV • G0 * F.V0 := by rw [hV0G]
      simp only [Pp, Q0, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, h1]
    have hVQ1 : F.V0 * Pm = Q1 * F.V0 := by
      have h1 : F.V0 * G0 = sV • G0 * F.V0 := by
        calc F.V0 * G0 = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
          _ = sV • G0 * F.V0 := by rw [hV0G]
      simp only [Pm, Q1, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, h1]
    have hQ0V : Pp * F.V0ᴴ = F.V0ᴴ * Q0 := by
      have h1 := congrArg Matrix.conjTranspose hVQ0
      simpa [Matrix.conjTranspose_mul, hPp_h, hQ0_h] using h1
    have hQ1V : Pm * F.V0ᴴ = F.V0ᴴ * Q1 := by
      have h1 := congrArg Matrix.conjTranspose hVQ1
      simpa [Matrix.conjTranspose_mul, hPm_h, hQ1_h] using h1
    let K : CMatrix M M := F.V0 * F.Wᴴ * F.V0ᴴ
    let Da : CMatrix M M := F.u0p 0 • Q0 + F.u0m 0 • Q1
    let Db : CMatrix M M := (-F.u0p 1) • Q0 + (-F.u0m 1) • Q1
    let Da' : CMatrix M M := F.u0p 1 • Q0 + F.u0m 1 • Q1
    have hM01_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ = Da * K * Db := by
      have h00 : gBlk g 0 0 = Da * F.V0 := by
        rw [hBlk0 0, hVQ0, hVQ1]; simp [Da, Matrix.add_mul]
      have h01H : (gBlk g 0 1)ᴴ = F.Wᴴ * F.V0ᴴ * Db := by
        have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using hBlk1 0
        rw [h01]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_neg, star_star, Matrix.mul_assoc, hQ0V, hQ1V]
        simp [Db, Matrix.mul_add]
      rw [h00, h01H]; simp [K, Matrix.mul_assoc]
    have hM11_eq : gBlk g 1 0 * (gBlk g 1 1)ᴴ = Da' * K * Da := by
      have h10 : gBlk g 1 0 = Da' * F.V0 := by
        rw [hBlk0 1, hVQ0, hVQ1]; simp [Da', Matrix.add_mul]
      have h11H : (gBlk g 1 1)ᴴ = F.Wᴴ * F.V0ᴴ * Da := by
        have h11 : gBlk g 1 1 = star (F.u0p 0) • (F.V0 * Pp * F.W) + star (F.u0m 0) • (F.V0 * Pm * F.W) := by
          simpa [orthQubitVec] using hBlk1 1
        rw [h11]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, star_star, Matrix.mul_assoc, hQ0V, hQ1V]
        simp [Da, Matrix.mul_add]
      rw [h10, h11H]; simp [K, Matrix.mul_assoc]
    -- Construct non-scalar unitary `A = αp • Q0 + αm • Q1` with `A * U01 * Aᴴ = -U11`!
    let r : ℝ := Real.sqrt (c0 / (1 - c0))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc0_pos hc1_pos)
    have hr_sq : r * r = c0 / (1 - c0) := Real.mul_self_sqrt (le_of_lt (div_pos hc0_pos hc1_pos))
    have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    let αp : ℂ := (r : ℂ) * (F.u0p 1 / F.u0p 0)
    let αm : ℂ := (r : ℂ) * (F.u0m 1 / F.u0m 0)
    have hαp_unit : star αp * αp = 1 := by
      have h1 : (r : ℂ) * (r : ℂ) = (c0 : ℂ) / ((1 - c0 : ℝ) : ℂ) := by exact_mod_cast hr_sq
      have h2 : star (F.u0p 1) * F.u0p 1 = ((1 - c0 : ℝ) : ℂ) := by rw [mul_comm]; exact hup1_sq
      have h3 : star (F.u0p 0) * F.u0p 0 = (c0 : ℂ) := by rw [mul_comm]; exact hup0_sq
      have h1c0_ne : ((1 - c0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc1_pos)
      have hc0_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
      have hStep : star αp * αp =
          ((r : ℂ) * (r : ℂ)) * ((star (F.u0p 1) * F.u0p 1) / (star (F.u0p 0) * F.u0p 0)) := by
        simp only [αp, star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hStep, h1, h2, h3]; field_simp [h1c0_ne, hc0_ne]
    have hαm_unit : star αm * αm = 1 := by
      have h1 : (r : ℂ) * (r : ℂ) = (c0 : ℂ) / ((1 - c0 : ℝ) : ℂ) := by exact_mod_cast hr_sq
      have h2 : star (F.u0m 1) * F.u0m 1 = ((1 - c0 : ℝ) : ℂ) := by rw [mul_comm]; exact hum1_sq
      have h3 : star (F.u0m 0) * F.u0m 0 = (c0 : ℂ) := by rw [mul_comm]; exact hum0_sq
      have h1c0_ne : ((1 - c0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc1_pos)
      have hc0_ne : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc0_pos)
      have hStep : star αm * αm =
          ((r : ℂ) * (r : ℂ)) * ((star (F.u0m 1) * F.u0m 1) / (star (F.u0m 0) * F.u0m 0)) := by
        simp only [αm, star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hStep, h1, h2, h3]; field_simp [h1c0_ne, hc0_ne]
    have hα_ne : αp ≠ αm := by
      intro hEq
      have h1 : F.u0p 1 / F.u0p 0 = F.u0m 1 / F.u0m 0 := mul_left_cancel₀ hrC_ne hEq
      have hDet : F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1 = 0 := by
        have := (div_eq_div_iff hp0_ne hm0_ne).mp h1
        linear_combination this
      exact lagrange_det_ne_zero_of_ip_lt_one F.u0p F.u0m F.hu0p F.hu0m hAct hDet
    have hαp_star : star αp = (r : ℂ)⁻¹ * (F.u0p 0 / F.u0p 1) := by
      have hne : αp ≠ 0 := mul_ne_zero hrC_ne (div_ne_zero hp1_ne hp0_ne)
      apply mul_right_cancel₀ hne
      rw [hαp_unit]; dsimp only [αp]; field_simp [hrC_ne, hp0_ne, hp1_ne]
    have hαm_star : star αm = (r : ℂ)⁻¹ * (F.u0m 0 / F.u0m 1) := by
      have hne : αm ≠ 0 := mul_ne_zero hrC_ne (div_ne_zero hm1_ne hm0_ne)
      apply mul_right_cancel₀ hne
      rw [hαm_unit]; dsimp only [αm]; field_simp [hrC_ne, hm0_ne, hm1_ne]
    let A : CMatrix M M := αp • Q0 + αm • Q1
    have hADa : A * Da = (r : ℂ) • Da' := by
      simp only [A, Da, Da', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul]
      have h1 : F.u0p 0 * αp = (r : ℂ) * F.u0p 1 := by dsimp only [αp]; field_simp [hp0_ne]
      have h2 : F.u0m 0 * αm = (r : ℂ) * F.u0m 1 := by dsimp only [αm]; field_simp [hm0_ne]
      rw [h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
    have hDbAH : Db * Aᴴ = (-(r : ℂ)⁻¹) • Da := by
      simp only [A, Db, Da, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hQ0_h, hQ1_h,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul]
      have h1 : star αp * (-F.u0p 1) = (-(r : ℂ)⁻¹) * F.u0p 0 := by
        rw [hαp_star]; field_simp [hp1_ne]
      have h2 : star αm * (-F.u0m 1) = (-(r : ℂ)⁻¹) * F.u0m 0 := by
        rw [hαm_star]; field_simp [hm1_ne]
      rw [h1, h2, ← smul_smul, ← smul_smul, ← smul_add]
    have hAU01AH : A * U01 * Aᴴ = -U11 := by
      simp only [U01, U11, Matrix.mul_smul, Matrix.smul_mul, hM01_eq, hM11_eq]
      calc (s : ℂ)⁻¹ • (A * (Da * K * Db) * Aᴴ)
          = (s : ℂ)⁻¹ • ((A * Da) * K * (Db * Aᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (s : ℂ)⁻¹ • (((r : ℂ) • Da') * K * ((-(r : ℂ)⁻¹) • Da)) := by rw [hADa, hDbAH]
        _ = (s : ℂ)⁻¹ • (((-(r : ℂ)⁻¹) * (r : ℂ)) • (Da' * K * Da)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = -((s : ℂ)⁻¹ • (Da' * K * Da)) := by
            rw [neg_mul, inv_mul_cancel₀ hrC_ne, neg_smul, one_smul, smul_neg]
    -- Show `U01` commutes with `G0`!
    have hU01_comm : U01 * G0 = G0 * U01 := by
      have hClass01 := nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn
        a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq U01 hU01_l hU01_r hU01_L
      rcases hClass01 with ⟨d1, hd1⟩ | ⟨c1, c2, hU01_poly, _, _⟩
      · -- `U01 = diag(d1)`: classify `U11 = -A * diag(d1) * Aᴴ`!
        have hClass11 := nonbipartite_shifted_unitary_in_L_classification H hH hDiag hConn
          a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq U11 hU11_l hU11_r hU11_L
        have hd1_const : ∀ i j : M, d1 i = d1 j := by
          have hA_poly : A = ((αp + αm) / 2) • (1 : CMatrix M M) + (((αp - αm) / 2) * sV) • G0 := by
            simp only [A, Q0, Q1, smul_add, smul_sub, smul_smul]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
          have hbA_ne : ((αp - αm) / 2) * sV ≠ 0 :=
            mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hα_ne) (by norm_num))
              (by rcases hsV with rfl | rfl <;> norm_num)
          have hAl : Aᴴ * A = 1 := by
            simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hQ0_h, hQ1_h,
              Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul]
            rw [mul_comm αp, hαp_unit, mul_comm αm, hαm_unit, one_smul, one_smul, hQSum]
          have hAr : A * Aᴴ = 1 := by
            simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hQ0_h, hQ1_h,
              Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul,
              hαp_unit, hαm_unit, one_smul, hQSum]
          rcases hClass11 with ⟨d2, hd2⟩ | ⟨e1, e2, hU11_poly, _, _⟩
          · -- `A * diag(d1) * Aᴴ = diag(-d2)` ⇒ `A * diag(d1) = diag(-d2) * A`: apply `nonbipartite_shifted_poly_conj_diag_forces_scalar`!
            have hDiagEq : A * Matrix.diagonal d1 * Aᴴ = Matrix.diagonal (fun i => -d2 i) := by
              rw [← hd1, hAU01AH, hd2]; ext i j; by_cases h : i = j <;> simp [h]
            have hMulEq : A * Matrix.diagonal d1 = Matrix.diagonal (fun i => -d2 i) * A := by
              calc A * Matrix.diagonal d1 = (A * Matrix.diagonal d1) * (Aᴴ * A) := by rw [hAl, Matrix.mul_one]
                _ = (A * Matrix.diagonal d1 * Aᴴ) * A := by simp only [Matrix.mul_assoc]
                _ = Matrix.diagonal (fun i => -d2 i) * A := by rw [hDiagEq]
            have hConst := nonbipartite_shifted_poly_conj_diag_forces_scalar H hH hDiag hConn
              a b c hab hbc hca d0 γ0 hγ0 ((αp + αm) / 2) (((αp - αm) / 2) * sV) hbA_ne
              d1 (fun i => -d2 i) (by rw [← hA_poly]; exact hMulEq)
            intro i j; rw [hConst i, hConst j]
          · -- `U11 = e1 • Pp + e2 • Pm`: then `diag(d1) = -Aᴴ * U11 * A` is in `span{1, G0}`, so scalar!
            change U11 = e1 • Pp + e2 • Pm at hU11_poly
            have hPolyDiag : Matrix.diagonal d1 = ((-e1) • Pp + (-e2) • Pm) := by
              have hAcommU : A * U11 = U11 * A := by
                have hGPp : G0 * Pp = Pp * G0 := by simp [Pp, invSectorP, Matrix.mul_add, Matrix.add_mul]
                have hGPm : G0 * Pm = Pm * G0 := by simp [Pm, invSectorP, Matrix.mul_sub, Matrix.sub_mul]
                rw [hA_poly, hU11_poly]
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, hGPp, hGPm]
                ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
              have h1 : Matrix.diagonal d1 = -U11 := by
                calc Matrix.diagonal d1 = Aᴴ * (A * Matrix.diagonal d1 * Aᴴ) * A := by
                      calc Matrix.diagonal d1 = (Aᴴ * A) * Matrix.diagonal d1 * (Aᴴ * A) := by
                            rw [hAl, Matrix.one_mul, Matrix.mul_one]
                        _ = Aᴴ * (A * Matrix.diagonal d1 * Aᴴ) * A := by simp only [Matrix.mul_assoc]
                  _ = Aᴴ * (-U11) * A := by rw [← hd1, hAU01AH]
                  _ = -(Aᴴ * (U11 * A)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
                  _ = -(Aᴴ * (A * U11)) := by rw [hAcommU]
                  _ = -U11 := by rw [← Matrix.mul_assoc, hAl, Matrix.one_mul]
              rw [h1, hU11_poly, neg_add, neg_smul, neg_smul]
            have heEq : e1 = e2 := by
              have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
              have hE := congrFun (congrFun hPolyDiag a) b
              simp only [Matrix.diagonal_apply, hab_ne, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
                Pp, Pm, invSectorP, Matrix.sub_apply, Matrix.one_apply, G0, smul_eq_mul, zero_add] at hE
              have hE' : (0 : ℂ) = ((-e1) * ((1 / 2 : ℂ) * (γ0 * H a b)) +
                  (-e2) * ((1 / 2 : ℂ) * -(γ0 * H a b))) := by
                simpa using hE
              have hFac : ((e2 - e1) / 2) * (γ0 * H a b) = 0 := by linear_combination -hE'
              rcases mul_eq_zero.mp hFac with h0 | h0
              · have : e2 - e1 = 0 := by linear_combination 2 * h0
                exact (sub_eq_zero.mp this).symm
              · exact absurd h0 (mul_ne_zero hγ0 hab)
            subst heEq
            have hSc : Matrix.diagonal d1 = (-e1) • (1 : CMatrix M M) := by
              rw [hPolyDiag, ← smul_add, hSumP]
            intro i j
            have hi := congrFun (congrFun hSc i) i
            have hj := congrFun (congrFun hSc j) j
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
              mul_one] at hi hj
            exact hi.trans hj.symm
        have hSc : U01 = d1 a • (1 : CMatrix M M) := by
          rw [hd1]; ext i j
          by_cases h : i = j
          · subst h; simp [hd1_const i a]
          · simp [h]
        rw [hSc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      · -- `U01 = c1 • Pp + c2 • Pm`: commutes with `G0` immediately!
        change U01 = c1 • Pp + c2 • Pm at hU01_poly
        have hGPp : Pp * G0 = G0 * Pp := by simp [Pp, invSectorP, Matrix.mul_add, Matrix.add_mul]
        have hGPm : Pm * G0 = G0 * Pm := by simp [Pm, invSectorP, Matrix.mul_sub, Matrix.sub_mul]
        rw [hU01_poly]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hGPp, hGPm]
    -- Step 4: `U01 * G0 = G0 * U01` ⇒ `M01 * G0 = G0 * M01` ⇒ `K * G0 = G0 * K` ⇒ `F.Wᴴ * G0 = G0 * F.Wᴴ`!
    have hM01_comm : (Da * K * Db) * G0 = G0 * (Da * K * Db) := by
      have h1 : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * G0 = G0 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
        have hU : (s : ℂ) • U01 = gBlk g 0 0 * (gBlk g 0 1)ᴴ := by
          simp only [U01, smul_smul, mul_inv_cancel₀ hsC_ne, one_smul]
        rw [← hU, Matrix.smul_mul, Matrix.mul_smul, hU01_comm]
      rwa [hM01_eq] at h1
    let Da_inv : CMatrix M M := (F.u0p 0)⁻¹ • Q0 + (F.u0m 0)⁻¹ • Q1
    let Db_inv : CMatrix M M := (-F.u0p 1)⁻¹ • Q0 + (-F.u0m 1)⁻¹ • Q1
    have hDa_l : Da_inv * Da = 1 := by
      simp only [Da_inv, Da, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul]
      rw [mul_inv_cancel₀ hp0_ne, mul_inv_cancel₀ hm0_ne, one_smul, one_smul, hQSum]
    have hDb_r : Db * Db_inv = 1 := by
      simp only [Db_inv, Db, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hQ0_2, hQ1_2, hQ01, hQ10, smul_zero, add_zero, zero_add, smul_smul]
      rw [inv_mul_cancel₀ (neg_ne_zero.mpr hp1_ne), inv_mul_cancel₀ (neg_ne_zero.mpr hm1_ne),
        one_smul, one_smul, hQSum]
    have hQ0G : Q0 * G0 = G0 * Q0 := by simp [Q0, Matrix.mul_add, Matrix.add_mul]
    have hQ1G : Q1 * G0 = G0 * Q1 := by simp [Q1, Matrix.mul_sub, Matrix.sub_mul]
    have hDaInvG : Da_inv * G0 = G0 * Da_inv := by
      simp only [Da_inv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hQ0G, hQ1G]
    have hDbInvG : Db_inv * G0 = G0 * Db_inv := by
      simp only [Db_inv, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hQ0G, hQ1G]
    have hK_comm : K * G0 = G0 * K := by
      have hK1 : Da_inv * (Da * K * Db) * Db_inv = K := by
        calc Da_inv * (Da * K * Db) * Db_inv
            = (Da_inv * Da) * K * (Db * Db_inv) := by simp only [Matrix.mul_assoc]
          _ = K := by rw [hDa_l, hDb_r, Matrix.one_mul, Matrix.mul_one]
      calc K * G0 = (Da_inv * (Da * K * Db) * Db_inv) * G0 := by rw [hK1]
        _ = Da_inv * (Da * K * Db) * (Db_inv * G0) := by simp only [Matrix.mul_assoc]
        _ = Da_inv * (Da * K * Db) * (G0 * Db_inv) := by rw [hDbInvG]
        _ = Da_inv * ((Da * K * Db) * G0) * Db_inv := by simp only [Matrix.mul_assoc]
        _ = Da_inv * (G0 * (Da * K * Db)) * Db_inv := by rw [hM01_comm]
        _ = (Da_inv * G0) * (Da * K * Db) * Db_inv := by simp only [Matrix.mul_assoc]
        _ = (G0 * Da_inv) * (Da * K * Db) * Db_inv := by rw [hDaInvG]
        _ = G0 * (Da_inv * (Da * K * Db) * Db_inv) := by simp only [Matrix.mul_assoc]
        _ = G0 * K := by rw [hK1]
    have hVhGV : F.V0ᴴ * G0 * F.V0 = sV • G0 := by
      calc F.V0ᴴ * G0 * F.V0 = sV • (F.V0ᴴ * (sV • G0) * F.V0) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsV_sq, one_smul]
        _ = sV • (F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) * F.V0) := by rw [hV0G]
        _ = sV • ((F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0)) := by simp only [Matrix.mul_assoc]
        _ = sV • G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    have h1 : F.Wᴴ * (sV • G0) = (sV • G0) * F.Wᴴ := by
      calc F.Wᴴ * (sV • G0) = F.Wᴴ * (F.V0ᴴ * G0 * F.V0) := by rw [hVhGV]
        _ = F.V0ᴴ * (K * G0) * F.V0 := by
            simp only [K, Matrix.mul_assoc]; rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul]
        _ = F.V0ᴴ * (G0 * K) * F.V0 := by rw [hK_comm]
        _ = (F.V0ᴴ * G0 * F.V0) * F.Wᴴ := by
            simp only [K, Matrix.mul_assoc]; rw [F.hV0_l, Matrix.mul_one]
        _ = (sV • G0) * F.Wᴴ := by rw [hVhGV]
    have hsV_ne : sV ≠ 0 := by rcases hsV with rfl | rfl <;> norm_num
    have h2 : sV • (F.Wᴴ * G0) = sV • (G0 * F.Wᴴ) := by
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using h1
    calc F.Wᴴ * G0 = sV⁻¹ • (sV • (F.Wᴴ * G0)) := by rw [smul_smul, inv_mul_cancel₀ hsV_ne, one_smul]
      _ = sV⁻¹ • (sV • (G0 * F.Wᴴ)) := by rw [h2]
      _ = G0 * F.Wᴴ := by rw [smul_smul, inv_mul_cancel₀ hsV_ne, one_smul]
  rcases hV0_sym with h1 | h1
  · exact hMain 1 (Or.inl rfl) (by simpa [G0] using h1)
  · exact hMain (-1) (Or.inr rfl) (by dsimp only [G0]; rw [h1, neg_smul, one_smul])

set_option maxHeartbeats 600000 in
/-- **Arbitrary-`W` Universal Two-Site `(β)` Elimination on Connected Non-Bipartite Shifted `G0`
(`nonbipartite_shifted_beta_arbitrary_W_twoSite_false`):**
Eliminates EVERY active `(β)` gate `g` on ANY connected non-bipartite shifted Hermitian involution
`G0 = diag(d0) + γ0 • H` (`Tr(Pp) ≥ 2, Tr(Pm) ≥ 2`) with **ZERO ASSUMPTION ON `Fg.W`** (covering
`Wᴴ G0 W = G0`, `Wᴴ G0 W = -G0`, AND `Wᴴ G0 W = diag(sW)` simultaneously!) whenever the `N_dag(0, 0)`
coefficient `‖Fg.u0p 0‖^2 * x0 + (1 - ‖Fg.u0p 0‖^2) * x1 ≠ 0`!
(And when `c = 1/2, x0 + x1 = 0`, `nonbipartite_shifted_beta_W_sym_twoSite_false` covers `sW = ±1`!) -/
theorem nonbipartite_shifted_beta_arbitrary_W_twoSite_false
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
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hgl : gᴴ * g = 1) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hFhW : Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (hCoeffNe : ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - σ * w (0, 1)) +
      (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - σ * w (1, 1)) ≠ 0)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hPopR : ∀ k : Qubit × B,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hPopC : ∀ k : Qubit × B,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) :=
    fun k => let ⟨d, α, hE⟩ := hPopR k; ⟨fun i => (d i : ℂ), (α : ℂ), hE⟩
  -- Step 1: Extract `Fg.V0 * G0 * Fg.V0ᴴ ∈ L_H` directly from `N_dag(0, 0)` with ZERO `Fg.W` assumption!
  let x0 : ℝ := w (0, 0) - σ * w (0, 1)
  let x1 : ℝ := w (1, 0) - σ * w (1, 1)
  let c0 : ℝ := ‖Fg.u0p 0‖ ^ 2
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2ShiftedAndR2Close.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hX0 : (w (0, 0) : ℂ) • G0 - (w (0, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x0 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • G0 - (w (1, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x1 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hN00_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 0 0
  dsimp only at hN00_L
  rw [hX0, hX1] at hN00_L
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hPpG : Pp * G0 = Pp := by
    calc Pp * G0 = ((1 / 2 : ℝ) : ℂ) • ((1 + G0) * G0) := by simp only [Pp, invSectorP, Matrix.smul_mul]
      _ = ((1 / 2 : ℝ) : ℂ) • (G0 + 1) := by rw [Matrix.add_mul, Matrix.one_mul, hG0_sq]
      _ = Pp := by simp only [Pp, invSectorP, add_comm]
  have hPmG : Pm * G0 = -Pm := by
    calc Pm * G0 = ((1 / 2 : ℝ) : ℂ) • ((1 - G0) * G0) := by simp only [Pm, invSectorP, Matrix.smul_mul]
      _ = ((1 / 2 : ℝ) : ℂ) • (G0 - 1) := by rw [Matrix.sub_mul, Matrix.one_mul, hG0_sq]
      _ = -Pm := by simp only [Pm, invSectorP, ← smul_neg, neg_sub]
  have hNormP : ‖Fg.u0p 0‖ ^ 2 + ‖Fg.u0p 1‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re Fg.hu0p
    simpa [vecIP, Fin.sum_univ_two, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using h1
  have hNormM : ‖Fg.u0m 0‖ ^ 2 + ‖Fg.u0m 1‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re Fg.hu0m
    simpa [vecIP, Fin.sum_univ_two, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using h1
  have hup0_sq : Fg.u0p 0 * star (Fg.u0p 0) = (c0 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hum0_sq : Fg.u0m 0 * star (Fg.u0m 0) = (c0 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hBeta]
  have hup1_sq : Fg.u0p 1 * star (Fg.u0p 1) = ((1 - c0 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖Fg.u0p 1‖ ^ 2 = 1 - c0 := by linarith
    rw [this]
  have hum1_sq : Fg.u0m 1 * star (Fg.u0m 1) = ((1 - c0 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖Fg.u0m 1‖ ^ 2 = 1 - c0 := by linarith
    rw [this]
  have hBlk0 : ∀ a' : Qubit, gBlk g a' 0 = Fg.u0p a' • (Fg.V0 * Pp) + Fg.u0m a' • (Fg.V0 * Pm) := Fg.hBlk0
  have hQuadG0 : ∀ (a1 b1 : ℂ),
      (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * G0 * (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm))ᴴ =
      (a1 * star a1) • (Fg.V0 * Pp * Fg.V0ᴴ) - (b1 * star b1) • (Fg.V0 * Pm * Fg.V0ᴴ) := fun a1 b1 => by
    have h1 : (Fg.V0 * Pp) * G0 * (Fg.V0 * Pp)ᴴ = Fg.V0 * Pp * Fg.V0ᴴ := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp G0, hPpG, ← Matrix.mul_assoc Pp Pp, hPp2]
    have h2 : (Fg.V0 * Pm) * G0 * (Fg.V0 * Pm)ᴴ = -(Fg.V0 * Pm * Fg.V0ᴴ) := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm G0, hPmG, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc Pm Pm, hPm2]
    have h3 : (Fg.V0 * Pp) * G0 * (Fg.V0 * Pm)ᴴ = 0 := by
      simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pp G0, hPpG, ← Matrix.mul_assoc Pp Pm, hPpPm, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : (Fg.V0 * Pm) * G0 * (Fg.V0 * Pp)ᴴ = 0 := by
      simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pm G0, hPmG, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc Pm Pp, hPmPp,
        Matrix.zero_mul, Matrix.mul_zero, neg_zero]
    have hExpand : (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * G0 * (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm))ᴴ =
        (a1 * star a1) • ((Fg.V0 * Pp) * G0 * (Fg.V0 * Pp)ᴴ) +
        (a1 * star b1) • ((Fg.V0 * Pp) * G0 * (Fg.V0 * Pm)ᴴ) +
        (b1 * star a1) • ((Fg.V0 * Pm) * G0 * (Fg.V0 * Pp)ᴴ) +
        (b1 * star b1) • ((Fg.V0 * Pm) * G0 * (Fg.V0 * Pm)ᴴ) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hExpand, h1, h2, h3, h4]
    simp only [smul_zero, add_zero, smul_neg, sub_eq_add_neg]
  have hVSub : Fg.V0 * Pp * Fg.V0ᴴ - Fg.V0 * Pm * Fg.V0ᴴ = Fg.V0 * G0 * Fg.V0ᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
  have hG00 : gBlk g 0 0 * G0 * (gBlk g 0 0)ᴴ = (c0 : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    rw [hBlk0 0, hQuadG0, hup0_sq, hum0_sq, ← smul_sub, hVSub]
  have hG10 : gBlk g 1 0 * G0 * (gBlk g 1 0)ᴴ = ((1 - c0 : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    rw [hBlk0 1, hQuadG0, hup1_sq, hum1_sq, ← smul_sub, hVSub]
  have hN00_eq : (gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • G0) * gBlk gᴴ 0 0 +
      (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • G0) * gBlk gᴴ 0 1 =
      (((c0 * x0 + (1 - c0) * x1 : ℝ) : ℂ)) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, hG00, hG10, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [hN00_eq] at hN00_L
  have hV0_in_L : InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ) := by
    have h1 := inStrictB2L_smul (((c0 * x0 + (1 - c0) * x1 : ℝ) : ℂ)⁻¹) hN00_L
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hCoeffNe), one_smul] at h1
  -- Step 2: Classify `Fg.V0 * G0 * Fg.V0ᴴ ∈ L_H` as `diag(dV)` or `±G0`, then kill BOTH!
  have hV0_sq : (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ) = 1 := by
    calc (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ)
        = Fg.V0 * G0 * (Fg.V0ᴴ * Fg.V0) * G0 * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
      _ = Fg.V0 * (G0 * G0) * Fg.V0ᴴ := by rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hG0_sq, Matrix.mul_one, Fg.hV0_r]
  rcases hV0_in_L with ⟨dV, γV, hV_eq⟩
  by_cases hγV : γV = 0
  · rw [hγV, zero_smul, add_zero] at hV_eq
    exact nonbipartite_shifted_beta_diag_V0_false H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq hTrPp (by linarith) g Fg hAct hBeta dV hV_eq hRow01_L hRow11_L p0 p1 hpSum hPopC
  · have hV0_sym : Fg.V0 * G0 * Fg.V0ᴴ = G0 ∨ Fg.V0 * G0 * Fg.V0ᴴ = -G0 := by
      have hSq1 : (Matrix.diagonal dV + γV • H) * (Matrix.diagonal dV + γV • H) = 1 := by
        rw [← hV_eq]; exact hV0_sq
      rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
          (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 dV γ0 γV hγ0 hγV hG0_sq hSq1 with
        ⟨hγE, hdE⟩ | ⟨hγE, hdE⟩
      · left; rw [hV_eq, hγE]; ext i j
        by_cases h : i = j
        · subst h; simp [G0, hdE i trivial]
        · simp [G0, h]
      · right; rw [hV_eq, hγE]; ext i j
        by_cases h : i = j
        · subst h; simp [G0, hdE i trivial, hDiag i]
        · simp [G0, h]
    have hWhG0 : Fg.Wᴴ * G0 = G0 * Fg.Wᴴ :=
      nonbipartite_shifted_beta_V0_sym_forces_W_comm H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
        hG0_herm hG0_sq g Fg hAct hBeta hV0_sym hRow01_L hRow11_L
    have hWh_Pp : Fg.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * Fg.Wᴴ := by
      simp only [invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hWhG0]
    have hWh_Pm : Fg.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * Fg.Wᴴ := by
      simp only [invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hWhG0]
    exact nonbipartite_shifted_beta_V0_sym_false H hH hDiag hConn a b hab d0 γ0 hγ0
      hG0_herm hG0_sq hTrPp hTrPm g hgl Fg hAct hBeta hV0_sym hWh_Pp hWh_Pm hRow01_L
      p0 p1 hp0 hp1 hpSum hPopR

/-- **Zero Anticommutant in `L_H` on Connected Non-Bipartite Shifted `G0`
(`nonbipartite_shifted_anticomm_in_L_eq_zero`):**
On ANY finite connected non-bipartite `H` (triangle `a - b - c - a`) and ANY diagonally shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), the ONLY matrix `Z ∈ InStrictB2L H`
anticommuting with `G0` (`G0 * Z + Z * G0 = 0`) is `Z = 0`!
Proof: Write `Z = diag(δ') + μ • G0`. Off-diagonal entry `(i, j)` of `G0 * Z + Z * G0 = 0` on
every edge `H i j ≠ 0` gives `(δ' i + δ' j) * γ0 * H i j = 0`, so `δ' i + δ' j = 0` on every edge;
on triangle `a - b - c - a`, `δ' a = δ' b = δ' c = 0`, so by connectivity `δ' = 0`; then
`2 μ • 1 = 0` gives `μ = 0`, hence `Z = 0`! -/
theorem nonbipartite_shifted_anticomm_in_L_eq_zero
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (_hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (Z : CMatrix M M) (hZL : InStrictB2L H Z)
    (hAnti : (Matrix.diagonal d0 + γ0 • H) * Z + Z * (Matrix.diagonal d0 + γ0 • H) = 0) :
    Z = 0 := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  rcases hZL with ⟨δ, lam, hZ_eq⟩
  let μ : ℂ := lam / γ0
  let δ' : M → ℂ := fun i => δ i - μ * d0 i
  have hZ_decomp : Z = Matrix.diagonal δ' + μ • G0 := by
    rw [hZ_eq]; ext i j
    by_cases h : i = j
    · subst h; simp only [G0, δ', Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
        smul_eq_mul, hDiag i, mul_zero, add_zero]; ring
    · simp only [G0, δ', μ, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, Matrix.smul_apply,
        smul_eq_mul, zero_add]
      have : lam / γ0 * (γ0 * H i j) = lam * H i j := by field_simp [hγ0]
      exact this.symm
  have hAnti' : G0 * Matrix.diagonal δ' + Matrix.diagonal δ' * G0 + (2 * μ) • (1 : CMatrix M M) = 0 := by
    have hGsq : G0 * G0 = 1 := hG0_sq
    have h1 : G0 * (Matrix.diagonal δ' + μ • G0) + (Matrix.diagonal δ' + μ • G0) * G0 = 0 := by
      rwa [← hZ_decomp]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hGsq] at h1
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hEdge : ∀ p q : M, H p q ≠ 0 → δ' p + δ' q = 0 := by
    intro p q hpq
    have hpq_ne : p ≠ q := fun h => hpq (by rw [h]; exact hDiag q)
    have h1 := congrFun (congrFun hAnti' p) q
    simp only [G0, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hpq_ne,
      Matrix.smul_apply, Matrix.one_apply_ne hpq_ne, Matrix.zero_apply, smul_eq_mul, mul_zero, zero_add,
      add_zero] at h1
    have h2 : (δ' p + δ' q) * (γ0 * H p q) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero hγ0 hpq)
  have hδa : δ' a = 0 := by
    have h1 := hEdge a b hab; have h2 := hEdge b c hbc; have h3 := hEdge c a hca
    have h2a : (2 : ℂ) * δ' a = 0 := by linear_combination h1 - h2 + h3
    exact (mul_eq_zero.mp h2a).resolve_left (by norm_num)
  have hδ_zero : ∀ i : M, δ' i = 0 := by
    have hReach : ∀ i j : M, graphReach H i j → δ' i = 0 → δ' j = 0 := by
      intro i j hr
      induction hr with
      | refl => exact id
      | @tail u v _ hE ih =>
        intro hi
        have hu : δ' u = 0 := ih hi
        have hEq : δ' u + δ' v = 0 := hEdge u v hE.2
        linear_combination hEq - hu
    exact fun i => hReach a i (hConn a i) hδa
  have hD0 : Matrix.diagonal δ' = 0 := by
    ext i j; by_cases h : i = j <;> simp [h, hδ_zero]
  rw [hD0, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hAnti'
  have hμ0 : μ = 0 := by
    have h1 := congrFun (congrFun hAnti' a) a
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  rw [hZ_decomp, hD0, hμ0, zero_smul, add_zero]

set_option maxHeartbeats 500000 in
/-- **General Weighted Signed-`C_4` (`∀ (cs, sn) ∈ S¹`) Two-Site `g_beta(1/2)` Kill
(`weightedSignedC4_beta_twoSite_kill_gbeta_general`):**
Upgrades `weightedSignedC4_beta_twoSite_kill_gbeta_c_half` from `(3/5, 4/5)` to **ARBITRARY**
`(cs, sn : ℝ)` with `cs ^ 2 + sn ^ 2 = 1` (eliminating any fixed-angle restriction)! -/
theorem weightedSignedC4_beta_twoSite_kill_gbeta_general
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (cs sn : ℝ) (hNorm : cs ^ 2 + sn ^ 2 = 1)
    (e : Fin 4 ≃ (Qubit × B))
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hH_eq : H.submatrix e e = weightedSignedC4H cs sn)
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (s2 : ℝ) (hs2 : s2 ^ 2 = 1 / 2)
    (hB00 : (gBlk g 0 0).submatrix e e = (s2 : ℂ) • blockDiag2 1 matY2)
    (hB10 : (gBlk g 1 0).submatrix e e = (s2 : ℂ) • (blockDiag2 1 matY2 * weightedSignedC4H cs sn))
    (hB01 : (gBlk g 0 1).submatrix e e = (-(s2 : ℂ)) • (blockDiag2 1 matY2 * weightedSignedC4H cs sn * blockDiag2 matY2 matY2))
    (hB11 : (gBlk g 1 1).submatrix e e = (s2 : ℂ) • (blockDiag2 1 matY2 * blockDiag2 matY2 matY2))
    (Fh : ActiveSliceFormGen H h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hFhW : Fh.Wᴴ * H * Fh.W = (σ : ℂ) • H) :
    False := by
  let Hc := weightedSignedC4H cs sn
  have hHc_herm : Hc.IsHermitian := weightedSignedC4H_herm cs sn
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq cs sn hNorm
  have hNe : H ≠ 0 := by
    intro h0
    have h02 := congrFun (congrFun hH_eq 0) 2
    have h03 := congrFun (congrFun hH_eq 0) 3
    simp only [h0, Matrix.submatrix_apply, Matrix.zero_apply, weightedSignedC4H] at h02 h03
    have hcs0 : cs = 0 := by exact_mod_cast h02.symm
    have hsn0 : sn = 0 := by exact_mod_cast h03.symm
    nlinarith
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    have h1 := congrFun (congrFun hHc_herm.eq (e.symm i)) (e.symm j)
    dsimp only [Hc] at h1; rw [← hH_eq] at h1
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h1
  have hH_sq : H * H = 1 := by
    ext i j
    have h1 := congrFun (congrFun hHc_sq (e.symm i)) (e.symm j)
    dsimp only [Hc] at h1; rw [← hH_eq] at h1
    rw [Matrix.mul_apply] at h1 ⊢
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq] at h1
    have hSum : ∑ k : Fin 4, H i (e k) * H (e k) j = ∑ k : Qubit × B, H i k * H k j :=
      Equiv.sum_comp e (fun k => H i k * H k j)
    rw [hSum] at h1; simpa [Matrix.one_apply] using h1
  let x0 : ℝ := w (0, 0) - σ * w (0, 1)
  let x1 : ℝ := w (1, 0) - σ * w (1, 1)
  have hx_ne : x0 ≠ 0 ∨ x1 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    rcases hAll0 with ⟨hx0, hx1⟩
    rcases hσ with rfl | rfl
    · have h0 : w (0, 0) = w (0, 1) := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) = w (1, 1) := by dsimp [x1] at hx1; linarith
      have hB0_eq : B0 = (w (0, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 0 b1 0 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h0] at this ⊢ <;> exact this.symm
        · have hne : ((0 : Qubit), b1) ≠ ((0 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      have hB1_eq : B1 = (w (1, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext b1 b2; have := hω_r2 1 b1 1 b2; rw [hω_diag] at this
        by_cases hb : b1 = b2
        · subst hb; fin_cases b1 <;> simp [h1] at this ⊢ <;> exact this.symm
        · have hne : ((1 : Qubit), b1) ≠ ((1 : Qubit), b2) := fun h0 => hb (congrArg Prod.snd h0)
          simp [hb, hne] at this ⊢; exact this.symm
      by_cases hw0 : w (0, 0) = 0
      · have hB0z : B0 = 0 := by rw [hB0_eq, hw0, Complex.ofReal_zero, zero_smul]
        exact one_ne_zero (hIndep 1 0 (by rw [hB0z, smul_zero, zero_smul, add_zero])).1
      · have hDep := hIndep (w (1, 0) : ℂ) (-(w (0, 0) : ℂ)) (by
          rw [hB0_eq, hB1_eq, smul_smul, smul_smul, ← add_smul]
          have : (w (1, 0) : ℂ) * (w (0, 0) : ℂ) + -(w (0, 0) : ℂ) * (w (1, 0) : ℂ) = 0 := by ring
          rw [this, zero_smul])
        exact hw0 (by exact_mod_cast neg_eq_zero.mp hDep.2)
    · have h0 : w (0, 0) + w (0, 1) = 0 := by dsimp [x0] at hx0; linarith
      have h1 : w (1, 0) + w (1, 1) = 0 := by dsimp [x1] at hx1; linarith
      have hp0_eq : (p0 : ℂ) = (w (0, 0) : ℂ) + (w (0, 1) : ℂ) := by
        have := hMargA 0 0; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp1_eq : (p1 : ℂ) = (w (1, 0) : ℂ) + (w (1, 1) : ℂ) := by
        have := hMargA 1 1; simp [matterMarginalA, hω_diag, Fin.sum_univ_two] at this; exact this.symm
      have hp0z : p0 = 0 := by exact_mod_cast (by rw [hp0_eq]; exact_mod_cast h0 : (p0 : ℂ) = 0)
      have hp1z : p1 = 0 := by exact_mod_cast (by rw [hp1_eq]; exact_mod_cast h1 : (p1 : ℂ) = 0)
      linarith
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2ShiftedAndR2Close.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hX0 : (w (0, 0) : ℂ) • H - (w (0, 1) : ℂ) • (Fh.Wᴴ * H * Fh.W) = (x0 : ℂ) • H := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • H - (w (1, 1) : ℂ) • (Fh.Wᴴ * H * Fh.W) = (x1 : ℂ) • H := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hSubAdd : ∀ X Y : CMatrix (Qubit × B) (Qubit × B),
      (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := fun _ _ => rfl
  have hSubSmul : ∀ (c : ℂ) (X : CMatrix (Qubit × B) (Qubit × B)),
      (c • X).submatrix e e = c • X.submatrix e e := fun _ _ => rfl
  have hSubMul : ∀ X Y : CMatrix (Qubit × B) (Qubit × B),
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e := fun X Y => by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e (fun k => X (e i) k * Y k (e j))).symm
  have hSubCT : ∀ X : CMatrix (Qubit × B) (Qubit × B),
      (Xᴴ).submatrix e e = (X.submatrix e e)ᴴ := fun X => by
    ext i j; simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hSubL : ∀ X : CMatrix (Qubit × B) (Qubit × B), InStrictB2L H X → InStrictB2L Hc (X.submatrix e e) := by
    intro X ⟨d, α, hEq⟩
    refine ⟨d ∘ e, α, ?_⟩
    dsimp only [Hc]; rw [← hH_eq, hEq]; ext i j
    by_cases h : i = j <;> simp [h]
  have hN00_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh H hH_herm hH_sq Fh hipB 0 0
  have hN01_L := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh H hH_herm hH_sq Fh hipB 1 0
  dsimp only at hN00_L hN01_L
  rw [hX0, hX1] at hN00_L hN01_L
  have hN00_c := hSubL _ hN00_L
  have hN01_c := hSubL _ hN01_L
  have hs2C : ((s2 : ℂ) * (s2 : ℂ)) = (1 / 2 : ℂ) := by
    have : ((s2 ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hs2
    push_cast at this; simpa [sq] using this
  let V0c := blockDiag2 (1 : CMatrix Qubit Qubit) matY2
  let Wc := blockDiag2 matY2 matY2
  have hN00_mat : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 0 0 +
      (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 0 1).submatrix e e =
      (((x0 + x1 : ℝ) : ℂ) / 2) • (V0c * Hc * V0cᴴ) := by
    have h1 : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 0 0 +
        (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 0 1).submatrix e e =
        (x0 : ℂ) • (((s2 : ℂ) • V0c) * Hc * ((s2 : ℂ) • V0c)ᴴ) +
        (x1 : ℂ) • (((s2 : ℂ) • (V0c * Hc)) * Hc * ((s2 : ℂ) • (V0c * Hc))ᴴ) := by
      simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, hSubAdd, hSubSmul, hSubMul, hSubCT, hB00, hB10, hH_eq, V0c, Hc]
    have hE2 : (V0c * Hc) * Hc * (V0c * Hc)ᴴ = V0c * Hc * V0cᴴ := by
      simp only [Matrix.conjTranspose_mul, hHc_herm.eq, Matrix.mul_assoc, hHc_sq, Matrix.mul_one]
    rw [h1]
    simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
      Complex.conj_ofReal, hE2]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast
    linear_combination ((V0c * Hc * V0cᴴ) i j * ((x0 : ℂ) + (x1 : ℂ))) * hs2C
  by_cases hSum : x0 + x1 ≠ 0
  · have hV02 : (V0c * Hc * V0cᴴ) 0 2 = (sn : ℂ) * Complex.I := by
      simp [V0c, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    have hV03 : (V0c * Hc * V0cᴴ) 0 3 = -(cs : ℂ) * Complex.I := by
      simp [V0c, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    have hNormC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hNorm
    rcases hN00_c with ⟨dd, α, hEq⟩
    rw [hN00_mat] at hEq
    have h02 := congrFun (congrFun hEq 0) 2
    have h03 := congrFun (congrFun hEq 0) 3
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      hV02, hV03, Hc, weightedSignedC4H, Fin.isValue] at h02 h03
    have h02' : ((x0 + x1 : ℝ) : ℂ) / 2 * ((sn : ℂ) * Complex.I) = α * (cs : ℂ) := by simpa using h02
    have h03' : ((x0 + x1 : ℝ) : ℂ) / 2 * (-(cs : ℂ) * Complex.I) = α * (sn : ℂ) := by simpa using h03
    have hCont : (((x0 + x1 : ℝ) : ℂ) * Complex.I) = 0 := by
      linear_combination 2 * (sn : ℂ) * h02' - 2 * (cs : ℂ) * h03' -
        (((x0 + x1 : ℝ) : ℂ) * Complex.I) * hNormC
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hSum) Complex.I_ne_zero) hCont
  · push_neg at hSum
    have hx0_ne : x0 ≠ 0 := by rcases hx_ne with h | h; exact h; intro h0; apply h; linarith
    have hN01_mat : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 1 0 +
        (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 1 1).submatrix e e =
        (-((x0 : ℂ) / 2)) • (V0c * Hc * (V0c * Hc * Wc)ᴴ) +
        ((x1 : ℂ) / 2) • ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) := by
      have h1 : ((gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • H) * gBlk gᴴ 1 0 +
          (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • H) * gBlk gᴴ 1 1).submatrix e e =
          (x0 : ℂ) • (((s2 : ℂ) • V0c) * Hc * ((-(s2 : ℂ)) • (V0c * Hc * Wc))ᴴ) +
          (x1 : ℂ) • (((s2 : ℂ) • (V0c * Hc)) * Hc * ((s2 : ℂ) • (V0c * Wc))ᴴ) := by
        simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
          Matrix.smul_mul, hSubAdd, hSubSmul, hSubMul, hSubCT, hB00, hB10, hB01, hB11, hH_eq, V0c, Wc, Hc]
      rw [h1]
      simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def,
        star_neg, Complex.conj_ofReal]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (-(x0 : ℂ) * (V0c * Hc * (V0c * Hc * Wc)ᴴ) i j +
        (x1 : ℂ) * ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) i j) * hs2C
    have hE1 : (V0c * Hc * (V0c * Hc * Wc)ᴴ) 0 1 = -Complex.I := by
      have hNormC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hNorm
      have hSimp : V0c * Hc * (V0c * Hc * Wc)ᴴ = V0c * Wcᴴ * V0cᴴ := by
        simp only [Matrix.conjTranspose_mul, hHc_herm.eq, Matrix.mul_assoc]
        -- Wait: `Hc * Wcᴴ * Hc = Wcᴴ` since `Wc = diag(Y, Y)` commutes with `Hc`? Let's compute directly!
        have hWcH : Wcᴴ * Hc = Hc * Wcᴴ := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp [Wc, Hc, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
        calc V0c * (Hc * (Wcᴴ * (Hc * V0cᴴ)))
            = V0c * (Hc * ((Wcᴴ * Hc) * V0cᴴ)) := by simp only [Matrix.mul_assoc]
          _ = V0c * (Hc * ((Hc * Wcᴴ) * V0cᴴ)) := by rw [hWcH]
          _ = V0c * ((Hc * Hc) * (Wcᴴ * V0cᴴ)) := by simp only [Matrix.mul_assoc]
          _ = V0c * (Wcᴴ * V0cᴴ) := by rw [hHc_sq, Matrix.one_mul]
      rw [hSimp]
      simp [V0c, Wc, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]
    have hE2 : ((V0c * Hc) * Hc * (V0c * Wc)ᴴ) 0 1 = -Complex.I := by
      have hSq : (V0c * Hc) * Hc * (V0c * Wc)ᴴ = V0c * (V0c * Wc)ᴴ := by
        rw [Matrix.mul_assoc V0c Hc Hc, hHc_sq, Matrix.mul_one]
      rw [hSq]
      simp [V0c, Wc, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]
    rcases hN01_c with ⟨dd, α, hEq⟩
    rw [hN01_mat] at hEq
    have h01 := congrFun (congrFun hEq 0) 1
    have hHc01 : Hc 0 1 = 0 := by simp [Hc, weightedSignedC4H]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      hE1, hE2, hHc01, mul_zero, add_zero] at h01
    have hZero : ((x0 - x1 : ℝ) : ℂ) * (Complex.I / 2) = 0 := by
      have h01' : -((x0 : ℂ) / 2) * -Complex.I + (x1 : ℂ) / 2 * -Complex.I = 0 := by simpa using h01
      push_cast; linear_combination h01'
    have hDiffNe : (x0 - x1 : ℝ) ≠ 0 := by intro h0; apply hx0_ne; linarith
    have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hDiffNe) hI2) hZero

end Boundary1BetaElimination

/-!
## Section 2: Boundary 2 — Passive Exact Factorization, Universal Two-Site Passive Rigidity,
and Exact Sharp Countermodels (`g_test` and `g_adv`)
-/

section Boundary2PassiveClosure

/-- **Exact Passive Col-0 Factorization (`passive_col0_exact_factorization`):**
Every unitary `g : CMatrix (Qubit × M) (Qubit × M)` (`gᴴ * g = 1`) with `IsPassiveColSlice g 0`
admits a unitary `V : CMatrix M M` and diagonal amplitudes `u0, u1 : M → ℂ` such that
`gBlk g 0 0 = V * Matrix.diagonal u0`, `gBlk g 1 0 = V * Matrix.diagonal u1`, and
`∀ m, ‖u0 m‖^2 + ‖u1 m‖^2 = 1`! -/
theorem passive_col0_exact_factorization {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (hPass : IsPassiveColSlice g 0) :
    ∃ (V : CMatrix M M) (u0 u1 : M → ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      gBlk g 0 0 = V * Matrix.diagonal u0 ∧
      gBlk g 1 0 = V * Matrix.diagonal u1 ∧
      ∀ m : M, ‖u0 m‖ ^ 2 + ‖u1 m‖ ^ 2 = 1 := by
  let A : CMatrix M M := gBlk g 0 0
  let C : CMatrix M M := gBlk g 1 0
  have hSum : Aᴴ * A + Cᴴ * C = 1 := by
    simpa [A, C, Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  have hNormSum : ∀ m : M, (∑ k : M, ‖A k m‖ ^ 2) + (∑ k : M, ‖C k m‖ ^ 2) = 1 := by
    intro m
    have h1 := congrArg Complex.re (congrFun (congrFun hSum m) m)
    have hReA : ((Aᴴ * A) m m).re = ∑ k : M, ‖A k m‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hReC : ((Cᴴ * C) m m).re = ∑ k : M, ‖C k m‖ ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa [Matrix.add_apply, hReA, hReC] using h1
  let na : M → ℝ := fun m => Real.sqrt (∑ k : M, ‖A k m‖ ^ 2)
  have hna_sq : ∀ m : M, (na m) ^ 2 = ∑ k : M, ‖A k m‖ ^ 2 := fun m =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAA_diag : ∀ m : M, (Aᴴ * A) m m = ((na m ^ 2 : ℝ) : ℂ) := by
    intro m
    rw [hna_sq m, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hCC_diag : ∀ m : M, (Cᴴ * C) m m = ((1 - na m ^ 2 : ℝ) : ℂ) := by
    intro m
    have h1 := congrFun (congrFun hSum m) m
    simp only [Matrix.add_apply, Matrix.one_apply_eq, hAA_diag m] at h1
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination h1
  let V : CMatrix M M := fun k m => if na m ≠ 0 then ((na m : ℂ)⁻¹) * A k m else C k m
  have hV_pos : ∀ {m : M}, na m ≠ 0 → ∀ k : M, V k m = (na m : ℂ)⁻¹ * A k m :=
    fun hm k => if_pos hm
  have hV_zero : ∀ {m : M}, ¬ na m ≠ 0 → ∀ k : M, V k m = C k m :=
    fun hm k => if_neg hm
  have hOff : ∀ r s : Qubit, ∀ m n : M, m ≠ n →
      ∑ k : M, star (gBlk g r 0 k m) * gBlk g s 0 k n = 0 := by
    intro r s m n hmn
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hPass r s m n hmn
  have hVl : Vᴴ * V = 1 := by
    ext m n
    rw [Matrix.mul_apply]
    by_cases hmn : m = n
    · subst hmn
      rw [Matrix.one_apply_eq]
      by_cases hna : na m ≠ 0
      · have hSumA : ∑ k : M, Vᴴ m k * V k m =
            ((na m : ℂ)⁻¹ * (na m : ℂ)⁻¹) * (Aᴴ * A) m m := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hV_pos hna k, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [hSumA, hAA_diag m]
        have hnaC : (na m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
        push_cast; field_simp [hnaC]
      · have hna0 : na m = 0 := not_not.mp hna
        have hSumC : ∑ k : M, Vᴴ m k * V k m = (Cᴴ * C) m m := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hV_zero hna k]
        rw [hSumC, hCC_diag m, hna0]; norm_num
    · rw [Matrix.one_apply_ne hmn]
      by_cases hm : na m ≠ 0 <;> by_cases hn : na n ≠ 0
      · have h1 : ∑ k : M, Vᴴ m k * V k n =
            ((na m : ℂ)⁻¹ * (na n : ℂ)⁻¹) * (∑ k : M, star (A k m) * A k n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_pos hm k, hV_pos hn k, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [h1, hOff 0 0 m n hmn, mul_zero]
      · have h1 : ∑ k : M, Vᴴ m k * V k n =
            (na m : ℂ)⁻¹ * (∑ k : M, star (A k m) * C k n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_pos hm k, hV_zero hn k, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [h1, hOff 0 1 m n hmn, mul_zero]
      · have h1 : ∑ k : M, Vᴴ m k * V k n =
            (na n : ℂ)⁻¹ * (∑ k : M, star (C k m) * A k n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_zero hm k, hV_pos hn k]
          ring
        rw [h1, hOff 1 0 m n hmn, mul_zero]
      · have h1 : ∑ k : M, Vᴴ m k * V k n = ∑ k : M, star (C k m) * C k n := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_zero hm k, hV_zero hn k]
        rw [h1]; exact hOff 1 1 m n hmn
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  let u0 : M → ℂ := fun m => (Vᴴ * A) m m
  let u1 : M → ℂ := fun m => (Vᴴ * C) m m
  have hVHA : Vᴴ * A = Matrix.diagonal u0 := by
    ext m n
    by_cases hmn : m = n
    · subst hmn; simp [u0]
    · rw [Matrix.diagonal_apply_ne _ hmn, Matrix.mul_apply]
      by_cases hm : na m ≠ 0
      · have h1 : ∑ k : M, Vᴴ m k * A k n =
            (na m : ℂ)⁻¹ * (∑ k : M, star (A k m) * A k n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_pos hm k, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [h1, hOff 0 0 m n hmn, mul_zero]
      · have h1 : ∑ k : M, Vᴴ m k * A k n = ∑ k : M, star (C k m) * A k n := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_zero hm k]
        rw [h1]; exact hOff 1 0 m n hmn
  have hVHC : Vᴴ * C = Matrix.diagonal u1 := by
    ext m n
    by_cases hmn : m = n
    · subst hmn; simp [u1]
    · rw [Matrix.diagonal_apply_ne _ hmn, Matrix.mul_apply]
      by_cases hm : na m ≠ 0
      · have h1 : ∑ k : M, Vᴴ m k * C k n =
            (na m : ℂ)⁻¹ * (∑ k : M, star (A k m) * C k n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_pos hm k, star_mul',
            Complex.star_def, map_inv₀, Complex.conj_ofReal]
          ring
        rw [h1, hOff 0 1 m n hmn, mul_zero]
      · have h1 : ∑ k : M, Vᴴ m k * C k n = ∑ k : M, star (C k m) * C k n := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hV_zero hm k]
        rw [h1]; exact hOff 1 1 m n hmn
  have hA_eq : A = V * Matrix.diagonal u0 := by
    rw [← hVHA, ← Matrix.mul_assoc, hVr, Matrix.one_mul]
  have hC_eq : C = V * Matrix.diagonal u1 := by
    rw [← hVHC, ← Matrix.mul_assoc, hVr, Matrix.one_mul]
  refine ⟨V, u0, u1, hVl, hVr, hA_eq, hC_eq, fun m => ?_⟩
  have h1 := congrFun (congrFun hSum m) m
  rw [hA_eq, hC_eq] at h1
  have hDiagSq : ∀ u : M → ℂ, ((V * Matrix.diagonal u)ᴴ * (V * Matrix.diagonal u)) m m =
      star (u m) * u m := fun u => by
    have hM : (V * Matrix.diagonal u)ᴴ * (V * Matrix.diagonal u) =
        (Matrix.diagonal u)ᴴ * Matrix.diagonal u := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V, hVl, Matrix.one_mul]
    rw [hM, Matrix.mul_apply]
    rw [Finset.sum_eq_single m]
    · simp [Matrix.conjTranspose_apply]
    · intro k _ hkm; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hkm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [Matrix.add_apply, hDiagSq u0, hDiagSq u1, Matrix.one_apply_eq] at h1
  have hRe := congrArg Complex.re h1
  rw [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hRe
  exact hRe

/-- **Universal Two-Site Passive Rigidity Law (`passive_twoSite_activeB_const_col0_norm`):**
Works on **ANY finite mediator `Qubit × B`** (arbitrary spectators `M \ J`, arbitrary other
components `J' ≠ J` of `H`, BOTH non-bipartite `G0` AND bipartite weighted signed-`C_4` `Hc`!)!
Given a passive site-`A` gate `g` (`localLiftA g ∈ ctx.G`) with diagonal row-0 Grams
`(gBlk g 0 0)ᴴ * gBlk g 0 0 = diag(d0)` and `(gBlk g 0 1)ᴴ * gBlk g 0 1 = diag(d1)` (`d0, d1 : M → ℝ`),
and an active sector-swap site-`B` gate `h0 = [[Pp, sH • Pm], [Pm, Pp]]` (`sH = ±1`, `localLiftB h0 ∈ ctx.G`)
for ANY Hermitian involution `G0 = diag(δ0) + γ0 • H` (`γ0 ≠ 0`):
literal two-site `ctx.hAnn (localLiftA g * localLiftB h0)` at `(a1' = a2' = 0, b1' = 0, b2' = 1)`
yields `M - Mᴴ = (1/2) • (D_eff * G0 - G0 * D_eff) ∈ InStrictB2L H`.
Since `M - Mᴴ` is skew-Hermitian while `γ0` and `d_eff i - d_eff j` are real on every edge `H i j ≠ 0`,
**`d_eff i = (w(0,0) - sH * w(0,1)) * d0 i + (w(1,0) - sH * w(1,1)) * d1 i` is CONSTANT across
every connected component `inJ` of `H`!**
In particular, whenever `d1 = 1 - d0` and `(w(0,0) - sH * w(0,1)) ≠ (w(1,0) - sH * w(1,1))`,
`d0 i` is constant across the entire connected component `inJ`! -/
theorem passive_twoSite_activeB_const_col0_norm
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (δ0 : (Qubit × B) → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal δ0 + γ0 • H).IsHermitian)
    (_hG0_sq : (Matrix.diagonal δ0 + γ0 • H) * (Matrix.diagonal δ0 + γ0 • H) = 1)
    (g h0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh0 : localLiftB h0 ∈ ctx.G)
    (d0 d1 : (Qubit × B) → ℝ)
    (hg00 : (gBlk g 0 0)ᴴ * gBlk g 0 0 = Matrix.diagonal (fun m => (d0 m : ℂ)))
    (hg01 : (gBlk g 0 1)ᴴ * gBlk g 0 1 = Matrix.diagonal (fun m => (d1 m : ℂ)))
    (sH : ℝ) (_hsH : sH = 1 ∨ sH = -1)
    (hh00 : gBlk h0 0 0 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 0)
    (hh10 : gBlk h0 1 0 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 1)
    (hh01 : gBlk h0 0 1 = (sH : ℂ) • invSectorP (Matrix.diagonal δ0 + γ0 • H) 1)
    (hh11 : gBlk h0 1 1 = invSectorP (Matrix.diagonal δ0 + γ0 • H) 0)
    (inJ : (Qubit × B) → Prop) (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j) :
    ∀ i j, inJ i → inJ j →
      (w (0, 0) - sH * w (0, 1)) * d0 i + (w (1, 0) - sH * w (1, 1)) * d1 i =
      (w (0, 0) - sH * w (0, 1)) * d0 j + (w (1, 0) - sH * w (1, 1)) * d1 j := by
  let G0 := Matrix.diagonal δ0 + γ0 • H
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  let dEff : (Qubit × B) → ℝ := fun m =>
    (w (0, 0) - sH * w (0, 1)) * d0 m + (w (1, 0) - sH * w (1, 1)) * d1 m
  -- If `H = 0`, connectivity `graphReach H i j` forces `i = j` immediately!
  by_cases hH0 : H = 0
  · intro i j hi hj
    have hij : i = j := by
      have hr := hConnJ i j hi hj
      induction hr with
      | refl => rfl
      | @tail u v _ hE _ => exact absurd hE.2 (by rw [hH0]; simp)
    rw [hij]
  · -- Extract `M ∈ InStrictB2L H` from `ctx.hAnn (localLiftA g * localLiftB h0)` at `(0, 0), (0, 1)`!
    let M0 : CMatrix (Qubit × B) (Qubit × B) :=
      (w (0, 0) : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 0 0) + (w (1, 0) : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 0 1)
    let M1 : CMatrix (Qubit × B) (Qubit × B) :=
      (w (0, 1) : ℂ) • ((gBlk g 0 0)ᴴ * gBlk g 0 0) + (w (1, 1) : ℂ) • ((gBlk g 0 1)ᴴ * gBlk g 0 1)
    let M : CMatrix (Qubit × B) (Qubit × B) := Pm * M0 * Pp + (sH : ℂ) • (Pp * M1 * Pm)
    have hML : InStrictB2L H M := by
      apply mem_L_complex_of_ann_kern H hDiag hH0
      intro X hXd hTrH
      have hProd : localLiftA g * localLiftB h0 ∈ ctx.G := ctx.hG_mul _ hg _ hh0
      have hAnn := (ctx.hAnn _ hProd X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
      have hE := congrFun (congrFun hAnn (0, 0)) (0, 1)
      rw [hω_diag, partialTraceRight_localLiftA_mul_localLiftB_diag_entry w g h0 X 0 0 0 1] at hE
      have hEqM : (∑ b : Qubit,
          (gBlk h0 1 b)ᴴ * (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g 0 a)ᴴ * gBlk g 0 a)) *
          gBlk h0 0 b) = M := by
        simp only [Fin.sum_univ_two, hh00, hh10, hh01, hh11]
        change Pmᴴ * M0 * Pp + Ppᴴ * M1 * ((sH : ℂ) • Pm) = M
        rw [hPp_h, hPm_h, Matrix.mul_smul]
      rwa [hEqM] at hE
    -- Since `M ∈ L_H` and `H` is Hermitian, `Mᴴ ∈ L_H`, hence `M - Mᴴ ∈ L_H`!
    have hMH_L : InStrictB2L H Mᴴ := by
      rcases hML with ⟨dd, α, hEq⟩
      refine ⟨fun i => star (dd i), star α, ?_⟩
      rw [hEq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq]
      congr 1; ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h, Ne.symm]
    have hSkew_L : InStrictB2L H (M - Mᴴ) := inStrictB2L_sub hML hMH_L
    have hDeff_eq : M0 - (sH : ℂ) • M1 = Matrix.diagonal (fun m => (dEff m : ℂ)) := by
      simp only [M0, M1, hg00, hg01]
      ext i j; by_cases h : i = j
      · subst h; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul, dEff]; push_cast; ring
      · simp [h]
    have hDiagRealH : ∀ f : (Qubit × B) → ℝ,
        (Matrix.diagonal (fun m => (f m : ℂ)))ᴴ = Matrix.diagonal (fun m => (f m : ℂ)) := fun f => by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h, Ne.symm]
    have hM0_h : M0ᴴ = M0 := by
      simp only [M0, hg00, hg01, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hDiagRealH]
    have hM1_h : M1ᴴ = M1 := by
      simp only [M1, hg00, hg01, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hDiagRealH]
    let Deff : CMatrix (Qubit × B) (Qubit × B) := Matrix.diagonal (fun m => (dEff m : ℂ))
    have hComm_eq : M - Mᴴ = (1 / 2 : ℂ) • (Deff * G0 - G0 * Deff) := by
      have hMH : Mᴴ = Pp * M0 * Pm + (sH : ℂ) • (Pm * M1 * Pp) := by
        simp only [M, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          hPp_h, hPm_h, hM0_h, hM1_h, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
      have hSub : M - Mᴴ = Pm * Deff * Pp - Pp * Deff * Pm := by
        dsimp only [Deff]
        rw [hMH, ← hDeff_eq]
        simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hAlg : Pm * Deff * Pp - Pp * Deff * Pm = (1 / 2 : ℂ) • (Deff * G0 - G0 * Deff) := by
        simp only [Pp, Pm, invSectorP, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      exact hSub.trans hAlg
    -- On every edge `H p q ≠ 0`: `(M - Mᴴ) p q = (γ0 / 2) * (dEff p - dEff q) * H p q`,
    -- while `M - Mᴴ = diag(δ) + c • H` with skew-Hermiticity forcing `c + star c = 0`, and `γ0` real!
    rcases hSkew_L with ⟨δs, cS, hSkew_eq⟩
    have hEdge_eq : ∀ p q : Qubit × B, H p q ≠ 0 → dEff p = dEff q := by
      intro p q hpq
      have hpq_ne : p ≠ q := fun h => hpq (by rw [h]; exact hDiag q)
      have hγ0_real : star γ0 = γ0 := by
        have h1 := congrFun (congrFun hG0_herm.eq p) q
        have hHpq : star (H q p) = H p q := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq p) q
        simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq_ne,
          Matrix.diagonal_apply_ne _ (Ne.symm hpq_ne), Matrix.smul_apply, smul_eq_mul, zero_add,
          star_mul', hHpq] at h1
        have h2 : (star γ0 - γ0) * H p q = 0 := by linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpq)
      have hcS_imag : star cS = -cS := by
        have hSk : (M - Mᴴ)ᴴ = -(M - Mᴴ) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_sub]
        have h1 := congrFun (congrFun hSk p) q
        rw [hSkew_eq] at h1
        have hHpq : star (H q p) = H p q := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq p) q
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hpq_ne, Matrix.diagonal_apply_ne _ (Ne.symm hpq_ne),
          Matrix.smul_apply, smul_eq_mul, zero_add, star_mul', hHpq] at h1
        have h2 : (star cS + cS) * H p q = 0 := by linear_combination h1
        have h3 : star cS + cS = 0 := (mul_eq_zero.mp h2).resolve_right hpq
        linear_combination h3
      have hEval : cS = (γ0 / 2) * ((dEff p - dEff q : ℝ) : ℂ) := by
        have h1 := congrFun (congrFun (hComm_eq.symm.trans hSkew_eq) p) q
        simp only [Deff, G0, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ hpq_ne,
          smul_eq_mul, zero_add] at h1
        have h2 : (cS - (γ0 / 2) * ((dEff p - dEff q : ℝ) : ℂ)) * H p q = 0 := by
          push_cast; linear_combination -h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hpq)
      -- Now `cS` is simultaneously real (since `γ0` and `dEff p - dEff q` are real) and purely imaginary!
      have hcS_real : star cS = cS := by
        rw [hEval, star_mul', star_div₀, hγ0_real]
        simp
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

/-- **Exact Sharp Countermodel 1 (`countermodel_all_passive_not_3way_gtest`):**
On `Hc = weightedSignedC4H (3/5) (4/5)` with `Zbip = diag(1, 1, -1, -1)` and `s2^2 = 1/2`,
`g_test = [[s2 • Hc, (-s2) • Hc], [s2 • (Hc * Zbip), s2 • (Hc * Zbip)]]` is:
1. Unitary (`g_testᴴ * g_test = 1 ∧ g_test * g_testᴴ = 1`),
2. All-passive (`IsPassiveLocalA g_test`),
3. Satisfies `InStrictB2L Hc` on all column-0, column-1, and row-0/row-1 Grams,
4. **NOT** `PreservesZOnA g_test`, **NOT** `IsProductLocalA g_test`, and **NOT** `IsMediatorDiag g_test`,
5. **YET IS `IsMediatorSectorMonomial P_bip (localLiftA g_test)`** for the orthogonal bipartition
   `P_bip 0 = diag(1, 1, 0, 0), P_bip 1 = diag(0, 0, 1, 1)` (hence PPT by `isMediatorSectorMonomial_ppt`!)!
This proves the old 3-way `hOneSitePass` wrapper (`PreservesZ ∨ ProductLocal ∨ MediatorDiag`) is
mathematically TOO NARROW and MUST be upgraded to include `IsMediatorSectorMonomial`! -/
theorem countermodel_all_passive_not_3way_gtest (s2 : ℝ) (hs2 : s2 ^ 2 = 1 / 2) :
    let Hc : CMatrix (Fin 4) (Fin 4) := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
    let Zbip : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![1, 1, -1, -1]
    let g_test : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
      fun ⟨a', m'⟩ ⟨a, m⟩ =>
        match a', a with
        | 0, 0 => (s2 : ℂ) * Hc m' m
        | 0, 1 => -(s2 : ℂ) * Hc m' m
        | 1, 0 => (s2 : ℂ) * (Hc * Zbip) m' m
        | 1, 1 => (s2 : ℂ) * (Hc * Zbip) m' m
    let Pbip : Fin 2 → CMatrix (Fin 4) (Fin 4) :=
      ![Matrix.diagonal ![1, 1, 0, 0], Matrix.diagonal ![0, 0, 1, 1]]
    g_testᴴ * g_test = 1 ∧ g_test * g_testᴴ = 1 ∧
    IsPassiveLocalA g_test ∧
    (∀ r s : Qubit, InStrictB2L Hc ((gBlk g_test r 0)ᴴ * gBlk g_test s 0) ∧
      InStrictB2L Hc ((gBlk g_test r 1)ᴴ * gBlk g_test s 1)) ∧
    ¬ PreservesZOnA g_test ∧
    ¬ IsProductLocalA g_test ∧
    ¬ IsMediatorDiag g_test ∧
    IsMediatorSectorMonomial Pbip (localLiftA g_test) := by
  intro Hc Zbip g_test Pbip
  have hHc_h : Hcᴴ = Hc := (weightedSignedC4H_herm (3 / 5) (4 / 5)).eq
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
  have hs2C : (s2 : ℂ) * (s2 : ℂ) = (1 / 2 : ℂ) := by
    have : ((s2 ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hs2
    push_cast at this; simpa [sq] using this
  have hs2_ne : (s2 : ℂ) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs2C; norm_num at hs2C
  have hZ_h : Zbipᴴ = Zbip := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, Matrix.conjTranspose_apply]
  have hZ_sq : Zbip * Zbip = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, Matrix.mul_apply, Fin.sum_univ_four]
  have hB00 : gBlk g_test 0 0 = (s2 : ℂ) • Hc := by ext i j; rfl
  have hB01 : gBlk g_test 0 1 = (-(s2 : ℂ)) • Hc := by ext i j; simp [gBlk, g_test]
  have hB10 : gBlk g_test 1 0 = (s2 : ℂ) • (Hc * Zbip) := by ext i j; rfl
  have hB11 : gBlk g_test 1 1 = (s2 : ℂ) • (Hc * Zbip) := by ext i j; rfl
  have hHZ_anti : Hc * Zbip = -(Zbip * Hc) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Hc, Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
  -- 1. Unitarity:
  have hgl : g_testᴴ * g_test = 1 := by
    ext ⟨a', m'⟩ ⟨a, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hE : (∑ x : Qubit, ∑ y : Fin 4, g_testᴴ (a', m') (x, y) * g_test (x, y) (a, m)) =
        ((gBlk g_test 0 a')ᴴ * gBlk g_test 0 a + (gBlk g_test 1 a')ᴴ * gBlk g_test 1 a) m' m := by
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk]
    rw [hE]
    fin_cases a' <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [hB00, hB10, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hHc_h, hZ_h,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2C,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Hc Hc, hHc_sq, Matrix.one_mul, hZ_sq, ← smul_add]
      by_cases h : m' = m
      · subst h; simp [Matrix.add_apply, Matrix.smul_apply]; norm_num
      · simp [Matrix.add_apply, Matrix.smul_apply, h]
    · simp only [hB00, hB01, hB10, hB11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hHc_h, hZ_h, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hs2C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Hc Hc, hHc_sq, Matrix.one_mul, hZ_sq]
      simp [Matrix.add_apply, Matrix.smul_apply, hs2C]
    · simp only [hB00, hB01, hB10, hB11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hHc_h, hZ_h, Complex.star_def, star_neg, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hs2C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Hc Hc, hHc_sq, Matrix.one_mul, hZ_sq]
      simp [Matrix.add_apply, Matrix.smul_apply, hs2C]
    · simp only [hB01, hB11, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hHc_h, hZ_h,
        Complex.star_def, star_neg, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, neg_mul, mul_neg, neg_neg, hs2C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Hc Hc, hHc_sq, Matrix.one_mul, hZ_sq, ← smul_add]
      by_cases h : m' = m
      · subst h; simp [Matrix.add_apply, Matrix.smul_apply]; norm_num
      · simp [Matrix.add_apply, Matrix.smul_apply, h]
  have hgr : g_test * g_testᴴ = 1 := mul_eq_one_comm.mp hgl
  -- 2 & 3. All column Grams are diagonal (passive AND in `L_Hc`)!
  have hGrams : ∀ a r s : Qubit, ∃ d : Fin 4 → ℂ, (gBlk g_test r a)ᴴ * gBlk g_test s a = Matrix.diagonal d := by
    have hHZ_sq : (Hc * Zbip)ᴴ * (Hc * Zbip) = 1 := by
      rw [Matrix.conjTranspose_mul, hHc_h, hZ_h, Matrix.mul_assoc, ← Matrix.mul_assoc Hc Hc,
        hHc_sq, Matrix.one_mul, hZ_sq]
    have hH_HZ : Hcᴴ * (Hc * Zbip) = Zbip := by
      rw [hHc_h, ← Matrix.mul_assoc, hHc_sq, Matrix.one_mul]
    have hHZ_H : (Hc * Zbip)ᴴ * Hc = Zbip := by
      rw [Matrix.conjTranspose_mul, hHc_h, hZ_h, Matrix.mul_assoc, hHc_sq, Matrix.mul_one]
    have hH_H : Hcᴴ * Hc = 1 := by rw [hHc_h, hHc_sq]
    have hD1 : (1 / 2 : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) = Matrix.diagonal (fun _ => (1 / 2 : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    have hDZp : (1 / 2 : ℂ) • Zbip = Matrix.diagonal (fun i => (1 / 2 : ℂ) * (![1, 1, -1, -1] i)) := by
      ext i j; by_cases h : i = j <;> simp [Zbip, h]
    have hDZm : (-(1 / 2 : ℂ)) • Zbip = Matrix.diagonal (fun i => -(1 / 2 : ℂ) * (![1, 1, -1, -1] i)) := by
      ext i j; by_cases h : i = j <;> simp [Zbip, h]
    intro a r s
    fin_cases a <;> fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hB00, hB01, hB10, hB11,
        Matrix.conjTranspose_smul, Complex.star_def, star_neg, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, mul_neg, neg_neg, hs2C,
        hH_H, hH_HZ, hHZ_H, hHZ_sq]
    all_goals
      first
      | exact ⟨_, hD1⟩
      | exact ⟨_, hDZp⟩
      | exact ⟨_, hDZm⟩
  have hPass : IsPassiveLocalA g_test :=
    ⟨fun r s i j hij => let ⟨d, hd⟩ := hGrams 0 r s; by rw [hd, Matrix.diagonal_apply_ne _ hij],
     fun r s i j hij => let ⟨d, hd⟩ := hGrams 1 r s; by rw [hd, Matrix.diagonal_apply_ne _ hij]⟩
  have hL : ∀ r s : Qubit, InStrictB2L Hc ((gBlk g_test r 0)ᴴ * gBlk g_test s 0) ∧
      InStrictB2L Hc ((gBlk g_test r 1)ᴴ * gBlk g_test s 1) := fun r s =>
    ⟨let ⟨d, hd⟩ := hGrams 0 r s; ⟨d, 0, by rw [hd, zero_smul, add_zero]⟩,
     let ⟨d, hd⟩ := hGrams 1 r s; ⟨d, 0, by rw [hd, zero_smul, add_zero]⟩⟩
  -- 4a. `¬ PreservesZOnA g_test`: both `gBlk g_test 0 0` and `gBlk g_test 1 0` are nonzero at `(0, 2)`!
  have hNotPresZ : ¬ PreservesZOnA g_test := by
    rintro ⟨π, hπ⟩
    have h00 : g_test (0, 0) (0, 2) ≠ 0 := by
      simp only [g_test, Hc, weightedSignedC4H]; exact mul_ne_zero hs2_ne (by norm_num)
    have h10 : g_test (1, 0) (0, 2) ≠ 0 := by
      have hE : (Hc * Zbip) 0 2 = -(3 / 5 : ℂ) := by
        simp [Hc, Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
      simp only [g_test, hE]; exact mul_ne_zero hs2_ne (by norm_num)
    have h0eq : (0 : Qubit) = π 0 := by by_contra hne; exact h00 (hπ 0 0 0 2 hne)
    have h1eq : (1 : Qubit) = π 0 := by by_contra hne; exact h10 (hπ 1 0 0 2 hne)
    exact (by decide : (0 : Qubit) ≠ 1) (h0eq.trans h1eq.symm)
  -- 4b. `¬ IsProductLocalA g_test`: ratio `(0, 0)/(1, 0)` at `(0, 2)` is `-1` while at `(2, 0)` is `+1`!
  have hNotProd : ¬ IsProductLocalA g_test := by
    rintro ⟨U, V, hUV⟩
    have h00_02 := congrFun (congrFun hUV (0, 0)) (0, 2)
    have h10_02 := congrFun (congrFun hUV (1, 0)) (0, 2)
    have h00_20 := congrFun (congrFun hUV (0, 2)) (0, 0)
    have h10_20 := congrFun (congrFun hUV (1, 2)) (0, 0)
    have hZ02 : (Hc * Zbip) 0 2 = -(3 / 5 : ℂ) := by
      simp [Hc, Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    have hZ20 : (Hc * Zbip) 2 0 = (3 / 5 : ℂ) := by
      simp [Hc, Zbip, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
    have hH02 : Hc 0 2 = (3 / 5 : ℂ) := by simp [Hc, weightedSignedC4H]
    have hH20 : Hc 2 0 = (3 / 5 : ℂ) := by simp [Hc, weightedSignedC4H]
    simp only [g_test, Matrix.kroneckerMap_apply, hH02, hH20, hZ02, hZ20] at h00_02 h10_02 h00_20 h10_20
    have hSum0 : (U 0 0 + U 1 0) * V 0 2 = 0 := by linear_combination -(h00_02 + h10_02)
    have hV02 : V 0 2 ≠ 0 := fun hv => by
      rw [hv, mul_zero] at h00_02; exact mul_ne_zero hs2_ne (by norm_num) h00_02
    have hUsum : U 0 0 + U 1 0 = 0 := (mul_eq_zero.mp hSum0).resolve_right hV02
    have hDiff0 : (U 0 0 - U 1 0) * V 2 0 = 0 := by linear_combination -(h00_20 - h10_20)
    have hV20 : V 2 0 ≠ 0 := fun hv => by
      rw [hv, mul_zero] at h00_20; exact mul_ne_zero hs2_ne (by norm_num) h00_20
    have hUdiff : U 0 0 - U 1 0 = 0 := (mul_eq_zero.mp hDiff0).resolve_right hV20
    have hU00 : U 0 0 = 0 := by
      have : (2 : ℂ) * U 0 0 = 0 := by linear_combination hUsum + hUdiff
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hU00, zero_mul] at h00_02
    exact mul_ne_zero hs2_ne (by norm_num) h00_02
  -- 4c. `¬ IsMediatorDiag g_test`: entry `(0, 0), (0, 2)` is `s2 * (3/5) ≠ 0` while `0 ≠ 2`!
  have hNotDiag : ¬ IsMediatorDiag g_test := by
    rintro ⟨U, hU⟩
    have h1 := hU 0 0 0 2
    simp only [g_test, Hc, weightedSignedC4H, (by decide : (0 : Fin 4) ≠ 2), ↓reduceIte] at h1
    exact mul_ne_zero hs2_ne (by norm_num) h1
  -- 5. `IsMediatorSectorMonomial Pbip (localLiftA g_test)` with sector swap `σ = Equiv.swap 0 1`!
  have hMono : IsMediatorSectorMonomial Pbip (localLiftA g_test) := by
    have hPbip0 : Pbip 0 = Matrix.diagonal (![1, 1, 0, 0] : Fin 4 → ℂ) := rfl
    have hPbip1 : Pbip 1 = Matrix.diagonal (![0, 0, 1, 1] : Fin 4 → ℂ) := rfl
    have hHc_split : Pbip 1 * Hc * Pbip 0 + Pbip 0 * Hc * Pbip 1 = Hc := by
      rw [hPbip0, hPbip1]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      fin_cases i <;> fin_cases j <;> simp [Hc, weightedSignedC4H]
    have hHZ_split : Pbip 1 * Hc * Pbip 0 - Pbip 0 * Hc * Pbip 1 = Hc * Zbip := by
      rw [hPbip0, hPbip1]
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Zbip]
      fin_cases i <;> fin_cases j <;> simp [Hc, weightedSignedC4H]
    let UA : Fin 2 → CMatrix Qubit Qubit :=
      ![fun a' a => match a', a with | 0, 0 => (s2 : ℂ) | 0, 1 => -(s2 : ℂ) | 1, 0 => (s2 : ℂ) | 1, 1 => (s2 : ℂ),
        fun a' a => match a', a with | 0, 0 => (s2 : ℂ) | 0, 1 => -(s2 : ℂ) | 1, 0 => -(s2 : ℂ) | 1, 1 => -(s2 : ℂ)]
    refine ⟨Equiv.swap 0 1, UA, fun _ => 1, fun _ => Hc, ?_⟩
    intro a' b' m' a b m
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
    simp only [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, UA]
    by_cases hb : b' = b
    · subst hb
      simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
      have hS1 := congrFun (congrFun hHc_split m') m
      have hS2 := congrFun (congrFun hHZ_split m') m
      simp only [Matrix.add_apply, Matrix.sub_apply] at hS1 hS2
      fin_cases a' <;> fin_cases a <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, g_test, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · linear_combination -(s2 : ℂ) * hS1
      · linear_combination (s2 : ℂ) * hS1
      · linear_combination -(s2 : ℂ) * hS2
      · linear_combination -(s2 : ℂ) * hS2
    · simp [hb, Matrix.one_apply_ne hb]
  exact ⟨hgl, hgr, hPass, hL, hNotPresZ, hNotProd, hNotDiag, hMono⟩

/-- **Exact Sharp Countermodel 2 (`countermodel_passive_mul_active_single_word_passive`):**
On `Hc = weightedSignedC4H (3/5) (4/5)` with active `g0 = [[Pp, Pm], [Pm, Pp]]` and passive
`g_adv = (Had ⊗ P01 + (-Z * Had) ⊗ P23) * (|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ Zbip)`:
1. `g_adv` is unitary and passive (`IsPassiveColSlice g_adv 0`),
2. The single product `g_adv * g0` is **STILL PASSIVE** (`IsPassiveColSlice (g_adv * g0) 0`),
3. The reversed product `g0 * g_adv` **IS ACTIVE** (`¬ IsPassiveColSlice (g0 * g_adv) 0`),
   so **`HasActiveSixWordClosure g_adv g0`** holds!
This proves single-word `g * g0` activity is FALSE and that the 6-word closure
`HasActiveSixWordClosure` in `ShiftedAndR2Close` is genuinely necessary and sharp! -/
theorem countermodel_passive_mul_active_single_word_passive (s2 : ℝ) (hs2 : s2 ^ 2 = 1 / 2) :
    let Hc : CMatrix (Fin 4) (Fin 4) := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
    let Pp : CMatrix (Fin 4) (Fin 4) := invSectorP Hc 0
    let Pm : CMatrix (Fin 4) (Fin 4) := invSectorP Hc 1
    let g0 : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
      fun ⟨a', m'⟩ ⟨a, m⟩ => if a' = a then Pp m' m else Pm m' m
    let P01 : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![1, 1, 0, 0]
    let P23 : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![0, 0, 1, 1]
    let g_adv : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
      fun ⟨a', m'⟩ ⟨a, m⟩ =>
        match a', a with
        | 0, 0 => (s2 : ℂ) * (P01 - P23) m' m
        | 0, 1 => (s2 : ℂ) * (P01 + P23) m' m
        | 1, 0 => (s2 : ℂ) * (P01 + P23) m' m
        | 1, 1 => -(s2 : ℂ) * (P01 - P23) m' m
    g_advᴴ * g_adv = 1 ∧
    IsPassiveColSlice g_adv 0 ∧
    IsPassiveColSlice (g_adv * g0) 0 ∧
    ¬ IsPassiveColSlice (g0 * g_adv) 0 ∧
    HasActiveSixWordClosure g_adv g0 := by
  intro Hc Pp Pm g0 P01 P23 g_adv
  have hs2C : (s2 : ℂ) * (s2 : ℂ) = (1 / 2 : ℂ) := by
    have : ((s2 ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast hs2
    push_cast at this; simpa [sq] using this
  have hHc_h : Hcᴴ = Hc := (weightedSignedC4H_herm (3 / 5) (4 / 5)).eq
  have hHc_sq : Hc * Hc = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
  have hP01_p_P23 : P01 + P23 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P01, P23]
  let Zbip : CMatrix (Fin 4) (Fin 4) := P01 - P23
  have hZ_h : Zbipᴴ = Zbip := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, P01, P23, Matrix.conjTranspose_apply]
  have hZ_sq : Zbip * Zbip = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, P01, P23, Matrix.mul_apply, Fin.sum_univ_four]
  have hZ_Hc : Zbip * Hc = -(Hc * Zbip) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Zbip, P01, P23, Hc, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four]
  have hA00 : gBlk g_adv 0 0 = (s2 : ℂ) • Zbip := by ext i j; rfl
  have hA01 : gBlk g_adv 0 1 = (s2 : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
    ext i j; change (s2 : ℂ) * (P01 + P23) i j = _; rw [hP01_p_P23]; simp
  have hA10 : gBlk g_adv 1 0 = (s2 : ℂ) • (1 : CMatrix (Fin 4) (Fin 4)) := by
    ext i j; change (s2 : ℂ) * (P01 + P23) i j = _; rw [hP01_p_P23]; simp
  have hA11 : gBlk g_adv 1 1 = (-(s2 : ℂ)) • Zbip := by ext i j; simp [gBlk, g_adv, Zbip]
  -- 1. Unitarity of `g_adv`:
  have hgl : g_advᴴ * g_adv = 1 := by
    ext ⟨a', m'⟩ ⟨a, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hE : (∑ x : Qubit, ∑ y : Fin 4, g_advᴴ (a', m') (x, y) * g_adv (x, y) (a, m)) =
        ((gBlk g_adv 0 a')ᴴ * gBlk g_adv 0 a + (gBlk g_adv 1 a')ᴴ * gBlk g_adv 1 a) m' m := by
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gBlk]
    rw [hE]
    fin_cases a' <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [hA00, hA10, Matrix.conjTranspose_smul, hZ_h, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2C,
        hZ_sq, Matrix.one_mul, ← smul_add]
      by_cases h : m' = m
      · subst h; simp [Matrix.add_apply, Matrix.smul_apply]; norm_num
      · simp [Matrix.add_apply, Matrix.smul_apply, h]
    · simp only [hA00, hA01, hA10, hA11, Matrix.conjTranspose_smul, hZ_h, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hs2C, Matrix.mul_one, Matrix.one_mul]
      simp [Matrix.add_apply, Matrix.smul_apply, hs2C]
    · simp only [hA00, hA01, hA10, hA11, Matrix.conjTranspose_smul, hZ_h, Matrix.conjTranspose_one,
        Complex.star_def, star_neg, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hs2C, Matrix.mul_one, Matrix.one_mul]
      simp [Matrix.add_apply, Matrix.smul_apply, hs2C]
    · simp only [hA01, hA11, Matrix.conjTranspose_smul, hZ_h, Matrix.conjTranspose_one,
        Complex.star_def, star_neg, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        neg_mul, mul_neg, neg_neg, hs2C, hZ_sq, Matrix.one_mul, ← smul_add]
      by_cases h : m' = m
      · subst h; simp [Matrix.add_apply, Matrix.smul_apply]; norm_num
      · simp [Matrix.add_apply, Matrix.smul_apply, h]
  -- 2. `g_adv` is col-0 passive (both `gBlk g_adv 0 0 = s2 • Zbip` and `gBlk g_adv 1 0 = s2 • 1` are diagonal!):
  have hPass_adv : IsPassiveColSlice g_adv 0 := by
    intro r s i j hij
    fin_cases r <;> fin_cases s <;>
      simp [hA00, hA10, Zbip, P01, P23, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  -- 3. `g_adv * g0` is STILL col-0 passive!
  have hG0_blks : gBlk g0 0 0 = Pp ∧ gBlk g0 1 0 = Pm := ⟨by ext i j; simp [gBlk, g0], by ext i j; simp [gBlk, g0]⟩
  have hBlkMul : ∀ (X Y : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (r : Qubit),
      gBlk (X * Y) r 0 = gBlk X r 0 * gBlk Y 0 0 + gBlk X r 1 * gBlk Y 1 0 := fun X Y r => by
    ext i j; simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply]
  have hProd0 : gBlk (g_adv * g0) 0 0 = (s2 : ℂ) • (Zbip * Pp + Pm) := by
    rw [hBlkMul, hA00, hA01, hG0_blks.1, hG0_blks.2]
    simp [smul_add]
  have hProd1 : gBlk (g_adv * g0) 1 0 = (s2 : ℂ) • (Pp - Zbip * Pm) := by
    rw [hBlkMul, hA10, hA11, hG0_blks.1, hG0_blks.2]
    simp [neg_smul, sub_eq_add_neg]
  have hZPp : Zbip * Pp = Pm * Zbip := by
    simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hZ_Hc]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]; ring
  have hZPm : Zbip * Pm = Pp * Zbip := by
    simp only [Pp, Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, hZ_Hc]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]; ring
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm Hc (weightedSignedC4H_herm (3 / 5) (4 / 5)) 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm Hc (weightedSignedC4H_herm (3 / 5) (4 / 5)) 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem Hc hHc_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem Hc hHc_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth Hc hHc_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth Hc hHc_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum Hc
  have hPass_prod : IsPassiveColSlice (g_adv * g0) 0 := by
    have h00_gram : (gBlk (g_adv * g0) 0 0)ᴴ * gBlk (g_adv * g0) 0 0 = P01 := by
      have hT1 : Pp * (Zbip * (Zbip * Pp)) = Pp := by
        rw [← Matrix.mul_assoc Zbip Zbip, hZ_sq, Matrix.one_mul, hPp2]
      have hT2 : Pp * (Zbip * Pm) = Pp * Zbip := by rw [hZPm, ← Matrix.mul_assoc, hPp2]
      have hT3 : Pm * (Zbip * Pp) = Pm * Zbip := by rw [hZPp, ← Matrix.mul_assoc, hPm2]
      rw [hProd0]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        hZ_h, hPp_h, hPm_h, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hT1, hT2, hT3, hPm2]
      rw [← smul_add, smul_smul, hs2C]
      have hComb : Pp + Pm * Zbip + (Pp * Zbip + Pm) = 1 + Zbip := by
        calc Pp + Pm * Zbip + (Pp * Zbip + Pm)
            = (Pp + Pm) + (Pp + Pm) * Zbip := by rw [Matrix.add_mul]; abel
          _ = 1 + Zbip := by rw [hSumP, Matrix.one_mul]
      rw [hComb]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, P01, P23] <;> norm_num
    have h11_gram : (gBlk (g_adv * g0) 1 0)ᴴ * gBlk (g_adv * g0) 1 0 = P23 := by
      have hT1 : Pp * (Zbip * Pm) = Pp * Zbip := by rw [hZPm, ← Matrix.mul_assoc, hPp2]
      have hT2 : Pm * (Zbip * Pp) = Pm * Zbip := by rw [hZPp, ← Matrix.mul_assoc, hPm2]
      have hT3 : Pm * (Zbip * (Zbip * Pm)) = Pm := by
        rw [← Matrix.mul_assoc Zbip Zbip, hZ_sq, Matrix.one_mul, hPm2]
      rw [hProd1]; simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        hZ_h, hPp_h, hPm_h, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hPp2, hT1, hT2, hT3]
      rw [← smul_sub, smul_smul, hs2C]
      have hComb : Pp - Pm * Zbip - (Pp * Zbip - Pm) = 1 - Zbip := by
        calc Pp - Pm * Zbip - (Pp * Zbip - Pm)
            = (Pp + Pm) - (Pp + Pm) * Zbip := by rw [Matrix.add_mul]; abel
          _ = 1 - Zbip := by rw [hSumP, Matrix.one_mul]
      rw [hComb]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Zbip, P01, P23] <;> norm_num
    have h01_gram : (gBlk (g_adv * g0) 0 0)ᴴ * gBlk (g_adv * g0) 1 0 = 0 := by
      have hT1 : Pp * (Zbip * Pp) = 0 := by rw [hZPp, ← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
      have hT2 : Pp * (Zbip * (Zbip * Pm)) = 0 := by
        rw [← Matrix.mul_assoc Zbip Zbip, hZ_sq, Matrix.one_mul, hPpPm]
      have hT4 : Pm * (Zbip * Pm) = 0 := by rw [hZPm, ← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
      rw [hProd0, hProd1]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        hZ_h, hPp_h, hPm_h, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, hT1, hT2, hPmPp, hT4,
        sub_self, add_zero, smul_zero]
    have h10_gram : (gBlk (g_adv * g0) 1 0)ᴴ * gBlk (g_adv * g0) 0 0 = 0 := by
      have h1 := congrArg Matrix.conjTranspose h01_gram
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h1
    intro r s i j hij
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [h00_gram]; simp [P01, Matrix.diagonal_apply_ne _ hij]
    · rw [h01_gram]; simp
    · rw [h10_gram]; simp
    · rw [h11_gram]; simp [P23, Matrix.diagonal_apply_ne _ hij]
  -- 4. `g0 * g_adv` IS ACTIVE: `(gBlk (g0 * g_adv) 0 0)ᴴ * gBlk (g0 * g_adv) 0 0 = Pm`, with `(0, 2)` entry `-3/10 ≠ 0`!
  have hAct_rev : ¬ IsPassiveColSlice (g0 * g_adv) 0 := by
    intro hP
    have hG0_01 : gBlk g0 0 1 = Pm := by ext i j; simp [gBlk, g0]
    have hRev0 : gBlk (g0 * g_adv) 0 0 = (s2 : ℂ) • (Pp * Zbip + Pm) := by
      rw [hBlkMul, hG0_blks.1, hG0_01, hA00, hA10]
      simp [smul_add]
    have hRev00 : (gBlk (g0 * g_adv) 0 0)ᴴ * gBlk (g0 * g_adv) 0 0 = Pm := by
      have hZPmZ : Zbip * Pp * Zbip = Pm := by
        rw [hZPp, Matrix.mul_assoc, hZ_sq, Matrix.mul_one]
      have hT1 : Zbip * (Pp * (Pp * Zbip)) = Pm := by
        rw [← Matrix.mul_assoc Pp Pp, hPp2, ← Matrix.mul_assoc, hZPmZ]
      have hT2 : Zbip * (Pp * Pm) = 0 := by rw [hPpPm, Matrix.mul_zero]
      have hT3 : Pm * (Pp * Zbip) = 0 := by rw [← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
      rw [hRev0]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        hZ_h, hPp_h, hPm_h, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hT1, hT2, hT3, hPm2,
        add_zero, zero_add]
      rw [← smul_add, smul_smul, hs2C]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have h02 := hP 0 0 0 2 (by decide)
    rw [hRev00] at h02
    simp only [Pm, invSectorP, Hc, weightedSignedC4H, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 2), smul_eq_mul, zero_sub] at h02
    norm_num at h02
  exact ⟨hgl, hPass_adv, hPass_prod, hAct_rev, Or.inr (Or.inl hAct_rev)⟩

end Boundary2PassiveClosure

/-!
## Section 3: Activity-Guarded Master Closures (`Codex Finding 1`), Shifted `K_3` Closure,
and Shared Mixed-Component Full-Word Interface for `PairsD2` Integration (`Codex Finding 2`)
-/

section Section3MasterClosuresAndMixedInterface

/-! ### 3A. Automatic Activity Guard (`‖vecIP F.u0p F.u0m‖ < 1`) & Upgraded Passive Closure -/

/-- **Automatic Activity Guard (`activeSliceFormGen_ip_lt_one_of_not_passive`):**
For ANY Hermitian involution `G0` (`G0.IsHermitian`, `G0 * G0 = 1`), ANY local gate
`g : CMatrix (Qubit × M) (Qubit × M)`, and ANY `F : ActiveSliceFormGen G0 g`,
non-passivity `¬ IsPassiveColSlice g 0` AUTOMATICALLY forces `‖vecIP F.u0p F.u0m‖ < 1`!
(Resolves Codex `11:00Z` Finding 1: `ActiveSliceFormGen` carries no `hip_lt` field, so
quantifying `(β)` over ALL `g` and ALL `F : ActiveSliceFormGen` is false at `g = 1`;
guarding with `¬ IsPassiveColSlice g 0` automatically supplies `‖vecIP F.u0p F.u0m‖ < 1`!) -/
theorem activeSliceFormGen_ip_lt_one_of_not_passive
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hAct : ¬ IsPassiveColSlice g 0)
    (F : ActiveSliceFormGen G0 g) :
    ‖vecIP F.u0p F.u0m‖ < 1 := by
  by_contra hGe
  push_neg at hGe
  have hLag := lagrange_identity_qubit F.u0p F.u0m F.hu0p F.hu0m
  have hDet0 : ‖F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1‖ = 0 := by
    have hSqLe : ‖F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1‖ ^ 2 ≤ 0 := by
      have h1 : (1 : ℝ) ≤ ‖vecIP F.u0p F.u0m‖ ^ 2 := by nlinarith
      linarith
    have hSq0 : ‖F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1‖ ^ 2 = 0 :=
      le_antisymm hSqLe (sq_nonneg _)
    exact sq_eq_zero_iff.mp hSq0
  have hDet : F.u0p 1 * F.u0m 0 - F.u0p 0 * F.u0m 1 = 0 := norm_eq_zero.mp hDet0
  have hNormIP : ‖vecIP F.u0p F.u0m‖ = 1 := by
    have hSq : ‖vecIP F.u0p F.u0m‖ ^ 2 = 1 := by rw [hDet0] at hLag; linarith
    have hNonneg : 0 ≤ ‖vecIP F.u0p F.u0m‖ := norm_nonneg _
    nlinarith
  let ω : ℂ := vecIP F.u0p F.u0m
  have hω_unit : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hNormIP]; norm_num
  have hu0p_eq : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
    simpa [vecIP, Fin.sum_univ_two] using F.hu0p
  have hω_def : ω = star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1 := by
    simp [ω, vecIP, Fin.sum_univ_two]
  have hCol0 : F.u0m 0 = ω * F.u0p 0 := by
    rw [hω_def]
    linear_combination F.u0m 0 * hu0p_eq.symm + star (F.u0p 1) * hDet
  have hCol1 : F.u0m 1 = ω * F.u0p 1 := by
    rw [hω_def]
    linear_combination F.u0m 1 * hu0p_eq.symm - star (F.u0p 0) * hDet
  have hCol : ∀ r : Qubit, F.u0m r = ω * F.u0p r := fun r => by
    fin_cases r; exact hCol0; exact hCol1
  -- Therefore `(gBlk g r 0)ᴴ * gBlk g s 0 = (star (F.u0p r) * F.u0p s) • 1` is diagonal!
  apply hAct
  intro r s i j hij
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hGram : (gBlk g r 0)ᴴ * gBlk g s 0 = (star (F.u0p r) * F.u0p s) • (1 : CMatrix M M) := by
    rw [F.hBlk0 r, F.hBlk0 s]
    have hProd : ∀ (a b c d : ℂ),
        (a • (F.V0 * Pp) + b • (F.V0 * Pm))ᴴ * (c • (F.V0 * Pp) + d • (F.V0 * Pm)) =
        (star a * c) • Pp + (star b * d) • Pm := fun a b c d => by
      have hT1 : Pp * (F.V0ᴴ * (F.V0 * Pp)) = Pp := by
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPp2]
      have hT2 : Pp * (F.V0ᴴ * (F.V0 * Pm)) = 0 := by
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPpPm]
      have hT3 : Pm * (F.V0ᴴ * (F.V0 * Pp)) = 0 := by
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPmPp]
      have hT4 : Pm * (F.V0ᴴ * (F.V0 * Pm)) = Pm := by
        rw [← Matrix.mul_assoc F.V0ᴴ F.V0, F.hV0_l, Matrix.one_mul, hPm2]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc, hT1, hT2, hT3, hT4, smul_zero, add_zero, zero_add]
      rw [mul_comm c (star a), mul_comm d (star b)]
    rw [hProd, hCol r, hCol s, star_mul']
    have hCoef : star ω * star (F.u0p r) * (ω * F.u0p s) = star (F.u0p r) * F.u0p s := by
      calc star ω * star (F.u0p r) * (ω * F.u0p s)
          = (star ω * ω) * (star (F.u0p r) * F.u0p s) := by ring
        _ = star (F.u0p r) * F.u0p s := by rw [hω_unit, one_mul]
    rw [hCoef, ← smul_add, hSumP]
  rw [hGram, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]

/-- **Upgraded One-Site Passive Closure (`HasOneSitePassiveSepClosureA`):**
Extends the old 3-way closure (`PreservesZ ∨ ProductLocal ∨ MediatorDiag`) with arbitrary
orthogonal mediator-sector-monomial partitions (`IsMediatorSectorMonomial P`), explicitly
absorbing our exact `g_test` countermodel (`countermodel_all_passive_not_3way_gtest`)! -/
def HasOneSitePassiveSepClosureA {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Prop :=
  (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
  (∀ g, localLiftA g ∈ ctx.G → IsProductLocalA g) ∨
  ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
   (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)) ∨
  (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
     (P : S → CMatrix (Qubit × B) (Qubit × B)),
     (∀ s, (P s)ᴴ = P s) ∧ (∀ s, P s * P s = P s) ∧
     (∀ s t, s ≠ t → P s * P t = 0) ∧ (∑ s, P s = 1) ∧
     (∀ g, localLiftA g ∈ ctx.G → IsMediatorSectorMonomial P (localLiftA g)) ∧
     (∀ h, localLiftB h ∈ ctx.G → IsMediatorSectorMonomial P (localLiftB h)))

/-- Symmetric site-`B` version of `HasOneSitePassiveSepClosureA`. -/
def HasOneSitePassiveSepClosureB {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) : Prop :=
  (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
  (∀ h, localLiftB h ∈ ctx.G → IsProductLocalA h) ∨
  ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
   (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)) ∨
  (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
     (P : S → CMatrix (Qubit × B) (Qubit × B)),
     (∀ s, (P s)ᴴ = P s) ∧ (∀ s, P s * P s = P s) ∧
     (∀ s t, s ≠ t → P s * P t = 0) ∧ (∑ s, P s = 1) ∧
     (∀ g, localLiftA g ∈ ctx.G → IsMediatorSectorMonomial P (localLiftA g)) ∧
     (∀ h, localLiftB h ∈ ctx.G → IsMediatorSectorMonomial P (localLiftB h)))

/-- Every `HasOneSitePassiveSepClosureA` discharges arbitrary-depth `IsPSDProductSum` (hence PPT). -/
theorem oneSitePassiveSepClosureA_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hClose : HasOneSitePassiveSepClosureA ctx) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hω_psd : IsPSDProductSum ctx.ω.matrix := by
    rw [hω_diag]; exact isPSDProductSum_diagonal_nonneg w hw
  have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 ha; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha (congrArg Prod.fst h0)
    simp [hne]
  rcases hClose with hPres | hProd | ⟨hDA, hDB⟩ | ⟨S, _, _, P, hPh, hPi, hPo, hPs, hMA, hMB⟩
  · exact oneSite_Z_invariance_sep ctx.ω.matrix ctx.ω.positive hωZA word
      (fun g hg => hPres g (hMem (.siteA g) hg)) ρM hρM
  · exact oneSite_productLocalA_sep ctx.ω.matrix hω_psd word
      (fun g hg => hProd g (hMem (.siteA g) hg)) ρM hρM
  · exact classical_mediator_controlled_sep ctx.ω.matrix hω_psd word
      (fun g hg => hDA g (hMem (.siteA g) hg))
      (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
  · rw [hω_diag, localCircuit_eq_reverse_prod]
    apply isMediatorSectorMonomial_sep P hPh hPo _ _ w hw ρM hρM
    apply isMediatorSectorMonomial_list_prod P hPi hPo hPs
    intro W hW
    rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
    have hl' : l ∈ word := List.mem_reverse.mp hl
    cases l with
    | siteA g => exact hMA g (hMem (.siteA g) hl')
    | siteB h => exact hMB h (hMem (.siteB h) hl')

/-- Symmetric site-`B` version of `oneSitePassiveSepClosureA_sep`. -/
theorem oneSitePassiveSepClosureB_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hClose : HasOneSitePassiveSepClosureB ctx) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  have hω_psd : IsPSDProductSum ctx.ω.matrix := by
    rw [hω_diag]; exact isPSDProductSum_diagonal_nonneg w hw
  have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 hb; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => hb (congrArg Prod.snd h0)
    simp [hne]
  rcases hClose with hPres | hProd | ⟨hDA, hDB⟩ | ⟨S, _, _, P, hPh, hPi, hPo, hPs, hMA, hMB⟩
  · exact oneSite_Z_invariance_B_sep ctx.ω.matrix ctx.ω.positive hωZB word
      (fun h hh => hPres h (hMem (.siteB h) hh)) ρM hρM
  · exact oneSite_productLocalB_sep ctx.ω.matrix hω_psd word
      (fun h hh => hProd h (hMem (.siteB h) hh)) ρM hρM
  · exact classical_mediator_controlled_sep ctx.ω.matrix hω_psd word
      (fun g hg => hDA g (hMem (.siteA g) hg))
      (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
  · rw [hω_diag, localCircuit_eq_reverse_prod]
    apply isMediatorSectorMonomial_sep P hPh hPo _ _ w hw ρM hρM
    apply isMediatorSectorMonomial_list_prod P hPi hPo hPs
    intro W hW
    rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
    have hl' : l ∈ word := List.mem_reverse.mp hl
    cases l with
    | siteA g => exact hMA g (hMem (.siteA g) hl')
    | siteB h => exact hMB h (hMem (.siteB h) hl')

/-! ### 3B. Activity-Guarded Shifted Non-Bipartite Master `v3` & 4-Vertex Master `v4` (`Codex Finding 1` Fixed!) -/

/-- **Activity-Guarded Shifted Non-Bipartite Master Separability (`ctx_nonbipartite_shifted_involution_literal_sep_v3`):**
Completely resolves Codex `11:00Z` Finding 1 on shifted non-bipartite involutions:
1. **ZERO unguarded `ActiveSliceFormGen` premise!** Every `(β)` condition is guarded by BOTH
   `¬ IsPassiveColSlice _ 0` AND `‖vecIP F.u0p F.u0m‖ < 1` (never vacuous/false on `g = 1`!).
2. **Directly invokes Section 1's two-site `(β)` elimination theorems**
   (`nonbipartite_shifted_beta_arbitrary_W_twoSite_false` + `nonbipartite_shifted_beta_W_sym_twoSite_false`)
   INSIDE the proof to kill `(β)` on site `A` whenever `c0 * x0 + (1 - c0) * x1 ≠ 0` (for **ARBITRARY `Fg.W`**!)
   OR whenever `Fg.W * G0 * Fg.Wᴴ = ±G0` (with the explicit `c0 = 1/2, x0 + x1 = 0, sW = -1` antipodal guard)!
   Hence `hNoBetaCornerA` ONLY guards the exact vanishing-coefficient non-`±G0`-symmetric corner!
3. **Upgrades `hOneSitePassA` / `hOneSitePassB`** to `HasOneSitePassiveSepClosureA/B` (absorbing `g_test`!).
4. **Strengthens conclusion from PPT to `IsPSDProductSum`** (ready for `classD_componentPinch_sum_sep`!). -/
theorem ctx_nonbipartite_shifted_involution_literal_sep_v3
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    -- Activity-guarded `(β)` exclusion on site `B` (NEVER quantified over passive gates or `g = 1`!):
    (hNoBetaActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    -- Activity-guarded VANISHING-COEFFICIENT NON-SYMMETRIC `(β)` corner on site `A`:
    -- Section 1's two-site theorems ALREADY kill ALL other `(β)` cases on site `A` unconditionally!
    (hNoBetaCornerA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 →
        ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * (Matrix.diagonal d0 + γ0 • H) * Fg.Wᴴ = (sW : ℂ) • (Matrix.diagonal d0 + γ0 • H) →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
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
      -- First establish site-`B` active normal form (using activity-guarded `hNoBetaActiveB` + `ip_lt_one_of_not_passive`)!
      have hExtractB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
          ∃ F : ActiveSliceFormGen G0 h,
            (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
            F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
            F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
            F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
        intro h hh hAct0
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
        exact nonbipartite_shifted_alpha_monomial H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
          hG0_herm hG0_sq hTrPp hTrPm h hhl hhr hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L
          (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPop hAct0
          (fun F => hNoBetaActiveB h hh hAct0 F (activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq h hAct0 F))
      have hAllActB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
          IsSectorMonomialABPerm P (localLiftB h) := fun h hh hAct0 => by
        obtain ⟨F, hV0_sym, hWh_Pp, hWh_Pm, hup_m, hum_m⟩ := hExtractB h hh hAct0
        exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F
          hV0_sym hWh_Pp hWh_Pm hup_m hum_m
      -- Extract witness `Fh0` for active `h0` with `Fh0.Wᴴ * G0 * Fh0.W = (1 : ℂ) • G0`!
      obtain ⟨Fh0, _, hWh0_Pp, hWh0_Pm, _, _⟩ := hExtractB h0 hh0_mem hh0_act
      have hipB0 : ‖vecIP Fh0.u0p Fh0.u0m‖ < 1 :=
        activeSliceFormGen_ip_lt_one_of_not_passive G0 hG0_herm hG0_sq h0 hh0_act Fh0
      have hFh0W : Fh0.Wᴴ * G0 * Fh0.W = (1 : ℂ) • G0 := by
        have hComm : Fh0.Wᴴ * G0 = G0 * Fh0.Wᴴ := by
          have hSub : invSectorP G0 0 - invSectorP G0 1 = G0 := invSectorP_sub_eq G0
          calc Fh0.Wᴴ * G0
              = Fh0.Wᴴ * (invSectorP G0 0 - invSectorP G0 1) := congrArg (Fh0.Wᴴ * ·) hSub.symm
            _ = Fh0.Wᴴ * invSectorP G0 0 - Fh0.Wᴴ * invSectorP G0 1 := Matrix.mul_sub _ _ _
            _ = invSectorP G0 0 * Fh0.Wᴴ - invSectorP G0 1 * Fh0.Wᴴ := by rw [hWh0_Pp, hWh0_Pm]
            _ = (invSectorP G0 0 - invSectorP G0 1) * Fh0.Wᴴ := (Matrix.sub_mul _ _ _).symm
            _ = G0 * Fh0.Wᴴ := congrArg (· * Fh0.Wᴴ) hSub
        rw [hComm, Matrix.mul_assoc, Fh0.hW_l, Matrix.mul_one, one_smul]
      -- Now discharge site-`A` active `(β)` DIRECTLY using Section 1's two-site theorems!
      have hAllActA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
          IsSectorMonomialABPerm P (localLiftA g) := by
        intro g hg hAct0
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
          by_cases hCoeff : ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - 1 * w (0, 1)) +
              (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - 1 * w (1, 1)) ≠ 0
          · -- Killed UNCONDITIONALLY for ARBITRARY `Fg.W` by Section 1!
            exact nonbipartite_shifted_beta_arbitrary_W_twoSite_false ctx H hH hDiag hConn
              a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hω_diag
              p0 p1 hp0 hp1 hpSum g h0 hgl hg hh0_mem Fg hActIP hBeta Fh0 hipB0 1 hFh0W
              hCoeff hAdj10.1 hAdj10.2 hPop
          · push_neg at hCoeff
            have hCoeff' : ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
                (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 := by simpa using hCoeff
            apply hNoBetaCornerA g hg hAct0 Fg hActIP hBeta hCoeff'
            intro sW hsW hFgW
            -- If `Fg.W` is `±G0`-symmetric, Section 1 kills every case outside the exact antipodal corner!
            by_contra hNotAntipod
            have hsW_or : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨
                (w (0, 0) - 1 * w (0, 1)) + (w (1, 0) - 1 * w (1, 1)) ≠ 0 ∨
                sW = 1 ∨ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 ≠ 0 := by
              by_contra hNeg; push_neg at hNeg
              rcases hNeg with ⟨h1, h2, h3, h4⟩
              have hsWm1 : sW = -1 := hsW.resolve_left h3
              exact hNotAntipod ⟨h1, by simpa using h2, hsWm1, h4⟩
            exact nonbipartite_shifted_beta_W_sym_twoSite_false ctx H hH hDiag hConn
              a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hω_diag
              B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA g h0 hg hh0_mem Fg hActIP hBeta
              sW hsW hFgW Fh0 hipB0 1 (Or.inl rfl) hFh0W hsW_or
        obtain ⟨F, hV0_sym, hWh_Pp, hWh_Pm, hup_m, hum_m⟩ := nonbipartite_shifted_alpha_monomial
          H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr
          hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L p0 p1 hp0 hp1 hpSum hPop hAct0 hNoBeta_g
        exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F
          hV0_sym hWh_Pp hWh_Pm hup_m hum_m
      have hAllMonoA : ∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialABPerm P (localLiftA g) := by
        intro g hg
        by_cases hPass : IsPassiveColSlice g 0
        · exact siteA_passive_mul_active_isSectorMonomial ctx P
            (fun s => (invSectorP_herm G0 hG0_herm s).eq)
            (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
            g0 hg0_mem (hAllActA g0 hg0_mem hg0_act) hAllActA g hg
            (hSixWordA g0 hg0_mem hg0_act g hg hPass)
        · exact hAllActA g hg hPass
      have hAllMonoB : ∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialABPerm P (localLiftB h) := by
        intro h hh
        by_cases hPass : IsPassiveColSlice h 0
        · exact siteB_passive_mul_active_isSectorMonomial ctx P
            (fun s => (invSectorP_herm G0 hG0_herm s).eq)
            (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
            h0 hh0_mem (hAllActB h0 hh0_mem hh0_act) hAllActB h hh
            (hSixWordB h0 hh0_mem hh0_act h hh hPass)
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

/-- Direct PPT corollary of `ctx_nonbipartite_shifted_involution_literal_sep_v3`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v3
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaCornerA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 →
        ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * (Matrix.diagonal d0 + γ0 • H) * Fg.Wᴴ = (sW : ℂ) • (Matrix.diagonal d0 + γ0 • H) →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
        False) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (ctx_nonbipartite_shifted_involution_literal_sep_v3 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep
    hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA
    hSixWordB hNoBetaActiveB hNoBetaCornerA)

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v3`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v3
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaActiveB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
        ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaCornerA : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 →
        ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * (Matrix.diagonal d0 + γ0 • H) * Fg.Wᴴ = (sW : ℂ) • (Matrix.diagonal d0 + γ0 • H) →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
        False) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v3 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hNoBetaActiveB
    hNoBetaCornerA

/-- **Activity-Guarded Connected 4-Vertex Involution Master Separability `v4`
(`ctx_connected_4vertex_involution_r2_typeI_sep_v4`):**
Resolves Codex `11:00Z` Finding 1 on BOTH branches (bipartite weighted signed-`C_4` AND
non-bipartite 4-vertex triangle):
- Guards EVERY `(β)` premise with `¬ IsPassiveColSlice _ 0` (and `‖vecIP F.u0p F.u0m‖ < 1`!),
  eliminating the false identity-gate premise of `v3`.
- Wires Section 1's two-site `(β)` elimination (`ctx_nonbipartite_shifted_involution_literal_sep_v3`)
  directly on the triangle branch.
- Upgrades `hOneSitePassA/B` to `HasOneSitePassiveSepClosureA/B` (absorbing `g_test`).
- Returns `IsPSDProductSum` (stronger than PPT). -/
theorem ctx_connected_4vertex_involution_r2_typeI_sep_v4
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    -- Activity-guarded triangle `(β)` (site B + exact vanishing-coeff non-sym corner on site A):
    (hNoBetaActiveB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen H h, ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaCornerA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * H * Fg.Wᴴ = (sW : ℂ) • H →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
        False)
    -- Activity-guarded bipartite weighted signed-`C_4` `(β)` (`ActiveSliceForm` already carries `hip_lt`!):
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
        obtain ⟨ctB0, stB0, Fh0, hctB0, _, hGtB0, _, hWhB0_Pp, hWhB0_Pm, huB0p_m, huB0m_m, _, _⟩ :=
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
          have hMono_h : IsSectorMonomialABPerm (gaugeTiltedSectorP G cth sth) (localLiftB h) :=
            activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteB G cth sth hcth h Fh
              hGth hV_sym hWh_Pp hWh_Pm hup_m hum_m
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 cth sth hct0 hcth
            hLock (localLiftB h) hMono_h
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
            rw [hctB0, mul_one, hLock0, hLock_g] at hId
            linarith
          have hMono_g : IsSectorMonomialABPerm (gaugeTiltedSectorP G ctg stg) (localLiftA g) :=
            activeSliceForm_tilted_monomial_to_isSectorMonomialABPerm_siteA G ctg stg hctg g Fg
              hGtg hV_sym hWh_Pp hWh_Pm hup_m hum_m
          exact isSectorMonomialABPerm_gaugeTiltedSectorP_of_collinear G ct0 st0 ctg stg hct0 hctg
            hLock (localLiftA g) hMono_g
        have hAllMonoA : ∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialABPerm P (localLiftA g) := by
          intro g hg
          by_cases hPass : IsPassiveColSlice g 0
          · exact siteA_passive_mul_active_isSectorMonomial ctx P (fun s => (hP_herm s).eq)
              hP_idem hP_orth g0 hg0_mem (hAllActA g0 hg0_mem hg0_act) hAllActA g hg
              (hSixWordA g0 hg0_mem hg0_act g hg hPass)
          · exact hAllActA g hg hPass
        have hAllMonoB : ∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialABPerm P (localLiftB h) := by
          intro h hh
          by_cases hPass : IsPassiveColSlice h 0
          · exact siteB_passive_mul_active_isSectorMonomial ctx P (fun s => (hP_herm s).eq)
              hP_idem hP_orth h0 hh0_mem (hAllActB h0 hh0_mem hh0_act) hAllActB h hh
              (hSixWordB h0 hh0_mem hh0_act h hh hPass)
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
  · have hG0_eq : Matrix.diagonal (fun _ : Qubit × B => (0 : ℂ)) + (1 : ℂ) • H = H := by
      simp [Matrix.diagonal_zero]
    have hTrH : Matrix.trace H = 0 := by simp [Matrix.trace, Matrix.diag_apply, hDiag]
    have hTr1 : Matrix.trace (1 : CMatrix (Qubit × B) (Qubit × B)) = (4 : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, hCard]
    have hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 0)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_add, Matrix.trace_smul, hTr1, hTrH]; norm_num
    have hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 1)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_sub, Matrix.trace_smul, hTr1, hTrH]; norm_num
    let liftForm : ∀ {g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))},
        ActiveSliceFormGen (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) g →
        ActiveSliceFormGen H g := fun F =>
      { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
        W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
        u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
        hBlk0 := fun a' => by simpa only [hG0_eq] using F.hBlk0 a',
        hBlk1 := fun a' => by simpa only [hG0_eq] using F.hBlk1 a' }
    exact ctx_nonbipartite_shifted_involution_literal_sep_v3 ctx H hHerm hDiag hConn a b c
      hab hbc hca (fun _ => 0) 1 one_ne_zero (by rwa [hG0_eq]) (by rwa [hG0_eq]) hTrPp hTrPm
      hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      hOneSitePassA hOneSitePassB hSixWordA hSixWordB
      (fun h hh hAct F hIP => hNoBetaActiveB_tri h hh hAct (liftForm F) hIP)
      (fun g hg hAct Fg hIP hBeta hCoeff hAntipod =>
        hNoBetaCornerA_tri g hg hAct (liftForm Fg) hIP hBeta hCoeff
          (fun sW hsW hW => hAntipod sW hsW (by simpa only [hG0_eq] using hW)))

/-- Direct PPT corollary of `ctx_connected_4vertex_involution_r2_typeI_sep_v4`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_v4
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaActiveB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen H h, ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaCornerA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * H * Fg.Wᴴ = (sW : ℂ) • H →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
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
  isPSDProductSum_ppt (ctx_connected_4vertex_involution_r2_typeI_sep_v4 ctx H hCard hHerm hDiag
    hSq hConn hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hNoBetaActiveB_tri hNoBetaCornerA_tri
    hNoBetaActiveB_G hNoBetaActiveA_G)

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_v4`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_v4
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaActiveB_tri : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
      ∀ F : ActiveSliceFormGen H h, ‖vecIP F.u0p F.u0m‖ < 1 → ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaCornerA_tri : ∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
      ∀ Fg : ActiveSliceFormGen H g,
        ‖vecIP Fg.u0p Fg.u0m‖ < 1 → ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 →
        ‖Fg.u0p 0‖ ^ 2 * (w (0, 0) - w (0, 1)) +
          (1 - ‖Fg.u0p 0‖ ^ 2) * (w (1, 0) - w (1, 1)) = 0 →
        (∀ sW : ℝ, (sW = 1 ∨ sW = -1) →
          Fg.W * H * Fg.Wᴴ = (sW : ℂ) • H →
          ‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ (w (0, 0) - w (0, 1)) + (w (1, 0) - w (1, 1)) = 0 ∧
          sW = -1 ∧ Fg.u0p 1 * Fg.u0m 0 + Fg.u0p 0 * Fg.u0m 1 = 0) →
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
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_v4 ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hNoBetaActiveB_tri hNoBetaCornerA_tri
    hNoBetaActiveB_G hNoBetaActiveA_G

/-! ### 3C. `|J| = 3` Shifted `K_3` Arbitrary-Depth Monomial Closure -/

/-- A full-space unitary `W` is **`K_3`-sector-preserving** relative to orthogonal projectors
`(Pplus, Pminus)` (`Pplus + Pminus = 1`, where on `K_3` `Pplus` is the 1D sector carrying
arbitrary product local qubit unitaries `UA_p ⊗ UB_p` and `Pminus` is the 2D sector carrying
`Z_A`-monomial `a' = πA a` with arbitrary `B-M` action `WB_m a`). -/
def IsK3SectorPreserving {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M) (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ (UA_p UB_p : CMatrix Qubit Qubit) (VP_p : CMatrix M M)
    (πA : Qubit → Qubit) (WB_m : Qubit → CMatrix (Qubit × M) (Qubit × M)),
    ∀ a' b' m' a b m,
      W ((a', b'), m') ((a, b), m) =
        UA_p a' a * UB_p b' b * (Pplus * VP_p * Pplus) m' m +
        (if a' = πA a then
          (((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * WB_m a *
           ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b', m') (b, m)
        else 0)

theorem isK3SectorPreserving_one {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hSum : Pplus + Pminus = 1) :
    IsK3SectorPreserving Pplus Pminus (1 : CMatrix (Whole M) (Whole M)) := by
  refine ⟨1, 1, 1, id, fun _ => 1, fun a' b' m' a b m => ?_⟩
  have h1 : Pplus * (1 : CMatrix M M) * Pplus = Pplus := by rw [Matrix.mul_one, hPp_idem]
  have h2 : ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * 1 * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ Pminus := by
    rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPm_idem]
  rw [h1, h2]
  by_cases ha : a' = a
  · subst ha
    by_cases hb : b' = b
    · subst hb
      have hS := congrFun (congrFun hSum m') m
      simp only [Matrix.add_apply, Matrix.one_apply] at hS
      simp only [id_eq, ↓reduceIte, Matrix.one_apply_eq, one_mul, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      simpa using hS.symm
    · have hne : ((a', b'), m') ≠ ((a', b), m) := fun h0 => hb (congrArg (fun x => x.1.2) h0)
      simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne hb]
  · have hne : ((a', b'), m') ≠ ((a, b), m) := fun h0 => ha (congrArg (fun x => x.1.1) h0)
    simp [Matrix.one_apply_ne hne, Matrix.one_apply_ne ha, ha]

theorem isK3SectorPreserving_mul {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (W1 W2 : CMatrix (Whole M) (Whole M))
    (h1 : IsK3SectorPreserving Pplus Pminus W1)
    (h2 : IsK3SectorPreserving Pplus Pminus W2) :
    IsK3SectorPreserving Pplus Pminus (W1 * W2) := by
  obtain ⟨UA1, UB1, V1, π1, WB1, hE1⟩ := h1
  obtain ⟨UA2, UB2, V2, π2, WB2, hE2⟩ := h2
  refine ⟨UA1 * UA2, UB1 * UB2, V1 * Pplus * V2, π1 ∘ π2,
    fun a => WB1 (π2 a) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * WB2 a, fun a' b' m' a b m => ?_⟩
  let Q1p : CMatrix M M := Pplus * V1 * Pplus
  let Q2p : CMatrix M M := Pplus * V2 * Pplus
  let IPm : CMatrix (Qubit × M) (Qubit × M) := (1 : CMatrix Qubit Qubit) ⊗ₖ Pminus
  have hQp_prod : Q1p * Q2p = Pplus * (V1 * Pplus * V2) * Pplus := by
    simp only [Q1p, Q2p, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pplus Pplus, hPp_idem]
  have hCross1 : ∀ x b1 b2, ∑ k : M, Q1p m' k * (IPm * WB2 x * IPm) (b1, k) (b2, m) = 0 := by
    intro x b1 b2
    let R2 : CMatrix M M := Matrix.of fun r s => (WB2 x * IPm) (b1, r) (b2, s)
    have hEq : ∑ k : M, Q1p m' k * (IPm * WB2 x * IPm) (b1, k) (b2, m) =
        ∑ k : M, (Pplus * V1 * Pplus) m' k * (Pminus * R2) k m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b1]
      · simp only [IPm, R2, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Matrix.of_apply]
      · intro c _ hc; apply Finset.sum_eq_zero; intro r _
        simp [IPm, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hc)]
      · intro hb; exact absurd (Finset.mem_univ b1) hb
    rw [hEq, ← Matrix.mul_apply]
    have hZ : Pplus * V1 * Pplus * (Pminus * R2) = 0 := by
      calc Pplus * V1 * Pplus * (Pminus * R2)
          = Pplus * V1 * (Pplus * Pminus) * R2 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hOrth, Matrix.mul_zero, Matrix.zero_mul]
    rw [hZ]; rfl
  have hCross2 : ∀ x b1 b2, ∑ k : M, (IPm * WB1 x * IPm) (b1, m') (b2, k) * Q2p k m = 0 := by
    intro x b1 b2
    let R1 : CMatrix M M := Matrix.of fun r s => (IPm * WB1 x) (b1, r) (b2, s)
    have hEq : ∑ k : M, (IPm * WB1 x * IPm) (b1, m') (b2, k) * Q2p k m =
        ∑ k : M, (R1 * Pminus) m' k * (Pplus * V2 * Pplus) k m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b2]
      · simp only [IPm, R1, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply, Matrix.of_apply]
      · intro c _ hc; apply Finset.sum_eq_zero; intro r _
        simp [IPm, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hc]
      · intro hb; exact absurd (Finset.mem_univ b2) hb
    rw [hEq, ← Matrix.mul_apply]
    have hZ : R1 * Pminus * (Pplus * V2 * Pplus) = 0 := by
      calc R1 * Pminus * (Pplus * V2 * Pplus)
          = R1 * (Pminus * Pplus) * V2 * Pplus := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hOrth', Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hZ]; rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hE1, hE2]
  have hExpand : ∀ ak bk mk,
      (UA1 a' ak * UB1 b' bk * Q1p m' mk +
        if a' = π1 ak then (IPm * WB1 ak * IPm) (b', m') (bk, mk) else 0) *
      (UA2 ak a * UB2 bk b * Q2p mk m +
        if ak = π2 a then (IPm * WB2 a * IPm) (bk, mk) (b, m) else 0) =
      (UA1 a' ak * UA2 ak a) * (UB1 b' bk * UB2 bk b) * (Q1p m' mk * Q2p mk m) +
      (if ak = π2 a then (UA1 a' ak * UB1 b' bk) * (Q1p m' mk * (IPm * WB2 a * IPm) (bk, mk) (b, m)) else 0) +
      (if a' = π1 ak then (UA2 ak a * UB2 bk b) * ((IPm * WB1 ak * IPm) (b', m') (bk, mk) * Q2p mk m) else 0) +
      (if a' = π1 ak ∧ ak = π2 a then (IPm * WB1 ak * IPm) (b', m') (bk, mk) * (IPm * WB2 a * IPm) (bk, mk) (b, m) else 0) := by
    intro ak bk mk
    by_cases hA2 : ak = π2 a
    · subst hA2
      by_cases hA1 : a' = π1 (π2 a)
      · simp only [hA1, and_self, ↓reduceIte]; ring
      · simp only [hA1, false_and, ↓reduceIte]; ring
    · by_cases hA1 : a' = π1 ak <;>
        simp only [hA1, hA2, and_false, ↓reduceIte] <;> ring
  change (∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
      (UA1 a' ak * UB1 b' bk * Q1p m' mk +
        if a' = π1 ak then (IPm * WB1 ak * IPm) (b', m') (bk, mk) else 0) *
      (UA2 ak a * UB2 bk b * Q2p mk m +
        if ak = π2 a then (IPm * WB2 a * IPm) (bk, mk) (b, m) else 0)) = _
  simp_rw [hExpand, Finset.sum_add_distrib]
  have hT1 : (∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
      (UA1 a' ak * UA2 ak a) * (UB1 b' bk * UB2 bk b) * (Q1p m' mk * Q2p mk m)) =
      (UA1 * UA2) a' a * (UB1 * UB2) b' b * (Pplus * (V1 * Pplus * V2) * Pplus) m' m := by
    rw [← hQp_prod, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∀ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
        (UA1 a' ak * UA2 ak a) * (UB1 b' bk * UB2 bk b) * (Q1p m' mk * Q2p mk m) =
        (UA1 a' ak * UA2 ak a) * ((∑ bk : Qubit, UB1 b' bk * UB2 bk b) * (∑ mk : M, Q1p m' mk * Q2p mk m)) := by
      intro ak
      trans (∑ bk : Qubit, (UA1 a' ak * UA2 ak a) * (UB1 b' bk * UB2 bk b) * (∑ mk : M, Q1p m' mk * Q2p mk m))
      · refine Finset.sum_congr rfl fun bk _ => ?_; rw [Finset.mul_sum]
      · rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    simp_rw [h1, ← Finset.sum_mul, mul_assoc]
  have hT2 : (∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
      if ak = π2 a then (UA1 a' ak * UB1 b' bk) * (Q1p m' mk * (IPm * WB2 a * IPm) (bk, mk) (b, m)) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro ak _; apply Finset.sum_eq_zero; intro bk _
    by_cases hAk : ak = π2 a
    · simp only [hAk, ↓reduceIte, ← Finset.mul_sum, hCross1, mul_zero]
    · simp [hAk]
  have hT3 : (∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
      if a' = π1 ak then (UA2 ak a * UB2 bk b) * ((IPm * WB1 ak * IPm) (b', m') (bk, mk) * Q2p mk m) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro ak _; apply Finset.sum_eq_zero; intro bk _
    by_cases hAk : a' = π1 ak
    · simp only [hAk, ↓reduceIte, ← Finset.mul_sum, hCross2, mul_zero]
    · simp [hAk]
  have hT4 : (∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
      if a' = π1 ak ∧ ak = π2 a then (IPm * WB1 ak * IPm) (b', m') (bk, mk) * (IPm * WB2 a * IPm) (bk, mk) (b, m) else 0) =
      if a' = (π1 ∘ π2) a then (IPm * (WB1 (π2 a) * IPm * WB2 a) * IPm) (b', m') (b, m) else 0 := by
    rw [Finset.sum_eq_single (π2 a)]
    · by_cases hA' : a' = π1 (π2 a)
      · simp only [Function.comp_apply, hA', and_self, ↓reduceIte]
        have hIdem : IPm * IPm = IPm := by
          simp only [IPm, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPm_idem]
        have hM : IPm * (WB1 (π2 a) * IPm * WB2 a) * IPm =
            (IPm * WB1 (π2 a) * IPm) * (IPm * WB2 a * IPm) := by
          calc IPm * (WB1 (π2 a) * IPm * WB2 a) * IPm
              = IPm * WB1 (π2 a) * (IPm * IPm) * WB2 a * IPm := by rw [hIdem]; simp only [Matrix.mul_assoc]
            _ = (IPm * WB1 (π2 a) * IPm) * (IPm * WB2 a * IPm) := by simp only [Matrix.mul_assoc]
        rw [hM, Matrix.mul_apply, Fintype.sum_prod_type]
      · simp [Function.comp_apply, hA']
    · intro ak _ hak; apply Finset.sum_eq_zero; intro bk _; apply Finset.sum_eq_zero; intro mk _; simp [hak]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hT1, hT2, hT3, hT4, add_zero, add_zero]

theorem isK3SectorPreserving_list_prod {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (hSum : Pplus + Pminus = 1)
    (L : List (CMatrix (Whole M) (Whole M)))
    (hL : ∀ W ∈ L, IsK3SectorPreserving Pplus Pminus W) :
    IsK3SectorPreserving Pplus Pminus L.prod := by
  induction L with
  | nil => exact isK3SectorPreserving_one Pplus Pminus hPp_idem hPm_idem hSum
  | cons W Ws ih =>
    rw [List.prod_cons]
    exact isK3SectorPreserving_mul Pplus Pminus hPp_idem hPm_idem hOrth hOrth' W Ws.prod
      (hL W (by simp)) (ih fun X hX => hL X (by simp [hX]))

/-- **Arbitrary-Depth Shifted `K_3` Separability (`ctx_k3_shifted_involution_sep`):**
For ANY arbitrary-depth word `word` whose local letters are `IsK3SectorPreserving Pplus Pminus`
(arbitrary product qubit unitaries on the 1D sector `Pplus` + `Z_A`-monomial action on the 2D sector
`Pminus`), returns `IsPSDProductSum` via `sector_preserving_K3_arbitrary_depth_sep`! -/
theorem ctx_k3_shifted_involution_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (Pplus Pminus : CMatrix (Qubit × B) (Qubit × B))
    (hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (hSum : Pplus + Pminus = 1)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hWordK3 : ∀ l ∈ word, IsK3SectorPreserving Pplus Pminus l.toMatrix)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) := by
  rw [hω_diag, localCircuit_eq_reverse_prod]
  have hProd : IsK3SectorPreserving Pplus Pminus (word.reverse.map LocalLetter.toMatrix).prod := by
    apply isK3SectorPreserving_list_prod Pplus Pminus hPp_idem hPm_idem hOrth hOrth' hSum
    intro W hW
    rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
    exact hWordK3 l (List.mem_reverse.mp hl)
  obtain ⟨UA_p, UB_p, VP_p, πA, WB_m, hDecomp⟩ := hProd
  exact sector_preserving_K3_arbitrary_depth_sep Pplus Pminus hPp_herm hPm_herm
    hPp_idem hPm_idem hOrth hOrth' hSum _ UA_p UB_p VP_p πA WB_m hDecomp w hw ρM hρM

/-- Direct PPT and `not_gie` returns of `ctx_k3_shifted_involution_sep`. -/
theorem ctx_k3_shifted_involution_not_gie {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (Pplus Pminus : CMatrix (Qubit × B) (Qubit × B))
    (hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (hSum : Pplus + Pminus = 1)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (word : List (LocalLetter B))
    (hWordK3 : ∀ l ∈ word, IsK3SectorPreserving Pplus Pminus l.toMatrix)
    (hT : localCircuit word = ctx.T)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact isPSDProductSum_ppt (ctx_k3_shifted_involution_sep ctx Pplus Pminus hPp_herm hPm_herm
    hPp_idem hPm_idem hOrth hOrth' hSum w hw hω_diag word hWordK3 ρM hρM)

/-! ### 3D. Shared Mixed-Component Full-Word Interface (`Codex Finding 2` — Direct Composition with `PairsD2`) -/

/-- **Zero-`hSupp` Strict-B2 Component Projection (`mixed_component_inStrictB2L_proj`):**
For ANY `H`-block partition `comp : M → ι` (`∀ i j, comp i ≠ comp j → H i j = 0`), ANY component
`r : ι`, and ANY `A ∈ InStrictB2L H`, projecting onto component `r` via `P_r = componentProj comp r`
gives `P_r * A * P_r ∈ InStrictB2L (P_r * H * P_r)` with **ZERO `hSupp` assumption** — arbitrary
other nonzero components (active pairs `|J'| = 2`, other `|J'| ≥ 3` components, isolated vertices)
may coexist in `H`! -/
theorem mixed_component_inStrictB2L_proj {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (H A : CMatrix M M) (comp : M → ι) (r : ι)
    (hA : InStrictB2L H A) :
    InStrictB2L (componentProj comp r * H * componentProj comp r)
      (componentProj comp r * A * componentProj comp r) := by
  rcases hA with ⟨d, α, rfl⟩
  refine ⟨fun i => if comp i = r then d i else 0, α, ?_⟩
  ext i j
  simp only [componentProj, Matrix.mul_add, Matrix.mul_smul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hr : comp i = r <;> simp [hr]
  · simp [hij]

/-- Real Strict-B2 version of `mixed_component_inStrictB2L_proj`. -/
theorem mixed_component_inStrictB2LReal_proj {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (H A : CMatrix M M) (comp : M → ι) (r : ι)
    (hA : InStrictB2LReal H A) :
    InStrictB2LReal (componentProj comp r * H * componentProj comp r)
      (componentProj comp r * A * componentProj comp r) := by
  rcases hA with ⟨d, α, rfl⟩
  refine ⟨fun i => if comp i = r then d i else 0, α, ?_⟩
  ext i j
  simp only [componentProj, Matrix.mul_add, Matrix.mul_smul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; by_cases hr : comp i = r <;> simp [hr]
  · simp [hij]

/-- Every component-pinched block `componentBlock comp r ρM` of a PSD `ρM` is PSD. -/
theorem componentBlock_posSemidef {M ι : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι]
    (comp : M → ι) (r : ι) (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    (componentBlock comp r ρM).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (componentProj comp r)

/-- **Component-Localized Sector-Monomial Action (`IsCompLocalizedSectorMonomial`):**
Captures the exact action of a **FULL-SPACE** gate or word `W : CMatrix (Whole M) (Whole M)`
when restricted on the right to an input projector family `P_in : S → CMatrix M M` (e.g. a
`|J| ≥ 3` component's sector projectors `{Pp_r, Pm_r}` summing to `componentProj comp r`),
mapping sector-monomially into ANY pairwise-orthogonal Hermitian output projector family
`P_out : S → CMatrix M M` (e.g. on a permuted component `π(r)` under `IsCompMonomial`, or
anywhere inside `M`), with **ZERO constraint on what `W` does on any other component `r' ≠ r`**!
Directly answers Codex `11:00Z` Finding 2! -/
def IsCompLocalizedSectorMonomial {M S : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (P_in P_out : S → CMatrix M M) (W : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ (σ : S ≃ S) (UA UB : S → CMatrix Qubit Qubit) (V : S → CMatrix M M),
    ∀ a' b' m' a b m,
      (W * ((1 : CMatrix Path Path) ⊗ₖ (∑ s : S, P_in s))) ((a', b'), m') ((a, b), m) =
        ∑ s : S, UA s a' a * UB s b' b * (P_out (σ s) * V s * P_in s) m' m

theorem isCompLocalizedSectorMonomial_id {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M) (hIdem : ∀ s, P s * P s = P s) :
    IsCompLocalizedSectorMonomial P P (1 : CMatrix (Whole M) (Whole M)) := by
  refine ⟨Equiv.refl S, fun _ => 1, fun _ => 1, fun _ => 1, fun a' b' m' a b m => ?_⟩
  rw [Matrix.one_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hp : (a', b') = (a, b)
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    simp only [↓reduceIte, one_mul, Equiv.refl_apply, Matrix.one_apply_eq, Matrix.mul_one, hIdem,
      Matrix.sum_apply]
  · have hA_or_B : a' ≠ a ∨ b' ≠ b := by
      by_contra h; push_neg at h; exact hp (Prod.ext h.1 h.2)
    rw [if_neg hp, zero_mul]
    symm; apply Finset.sum_eq_zero; intro s _
    rcases hA_or_B with ha | hb
    · dsimp only; rw [Matrix.one_apply_ne ha, zero_mul, zero_mul]
    · dsimp only; rw [Matrix.one_apply_ne hb, mul_zero, zero_mul]

/-- **Orbit Composition Law (`isCompLocalizedSectorMonomial_comp`):**
If a full-space gate/word `W1` maps `P0 → P1` sector-monomially and a full-space gate/word `W2`
maps `P1 → P2` sector-monomially (for orthogonal idempotent `P1`), then the FULL-SPACE product
`W2 * W1` maps `P0 → P2` sector-monomially — with ZERO assumptions on `W1` or `W2` outside the orbit! -/
theorem isCompLocalizedSectorMonomial_comp {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P0 P1 P2 : S → CMatrix M M)
    (hP1_idem : ∀ s, P1 s * P1 s = P1 s)
    (hP1_orth : ∀ s t, s ≠ t → P1 s * P1 t = 0)
    (W1 W2 : CMatrix (Whole M) (Whole M))
    (h1 : IsCompLocalizedSectorMonomial P0 P1 W1)
    (h2 : IsCompLocalizedSectorMonomial P1 P2 W2) :
    IsCompLocalizedSectorMonomial P0 P2 (W2 * W1) := by
  obtain ⟨σ1, UA1, UB1, V1, hE1⟩ := h1
  obtain ⟨σ2, UA2, UB2, V2, hE2⟩ := h2
  let Q0 : CMatrix M M := ∑ s : S, P0 s
  let Q1 : CMatrix M M := ∑ s : S, P1 s
  have hQ1_abs : ∀ s : S, Q1 * P1 s = P1 s := fun s => by
    simp only [Q1, Matrix.sum_mul]
    rw [Finset.sum_eq_single s]
    · exact hP1_idem s
    · intro t _ ht; exact hP1_orth t s ht
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hFactor : ((1 : CMatrix Path Path) ⊗ₖ Q1) * (W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0)) =
      W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0) := by
    ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a', b')]
    · dsimp only [Q0]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, hE1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hMul : (∑ k : M, Q1 m' k * (P1 (σ1 s) * V1 s * P0 s) k m) =
          (Q1 * (P1 (σ1 s) * V1 s * P0 s)) m' m := rfl
      have hPull : (∑ k : M, Q1 m' k * (UA1 s a' a * UB1 s b' b * (P1 (σ1 s) * V1 s * P0 s) k m)) =
          UA1 s a' a * UB1 s b' b * (∑ k : M, Q1 m' k * (P1 (σ1 s) * V1 s * P0 s) k m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hPull, hMul]
      have hA : Q1 * (P1 (σ1 s) * V1 s * P0 s) = P1 (σ1 s) * V1 s * P0 s := by
        calc Q1 * (P1 (σ1 s) * V1 s * P0 s)
            = (Q1 * P1 (σ1 s)) * V1 s * P0 s := by simp only [Matrix.mul_assoc]
          _ = P1 (σ1 s) * V1 s * P0 s := by rw [hQ1_abs]
      rw [hA]
    · intro p _ hp; apply Finset.sum_eq_zero; intro k _
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨σ1.trans σ2, fun s => UA2 (σ1 s) * UA1 s, fun s => UB2 (σ1 s) * UB1 s,
    fun s => V2 (σ1 s) * P1 (σ1 s) * V1 s, fun a' b' m' a b m => ?_⟩
  have hAssoc : (W2 * W1) * ((1 : CMatrix Path Path) ⊗ₖ Q0) =
      (W2 * ((1 : CMatrix Path Path) ⊗ₖ Q1)) * (W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0)) := by
    calc (W2 * W1) * ((1 : CMatrix Path Path) ⊗ₖ Q0)
        = W2 * (W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0)) := by rw [Matrix.mul_assoc]
      _ = W2 * (((1 : CMatrix Path Path) ⊗ₖ Q1) * (W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0))) := by rw [hFactor]
      _ = (W2 * ((1 : CMatrix Path Path) ⊗ₖ Q1)) * (W1 * ((1 : CMatrix Path Path) ⊗ₖ Q0)) := by rw [Matrix.mul_assoc]
  change ((W2 * W1) * ((1 : CMatrix Path Path) ⊗ₖ Q0)) ((a', b'), m') ((a, b), m) = _
  rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [Q0, Q1]
  simp_rw [Fintype.sum_prod_type, hE2, hE1]
  trans (∑ t : S, ∑ s : S,
      (∑ ak : Qubit, UA2 t a' ak * UA1 s ak a) *
      (∑ bk : Qubit, UB2 t b' bk * UB1 s bk b) *
      (∑ mk : M, (P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m))
  · have hTerm : ∀ ak bk mk,
        (∑ t : S, UA2 t a' ak * UB2 t b' bk * (P2 (σ2 t) * V2 t * P1 t) m' mk) *
        (∑ s : S, UA1 s ak a * UB1 s bk b * (P1 (σ1 s) * V1 s * P0 s) mk m) =
        ∑ t : S, ∑ s : S,
          (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
            ((P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m) := by
      intro ak bk mk
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hTerm]
    trans (∑ t : S, ∑ s : S, ∑ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
        (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
          ((P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m))
    · trans (∑ ak : Qubit, ∑ t : S, ∑ s : S, ∑ bk : Qubit, ∑ mk : M,
          (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
            ((P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m))
      · refine Finset.sum_congr rfl fun ak _ => ?_
        trans (∑ bk : Qubit, ∑ t : S, ∑ s : S, ∑ mk : M,
            (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
              ((P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m))
        · refine Finset.sum_congr rfl fun bk _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_comm]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_comm]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      have h1 : ∀ ak : Qubit, ∑ bk : Qubit, ∑ mk : M,
          (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
            ((P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m) =
          (UA2 t a' ak * UA1 s ak a) *
            ((∑ bk : Qubit, UB2 t b' bk * UB1 s bk b) *
             (∑ mk : M, (P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m)) := by
        intro ak
        trans (∑ bk : Qubit, (UA2 t a' ak * UA1 s ak a) * (UB2 t b' bk * UB1 s bk b) *
            (∑ mk : M, (P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m))
        · refine Finset.sum_congr rfl fun bk _ => ?_; rw [Finset.mul_sum]
        · rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      simp_rw [h1, ← Finset.sum_mul, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (σ1 s)]
    · have hM : (P2 (σ2 (σ1 s)) * V2 (σ1 s) * P1 (σ1 s)) * (P1 (σ1 s) * V1 s * P0 s) =
          P2 ((σ1.trans σ2) s) * (V2 (σ1 s) * P1 (σ1 s) * V1 s) * P0 s := by
        simp only [Equiv.trans_apply, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P1 (σ1 s)) (P1 (σ1 s)), hP1_idem]
      have hME := congrFun (congrFun hM m') m
      simpa only [Matrix.mul_apply] using congrArg (fun z => (UA2 (σ1 s) * UA1 s) a' a * (UB2 (σ1 s) * UB1 s) b' b * z) hME
    · intro t _ ht
      have hZ : (P2 (σ2 t) * V2 t * P1 t) * (P1 (σ1 s) * V1 s * P0 s) = 0 := by
        calc (P2 (σ2 t) * V2 t * P1 t) * (P1 (σ1 s) * V1 s * P0 s)
            = P2 (σ2 t) * V2 t * (P1 t * P1 (σ1 s)) * V1 s * P0 s := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hP1_orth t (σ1 s) ht, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have hZE : ∑ mk : M, (P2 (σ2 t) * V2 t * P1 t) m' mk * (P1 (σ1 s) * V1 s * P0 s) mk m = 0 := by
        rw [← Matrix.mul_apply, hZ]; rfl
      rw [hZE, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Arbitrary-Depth Orbit Composition (`isCompLocalizedSectorMonomial_orbit_prod`):**
Given a list `L` of full-space gates/unitaries (applied right-to-left as `L.prod`) and a sequence
of orthogonal idempotent projector families `Pseq : ℕ → S → CMatrix M M` (e.g. along a
component-permutation orbit `r_0 → r_1 → ... → r_n`), if each step `L` maps `Pseq (k+1) → Pseq k`
sector-monomially, then `L.prod` maps `Pseq L.length → Pseq 0` sector-monomially! -/
theorem isCompLocalizedSectorMonomial_orbit_prod {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (Pseq : ℕ → S → CMatrix M M)
    (hIdem : ∀ k s, Pseq k s * Pseq k s = Pseq k s)
    (hOrth : ∀ k s t, s ≠ t → Pseq k s * Pseq k t = 0) :
    ∀ (L : List (CMatrix (Whole M) (Whole M))) (offset : ℕ),
      (∀ (i : Fin L.length),
        IsCompLocalizedSectorMonomial (Pseq (offset + i.1 + 1)) (Pseq (offset + i.1)) (L.get i)) →
      IsCompLocalizedSectorMonomial (Pseq (offset + L.length)) (Pseq offset) L.prod
  | [], offset, _ => by
      simpa only [List.length_nil, add_zero, List.prod_nil] using
        isCompLocalizedSectorMonomial_id (Pseq offset) (hIdem offset)
  | W :: Ws, offset, hSteps => by
      rw [List.prod_cons, List.length_cons]
      have hHead : IsCompLocalizedSectorMonomial (Pseq (offset + 1)) (Pseq offset) W :=
        hSteps ⟨0, Nat.succ_pos _⟩
      have hTail : IsCompLocalizedSectorMonomial (Pseq (offset + 1 + Ws.length)) (Pseq (offset + 1)) Ws.prod :=
        isCompLocalizedSectorMonomial_orbit_prod Pseq hIdem hOrth Ws (offset + 1) fun i => by
          have hi := hSteps ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
          have hIdx1 : offset + 1 + i.1 + 1 = offset + (i.1 + 1) + 1 := by omega
          have hIdx2 : offset + 1 + i.1 = offset + (i.1 + 1) := by omega
          rw [hIdx1, hIdx2]
          exact hi
      have hLen : offset + (Ws.length + 1) = offset + 1 + Ws.length := by omega
      rw [hLen]
      exact isCompLocalizedSectorMonomial_comp (Pseq (offset + 1 + Ws.length)) (Pseq (offset + 1))
        (Pseq offset) (hIdem (offset + 1)) (hOrth (offset + 1)) Ws.prod W hTail hHead

/-- **FULL-WORD Component-Block Separability (`componentBlock_fullword_localizedSectorMonomial_sep`):**
For ANY full-space word/unitary `W : CMatrix (Whole M) (Whole M)` satisfying
`IsCompLocalizedSectorMonomial P_in P_out W` with `∑ s, P_in s = componentProj comp r` and
pairwise-orthogonal Hermitian output projectors `P_out`, ANY nonnegative diagonal `ω = diag(w)`,
and ANY PSD mediator state `ρM`, the FULL-SPACE output on the component-pinched input
`componentBlock comp r ρM` is **`IsPSDProductSum`** (hence unconditionally PPT, and directly
feedable into `classD_componentPinch_sum_sep` / `classD_componentPinch_sum_not_gie`!)! -/
theorem componentBlock_fullword_localizedSectorMonomial_sep
    {M ι S : Type*} [Fintype M] [DecidableEq M] [DecidableEq ι] [Fintype S] [DecidableEq S]
    (comp : M → ι) (r : ι)
    (P_in P_out : S → CMatrix M M)
    (hPin_sum : ∑ s : S, P_in s = componentProj comp r)
    (hPout_herm : ∀ s, (P_out s)ᴴ = P_out s)
    (hPout_orth : ∀ s t, s ≠ t → P_out s * P_out t = 0)
    (W : CMatrix (Whole M) (Whole M))
    (hW : IsCompLocalizedSectorMonomial P_in P_out W)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ componentBlock comp r ρM) * Wᴴ)) := by
  obtain ⟨σ, UA, UB, V, hE⟩ := hW
  let Pr : CMatrix M M := componentProj comp r
  have hPr_h : Prᴴ = Pr := componentProj_conjTranspose comp r
  have hPr_idem : Pr * Pr = Pr := by
    ext i j; simp only [Pr, componentProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hr : comp i = r <;> simp [hr]
    · simp [hij]
  -- Rewrite `W * (ω ⊗ₖ (Pr ρM Pr)) * Wᴴ = (W * (1 ⊗ₖ Pr)) * (ω ⊗ₖ ρM) * (W * (1 ⊗ₖ Pr))ᴴ`!
  let W_r : CMatrix (Whole M) (Whole M) := W * ((1 : CMatrix Path Path) ⊗ₖ Pr)
  have hConjugate : W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ componentBlock comp r ρM) * Wᴴ =
      W_r * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * W_rᴴ := by
    have hCore : Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ componentBlock comp r ρM =
        ((1 : CMatrix Path Path) ⊗ₖ Pr) * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) *
        ((1 : CMatrix Path Path) ⊗ₖ Pr)ᴴ := by
      have hAdj : ((1 : CMatrix Path Path) ⊗ₖ Pr)ᴴ = (1 : CMatrix Path Path) ⊗ₖ Prᴴ := by
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        by_cases hp : p1 = p2 <;> simp [hp, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, eq_comm]
      rw [hAdj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, componentBlock]
    rw [hCore]
    simp only [W_r, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hConjugate]
  -- Now follow the exact orthogonal-trace PSD-product-sum proof of `isMediatorSectorMonomial_sep`!
  let K : S → CMatrix M M := fun s => P_out (σ s) * V s * P_in s
  have hWr_eq : ∀ a' b' m' a b m,
      W_r ((a', b'), m') ((a, b), m) = ∑ s : S, UA s a' a * UB s b' b * K s m' m := fun a' b' m' a b m => by
    have := hE a' b' m' a b m
    rwa [hPin_sum] at this
  let cM : S → ℝ := fun s => Complex.re (Matrix.trace (K s * ρM * (K s)ᴴ))
  have hcM_nn : ∀ s : S, 0 ≤ cM s := fun s => by
    have hPsd : (K s * ρM * (K s)ᴴ).PosSemidef := hρM.mul_mul_conjTranspose_same (K s)
    dsimp [cM]; rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_nonneg; intro m _
    rw [Matrix.diag_apply]
    have hQuad := hPsd.2 (Finsupp.single m (1 : ℂ))
    simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at hQuad
    exact (Complex.le_def.mp hQuad).1
  have hcM_eq : ∀ s : S, Matrix.trace (K s * ρM * (K s)ᴴ) = (cM s : ℂ) := fun s => by
    have hPsd : (K s * ρM * (K s)ᴴ).PosSemidef := hρM.mul_mul_conjTranspose_same (K s)
    apply Complex.ext
    · simp [cM]
    · simp only [Complex.ofReal_im]; rw [Matrix.trace, Complex.im_sum]
      apply Finset.sum_eq_zero; intro m _
      rw [Matrix.diag_apply]
      have hQuad := hPsd.2 (Finsupp.single m (1 : ℂ))
      simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at hQuad
      exact (Complex.le_def.mp hQuad).2.symm
  have hOrthTr : ∀ s t : S, s ≠ t → Matrix.trace (K s * ρM * (K t)ᴴ) = 0 := by
    intro s t hst
    rw [Matrix.trace_mul_cycle]
    have hKtKs : (K t)ᴴ * K s = 0 := by
      have hNe : σ t ≠ σ s := fun h0 => hst (σ.injective h0).symm
      calc (K t)ᴴ * K s
          = ((P_in t)ᴴ * (V t)ᴴ * P_out (σ t)) * (P_out (σ s) * V s * P_in s) := by
            simp only [K, Matrix.conjTranspose_mul, hPout_herm, Matrix.mul_assoc]
        _ = (P_in t)ᴴ * (V t)ᴴ * (P_out (σ t) * P_out (σ s)) * V s * P_in s := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPout_orth (σ t) (σ s) hNe, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hKtKs, Matrix.zero_mul, Matrix.trace_zero]
  have hEq : partialTraceRight (W_r * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * W_rᴴ) =
      ∑ s : S, ∑ p : Path,
        (((cM s * w p : ℝ) : ℂ) •
          ((Matrix.of fun a1 a2 => UA s a1 p.1 * star (UA s a2 p.1)) ⊗ₖ
           (Matrix.of fun b1 b2 => UB s b1 p.2 * star (UB s b2 p.2)))) := by
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    have hSplit : ∀ f : Whole M → ℂ, (∑ x : Whole M, f x) = ∑ p : Path, ∑ mx : M, f (p, mx) :=
      fun f => Fintype.sum_prod_type _
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    simp_rw [hSplit]
    have hStep : ∀ m' : M, ∀ p2 : Path, ∀ m2 : M,
        (∑ p1 : Path, ∑ m1 : M,
          W_r ((a1', b1'), m') (p1, m1) * ((if p1 = p2 then (w p1 : ℂ) else 0) * ρM m1 m2)) =
        ∑ m1 : M, (w p2 : ℂ) * W_r ((a1', b1'), m') (p2, m1) * ρM m1 m2 := by
      intro m' p2 m2
      rw [Finset.sum_eq_single p2]
      · refine Finset.sum_congr rfl fun m1 _ => by simp; ring
      · intro p1 _ hp1; apply Finset.sum_eq_zero; intro m1 _; simp [hp1]
      · intro hp2; exact absurd (Finset.mem_univ p2) hp2
    simp_rw [hStep]
    have hExpand : ∀ m' : M, ∀ p : Path, ∀ m2 : M,
        (∑ m1 : M, (w p : ℂ) * W_r ((a1', b1'), m') (p, m1) * ρM m1 m2) *
          star (W_r ((a2', b2'), m') (p, m2)) =
        ∑ s1 : S, ∑ s2 : S,
          (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
            (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
            ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)) := by
      intro m' p m2
      rcases p with ⟨pa, pb⟩
      simp_rw [hWr_eq, star_sum, star_mul']
      trans (∑ s1 : S, ∑ m1 : M, (w (pa, pb) : ℂ) *
          (UA s1 a1' pa * UB s1 b1' pb * K s1 m' m1) * ρM m1 m2) *
          (∑ s2 : S, star (UA s2 a2' pa) * star (UB s2 b2' pb) * star (K s2 m' m2))
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m1 _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m1 _ => by ring
    simp_rw [hExpand]
    trans (∑ s1 : S, ∑ s2 : S, ∑ p : Path,
        (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
          (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
          Matrix.trace (K s1 * ρM * (K s2)ᴴ))
    · rw [Finset.sum_comm]
      trans (∑ p : Path, ∑ m' : M, ∑ m2 : M, ∑ s1 : S, ∑ s2 : S,
          (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
            (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
            ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)))
      · refine Finset.sum_congr rfl fun p _ => rfl
      · rw [Finset.sum_comm]
        trans (∑ s1 : S, ∑ s2 : S, ∑ p : Path,
            ∑ m' : M, ∑ m2 : M,
              (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
                (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
                ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)))
        · rw [Finset.sum_comm]
          trans (∑ p : Path, ∑ s1 : S, ∑ s2 : S, ∑ m' : M, ∑ m2 : M,
              (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
                (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
                ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)))
          · refine Finset.sum_congr rfl fun p _ => ?_
            trans (∑ m' : M, ∑ s1 : S, ∑ s2 : S, ∑ m2 : M,
                (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
                  (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
                  ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)))
            · refine Finset.sum_congr rfl fun m' _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => by rw [Finset.sum_comm]
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => by rw [Finset.sum_comm]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s1 _ => by rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ =>
            Finset.sum_congr rfl fun p _ => ?_
          simp_rw [← Finset.mul_sum]; congr 1
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_eq_single s1]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [hcM_eq s1]; push_cast; ring
      · intro s2 _ hs2; apply Finset.sum_eq_zero; intro p _
        rw [hOrthTr s1 s2 (Ne.symm hs2), mul_zero]
      · intro hs1; exact absurd (Finset.mem_univ s1) hs1
  rw [hEq]
  apply isPSDProductSum_finset_sum; intro s _
  apply isPSDProductSum_finset_sum; intro p _
  have hnn : 0 ≤ cM s * w p := mul_nonneg (hcM_nn s) (hw p)
  have hKetPsd : ∀ v : Qubit → ℂ, (Matrix.of fun i j => v i * star (v j)).PosSemidef := fun v => by
    have hEqV : (Matrix.of fun i j => v i * star (v j)) =
        (Matrix.of fun (k : Qubit) i => if k = 0 then star (v i) else 0)ᴴ *
        (Matrix.of fun (k : Qubit) i => if k = 0 then star (v i) else 0) := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEqV]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact isPSDProductSum_smul hnn (isPSDProductSum_single
    (hKetPsd (fun a => UA s a p.1)) (hKetPsd (fun b => UB s b p.2)))

/-- **Shared Mixed-Component Master Assembly (`ctx_strictB2_mixed_component_master_sep`):**
Unified arbitrary-mediator `Qubit × B` Strict-B2 capstone combining ALL connected components
`r : GraphComp H hH` of `H` via `classD_componentPinch_sum_sep` (Codex `11:00Z` Finding 2):
- For every `|J| ≤ 2` component `r` (isolated vertices & active pairs `|J| = 2`, owned by `PairsD2` / `B2R3` / `B2R4`):
  consumes `IsPSDProductSum` on `componentBlock (compOf H hH) r ρM` for the FULL word `W`.
- For every `|J| ≥ 3` component `r` (owned by this lane: `|J| ≥ 5` / `max(r_+, r_-) ≥ 3`,
  `|J| = 3` shifted `K_3`, `|J| = 4` shifted non-bipartite `G0`, `|J| = 4` weighted signed-`C_4`,
  or passive `IsMediatorSectorMonomial` orbits):
  discharges `IsPSDProductSum` on `componentBlock (compOf H hH) r ρM` for the FULL word `W` via
  EITHER `IsCompLocalizedSectorMonomial` (handling arbitrary component-permutation orbits!) OR
  direct component-block `IsPSDProductSum`!
Returns FULL-SPACE `IsPSDProductSum` for ANY PSD mediator state `ρM` (including arbitrary
cross-component coherences and Bell pairs across arbitrary `d = 2|B|`)! -/
theorem ctx_strictB2_mixed_component_master_sep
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
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ)))
    (hLargeComp : ∀ r : GraphComp H hH,
      3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} →
      (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
         (P_in P_out : S → CMatrix (Qubit × B) (Qubit × B)),
         (∑ s : S, P_in s = componentProj (compOf H hH) r) ∧
         (∀ s, (P_out s)ᴴ = P_out s) ∧
         (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
         IsCompLocalizedSectorMonomial P_in P_out W) ∨
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r ρM) * Wᴴ))) :
    IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρM) * Wᴴ)) := by
  apply classD_componentPinch_sum_sep ctx H hKern (compOf H hH)
    (fun _ _ hne => H_eq_zero_across_comp H hH hne) W hW ρM
  intro r
  by_cases hCard : Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2
  · exact hSmallComp r hCard
  · have hGe3 : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} := by omega
    rcases hLargeComp r hGe3 with ⟨S, _, _, P_in, P_out, hPin_sum, hPout_h, hPout_o, hLoc⟩ | hSep
    · rw [hω_diag]
      exact componentBlock_fullword_localizedSectorMonomial_sep (compOf H hH) r P_in P_out
        hPin_sum hPout_h hPout_o W hLoc w hw ρM hρM
    · exact hSep

/-- **Direct `not_gie` Return of `ctx_strictB2_mixed_component_master_sep`:**
Composes `|J| ≤ 2` (`PairsD2`) and `|J| ≥ 3` (`Ge3Master`) component closures on the FULL-SPACE
word `W ∈ ctx.G` directly into `classD_componentPinch_sum_not_gie`! -/
theorem ctx_strictB2_mixed_component_master_not_gie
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
    (hSmallComp : ∀ (σ : Density (Qubit × B)) (r : GraphComp H hH),
      Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2 →
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r σ.matrix) * Wᴴ)))
    (hLargeComp : ∀ (σ : Density (Qubit × B)) (r : GraphComp H hH),
      3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} →
      (∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S)
         (P_in P_out : S → CMatrix (Qubit × B) (Qubit × B)),
         (∑ s : S, P_in s = componentProj (compOf H hH) r) ∧
         (∀ s, (P_out s)ᴴ = P_out s) ∧
         (∀ s t, s ≠ t → P_out s * P_out t = 0) ∧
         IsCompLocalizedSectorMonomial P_in P_out W) ∨
      IsPSDProductSum (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) r σ.matrix) * Wᴴ))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply classD_componentPinch_sum_not_gie m ctx H hKern (compOf H hH)
    (fun _ _ hne => H_eq_zero_across_comp H hH hne) W hW ρM hOut
  intro σ r
  by_cases hCard : Fintype.card {i : Qubit × B // compOf H hH i = r} ≤ 2
  · exact hSmallComp σ r hCard
  · have hGe3 : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = r} := by omega
    rcases hLargeComp σ r hGe3 with ⟨S, _, _, P_in, P_out, hPin_sum, hPout_h, hPout_o, hLoc⟩ | hSep
    · rw [hω_diag]
      exact componentBlock_fullword_localizedSectorMonomial_sep (compOf H hH) r P_in P_out
        hPin_sum hPout_h hPout_o W hLoc w hw σ.matrix σ.positive
    · exact hSep

end Section3MasterClosuresAndMixedInterface

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master
