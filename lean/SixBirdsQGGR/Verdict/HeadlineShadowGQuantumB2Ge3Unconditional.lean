/-
Six Birds QG–GR: Strict-B2 Connected `|J| ≥ 3` Unconditional Bridges & Bootstrapped Masters
(`HeadlineShadowGQuantumB2Ge3Unconditional.lean`)

Zero-wrapper discharge of remaining hypotheses from `HeadlineShadowGQuantumB2Ge3Master.lean`
and honest sharp boundaries:

1. **Section 1 — Orthogonal-Pair Dichotomy in `L_H` + Arbitrary-`W` Non-Antipodal `(β)` Kill
   on BOTH Sites (Site A + Site B Mirror):**
   - `nonbipartite_shifted_orth_pair_in_L_dichotomy`: for ANY finite connected non-bipartite `H`
     and ANY shifted Hermitian involution `G0 = diag(d0) + γ0 • H`, any `A, B ∈ InStrictB2L H`
     with `Aᴴ * B = 0` satisfy `A = 0 ∨ B = 0`, OR both are diagonal, OR `{A, B}` are nonzero
     multiples of `{invSectorP G0 0, invSectorP G0 1}`!
   - `diag_orth_pair_full_rank_forces_V0_diag`: 6-line matrix identity showing that if
     `Ap = V0 Pp Wᴴ (αp Pp + βp Pm) V0ᴴ` and `Am = V0 Pm Wᴴ (αm Pp + βm Pm) V0ᴴ` (`αp,βp,αm,βm ≠ 0`)
     are diagonal with `Apᴴ * Am = 0`, then `V0 * G0 * V0ᴴ` is diagonal!
   - `nonbipartite_shifted_beta_core_nonantipodal_false`: shared site-agnostic core eliminating
     EVERY active `(β)` gate with **COMPLETELY ARBITRARY `Fg.W`** and **ZERO `hCoeffNe`**
     outside the single antipodal point `(c0 = 1/2 ∧ x0 + x1 = 0 ∧ u0p 0 * u0m 1 + u0p 1 * u0m 0 = 0)`!
   - `twoSite_phiA_extract`: direct site-B mirror of `twoSite_phiB_extract`.
   - `nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false` (site A) &
     `nonbipartite_shifted_beta_siteB_arbitrary_W_nonantipodal_twoSite_false` (site B)!

2. **Section 2 — Unconditional Active+Passive Six-Word Closure Discharges & Upgraded
   Bootstrapped Masters (`v4`/`v5`):**
   - `productLocalA_mul_active_isActive` & `productLocalA_hasActiveSixWordClosure`: for ANY unitary
     `IsProductLocalA g` and ANY active `g0` (`¬ IsPassiveColSlice g0 0`), `¬ IsPassiveColSlice (g * g0) 0`!
   - `preservesZOnA_mul_diagActive_isActive` & `preservesZOnA_hasActiveSixWordClosure`: for ANY
     unitary `PreservesZOnA g` and ANY `g0` with a non-diagonal diagonal block `(gBlk g0 r 0)ᴴ * gBlk g0 r 0`
     (automatic for every active `(α)` / sector-monomial gate!), `¬ IsPassiveColSlice (g * g0) 0`!
   - `ctx_nonbipartite_shifted_involution_literal_sep_v4` / `_ppt_v4` / `_not_gie_v4`:
     COMPLETELY DROPS `hNoBetaActiveB` and `hNoBetaCornerA` outside the single measure-zero antipodal
     point (`q0 = q1` on site A, `p0 = p1` on site B), bootstrapping BOTH sites from a SINGLE
     existential `hExistsSymW` trigger!
   - `ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v4` (`p0 ≠ p1 ∧ q0 ≠ q1`):
     **ZERO `(β)` GUARD ON EITHER SITE** (only the single existential `hExistsSymW` trigger)!
   - `ctx_connected_4vertex_involution_r2_typeI_sep_v5` / `_ppt_v5` / `_not_gie_v5`!

3. **Section 3 — Zero-`hSupp` Mixed-Component Structural Laws + Exact `g_cmix` Countermodel:**
   - `active_col_grams_cross_comp_zero_siteA` & `_siteB`
   - `multi_component_pop_purely_diagonal`
   - `countermodel_mixed_comp_preservesZ_not_compMonomial`

4. **Section 4 — Literal-`ctx` Wiring of `max(r_+, r_-) ≥ 3`, `r = 1`, and `r = 2` Type II
   on Arbitrary Mixed Mediators `Qubit × B`:**
   - `ctx_strictB2_mixed_rank_ge3_kill`
   - `ctx_strictB2_r1_straddling_diag_collapse`
   - `ctx_strictB2_r2_typeII_pauli_kill` & `ctx_strictB2_r2_typeII_u0_u1_zero_bipartite_lock`

STRICT DISCIPLINE: zero `sorry`, zero `admit`, zero new `axiom`s, strictly std-3 axioms
`[propext, Quot.sound, Classical.choice]`.
-/

import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Master

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Unconditional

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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private theorem inStrictB2L_sub {M : Type*} [Fintype M] [DecidableEq M]
    {H X Y : CMatrix M M} (hX : InStrictB2L H X) (hY : InStrictB2L H Y) :
    InStrictB2L H (X - Y) := by
  have h1 := inStrictB2L_add hX (inStrictB2L_smul (-1 : ℂ) hY)
  have hEq : X + (-1 : ℂ) • Y = X - Y := by ext i j; simp [sub_eq_add_neg]
  rwa [hEq] at h1

private theorem diag_conjTranspose {M : Type*} [DecidableEq M] (d : M → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-! ### Section 1: Orthogonal-Pair Dichotomy in `L_H` + Unconditional Non-Antipodal `(β)` Elimination (Both Sites) -/

/-- Helper: every vertex in a connected graph with a triangle has at least one neighbor. -/
private theorem connected_nonbipartite_has_neighbor {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (_hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H) (a b : M) (hab : H a b ≠ 0) (j : M) :
    ∃ i : M, H i j ≠ 0 := by
  by_cases hja : j = a
  · subst hja
    refine ⟨b, ?_⟩
    have hba : H b j = star (H j b) := by
      have h := congrFun (congrFun hH.eq b) j
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hba]; exact star_ne_zero.mpr hab
  · have hReach : graphReach H a j := hConn a j
    -- Extract the last edge of the walk from `a` to `j` (since `j ≠ a`):
    induction hReach with
    | refl => exact absurd rfl hja
    | @tail u v _ hE _ => exact ⟨u, hE.2⟩

/-- **Orthogonal-Pair Dichotomy in `L_H` (`nonbipartite_shifted_orth_pair_in_L_dichotomy`):**
On ANY finite connected non-bipartite graph `H` (triangle `a - b - c - a`) and ANY diagonally shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), if `A, B ∈ InStrictB2L H` satisfy
`Aᴴ * B = 0`, then ONE of three exhaustive alternatives holds:
1. `A = 0 ∨ B = 0`;
2. BOTH `A` and `B` are purely diagonal (`∃ dA, A = Matrix.diagonal dA` and `∃ dB, B = Matrix.diagonal dB`);
3. `{A, B}` are nonzero scalar multiples of `{invSectorP G0 0, invSectorP G0 1}`! -/
theorem nonbipartite_shifted_orth_pair_in_L_dichotomy
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (A B : CMatrix M M) (hAL : InStrictB2L H A) (hBL : InStrictB2L H B)
    (hOrth : Aᴴ * B = 0) :
    A = 0 ∨ B = 0 ∨
    ((∃ dA : M → ℂ, A = Matrix.diagonal dA) ∧ (∃ dB : M → ℂ, B = Matrix.diagonal dB)) ∨
    (∃ c1 c2 : ℂ, c1 ≠ 0 ∧ c2 ≠ 0 ∧
      A = c1 • invSectorP (Matrix.diagonal d0 + γ0 • H) 0 ∧
      B = c2 • invSectorP (Matrix.diagonal d0 + γ0 • H) 1) ∨
    (∃ c1 c2 : ℂ, c1 ≠ 0 ∧ c2 ≠ 0 ∧
      A = c1 • invSectorP (Matrix.diagonal d0 + γ0 • H) 1 ∧
      B = c2 • invSectorP (Matrix.diagonal d0 + γ0 • H) 0) := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  rcases hAL with ⟨dA, αA, hA_eq⟩
  rcases hBL with ⟨dB, αB, hB_eq⟩
  by_cases hαA : αA = 0
  · by_cases hαB : αB = 0
    · right; right; left
      exact ⟨⟨dA, by simpa [hαA] using hA_eq⟩, ⟨dB, by simpa [hαB] using hB_eq⟩⟩
    · -- `A = diag(dA)`, `B = diag(dB) + αB • H` with `αB ≠ 0` ⇒ `A = 0`!
      left
      have hA_diag : A = Matrix.diagonal dA := by simpa [hαA] using hA_eq
      have hdA_zero : ∀ i : M, dA i = 0 := by
        intro i
        obtain ⟨j, hji⟩ := connected_nonbipartite_has_neighbor H hH hDiag hConn a b hab i
        have hij : H i j ≠ 0 := by
          have h := congrFun (congrFun hH.eq i) j
          have hEq : H i j = star (H j i) := by simpa [Matrix.conjTranspose_apply] using h.symm
          rw [hEq]; exact star_ne_zero.mpr hji
        have hne : i ≠ j := fun h => hij (by rw [h]; exact hDiag j)
        have hEnt := congrFun (congrFun hOrth i) j
        rw [hA_diag, hB_eq, diag_conjTranspose] at hEnt
        simp only [Matrix.diagonal_mul, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply, smul_eq_mul, zero_add,
          Matrix.zero_apply] at hEnt
        have hProd : star (dA i) * (αB * H i j) = 0 := hEnt
        have hSt : star (dA i) = 0 := (mul_eq_zero.mp hProd).resolve_right (mul_ne_zero hαB hij)
        exact star_eq_zero.mp hSt
      rw [hA_diag]; ext i j; by_cases h : i = j <;> simp [h, hdA_zero]
  · by_cases hαB : αB = 0
    · -- `B = diag(dB)`, `A = diag(dA) + αA • H` with `αA ≠ 0` ⇒ `B = 0`!
      right; left
      have hB_diag : B = Matrix.diagonal dB := by simpa [hαB] using hB_eq
      have hdB_zero : ∀ j : M, dB j = 0 := by
        intro j
        obtain ⟨i, hij⟩ := connected_nonbipartite_has_neighbor H hH hDiag hConn a b hab j
        have hne : i ≠ j := fun h => hij (by rw [h]; exact hDiag j)
        have hEnt := congrFun (congrFun hOrth i) j
        rw [hA_eq, hB_diag] at hEnt
        simp only [Matrix.conjTranspose_add, diag_conjTranspose, Matrix.conjTranspose_smul,
          hH.eq, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne,
          Matrix.smul_apply, smul_eq_mul, zero_add, Matrix.zero_apply] at hEnt
        have hProd : (star αA * H i j) * dB j = 0 := hEnt
        exact (mul_eq_zero.mp hProd).resolve_left (mul_ne_zero (star_ne_zero.mpr hαA) hij)
      rw [hB_diag]; ext i j; by_cases h : i = j <;> simp [h, hdB_zero]
    · -- Both `αA ≠ 0` and `αB ≠ 0`! Write `A = μA • (G0 + diag ηA)` and `B = μB • (G0 + diag ηB)`.
      let μA : ℂ := αA / γ0
      let μB : ℂ := αB / γ0
      have hμA : μA ≠ 0 := div_ne_zero hαA hγ0
      have hμB : μB ≠ 0 := div_ne_zero hαB hγ0
      let ηA : M → ℂ := fun i => dA i / μA - d0 i
      let ηB : M → ℂ := fun i => dB i / μB - d0 i
      have hA_form : A = μA • (G0 + Matrix.diagonal ηA) := by
        rw [hA_eq]; ext i j
        by_cases h : i = j
        · subst h
          simp only [G0, ηA, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            smul_eq_mul, hDiag i, mul_zero, add_zero]
          field_simp [hμA]; ring
        · simp only [G0, ηA, μA, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
            Matrix.smul_apply, smul_eq_mul, zero_add, add_zero]
          field_simp [hγ0]
      have hB_form : B = μB • (G0 + Matrix.diagonal ηB) := by
        rw [hB_eq]; ext i j
        by_cases h : i = j
        · subst h
          simp only [G0, ηB, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
            smul_eq_mul, hDiag i, mul_zero, add_zero]
          field_simp [hμB]; ring
        · simp only [G0, ηB, μB, Matrix.add_apply, Matrix.diagonal_apply_ne _ h,
            Matrix.smul_apply, smul_eq_mul, zero_add, add_zero]
          field_simp [hγ0]
      have hProd0 : (G0 + Matrix.diagonal (fun i => star (ηA i))) * (G0 + Matrix.diagonal ηB) = 0 := by
        have h1 : (star μA * μB) •
            ((G0 + Matrix.diagonal (fun i => star (ηA i))) * (G0 + Matrix.diagonal ηB)) = 0 := by
          have h2 : Aᴴ * B = (star μA * μB) •
              ((G0 + Matrix.diagonal (fun i => star (ηA i))) * (G0 + Matrix.diagonal ηB)) := by
            rw [hA_form, hB_form, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hG0_herm.eq,
              diag_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rwa [← h2]
        have hne : star μA * μB ≠ 0 := mul_ne_zero (star_ne_zero.mpr hμA) hμB
        have h3 := congrArg ((star μA * μB)⁻¹ • ·) h1
        dsimp only at h3
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h3
      have hExpand : (1 : CMatrix M M) + G0 * Matrix.diagonal ηB +
          Matrix.diagonal (fun i => star (ηA i)) * G0 +
          Matrix.diagonal (fun i => star (ηA i) * ηB i) = 0 := by
        have hDiagMul : Matrix.diagonal (fun i => star (ηA i)) * Matrix.diagonal ηB =
            Matrix.diagonal (fun i => star (ηA i) * ηB i) := Matrix.diagonal_mul_diagonal _ _
        have hG0_mul : (G0 + Matrix.diagonal (fun i => star (ηA i))) * (G0 + Matrix.diagonal ηB) =
            G0 * G0 + G0 * Matrix.diagonal ηB +
            Matrix.diagonal (fun i => star (ηA i)) * G0 +
            Matrix.diagonal (fun i => star (ηA i)) * Matrix.diagonal ηB := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
        rw [← hG0_sq, ← hDiagMul, ← hG0_mul, hProd0]
      -- Off-diagonal entry `(i, j)` on every edge `H i j ≠ 0` gives `star (ηA i) + ηB j = 0`:
      have hEdge : ∀ i j : M, H i j ≠ 0 → star (ηA i) + ηB j = 0 := by
        intro i j hij
        have hne : i ≠ j := fun h => hij (by rw [h]; exact hDiag j)
        have hEnt := congrFun (congrFun hExpand i) j
        simp only [G0, Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.mul_diagonal,
          Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply, smul_eq_mul,
          zero_add, add_zero, Matrix.zero_apply] at hEnt
        have hF : (star (ηA i) + ηB j) * (γ0 * H i j) = 0 := by linear_combination hEnt
        exact (mul_eq_zero.mp hF).resolve_right (mul_ne_zero hγ0 hij)
      have hEdgeSym : ∀ i j : M, H i j ≠ 0 → H j i ≠ 0 := by
        intro i j hij
        have h := congrFun (congrFun hH.eq j) i
        have hEq : H j i = star (H i j) := by simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hEq]; exact star_ne_zero.mpr hij
      -- On every edge `H u v ≠ 0`: `ηB v = -star (ηA u)` AND `ηB u = -star (ηA v)`!
      -- On the triangle `a - b - c - a`, `ηB c = -star (ηA a)` and `ηB c = -star (ηA b)`
      -- ⇒ `star (ηA a) = star (ηA b)`, and `ηB a = -star (ηA b) = -star (ηA a)`!
      have hηA_ab : star (ηA a) = star (ηA b) := by
        have h1 := hEdge a c (hEdgeSym c a hca)
        have h2 := hEdge b c hbc
        linear_combination h1 - h2
      have hηB_a : ηB a = -star (ηA a) := by
        have h1 := hEdge b a (hEdgeSym a b hab)
        linear_combination h1 + hηA_ab
      -- Propagate `(star (ηA i) = star (ηA a) ∧ ηB i = -star (ηA a))` along ALL walks from `a`!
      let cA : ℂ := star (ηA a)
      have hConst : ∀ i : M, star (ηA i) = cA ∧ ηB i = -cA := by
        have hReach : ∀ u : M, graphReach H a u → star (ηA u) = cA ∧ ηB u = -cA := by
          intro u hr
          induction hr with
          | refl => exact ⟨rfl, hηB_a⟩
          | @tail u v _ hE ih =>
            have h1 := hEdge u v hE.2
            have h2 := hEdge v u (hEdgeSym u v hE.2)
            constructor
            · linear_combination h2 - ih.2
            · linear_combination h1 - ih.1
        exact fun i => hReach i (hConn a i)
      -- Plug constant `star (ηA i) = cA`, `ηB i = -cA` into `hProd0`:
      -- `(G0 + cA • 1) * (G0 - cA • 1) = (1 - cA^2) • 1 = 0` ⇒ `cA = 1 ∨ cA = -1`!
      have hDiagA : Matrix.diagonal (fun i => star (ηA i)) = cA • (1 : CMatrix M M) := by
        ext i j; by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          exact (hConst i).1
        · simp [h]
      have hDiagB : Matrix.diagonal ηB = (-cA) • (1 : CMatrix M M) := by
        ext i j; by_cases h : i = j
        · subst h; simp [(hConst i).2]
        · simp [h]
      rw [hDiagA, hDiagB] at hProd0
      have hCsq : (1 - cA ^ 2) • (1 : CMatrix M M) = 0 := by
        have h1 : (G0 + cA • (1 : CMatrix M M)) * (G0 + (-cA) • (1 : CMatrix M M)) =
            (1 - cA ^ 2) • (1 : CMatrix M M) := by
          calc (G0 + cA • (1 : CMatrix M M)) * (G0 + (-cA) • (1 : CMatrix M M))
              = G0 * G0 + (-cA) • G0 + cA • G0 + (cA * -cA) • (1 : CMatrix M M) := by
                  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
                  rw [mul_comm (-cA) cA]; abel
            _ = (1 : CMatrix M M) + ((-cA + cA) • G0) + (cA * -cA) • (1 : CMatrix M M) := by
                  rw [hG0_sq, add_assoc (1 : CMatrix M M), ← add_smul]
            _ = (1 - cA ^ 2) • (1 : CMatrix M M) := by
                  rw [neg_add_cancel, zero_smul, add_zero]
                  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [← h1, hProd0]
      have hcA_pm : cA = 1 ∨ cA = -1 := by
        have hEnt := congrFun (congrFun hCsq a) a
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.zero_apply] at hEnt
        have hFac : (cA - 1) * (cA + 1) = 0 := by linear_combination -hEnt
        rcases mul_eq_zero.mp hFac with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      have hηA_val : ∀ i : M, ηA i = star cA := fun i => by
        have h := congrArg star (hConst i).1
        simpa using h
      rcases hcA_pm with hc1 | hcm1
      · right; right; right; left
        refine ⟨2 * μA, -(2 * μB), mul_ne_zero (by norm_num) hμA,
          neg_ne_zero.mpr (mul_ne_zero (by norm_num) hμB), ?_, ?_⟩
        · rw [hA_form]
          have hD1 : Matrix.diagonal ηA = (1 : CMatrix M M) := by
            ext i j; by_cases h : i = j
            · subst h; simp [hηA_val, hc1]
            · simp [h]
          rw [hD1]
          ext i j
          simp only [invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          push_cast; ring
        · rw [hB_form, hDiagB, hc1]
          ext i j
          simp only [invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            smul_eq_mul]
          push_cast; ring
      · right; right; right; right
        refine ⟨-(2 * μA), 2 * μB, neg_ne_zero.mpr (mul_ne_zero (by norm_num) hμA),
          mul_ne_zero (by norm_num) hμB, ?_, ?_⟩
        · rw [hA_form]
          have hDm1 : Matrix.diagonal ηA = (-1 : ℂ) • (1 : CMatrix M M) := by
            ext i j; by_cases h : i = j <;> simp [h, hηA_val, hcm1]
          rw [hDm1]
          ext i j
          simp only [invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            smul_eq_mul]
          push_cast; ring
        · rw [hB_form, hDiagB, hcm1]
          ext i j
          simp only [invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          push_cast; ring

/-- **6-Line Full-Rank Diagonal Orthogonal Pair Forces `V0 * G0 * V0ᴴ` Diagonal
(`diag_orth_pair_full_rank_forces_V0_diag`):**
If `Ap = V0 * Pp * Wᴴ * (αp • Pp + βp • Pm) * V0ᴴ = diag(dp)` and
`Am = V0 * Pm * Wᴴ * (αm • Pp + βm • Pm) * V0ᴴ = diag(dm)` with ALL FOUR scalars
`αp, βp, αm, βm ≠ 0`, then `V0 * G0 * V0ᴴ` is PURELY DIAGONAL! -/
theorem diag_orth_pair_full_rank_forces_V0_diag
    {M : Type*} [Fintype M] [DecidableEq M]
    (G0 V0 W : CMatrix M M) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (hV0_l : V0ᴴ * V0 = 1) (hV0_r : V0 * V0ᴴ = 1) (hW_l : Wᴴ * W = 1)
    (αp βp αm βm : ℂ) (hαp : αp ≠ 0) (hβp : βp ≠ 0) (hαm : αm ≠ 0) (hβm : βm ≠ 0)
    (dp dm : M → ℂ)
    (hAp : V0 * invSectorP G0 0 * Wᴴ * (αp • invSectorP G0 0 + βp • invSectorP G0 1) * V0ᴴ =
      Matrix.diagonal dp)
    (hAm : V0 * invSectorP G0 1 * Wᴴ * (αm • invSectorP G0 0 + βm • invSectorP G0 1) * V0ᴴ =
      Matrix.diagonal dm) :
    ∃ dV : M → ℂ, V0 * G0 * V0ᴴ = Matrix.diagonal dV := by
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- Invert `αp • Pp + βp • Pm` and `αm • Pp + βm • Pm`:
  let Sp := αp⁻¹ • Pp + βp⁻¹ • Pm
  let Sm := αm⁻¹ • Pp + βm⁻¹ • Pm
  have hSp : (αp • Pp + βp • Pm) * Sp = 1 := by
    simp only [Sp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [mul_comm αp⁻¹ αp, mul_inv_cancel₀ hαp, mul_comm βp⁻¹ βp, mul_inv_cancel₀ hβp,
      one_smul, one_smul, hSumP]
  have hSm : (αm • Pp + βm • Pm) * Sm = 1 := by
    simp only [Sm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [mul_comm αm⁻¹ αm, mul_inv_cancel₀ hαm, mul_comm βm⁻¹ βm, mul_inv_cancel₀ hβm,
      one_smul, one_smul, hSumP]
  have hVPp : V0 * Pp * V0ᴴ = Matrix.diagonal dp * (V0 * Sp * W * V0ᴴ) := by
    rw [← hAp]
    calc V0 * Pp * V0ᴴ = V0 * Pp * (Wᴴ * 1 * W) * V0ᴴ := by rw [Matrix.mul_one, hW_l, Matrix.mul_one]
      _ = V0 * Pp * (Wᴴ * ((αp • Pp + βp • Pm) * Sp) * W) * V0ᴴ := by rw [hSp]
      _ = V0 * Pp * Wᴴ * (αp • Pp + βp • Pm) * (1 * Sp * W * V0ᴴ) := by
            simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = V0 * Pp * Wᴴ * (αp • Pp + βp • Pm) * ((V0ᴴ * V0) * Sp * W * V0ᴴ) := by rw [hV0_l]
      _ = (V0 * Pp * Wᴴ * (αp • Pp + βp • Pm) * V0ᴴ) * (V0 * Sp * W * V0ᴴ) := by
            simp only [Matrix.mul_assoc]
  have hVPm : V0 * Pm * V0ᴴ = Matrix.diagonal dm * (V0 * Sm * W * V0ᴴ) := by
    rw [← hAm]
    calc V0 * Pm * V0ᴴ = V0 * Pm * (Wᴴ * 1 * W) * V0ᴴ := by rw [Matrix.mul_one, hW_l, Matrix.mul_one]
      _ = V0 * Pm * (Wᴴ * ((αm • Pp + βm • Pm) * Sm) * W) * V0ᴴ := by rw [hSm]
      _ = V0 * Pm * Wᴴ * (αm • Pp + βm • Pm) * (1 * Sm * W * V0ᴴ) := by
            simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = V0 * Pm * Wᴴ * (αm • Pp + βm • Pm) * ((V0ᴴ * V0) * Sm * W * V0ᴴ) := by rw [hV0_l]
      _ = (V0 * Pm * Wᴴ * (αm • Pp + βm • Pm) * V0ᴴ) * (V0 * Sm * W * V0ᴴ) := by
            simp only [Matrix.mul_assoc]
  -- `Apᴴ * Am = 0` ⇒ `∀ i, dp i = 0 ∨ dm i = 0`:
  have hOrth : (Matrix.diagonal dp)ᴴ * Matrix.diagonal dm = 0 := by
    rw [← hAp, ← hAm]
    have h1 : (V0 * Pp * Wᴴ * (αp • Pp + βp • Pm) * V0ᴴ)ᴴ =
        V0 * (αp • Pp + βp • Pm)ᴴ * W * Pp * V0ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPp_h, Matrix.mul_assoc]
    rw [h1]
    calc V0 * (αp • Pp + βp • Pm)ᴴ * W * Pp * V0ᴴ *
          (V0 * Pm * Wᴴ * (αm • Pp + βm • Pm) * V0ᴴ)
        = V0 * (αp • Pp + βp • Pm)ᴴ * W * Pp * (V0ᴴ * V0) * Pm * Wᴴ * (αm • Pp + βm • Pm) * V0ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = V0 * (αp • Pp + βp • Pm)ᴴ * W * (Pp * Pm) * Wᴴ * (αm • Pp + βm • Pm) * V0ᴴ := by
            rw [hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hDisj : ∀ i : M, dp i = 0 ∨ dm i = 0 := by
    intro i
    have hEnt := congrFun (congrFun hOrth i) i
    rw [diag_conjTranspose] at hEnt
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.zero_apply] at hEnt
    rcases mul_eq_zero.mp hEnt with h1 | h2
    · exact Or.inl (star_eq_zero.mp h1)
    · exact Or.inr h2
  have hSumV : V0 * Pp * V0ᴴ + V0 * Pm * V0ᴴ = 1 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hSumP, Matrix.mul_one, hV0_r]
  have hSubV : V0 * Pp * V0ᴴ - V0 * Pm * V0ᴴ = V0 * G0 * V0ᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
  refine ⟨fun i => (V0 * G0 * V0ᴴ) i i, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hAdd0 : (V0 * Pp * V0ᴴ) i j + (V0 * Pm * V0ᴴ) i j = 0 := by
      have h := congrFun (congrFun hSumV i) j
      simpa [Matrix.add_apply, Matrix.one_apply_ne hij] using h
    rw [← hSubV, Matrix.sub_apply]
    rcases hDisj i with hdp | hdm
    · have hp0 : (V0 * Pp * V0ᴴ) i j = 0 := by
        rw [hVPp, Matrix.diagonal_mul, hdp, zero_mul]
      have hm0 : (V0 * Pm * V0ᴴ) i j = 0 := by linear_combination hAdd0 - hp0
      rw [hp0, hm0, sub_self]
    · have hm0 : (V0 * Pm * V0ᴴ) i j = 0 := by
        rw [hVPm, Matrix.diagonal_mul, hdm, zero_mul]
      have hp0 : (V0 * Pp * V0ᴴ) i j = 0 := by linear_combination hAdd0 - hm0
      rw [hp0, hm0, sub_self]

set_option maxHeartbeats 800000 in
/-- **Shared Site-Agnostic Core: Arbitrary-`W` Non-Antipodal `(β)` Kill on Connected Non-Bipartite
Shifted `G0` (`nonbipartite_shifted_beta_core_nonantipodal_false`):**
Takes ONLY the two `InStrictB2L H` memberships `N_dag(0, 0) ∈ L_H` and `N_dag(0, 1) ∈ L_H`
(for arbitrary nonzero `(x0, x1) ≠ (0, 0)`), plus single-site `U01, U11, POP`, and eliminates
EVERY active `(β)` gate `g` with **COMPLETELY ARBITRARY `Fg.W`** whenever
`¬ (‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ x0 + x1 = 0 ∧ Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0)`! -/
theorem nonbipartite_shifted_beta_core_nonantipodal_false
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (x0 x1 : ℝ) (hxNe : x0 ≠ 0 ∨ x1 ≠ 0)
    (hNotAntipod : ¬ (‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧ x0 + x1 = 0 ∧
      Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0))
    (hN00_L : InStrictB2L H
      (gBlk g 0 0 * ((x0 : ℂ) • (Matrix.diagonal d0 + γ0 • H)) * (gBlk g 0 0)ᴴ +
       gBlk g 1 0 * ((x1 : ℂ) • (Matrix.diagonal d0 + γ0 • H)) * (gBlk g 1 0)ᴴ))
    (hN01_L : InStrictB2L H
      (gBlk g 0 0 * ((x0 : ℂ) • (Matrix.diagonal d0 + γ0 • H)) * (gBlk g 0 1)ᴴ +
       gBlk g 1 0 * ((x1 : ℂ) • (Matrix.diagonal d0 + γ0 • H)) * (gBlk g 1 1)ᴴ))
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hPopR : ∀ k : M,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hPpG : Pp * G0 = Pp := by
    calc Pp * G0 = ((1 / 2 : ℝ) : ℂ) • ((1 + G0) * G0) := by simp only [Pp, invSectorP, Matrix.smul_mul]
      _ = ((1 / 2 : ℝ) : ℂ) • (G0 + 1) := by rw [Matrix.add_mul, Matrix.one_mul, hG0_sq]
      _ = Pp := by simp only [Pp, invSectorP, add_comm]
  have hPmG : Pm * G0 = -Pm := by
    calc Pm * G0 = ((1 / 2 : ℝ) : ℂ) • ((1 - G0) * G0) := by simp only [Pm, invSectorP, Matrix.smul_mul]
      _ = ((1 / 2 : ℝ) : ℂ) • (G0 - 1) := by rw [Matrix.sub_mul, Matrix.one_mul, hG0_sq]
      _ = -Pm := by simp only [Pm, invSectorP, ← smul_neg, neg_sub]
  have hPopC : ∀ k : M,
      InStrictB2L H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) :=
    fun k => let ⟨d, α, hE⟩ := hPopR k; ⟨fun i => (d i : ℂ), (α : ℂ), hE⟩
  -- Helper: kill whenever `Fg.V0 * G0 * Fg.V0ᴴ = ±G0` OR `= diag(dV)`!
  have hKill_V0_sym : (Fg.V0 * G0 * Fg.V0ᴴ = G0 ∨ Fg.V0 * G0 * Fg.V0ᴴ = -G0) → False := by
    intro hV0_sym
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
  have hKill_V0_diag : (∃ dV : M → ℂ, Fg.V0 * G0 * Fg.V0ᴴ = Matrix.diagonal dV) → False := by
    rintro ⟨dV, hV_eq⟩
    exact nonbipartite_shifted_beta_diag_V0_false H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      hG0_herm hG0_sq hTrPp (by linarith) g Fg hAct hBeta dV hV_eq hRow01_L hRow11_L p0 p1 hpSum hPopC
  let c0 : ℝ := ‖Fg.u0p 0‖ ^ 2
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
  -- Check `N_dag(0, 0)` coefficient `c0 * x0 + (1 - c0) * x1`:
  by_cases hCoeff : c0 * x0 + (1 - c0) * x1 ≠ 0
  · -- Nonzero coefficient: `N_dag(0, 0) = (c0 * x0 + (1 - c0) * x1) • (V0 * G0 * V0ᴴ) ∈ L_H`!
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
      rw [Fg.hBlk0 0, hQuadG0, hup0_sq, hum0_sq, ← smul_sub, hVSub]
    have hG10 : gBlk g 1 0 * G0 * (gBlk g 1 0)ᴴ = ((1 - c0 : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
      rw [Fg.hBlk0 1, hQuadG0, hup1_sq, hum1_sq, ← smul_sub, hVSub]
    have hN00_eq : gBlk g 0 0 * ((x0 : ℂ) • G0) * (gBlk g 0 0)ᴴ +
        gBlk g 1 0 * ((x1 : ℂ) • G0) * (gBlk g 1 0)ᴴ =
        (((c0 * x0 + (1 - c0) * x1 : ℝ) : ℂ)) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hG00, hG10, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    rw [hN00_eq] at hN00_L
    have hV0_in_L : InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ) := by
      have h1 := inStrictB2L_smul (((c0 * x0 + (1 - c0) * x1 : ℝ) : ℂ)⁻¹) hN00_L
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hCoeff), one_smul] at h1
    rcases hV0_in_L with ⟨dV, γV, hV_eq⟩
    by_cases hγV : γV = 0
    · exact hKill_V0_diag ⟨dV, by simpa [hγV] using hV_eq⟩
    · apply hKill_V0_sym
      have hV0_sq : (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ) = 1 := by
        calc (Fg.V0 * G0 * Fg.V0ᴴ) * (Fg.V0 * G0 * Fg.V0ᴴ)
            = Fg.V0 * G0 * (Fg.V0ᴴ * Fg.V0) * G0 * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
          _ = Fg.V0 * (G0 * G0) * Fg.V0ᴴ := by rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hG0_sq, Matrix.mul_one, Fg.hV0_r]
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
  · -- Vanishing coefficient `c0 * x0 + (1 - c0) * x1 = 0`: use Orthogonal-Pair Dichotomy on `(Ap, Am)`!
    push_neg at hCoeff
    -- First show `0 < c0` and `c0 < 1` (since `‖vecIP u0p u0m‖ < 1`), hence `x0 ≠ 0`, `x1 ≠ 0`, `x0 ≠ x1`!
    have hc0_pos : 0 < c0 := by
      by_contra hLe; push_neg at hLe
      have hc0_zero : c0 = 0 := le_antisymm hLe (sq_nonneg _)
      have h0p : Fg.u0p 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc0_zero)
      have h0m : Fg.u0m 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hDet0 : Fg.u0p 1 * Fg.u0m 0 - Fg.u0p 0 * Fg.u0m 1 = 0 := by rw [h0p, h0m]; ring
      exact lagrange_det_ne_zero_of_ip_lt_one Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAct hDet0
    have hc0_lt1 : c0 < 1 := by
      by_contra hGe; push_neg at hGe
      have h1p0 : ‖Fg.u0p 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Fg.u0p 1‖]
      have h1m0 : ‖Fg.u0m 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Fg.u0m 1‖]
      have h1p : Fg.u0p 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1p0)
      have h1m : Fg.u0m 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1m0)
      have hDet0 : Fg.u0p 1 * Fg.u0m 0 - Fg.u0p 0 * Fg.u0m 1 = 0 := by rw [h1p, h1m]; ring
      exact lagrange_det_ne_zero_of_ip_lt_one Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m hAct hDet0
    have hx0_ne : x0 ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_add] at hCoeff
      have hx1_0 : x1 = 0 := (mul_eq_zero.mp hCoeff).resolve_left (by linarith)
      exact hxNe.elim (fun h => h h0) (fun h => h hx1_0)
    have hx1_ne : x1 ≠ 0 := by
      intro h1; rw [h1, mul_zero, add_zero] at hCoeff
      have hx0_0 : x0 = 0 := (mul_eq_zero.mp hCoeff).resolve_left hc0_pos.ne'
      exact hx0_ne hx0_0
    have hx_sub_ne : (x0 : ℂ) - (x1 : ℂ) ≠ 0 := by
      intro hEq
      have hR : x0 = x1 := by
        have h1 : ((x0 - x1 : ℝ) : ℂ) = 0 := by push_cast; exact hEq
        linarith [Complex.ofReal_eq_zero.mp h1]
      rw [hR] at hCoeff
      have : x1 = 0 := by linarith
      exact hx1_ne this
    have hu0p0_ne : Fg.u0p 0 ≠ 0 := fun h => by
      have : c0 = 0 := by simp [c0, h]
      linarith
    have hu0p1_ne : Fg.u0p 1 ≠ 0 := fun h => by
      have : ‖Fg.u0p 1‖ ^ 2 = 0 := by simp [h]
      linarith
    have hu0m0_ne : Fg.u0m 0 ≠ 0 := fun h => by
      have : c0 = 0 := by dsimp [c0]; rw [hBeta, h]; simp
      linarith
    have hu0m1_ne : Fg.u0m 1 ≠ 0 := fun h => by
      have : ‖Fg.u0m 1‖ ^ 2 = 0 := by simp [h]
      linarith
    -- Define the 4 scalar coefficients `αp, βp, αm, βm` and prove ALL FOUR are nonzero!
    let αp : ℂ := -((x0 : ℂ) - (x1 : ℂ)) * Fg.u0p 0 * Fg.u0p 1
    let βp : ℂ := -((x0 : ℂ) * Fg.u0p 0 * Fg.u0m 1) + (x1 : ℂ) * Fg.u0p 1 * Fg.u0m 0
    let αm : ℂ := -((x0 : ℂ) * Fg.u0m 0 * Fg.u0p 1) + (x1 : ℂ) * Fg.u0m 1 * Fg.u0p 0
    let βm : ℂ := -((x0 : ℂ) - (x1 : ℂ)) * Fg.u0m 0 * Fg.u0m 1
    have hαp_ne : αp ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx_sub_ne) hu0p0_ne) hu0p1_ne
    have hβm_ne : βm ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx_sub_ne) hu0m0_ne) hu0m1_ne
    have hNorm_eq : ‖Fg.u0p 0‖ = ‖Fg.u0m 0‖ ∧ ‖Fg.u0p 1‖ = ‖Fg.u0m 1‖ := by
      have h1 : ‖Fg.u0p 0‖ = ‖Fg.u0m 0‖ := by
        have hsq : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2 := hBeta
        nlinarith [norm_nonneg (Fg.u0p 0), norm_nonneg (Fg.u0m 0)]
      have h2 : ‖Fg.u0p 1‖ = ‖Fg.u0m 1‖ := by
        have hsq : ‖Fg.u0p 1‖ ^ 2 = ‖Fg.u0m 1‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (Fg.u0p 1), norm_nonneg (Fg.u0m 1)]
      exact ⟨h1, h2⟩
    have hβp_ne : βp ≠ 0 := by
      intro h0
      have hEq : (x0 : ℂ) * Fg.u0p 0 * Fg.u0m 1 = (x1 : ℂ) * Fg.u0p 1 * Fg.u0m 0 := by
        linear_combination -h0
      have hN : |x0| * (‖Fg.u0p 0‖ * ‖Fg.u0m 1‖) = |x1| * (‖Fg.u0p 1‖ * ‖Fg.u0m 0‖) := by
        have hn := congrArg norm hEq
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
        linarith
      have hProdPos : 0 < ‖Fg.u0p 0‖ * ‖Fg.u0m 1‖ :=
        mul_pos (norm_pos_iff.mpr hu0p0_ne) (norm_pos_iff.mpr hu0m1_ne)
      have hProdEq : ‖Fg.u0p 1‖ * ‖Fg.u0m 0‖ = ‖Fg.u0p 0‖ * ‖Fg.u0m 1‖ := by
        rw [hNorm_eq.2, ← hNorm_eq.1, mul_comm]
      rw [hProdEq] at hN
      have hAbsEq : |x0| = |x1| := mul_right_cancel₀ hProdPos.ne' hN
      have hxSum0 : x0 + x1 = 0 := by
        rcases abs_eq_abs.mp hAbsEq with heq | hneg
        · rw [heq] at hCoeff; exfalso; exact hx1_ne (by linarith)
        · linarith
      have hc0_half : c0 = 1 / 2 := by
        have hx1_eq : x1 = -x0 := by linarith
        rw [hx1_eq] at hCoeff
        have : (2 * c0 - 1) * x0 = 0 := by linarith
        have h2c : 2 * c0 - 1 = 0 := (mul_eq_zero.mp this).resolve_right hx0_ne
        linarith
      have hAnti : Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 := by
        have hx1C : (x1 : ℂ) = -(x0 : ℂ) := by exact_mod_cast (show x1 = -x0 by linarith)
        dsimp only [βp] at h0
        rw [hx1C] at h0
        have hF : (x0 : ℂ) * (Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0) = 0 := by
          linear_combination -h0
        exact (mul_eq_zero.mp hF).resolve_left (Complex.ofReal_ne_zero.mpr hx0_ne)
      exact hNotAntipod ⟨hc0_half, hxSum0, hAnti⟩
    have hαm_ne : αm ≠ 0 := by
      intro h0
      have hEq : (x0 : ℂ) * Fg.u0m 0 * Fg.u0p 1 = (x1 : ℂ) * Fg.u0m 1 * Fg.u0p 0 := by
        linear_combination -h0
      have hN : |x0| * (‖Fg.u0m 0‖ * ‖Fg.u0p 1‖) = |x1| * (‖Fg.u0m 1‖ * ‖Fg.u0p 0‖) := by
        have hn := congrArg norm hEq
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
        linarith
      have hProdPos : 0 < ‖Fg.u0m 0‖ * ‖Fg.u0p 1‖ :=
        mul_pos (norm_pos_iff.mpr hu0m0_ne) (norm_pos_iff.mpr hu0p1_ne)
      have hProdEq : ‖Fg.u0m 1‖ * ‖Fg.u0p 0‖ = ‖Fg.u0m 0‖ * ‖Fg.u0p 1‖ := by
        rw [← hNorm_eq.2, hNorm_eq.1, mul_comm]
      rw [hProdEq] at hN
      have hAbsEq : |x0| = |x1| := mul_right_cancel₀ hProdPos.ne' hN
      have hxSum0 : x0 + x1 = 0 := by
        rcases abs_eq_abs.mp hAbsEq with heq | hneg
        · rw [heq] at hCoeff; exfalso; exact hx1_ne (by linarith)
        · linarith
      have hc0_half : c0 = 1 / 2 := by
        have hx1_eq : x1 = -x0 := by linarith
        rw [hx1_eq] at hCoeff
        have : (2 * c0 - 1) * x0 = 0 := by linarith
        have h2c : 2 * c0 - 1 = 0 := (mul_eq_zero.mp this).resolve_right hx0_ne
        linarith
      have hAnti : Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0 := by
        have hx1C : (x1 : ℂ) = -(x0 : ℂ) := by exact_mod_cast (show x1 = -x0 by linarith)
        dsimp only [αm] at h0
        rw [hx1C] at h0
        have hF : (x0 : ℂ) * (Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0) = 0 := by
          linear_combination -h0
        exact (mul_eq_zero.mp hF).resolve_left (Complex.ofReal_ne_zero.mpr hx0_ne)
      exact hNotAntipod ⟨hc0_half, hxSum0, hAnti⟩
    -- Define `Ap := (1/2) • (x0 • U01 + x1 • U11 + N01)` and `Am := (1/2) • (x0 • U01 + x1 • U11 - N01)`!
    let U01 := gBlk g 0 0 * (gBlk g 0 1)ᴴ
    let U11 := gBlk g 1 0 * (gBlk g 1 1)ᴴ
    let N01 := gBlk g 0 0 * ((x0 : ℂ) • G0) * (gBlk g 0 1)ᴴ +
      gBlk g 1 0 * ((x1 : ℂ) • G0) * (gBlk g 1 1)ᴴ
    let Ap := ((1 / 2 : ℝ) : ℂ) • ((x0 : ℂ) • U01 + (x1 : ℂ) • U11 + N01)
    let Am := ((1 / 2 : ℝ) : ℂ) • ((x0 : ℂ) • U01 + (x1 : ℂ) • U11 - N01)
    have hAp_L : InStrictB2L H Ap :=
      inStrictB2L_smul _ (inStrictB2L_add
        (inStrictB2L_add (inStrictB2L_smul _ hRow01_L) (inStrictB2L_smul _ hRow11_L)) hN01_L)
    have hAm_L : InStrictB2L H Am :=
      inStrictB2L_smul _ (inStrictB2L_sub
        (inStrictB2L_add (inStrictB2L_smul _ hRow01_L) (inStrictB2L_smul _ hRow11_L)) hN01_L)
    -- Compute exact factorizations of `Ap` and `Am`:
    have hPair : ∀ (a1 b1 c1 d1 : ℂ),
        (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * (1 + G0) *
          (c1 • (Fg.V0 * Pp * Fg.W) + d1 • (Fg.V0 * Pm * Fg.W))ᴴ =
        (2 : ℂ) • (Fg.V0 * Pp * Fg.Wᴴ * ((a1 * star c1) • Pp + (a1 * star d1) • Pm) * Fg.V0ᴴ) := by
      intro a1 b1 c1 d1
      have h1Pp : Pp * (1 + G0) = (2 : ℂ) • Pp := by
        rw [Matrix.mul_add, Matrix.mul_one, hPpG, two_smul]
      have h1Pm : Pm * (1 + G0) = 0 := by
        rw [Matrix.mul_add, Matrix.mul_one, hPmG, add_neg_cancel]
      have hLeft : (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * (1 + G0) =
          (2 * a1) • (Fg.V0 * Pp) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          h1Pp, h1Pm, Matrix.mul_zero, smul_zero, add_zero, Matrix.mul_smul, smul_smul, mul_comm]
      rw [hLeft]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hPp_h, hPm_h, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, smul_smul,
        Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hPairM : ∀ (a1 b1 c1 d1 : ℂ),
        (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * (1 - G0) *
          (c1 • (Fg.V0 * Pp * Fg.W) + d1 • (Fg.V0 * Pm * Fg.W))ᴴ =
        (2 : ℂ) • (Fg.V0 * Pm * Fg.Wᴴ * ((b1 * star c1) • Pp + (b1 * star d1) • Pm) * Fg.V0ᴴ) := by
      intro a1 b1 c1 d1
      have h1Pp : Pp * (1 - G0) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, hPpG, sub_self]
      have h1Pm : Pm * (1 - G0) = (2 : ℂ) • Pm := by
        rw [Matrix.mul_sub, Matrix.mul_one, hPmG, sub_neg_eq_add, two_smul]
      have hLeft : (a1 • (Fg.V0 * Pp) + b1 • (Fg.V0 * Pm)) * (1 - G0) =
          (2 * b1) • (Fg.V0 * Pm) := by
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          h1Pp, h1Pm, Matrix.mul_zero, smul_zero, zero_add, Matrix.mul_smul, smul_smul, mul_comm]
      rw [hLeft]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hPp_h, hPm_h, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, smul_smul,
        Matrix.mul_assoc]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hAp_eq : Ap = Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ := by
      have hSum1 : (x0 : ℂ) • U01 + (x1 : ℂ) • U11 + N01 =
          (x0 : ℂ) • (gBlk g 0 0 * (1 + G0) * (gBlk g 0 1)ᴴ) +
          (x1 : ℂ) • (gBlk g 1 0 * (1 + G0) * (gBlk g 1 1)ᴴ) := by
        simp only [U01, U11, N01, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_add]
        abel
      have hT0 : gBlk g 0 0 * (1 + G0) * (gBlk g 0 1)ᴴ =
          (2 : ℂ) • (Fg.V0 * Pp * Fg.Wᴴ *
            ((-(Fg.u0p 0 * Fg.u0p 1)) • Pp + (-(Fg.u0p 0 * Fg.u0m 1)) • Pm) * Fg.V0ᴴ) := by
        rw [Fg.hBlk0 0, Fg.hBlk1 0, hPair]
        simp [orthQubitVec]
      have hT1 : gBlk g 1 0 * (1 + G0) * (gBlk g 1 1)ᴴ =
          (2 : ℂ) • (Fg.V0 * Pp * Fg.Wᴴ *
            ((Fg.u0p 1 * Fg.u0p 0) • Pp + (Fg.u0p 1 * Fg.u0m 0) • Pm) * Fg.V0ᴴ) := by
        rw [Fg.hBlk0 1, Fg.hBlk1 1, hPair]
        simp [orthQubitVec]
      dsimp only [Ap]
      rw [hSum1, hT0, hT1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      ext i j; simp only [αp, βp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hAm_eq : Am = Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
      have hSub1 : (x0 : ℂ) • U01 + (x1 : ℂ) • U11 - N01 =
          (x0 : ℂ) • (gBlk g 0 0 * (1 - G0) * (gBlk g 0 1)ᴴ) +
          (x1 : ℂ) • (gBlk g 1 0 * (1 - G0) * (gBlk g 1 1)ᴴ) := by
        simp only [U01, U11, N01, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        abel
      have hT0 : gBlk g 0 0 * (1 - G0) * (gBlk g 0 1)ᴴ =
          (2 : ℂ) • (Fg.V0 * Pm * Fg.Wᴴ *
            ((-(Fg.u0m 0 * Fg.u0p 1)) • Pp + (-(Fg.u0m 0 * Fg.u0m 1)) • Pm) * Fg.V0ᴴ) := by
        rw [Fg.hBlk0 0, Fg.hBlk1 0, hPairM]
        simp [orthQubitVec]
      have hT1 : gBlk g 1 0 * (1 - G0) * (gBlk g 1 1)ᴴ =
          (2 : ℂ) • (Fg.V0 * Pm * Fg.Wᴴ *
            ((Fg.u0m 1 * Fg.u0p 0) • Pp + (Fg.u0m 1 * Fg.u0m 0) • Pm) * Fg.V0ᴴ) := by
        rw [Fg.hBlk0 1, Fg.hBlk1 1, hPairM]
        simp [orthQubitVec]
      dsimp only [Am]
      rw [hSub1, hT0, hT1]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      ext i j; simp only [αm, βm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    -- `Apᴴ * Am = 0` AND BOTH `Ap ≠ 0`, `Am ≠ 0` (since `Tr(Pp) ≥ 2, Tr(Pm) ≥ 2` and `αp,βp,αm,βm ≠ 0`)!
    have hOrth : Apᴴ * Am = 0 := by
      rw [hAp_eq, hAm_eq]
      have h1 : (Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ)ᴴ =
          Fg.V0 * (αp • Pp + βp • Pm)ᴴ * Fg.W * Pp * Fg.V0ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPp_h, Matrix.mul_assoc]
      rw [h1]
      calc Fg.V0 * (αp • Pp + βp • Pm)ᴴ * Fg.W * Pp * Fg.V0ᴴ *
            (Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ)
          = Fg.V0 * (αp • Pp + βp • Pm)ᴴ * Fg.W * Pp * (Fg.V0ᴴ * Fg.V0) * Pm * Fg.Wᴴ *
              (αm • Pp + βm • Pm) * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = Fg.V0 * (αp • Pp + βp • Pm)ᴴ * Fg.W * (Pp * Pm) * Fg.Wᴴ *
              (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
              rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hPp_ne : Pp ≠ 0 := by
      intro h0
      have h0' : invSectorP (Matrix.diagonal d0 + γ0 • H) 0 = 0 := h0
      rw [h0', Matrix.trace_zero] at hTrPp; norm_num at hTrPp
    have hPm_ne : Pm ≠ 0 := by
      intro h0
      have h0' : invSectorP (Matrix.diagonal d0 + γ0 • H) 1 = 0 := h0
      rw [h0', Matrix.trace_zero] at hTrPm; norm_num at hTrPm
    have hAp_ne : Ap ≠ 0 := by
      intro h0
      let Sp := αp⁻¹ • Pp + βp⁻¹ • Pm
      have hSp : (αp • Pp + βp • Pm) * Sp = 1 := by
        simp only [Sp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
        rw [mul_comm αp⁻¹ αp, mul_inv_cancel₀ hαp_ne, mul_comm βp⁻¹ βp, mul_inv_cancel₀ hβp_ne,
          one_smul, one_smul, hSumP]
      have hP0 : Pp = 0 := by
        calc Pp = Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * ((αp • Pp + βp • Pm) * Sp) * Fg.W) := by
              rw [hSp, Matrix.mul_one]
              calc Pp = (Fg.V0ᴴ * Fg.V0) * Pp * (Fg.Wᴴ * Fg.W) := by
                    rw [Fg.hV0_l, Fg.hW_l, Matrix.one_mul, Matrix.mul_one]
                _ = Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * Fg.W) := by simp only [Matrix.mul_assoc]
          _ = Fg.V0ᴴ * (Ap * (Fg.V0 * Sp * Fg.W)) := by
              rw [hAp_eq]
              calc Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * ((αp • Pp + βp • Pm) * Sp) * Fg.W)
                  = Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * ((Fg.V0ᴴ * Fg.V0) * Sp * Fg.W)) := by
                      rw [Fg.hV0_l, Matrix.one_mul]; simp only [Matrix.mul_assoc]
                _ = Fg.V0ᴴ * ((Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ) * (Fg.V0 * Sp * Fg.W)) := by
                      simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero]
      exact hPp_ne hP0
    have hAm_ne : Am ≠ 0 := by
      intro h0
      let Sm := αm⁻¹ • Pp + βm⁻¹ • Pm
      have hSm : (αm • Pp + βm • Pm) * Sm = 1 := by
        simp only [Sm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hPp2, hPm2, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
        rw [mul_comm αm⁻¹ αm, mul_inv_cancel₀ hαm_ne, mul_comm βm⁻¹ βm, mul_inv_cancel₀ hβm_ne,
          one_smul, one_smul, hSumP]
      have hP0 : Pm = 0 := by
        calc Pm = Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * ((αm • Pp + βm • Pm) * Sm) * Fg.W) := by
              rw [hSm, Matrix.mul_one]
              calc Pm = (Fg.V0ᴴ * Fg.V0) * Pm * (Fg.Wᴴ * Fg.W) := by
                    rw [Fg.hV0_l, Fg.hW_l, Matrix.one_mul, Matrix.mul_one]
                _ = Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * Fg.W) := by simp only [Matrix.mul_assoc]
          _ = Fg.V0ᴴ * (Am * (Fg.V0 * Sm * Fg.W)) := by
              rw [hAm_eq]
              calc Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * ((αm • Pp + βm • Pm) * Sm) * Fg.W)
                  = Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * ((Fg.V0ᴴ * Fg.V0) * Sm * Fg.W)) := by
                      rw [Fg.hV0_l, Matrix.one_mul]; simp only [Matrix.mul_assoc]
                _ = Fg.V0ᴴ * ((Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ) * (Fg.V0 * Sm * Fg.W)) := by
                      simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero]
      exact hPm_ne hP0
    -- Apply Orthogonal-Pair Dichotomy in `L_H`!
    rcases nonbipartite_shifted_orth_pair_in_L_dichotomy H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
        hG0_herm hG0_sq Ap Am hAp_L hAm_L hOrth with
      hA0 | hB0 | ⟨⟨dp, hdp⟩, ⟨dm, hdm⟩⟩ | ⟨c1, c2, hc1, hc2, hApP, hAmP⟩ | ⟨c1, c2, hc1, hc2, hApP, hAmP⟩
    · exact hAp_ne hA0
    · exact hAm_ne hB0
    · exact hKill_V0_diag (diag_orth_pair_full_rank_forces_V0_diag G0 Fg.V0 Fg.W hG0_herm hG0_sq
        Fg.hV0_l Fg.hV0_r Fg.hW_l αp βp αm βm hαp_ne hβp_ne hαm_ne hβm_ne dp dm
        (hAp_eq.symm.trans hdp) (hAm_eq.symm.trans hdm))
    · -- `Ap = c1 • Pp`, `Am = c2 • Pm` ⇒ `(V0 Pm V0ᴴ) Pp = 0` and `(V0 Pp V0ᴴ) Pm = 0` ⇒ `V0 G0 V0ᴴ = +G0`!
      apply hKill_V0_sym; left
      have h1 : (Fg.V0 * Pm * Fg.V0ᴴ) * Pp = 0 := by
        have hMul : (Fg.V0 * Pm * Fg.V0ᴴ) * Ap = 0 := by
          rw [hAp_eq]
          calc Fg.V0 * Pm * Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ)
              = Fg.V0 * Pm * (Fg.V0ᴴ * Fg.V0) * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = Fg.V0 * (Pm * Pp) * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ := by
                  rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPmPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hApP, Matrix.mul_smul] at hMul
        have hSc := congrArg (c1⁻¹ • ·) hMul
        dsimp only at hSc
        rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero] at hSc
      have h2 : (Fg.V0 * Pp * Fg.V0ᴴ) * Pm = 0 := by
        have hMul : (Fg.V0 * Pp * Fg.V0ᴴ) * Am = 0 := by
          rw [hAm_eq]
          calc Fg.V0 * Pp * Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ)
              = Fg.V0 * Pp * (Fg.V0ᴴ * Fg.V0) * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = Fg.V0 * (Pp * Pm) * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
                  rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hAmP, Matrix.mul_smul] at hMul
        have hSc := congrArg (c2⁻¹ • ·) hMul
        dsimp only at hSc
        rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_zero] at hSc
      have hSumV : Fg.V0 * Pp * Fg.V0ᴴ + Fg.V0 * Pm * Fg.V0ᴴ = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hSumP, Matrix.mul_one, Fg.hV0_r]
      have hSubV : Fg.V0 * Pp * Fg.V0ᴴ - Fg.V0 * Pm * Fg.V0ᴴ = Fg.V0 * G0 * Fg.V0ᴴ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
      have hVPp_eq : Fg.V0 * Pp * Fg.V0ᴴ = Pp := by
        calc Fg.V0 * Pp * Fg.V0ᴴ = (Fg.V0 * Pp * Fg.V0ᴴ) * (Pp + Pm) := by rw [hSumP, Matrix.mul_one]
          _ = (Fg.V0 * Pp * Fg.V0ᴴ) * Pp + 0 := by rw [Matrix.mul_add, h2]
          _ = (Fg.V0 * Pp * Fg.V0ᴴ + Fg.V0 * Pm * Fg.V0ᴴ) * Pp := by rw [Matrix.add_mul, h1]
          _ = Pp := by rw [hSumV, Matrix.one_mul]
      have hVPm_eq : Fg.V0 * Pm * Fg.V0ᴴ = Pm := by
        calc Fg.V0 * Pm * Fg.V0ᴴ = 1 - Fg.V0 * Pp * Fg.V0ᴴ := eq_sub_of_add_eq' hSumV
          _ = (Pp + Pm) - Pp := by rw [hSumP, hVPp_eq]
          _ = Pm := by abel
      rw [← hSubV, hVPp_eq, hVPm_eq, hSubP]
    · -- `Ap = c1 • Pm`, `Am = c2 • Pp` ⇒ `V0 G0 V0ᴴ = -G0`!
      apply hKill_V0_sym; right
      have h1 : (Fg.V0 * Pm * Fg.V0ᴴ) * Pm = 0 := by
        have hMul : (Fg.V0 * Pm * Fg.V0ᴴ) * Ap = 0 := by
          rw [hAp_eq]
          calc Fg.V0 * Pm * Fg.V0ᴴ * (Fg.V0 * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ)
              = Fg.V0 * Pm * (Fg.V0ᴴ * Fg.V0) * Pp * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = Fg.V0 * (Pm * Pp) * Fg.Wᴴ * (αp • Pp + βp • Pm) * Fg.V0ᴴ := by
                  rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPmPp, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hApP, Matrix.mul_smul] at hMul
        have hSc := congrArg (c1⁻¹ • ·) hMul
        dsimp only at hSc
        rwa [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero] at hSc
      have h2 : (Fg.V0 * Pp * Fg.V0ᴴ) * Pp = 0 := by
        have hMul : (Fg.V0 * Pp * Fg.V0ᴴ) * Am = 0 := by
          rw [hAm_eq]
          calc Fg.V0 * Pp * Fg.V0ᴴ * (Fg.V0 * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ)
              = Fg.V0 * Pp * (Fg.V0ᴴ * Fg.V0) * Pm * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = Fg.V0 * (Pp * Pm) * Fg.Wᴴ * (αm • Pp + βm • Pm) * Fg.V0ᴴ := by
                  rw [Fg.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hPpPm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [hAmP, Matrix.mul_smul] at hMul
        have hSc := congrArg (c2⁻¹ • ·) hMul
        dsimp only at hSc
        rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul, smul_zero] at hSc
      have hSumV : Fg.V0 * Pp * Fg.V0ᴴ + Fg.V0 * Pm * Fg.V0ᴴ = 1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hSumP, Matrix.mul_one, Fg.hV0_r]
      have hSubV : Fg.V0 * Pp * Fg.V0ᴴ - Fg.V0 * Pm * Fg.V0ᴴ = Fg.V0 * G0 * Fg.V0ᴴ := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
      have hVPp_eq : Fg.V0 * Pp * Fg.V0ᴴ = Pm := by
        calc Fg.V0 * Pp * Fg.V0ᴴ = (Fg.V0 * Pp * Fg.V0ᴴ) * (Pp + Pm) := by rw [hSumP, Matrix.mul_one]
          _ = 0 + (Fg.V0 * Pp * Fg.V0ᴴ) * Pm := by rw [Matrix.mul_add, h2]
          _ = (Fg.V0 * Pp * Fg.V0ᴴ + Fg.V0 * Pm * Fg.V0ᴴ) * Pm := by rw [Matrix.add_mul, h1, zero_add, add_zero]
          _ = Pm := by rw [hSumV, Matrix.one_mul]
      have hVPm_eq : Fg.V0 * Pm * Fg.V0ᴴ = Pp := by
        calc Fg.V0 * Pm * Fg.V0ᴴ = 1 - Fg.V0 * Pp * Fg.V0ᴴ := eq_sub_of_add_eq' hSumV
          _ = (Pp + Pm) - Pm := by rw [hSumP, hVPp_eq]
          _ = Pp := by abel
      rw [← hSubV, hVPp_eq, hVPm_eq, ← hSubP]; abel

/-- Helper: for rank-2 Type-I diagonal `ω = diag(w)` with `p0, p1 > 0` and `σ ∈ {1, -1}`,
the site-`A` two-site coefficients `(w(0,0) - σ w(0,1), w(1,0) - σ w(1,1))` cannot both vanish. -/
theorem r2_typeI_diag_twoSite_x_ne_zero
    (ω : CMatrix Path Path) (w : Path → ℝ)
    (hω_diag : ω = Matrix.diagonal (fun p => (w p : ℂ)))
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ω (a1, b1) (a2, b2) = if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (_hp1 : 0 < p1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ω a1 a2 = if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (w (0, 0) - σ * w (0, 1)) ≠ 0 ∨ (w (1, 0) - σ * w (1, 1)) ≠ 0 := by
  have hB0_eq : ∀ b1 b2 : Qubit, B0 b1 b2 = if b1 = b2 then (w (0, b1) : ℂ) else 0 := by
    intro b1 b2
    have h1 := hω_r2 0 b1 0 b2
    rw [hω_diag] at h1
    by_cases hb : b1 = b2
    · subst hb; simpa using h1.symm
    · have hne : ((0 : Qubit), b1) ≠ ((0 : Qubit), b2) := fun h => hb (congrArg Prod.snd h)
      simpa [hb, hne] using h1.symm
  have hB1_eq : ∀ b1 b2 : Qubit, B1 b1 b2 = if b1 = b2 then (w (1, b1) : ℂ) else 0 := by
    intro b1 b2
    have h1 := hω_r2 1 b1 1 b2
    rw [hω_diag] at h1
    by_cases hb : b1 = b2
    · subst hb; simpa using h1.symm
    · have hne : ((1 : Qubit), b1) ≠ ((1 : Qubit), b2) := fun h => hb (congrArg Prod.snd h)
      simpa [hb, hne] using h1.symm
  have hp0_eq : w (0, 0) + w (0, 1) = p0 := by
    have h1 := congrArg Complex.re (hMargA 0 0)
    rw [hω_diag] at h1
    simpa [matterMarginalA, Fin.sum_univ_two] using h1
  rcases hσ with rfl | rfl
  · by_contra hBoth; push_neg at hBoth
    have hw0 : w (0, 0) = w (0, 1) := by linarith [hBoth.1]
    have hw1 : w (1, 0) = w (1, 1) := by linarith [hBoth.2]
    have hB0_sc : B0 = (w (0, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
      ext b1 b2; rw [hB0_eq]; fin_cases b1 <;> fin_cases b2 <;> simp [hw0]
    have hB1_sc : B1 = (w (1, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
      ext b1 b2; rw [hB1_eq]; fin_cases b1 <;> fin_cases b2 <;> simp [hw1]
    have hDep : (w (1, 0) : ℂ) • B0 + (-(w (0, 0) : ℂ)) • B1 = 0 := by
      rw [hB0_sc, hB1_sc, smul_smul, smul_smul, ← add_smul]
      have : (w (1, 0) : ℂ) * (w (0, 0) : ℂ) + -(w (0, 0) : ℂ) * (w (1, 0) : ℂ) = 0 := by ring
      rw [this, zero_smul]
    have h0 := (hIndep _ _ hDep).2
    have hw00 : w (0, 0) = 0 := Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h0)
    linarith
  · left; linarith

/-- **Site-`A` Arbitrary-`W` Non-Antipodal `(β)` Kill (`nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false`):**
Eliminates EVERY active `(β)` gate `g` on site `A` with **ZERO `Fg.W` ASSUMPTION AND ZERO `hCoeffNe`**
given ANY active site-`B` partner `h` with `Fh.Wᴴ * G0 * Fh.W = (σ : ℂ) • G0` (`σ = ±1`),
outside the single antipodal point `(c0 = 1/2 ∧ x0 + x1 = 0 ∧ u0p 0 * u0m 1 + u0p 1 * u0m 0 = 0)`! -/
theorem nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false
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
    (Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (hNotAntipod : ¬ (‖Fg.u0p 0‖ ^ 2 = 1 / 2 ∧
      (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) = 0 ∧
      Fg.u0p 0 * Fg.u0m 1 + Fg.u0p 1 * Fg.u0m 0 = 0)) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2ShiftedAndR2Close.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  let x0 : ℝ := w (0, 0) - σ * w (0, 1)
  let x1 : ℝ := w (1, 0) - σ * w (1, 1)
  have hX0 : (w (0, 0) : ℂ) • G0 - (w (0, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x0 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • G0 - (w (1, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x1 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hN00 := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 0 0
  have hN01 := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 1 0
  dsimp only at hN00 hN01
  rw [hX0, hX1] at hN00 hN01
  simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hN00 hN01
  have hAdj10 := localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
  have hPopR : ∀ k : Qubit × B,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m)))) := by
    intro k
    obtain ⟨hEq, hL⟩ := localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg k
    rwa [hEq] at hL
  have hxNe := r2_typeI_diag_twoSite_x_ne_zero ctx.ω.matrix w hω_diag B0 B1 hIndep hω_r2 p0 p1
    hp0 hp1 hMargA σ hσ
  exact nonbipartite_shifted_beta_core_nonantipodal_false H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm p0 p1 hp0 hp1 hpSum g hgl Fg hAct hBeta x0 x1 hxNe
    hNotAntipod hN00 hN01 hAdj10.1 hAdj10.2 hPopR

/-- **Universal Two-Site `Φ_A` Extraction (`twoSite_phiA_extract`, Direct Site-`B` Mirror of `twoSite_phiB_extract`):**
Directly from `ctx.hAnn (localLiftA g * localLiftB h)` via `partialTraceRight_localLiftA_mul_localLiftB_diag_entry`,
for ANY active site-`A` gate `g` (`Fg : ActiveSliceFormGen GtA g`, `‖vecIP Fg.u0p Fg.u0m‖ < 1`) and ANY
site-`B` gate `h`, extracts the exact two-site `InStrictB2L H` membership on site `B`! -/
theorem twoSite_phiA_extract
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (GtA : CMatrix (Qubit × B) (Qubit × B))
    (hGtA_herm : GtA.IsHermitian) (hGtA_sq : GtA * GtA = 1)
    (Fg : ActiveSliceFormGen GtA g)
    (hip_lt : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (r s : Qubit) :
    let Q1A := Fg.Wᴴ * GtA * Fg.W
    let Y0 := (w (0, 0) : ℂ) • GtA - (w (1, 0) : ℂ) • Q1A
    let Y1 := (w (0, 1) : ℂ) • GtA - (w (1, 1) : ℂ) • Q1A
    InStrictB2L H ((gBlk h s 0)ᴴ * Y0 * gBlk h r 0 + (gBlk h s 1)ᴴ * Y1 * gBlk h r 1) := by
  intro Q1A Y0 Y1
  have hPairL : ∀ a1 a2 : Qubit,
      InStrictB2L H
        (∑ b : Qubit,
          (gBlk h s b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2 a)ᴴ * gBlk g a1 a)) *
          gBlk h r b) := by
    intro a1 a2
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    have hProdMem : localLiftA g * localLiftB h ∈ ctx.G := ctx.hG_mul _ hg _ hh
    have hAnn := (ctx.hAnn _ hProdMem X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
    have hEntry := congrFun (congrFun hAnn (a1, r)) (a2, s)
    rw [hω_diag, partialTraceRight_localLiftA_mul_localLiftB_diag_entry w g h X a1 r a2 s] at hEntry
    simpa only [Matrix.zero_apply] using hEntry
  let wt : Qubit → Qubit → ℂ := fun a1 a2 => Fg.u0p a2 * star (Fg.u0p a1) - Fg.u0m a2 * star (Fg.u0m a1)
  let cR : ℝ := 1 - ‖vecIP Fg.u0p Fg.u0m‖ ^ 2
  have hcR_pos : 0 < cR := by
    dsimp [cR]
    have h0 : 0 ≤ ‖vecIP Fg.u0p Fg.u0m‖ := norm_nonneg _
    nlinarith only [h0, hip_lt]
  have hcC_ne : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcR_pos.ne'
  have hCombL : InStrictB2L H
      (∑ a1 : Qubit, ∑ a2 : Qubit,
        wt a1 a2 • (∑ b : Qubit,
          (gBlk h s b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2 a)ᴴ * gBlk g a1 a)) *
          gBlk h r b)) := by
    have hRow : ∀ a1 : Qubit, InStrictB2L H
        (∑ a2 : Qubit, wt a1 a2 • (∑ b : Qubit,
          (gBlk h s b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2 a)ᴴ * gBlk g a1 a)) *
          gBlk h r b)) := fun a1 => by
      rw [Fin.sum_univ_two]
      exact inStrictB2L_add (inStrictB2L_smul _ (hPairL a1 0)) (inStrictB2L_smul _ (hPairL a1 1))
    rw [Fin.sum_univ_two]
    exact inStrictB2L_add (hRow 0) (hRow 1)
  obtain ⟨hw_p0, hw_m0, hw_p1, hw_m1⟩ := qubit_phi_weights_identities Fg.u0p Fg.u0m Fg.hu0p Fg.hu0m
  have hPhi0 : (∑ a1 : Qubit, ∑ a2 : Qubit, wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) =
      (cR : ℂ) • GtA := by
    have hSub : ∀ a1 a2 : Qubit,
        wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0) =
        (wt a1 a2 * (star (Fg.u0p a2) * Fg.u0p a1)) • invSectorP GtA 0 +
        (wt a1 a2 * (star (Fg.u0m a2) * Fg.u0m a1)) • invSectorP GtA 1 := by
      intro a1 a2
      rw [(activeSliceFormGen_col_grams GtA hGtA_herm hGtA_sq g Fg a1 a2).1, smul_add, smul_smul,
        smul_smul]
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hw_p0, hw_m0, neg_smul, ← sub_eq_add_neg, ← smul_sub, invSectorP_sub_eq]
  have hPhi1 : (∑ a1 : Qubit, ∑ a2 : Qubit, wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1)) =
      (-(cR : ℂ)) • Q1A := by
    have hSub : ∀ a1 a2 : Qubit,
        wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1) =
        (wt a1 a2 * (star (orthQubitVec Fg.u0p a2) * orthQubitVec Fg.u0p a1)) •
          (Fg.Wᴴ * invSectorP GtA 0 * Fg.W) +
        (wt a1 a2 * (star (orthQubitVec Fg.u0m a2) * orthQubitVec Fg.u0m a1)) •
          (Fg.Wᴴ * invSectorP GtA 1 * Fg.W) := by
      intro a1 a2
      rw [(activeSliceFormGen_col_grams GtA hGtA_herm hGtA_sq g Fg a1 a2).2, smul_add, smul_smul,
        smul_smul]
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hw_p1, hw_m1]
    have hDiff : Fg.Wᴴ * invSectorP GtA 0 * Fg.W - Fg.Wᴴ * invSectorP GtA 1 * Fg.W = Q1A := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, invSectorP_sub_eq]
    rw [← hDiff]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hCombEq :
      (∑ a1 : Qubit, ∑ a2 : Qubit,
        wt a1 a2 • (∑ b : Qubit,
          (gBlk h s b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2 a)ᴴ * gBlk g a1 a)) *
          gBlk h r b)) =
      (cR : ℂ) • ((gBlk h s 0)ᴴ * Y0 * gBlk h r 0 + (gBlk h s 1)ᴴ * Y1 * gBlk h r 1) := by
    have hExpand : ∀ a1 a2 : Qubit,
        wt a1 a2 • (∑ b : Qubit,
          (gBlk h s b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2 a)ᴴ * gBlk g a1 a)) *
          gBlk h r b) =
        ((gBlk h s 0)ᴴ * ((w (0, 0) : ℂ) • (wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) +
          (w (1, 0) : ℂ) • (wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1))) * gBlk h r 0) +
        ((gBlk h s 1)ᴴ * ((w (0, 1) : ℂ) • (wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) +
          (w (1, 1) : ℂ) • (wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1))) * gBlk h r 1) := by
      intro a1 a2
      simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, mul_comm (wt a1 a2)]
    simp_rw [hExpand, Finset.sum_add_distrib]
    have hFactor : ∀ (A C : CMatrix (Qubit × B) (Qubit × B)) (c0 c1 : ℂ),
        (∑ a1 : Qubit, ∑ a2 : Qubit,
          A * (c0 • (wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) +
               c1 • (wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1))) * C) =
        (cR : ℂ) • (A * (c0 • GtA - c1 • Q1A) * C) := by
      intro A C c0 c1
      have hPush : ∀ a1 a2 : Qubit,
          A * (c0 • (wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) +
               c1 • (wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1))) * C =
          c0 • (A * (wt a1 a2 • ((gBlk g a2 0)ᴴ * gBlk g a1 0)) * C) +
          c1 • (A * (wt a1 a2 • ((gBlk g a2 1)ᴴ * gBlk g a1 1)) * C) := by
        intro a1 a2
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hPush, Finset.sum_add_distrib, ← Finset.smul_sum]
      simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hPhi0, hPhi1]
      simp only [Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, smul_sub, smul_neg, smul_smul, neg_smul, mul_neg]
      rw [sub_eq_add_neg, mul_comm c0 (cR : ℂ), mul_comm c1 (cR : ℂ)]
    rw [hFactor (gBlk h s 0)ᴴ (gBlk h r 0) (w (0, 0) : ℂ) (w (1, 0) : ℂ),
        hFactor (gBlk h s 1)ᴴ (gBlk h r 1) (w (0, 1) : ℂ) (w (1, 1) : ℂ), smul_add]
  rw [hCombEq] at hCombL
  have hFinal := inStrictB2L_smul ((cR : ℂ)⁻¹) hCombL
  rwa [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul] at hFinal

/-- **Site-`B` Arbitrary-`W` Non-Antipodal `(β)` Kill
(`nonbipartite_shifted_beta_siteB_arbitrary_W_nonantipodal_twoSite_false`):**
Exact site-`B` mirror of `nonbipartite_shifted_beta_arbitrary_W_nonantipodal_twoSite_false`,
eliminating EVERY active `(β)` gate `h` on site `B` with **ZERO `Fh.W` ASSUMPTION AND ZERO `hCoeffNe`**
given ANY active site-`A` partner `g` with `Fg.Wᴴ * G0 * Fg.W = (σ : ℂ) • G0` (`σ = ±1`),
outside the single antipodal point `(c0 = 1/2 ∧ y0 + y1 = 0 ∧ u0p 0 * u0m 1 + u0p 1 * u0m 0 = 0)`! -/
theorem nonbipartite_shifted_beta_siteB_arbitrary_W_nonantipodal_twoSite_false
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
    (p0 p1 : ℝ) (_hp0 : 0 < p0) (_hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hipA : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFgW : Fg.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * Fg.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))
    (Fh : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h)
    (hActB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (hBetaB : ‖Fh.u0p 0‖ ^ 2 = ‖Fh.u0m 0‖ ^ 2)
    (hNotAntipodB : ¬ (‖Fh.u0p 0‖ ^ 2 = 1 / 2 ∧
      (w (0, 0) - σ * w (1, 0)) + (w (0, 1) - σ * w (1, 1)) = 0 ∧
      Fh.u0p 0 * Fh.u0m 1 + Fh.u0p 1 * Fh.u0m 0 = 0)) :
    False := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hhl : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
  have hhH : localLiftB hᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2ShiftedAndR2Close.localLiftB_conjTranspose]; exact ctx.hG_adj _ hh
  obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  let y0 : ℝ := w (0, 0) - σ * w (1, 0)
  let y1 : ℝ := w (0, 1) - σ * w (1, 1)
  have hY0 : (w (0, 0) : ℂ) • G0 - (w (1, 0) : ℂ) • (Fg.Wᴴ * G0 * Fg.W) = (y0 : ℂ) • G0 := by
    rw [hFgW, smul_smul, ← sub_smul]; congr 1; push_cast [y0]; ring
  have hY1 : (w (0, 1) : ℂ) • G0 - (w (1, 1) : ℂ) • (Fg.Wᴴ * G0 * Fg.W) = (y1 : ℂ) • G0 := by
    rw [hFgW, smul_smul, ← sub_smul]; congr 1; push_cast [y1]; ring
  have hN00 := twoSite_phiA_extract ctx H hDiag hNe hKern w hω_diag g hᴴ hg hhH G0 hG0_herm hG0_sq Fg hipA 0 0
  have hN01 := twoSite_phiA_extract ctx H hDiag hNe hKern w hω_diag g hᴴ hg hhH G0 hG0_herm hG0_sq Fg hipA 1 0
  dsimp only at hN00 hN01
  rw [hY0, hY1] at hN00 hN01
  simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hN00 hN01
  let A0B := Matrix.diagonal fun a => (w (a, 0) : ℂ)
  let A1B := Matrix.diagonal fun a => (w (a, 1) : ℂ)
  have hAdj10 := localB_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern A0B A1B hIndepB hω_r2B h hh 1 0
  have hPopR : ∀ k : Qubit × B,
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
  have hyNe : y0 ≠ 0 ∨ y1 ≠ 0 := by
    rcases hσ with rfl | rfl
    · by_contra hBoth; push_neg at hBoth
      have hw0 : w (0, 0) = w (1, 0) := by linarith [hBoth.1]
      have hw1 : w (0, 1) = w (1, 1) := by linarith [hBoth.2]
      have hA0_sc : A0B = (w (0, 0) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext a1 a2; fin_cases a1 <;> fin_cases a2 <;> simp [A0B, hw0]
      have hA1_sc : A1B = (w (0, 1) : ℂ) • (1 : CMatrix Qubit Qubit) := by
        ext a1 a2; fin_cases a1 <;> fin_cases a2 <;> simp [A1B, hw1]
      have hDep : (w (0, 1) : ℂ) • A0B + (-(w (0, 0) : ℂ)) • A1B = 0 := by
        rw [hA0_sc, hA1_sc, smul_smul, smul_smul, ← add_smul]
        have : (w (0, 1) : ℂ) * (w (0, 0) : ℂ) + -(w (0, 0) : ℂ) * (w (0, 1) : ℂ) = 0 := by ring
        rw [this, zero_smul]
      have h0 := (hIndepB _ _ hDep).2
      have hw00 : w (0, 0) = 0 := Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h0)
      linarith
    · left; dsimp [y0]; linarith
  exact nonbipartite_shifted_beta_core_nonantipodal_false H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1))
    hq0 hq1 hqSum h hhl Fh hActB hBetaB y0 y1 hyNe hNotAntipodB hN00 hN01 hAdj10.1 hAdj10.2 hPopR

/-! ### Section 2: Unconditional Active+Passive Six-Word Closure Discharges & Upgraded Bootstrapped Masters (`v4`/`v5`) -/

/-- **Unconditional `IsProductLocalA` Active+Passive Closure (`productLocalA_mul_active_isActive`):**
For ANY unitary `g` with `IsProductLocalA g` (`g = U ⊗ₖ V`) and ANY active `g0`
(`¬ IsPassiveColSlice g0 0`), the product `g * g0` is ALWAYS active (`¬ IsPassiveColSlice (g * g0) 0`)! -/
theorem productLocalA_mul_active_isActive
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M))
    (hgl : gᴴ * g = 1) (hProd : IsProductLocalA g)
    (hAct0 : ¬ IsPassiveColSlice g0 0) :
    ¬ IsPassiveColSlice (g * g0) 0 := by
  intro hPass
  rcases hProd with ⟨U, V, rfl⟩
  obtain ⟨c, hc_ne, hU_l, hV_l⟩ := productLocal_unitary_factors U V hgl
  -- `Uᴴ * U = c • 1` on `Qubit` (`Fin 2`) implies `U * Uᴴ = c • 1`:
  have hU_r : U * Uᴴ = c • (1 : CMatrix Qubit Qubit) := by
    have hInv : (c⁻¹ • Uᴴ) * U = 1 := by
      rw [Matrix.smul_mul, hU_l, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hRight : U * (c⁻¹ • Uᴴ) = 1 := mul_eq_one_comm.mp hInv
    rw [Matrix.mul_smul] at hRight
    calc U * Uᴴ = c • (c⁻¹ • (U * Uᴴ)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • (1 : CMatrix Qubit Qubit) := by rw [hRight]
  have hBlk : ∀ r : Qubit,
      gBlk ((U ⊗ₖ V) * g0) r 0 =
        U r 0 • (V * gBlk g0 0 0) + U r 1 • (V * gBlk g0 1 0) := by
    intro r; ext i j
    simp only [gBlk, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring
  have hGram : ∀ r s : Qubit,
      (gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0 =
        c⁻¹ • (∑ a : Qubit, ∑ b : Qubit,
          (star (U r a) * U s b) • ((gBlk g0 a 0)ᴴ * gBlk g0 b 0)) := by
    intro r s
    rw [hBlk r, hBlk s]
    have hTerm : ∀ a b : Qubit,
        (V * gBlk g0 a 0)ᴴ * (V * gBlk g0 b 0) = c⁻¹ • ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) := by
      intro a b
      calc (V * gBlk g0 a 0)ᴴ * (V * gBlk g0 b 0)
          = (gBlk g0 a 0)ᴴ * (Vᴴ * V) * gBlk g0 b 0 := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = c⁻¹ • ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) := by
              rw [hV_l, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hTerm, Fin.sum_univ_two, smul_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  apply hAct0
  intro a0 b0 i j hij
  -- Invert `U` via `∑ r s, U r a0 * star (U s b0) * ((g * g0) Gram (r, s)) i j = 0`:
  have hSum0 : (∑ r : Qubit, ∑ s : Qubit,
      (U r a0 * star (U s b0)) *
        ((gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0) i j) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro s _
    rw [hPass r s i j hij, mul_zero]
  have hEval : (∑ r : Qubit, ∑ s : Qubit,
      (U r a0 * star (U s b0)) *
        ((gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0) i j) =
      c * ((gBlk g0 a0 0)ᴴ * gBlk g0 b0 0) i j := by
    simp_rw [hGram, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hU_orth1 : ∀ a : Qubit, ∑ r : Qubit, U r a0 * star (U r a) = if a = a0 then c else 0 := by
      intro a
      have h := congrFun (congrFun hU_l a) a0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h
      simpa [mul_comm] using h
    have hU_orth2 : ∀ b : Qubit, ∑ s : Qubit, star (U s b0) * U s b = if b0 = b then c else 0 := by
      intro b
      have h := congrFun (congrFun hU_l b0) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] using h
    calc (∑ r : Qubit, ∑ s : Qubit,
            U r a0 * star (U s b0) *
              (c⁻¹ * ∑ a : Qubit, ∑ b : Qubit,
                star (U r a) * U s b * ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) i j))
        = c⁻¹ * ∑ a : Qubit, ∑ b : Qubit,
            ((∑ r : Qubit, U r a0 * star (U r a)) * (∑ s : Qubit, star (U s b0) * U s b)) *
              ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) i j := by
            simp only [Fin.sum_univ_two]; ring
      _ = c⁻¹ * ∑ a : Qubit, ∑ b : Qubit,
            ((if a = a0 then c else 0) * (if b0 = b then c else 0)) *
              ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) i j := by
            simp_rw [hU_orth1, hU_orth2]
      _ = c⁻¹ * ((c * c) * ((gBlk g0 a0 0)ᴴ * gBlk g0 b0 0) i j) := by
            congr 1
            rw [Finset.sum_eq_single a0]
            · rw [Finset.sum_eq_single b0]
              · simp
              · intro b _ hb; simp [hb.symm]
              · intro h; exact absurd (Finset.mem_univ b0) h
            · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [ha]
            · intro h; exact absurd (Finset.mem_univ a0) h
      _ = c * ((gBlk g0 a0 0)ᴴ * gBlk g0 b0 0) i j := by
            field_simp [hc_ne]
  rw [hEval] at hSum0
  exact (mul_eq_zero.mp hSum0).resolve_left hc_ne

/-- Direct `HasActiveSixWordClosure` corollary of `productLocalA_mul_active_isActive`. -/
theorem productLocalA_hasActiveSixWordClosure
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M))
    (hgl : gᴴ * g = 1) (hProd : IsProductLocalA g)
    (hAct0 : ¬ IsPassiveColSlice g0 0) :
    HasActiveSixWordClosure g g0 :=
  Or.inl (productLocalA_mul_active_isActive g g0 hgl hProd hAct0)

/-- **Unconditional `PreservesZOnA` Active+Passive Closure for Diagonal-Active `g0`
(`preservesZOnA_mul_diagActive_isActive`):**
For ANY unitary `g` with `PreservesZOnA g` and ANY `g0` whose col-0 diagonal block
`(gBlk g0 r 0)ᴴ * gBlk g0 r 0` is non-diagonal for some `r : Qubit` (AUTOMATIC for every
active `(α)` / `IsSectorMonomialABPerm` gate!), `¬ IsPassiveColSlice (g * g0) 0` ALWAYS holds! -/
theorem preservesZOnA_mul_diagActive_isActive
    {M : Type*} [Fintype M] [DecidableEq M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M))
    (hgl : gᴴ * g = 1) (hPres : PreservesZOnA g)
    (r : Qubit) (i j : M) (hij : i ≠ j)
    (hNonDiag : ((gBlk g0 r 0)ᴴ * gBlk g0 r 0) i j ≠ 0) :
    ¬ IsPassiveColSlice (g * g0) 0 := by
  intro hPass
  rcases hPres with ⟨π, hπ⟩
  have hgBlk_zero : ∀ a1 a2 : Qubit, a1 ≠ π a2 → gBlk g a1 a2 = 0 := by
    intro a1 a2 ha; ext m1 m2; exact hπ a1 a2 m1 m2 ha
  have hU_unit : (gBlk g (π r) r)ᴴ * gBlk g (π r) r = 1 := by
    have hSum := gBlk_col_gram_sum g hgl r r
    rw [Finset.sum_eq_single (π r)] at hSum
    · simpa using hSum
    · intro k _ hk; rw [hgBlk_zero k r hk, Matrix.conjTranspose_zero, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ (π r)) h
  have hBlk_prod : gBlk (g * g0) (π r) 0 = gBlk g (π r) r * gBlk g0 r 0 := by
    ext m1 m2
    simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_single r ?_ ?_
    · intro a _ ha
      apply Finset.sum_eq_zero; intro k _
      have hne : π r ≠ π a := fun h => ha (π.injective h).symm
      rw [hπ (π r) a m1 k hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hGram_eq : (gBlk (g * g0) (π r) 0)ᴴ * gBlk (g * g0) (π r) 0 =
      (gBlk g0 r 0)ᴴ * gBlk g0 r 0 := by
    rw [hBlk_prod]
    calc (gBlk g (π r) r * gBlk g0 r 0)ᴴ * (gBlk g (π r) r * gBlk g0 r 0)
        = (gBlk g0 r 0)ᴴ * ((gBlk g (π r) r)ᴴ * gBlk g (π r) r) * gBlk g0 r 0 := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (gBlk g0 r 0)ᴴ * gBlk g0 r 0 := by rw [hU_unit, Matrix.mul_one]
  have h0 := hPass (π r) (π r) i j hij
  rw [hGram_eq] at h0
  exact hNonDiag h0

/-- Direct `HasActiveSixWordClosure` corollary of `preservesZOnA_mul_diagActive_isActive`. -/
theorem preservesZOnA_hasActiveSixWordClosure
    {M : Type*} [Fintype M] [DecidableEq M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M))
    (hgl : gᴴ * g = 1) (hPres : PreservesZOnA g)
    (r : Qubit) (i j : M) (hij : i ≠ j)
    (hNonDiag : ((gBlk g0 r 0)ᴴ * gBlk g0 r 0) i j ≠ 0) :
    HasActiveSixWordClosure g g0 :=
  Or.inl (preservesZOnA_mul_diagActive_isActive g g0 hgl hPres r i j hij hNonDiag)

set_option maxHeartbeats 1200000 in
/-- **Bootstrapped Shifted Non-Bipartite Master Separability `v4`
(`ctx_nonbipartite_shifted_involution_literal_sep_v4`):**
Major upgrade over `ctx_nonbipartite_shifted_involution_literal_sep_v3`:
1. **COMPLETELY DROPS `hNoBetaActiveB` (universal site-B `(β)` exclusion) AND COMPLETELY DROPS
   `hNoBetaCornerA`'s `hCoeffNe` and `±G0`-sym conditions!**
2. **Bootstraps BOTH sites** from a SINGLE weak existential trigger `hExistsSymW` ("at least one
   active gate on site A OR site B has `F.Wᴴ * G0 * F.W = ±G0`", which holds automatically if even
   ONE active gate on either site is `(α)`!) together with ONLY the measure-zero antipodal point
   (`c0 = 1/2 ∧ q0 = q1 ∧ antipodal` on site A, `c0 = 1/2 ∧ p0 = p1 ∧ antipodal` on site B)!
3. When `p0 ≠ p1 ∧ q0 ≠ q1`, BOTH antipodal guards are 100% VACUOUSLY TRUE (see
   `ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v4` immediately below)! -/
theorem ctx_nonbipartite_shifted_involution_literal_sep_v4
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
    -- Single weak existential bootstrap trigger (at least one active gate on site A OR site B has `Wᴴ G0 W = ±G0`):
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)))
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
      -- Helper: given ANY active site-B witness `(hb, Fhb, σb)` with `Fhb.Wᴴ G0 Fhb.W = σb • G0`,
      -- extract `IsSectorMonomialABPerm P` AND `F.Wᴴ G0 F.W = G0` for EVERY active site-A gate!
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
      -- Symmetric helper: given ANY active site-A witness `(ga, Fga, σa)` with `Fga.Wᴴ G0 Fga.W = σa • G0`,
      -- extract `IsSectorMonomialABPerm P` AND `F.Wᴴ G0 F.W = G0` for EVERY active site-B gate!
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
      -- Helper to extract `Wᴴ * G0 * W = (1 : ℂ) • G0` from `Wᴴ` commuting with `Pp, Pm`:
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
      -- Bootstrap BOTH sites from the single `hExistsSymW` trigger!
      have hBoth :
          (∀ g, localLiftA g ∈ ctx.G → ¬ IsPassiveColSlice g 0 →
            IsSectorMonomialABPerm P (localLiftA g)) ∧
          (∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
            IsSectorMonomialABPerm P (localLiftB h)) := by
        rcases hExistsSymW ⟨g0, hg0_mem, hg0_act⟩ ⟨h0, hh0_mem, hh0_act⟩ with hSymA | hSymB
        · have hB := hExtractB_from_A hSymA
          obtain ⟨Fh0, _, hWh0_Pp, hWh0_Pm, _, _⟩ := hB h0 hh0_mem hh0_act
          have hSymB' : ∃ hb, localLiftB hb ∈ ctx.G ∧ ¬ IsPassiveColSlice hb 0 ∧
              ∃ Fb : ActiveSliceFormGen G0 hb, ∃ σb : ℝ, (σb = 1 ∨ σb = -1) ∧
                Fb.Wᴴ * G0 * Fb.W = (σb : ℂ) • G0 :=
            ⟨h0, hh0_mem, hh0_act, Fh0, 1, Or.inl rfl, hCommW Fh0.hW_l hWh0_Pp hWh0_Pm⟩
          have hA := hExtractA_from_B hSymB'
          exact ⟨fun g hg hAct => let ⟨F, h1, h2, h3, h4, h5⟩ := hA g hg hAct
                    activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F h1 h2 h3 h4 h5,
                 fun h hh hAct => let ⟨F, h1, h2, h3, h4, h5⟩ := hB h hh hAct
                    activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F h1 h2 h3 h4 h5⟩
        · have hA := hExtractA_from_B hSymB
          obtain ⟨Fg0, _, hWg0_Pp, hWg0_Pm, _, _⟩ := hA g0 hg0_mem hg0_act
          have hSymA' : ∃ ga, localLiftA ga ∈ ctx.G ∧ ¬ IsPassiveColSlice ga 0 ∧
              ∃ Fa : ActiveSliceFormGen G0 ga, ∃ σa : ℝ, (σa = 1 ∨ σa = -1) ∧
                Fa.Wᴴ * G0 * Fa.W = (σa : ℂ) • G0 :=
            ⟨g0, hg0_mem, hg0_act, Fg0, 1, Or.inl rfl, hCommW Fg0.hW_l hWg0_Pp hWg0_Pm⟩
          have hB := hExtractB_from_A hSymA'
          exact ⟨fun g hg hAct => let ⟨F, h1, h2, h3, h4, h5⟩ := hA g hg hAct
                    activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F h1 h2 h3 h4 h5,
                 fun h hh hAct => let ⟨F, h1, h2, h3, h4, h5⟩ := hB h hh hAct
                    activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F h1 h2 h3 h4 h5⟩
      have hAllMonoA : ∀ g, localLiftA g ∈ ctx.G → IsSectorMonomialABPerm P (localLiftA g) := by
        intro g hg
        by_cases hPass : IsPassiveColSlice g 0
        · exact siteA_passive_mul_active_isSectorMonomial ctx P
            (fun s => (invSectorP_herm G0 hG0_herm s).eq)
            (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
            g0 hg0_mem (hBoth.1 g0 hg0_mem hg0_act) hBoth.1 g hg
            (hSixWordA g0 hg0_mem hg0_act g hg hPass)
        · exact hBoth.1 g hg hPass
      have hAllMonoB : ∀ h, localLiftB h ∈ ctx.G → IsSectorMonomialABPerm P (localLiftB h) := by
        intro h hh
        by_cases hPass : IsPassiveColSlice h 0
        · exact siteB_passive_mul_active_isSectorMonomial ctx P
            (fun s => (invSectorP_herm G0 hG0_herm s).eq)
            (invSectorP_idem G0 hG0_sq) (invSectorP_orth G0 hG0_sq)
            h0 hh0_mem (hBoth.2 h0 hh0_mem hh0_act) hBoth.2 h hh
            (hSixWordB h0 hh0_mem hh0_act h hh hPass)
        · exact hBoth.2 h hh hPass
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

/-- **Zero-`(β)`-Guard Asymmetric-`ω` Shifted Non-Bipartite Master Separability
(`ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v4`):**
When `p0 ≠ p1` AND `q0 ≠ q1`, BOTH antipodal guards in `v4` are 100% VACUOUS — leaving ZERO
`(β)` exclusion premise on EITHER site (only the single existential `hExistsSymW` trigger)! -/
theorem ctx_nonbipartite_shifted_involution_asymmetric_omega_sep_v4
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
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H))) :
    IsPSDProductSum (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ)) :=
  ctx_nonbipartite_shifted_involution_literal_sep_v4 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    (fun _ _ _ _ _ _ _ hEq _ => hqNe hEq)
    (fun _ _ _ _ _ _ _ hEq _ => hpNe hEq)

/-- Direct PPT corollary of `ctx_nonbipartite_shifted_involution_literal_sep_v4`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v4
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
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)))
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
  isPSDProductSum_ppt (ctx_nonbipartite_shifted_involution_literal_sep_v4 ctx H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep
    hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA
    hSixWordB hExistsSymW hNoAntipodA hNoAntipodB)

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v4`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v4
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
    (hExistsSymW :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h,
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            F.Wᴴ * (Matrix.diagonal d0 + γ0 • H) * F.W = (σ : ℂ) • (Matrix.diagonal d0 + γ0 • H)))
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
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v4 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW
    hNoAntipodA hNoAntipodB

/-- **Upgraded Connected 4-Vertex Involution Master Separability `v5`
(`ctx_connected_4vertex_involution_r2_typeI_sep_v5`):**
Upgrades `v4` with the bootstrapped shifted non-bipartite closure on the triangle branch
(dropping `hNoBetaActiveB_tri` and `hNoBetaCornerA_tri` completely in favor of `hExistsSymW_tri` +
measure-zero antipodal-only guards!). -/
theorem ctx_connected_4vertex_involution_r2_typeI_sep_v5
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
    -- Bootstrapped triangle branch: ONLY `hExistsSymW_tri` + measure-zero antipodal-only guards!
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen H g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen H h, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H))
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
  · -- Bipartite branch: reuse `ctx_connected_4vertex_involution_r2_typeI_sep_v4` directly!
    -- Wait: the bipartite branch of `v4` is self-contained via `WeightedSignedC4Gauge`:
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
  · -- Triangle branch: invoke `ctx_nonbipartite_shifted_involution_literal_sep_v4`!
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
    exact ctx_nonbipartite_shifted_involution_literal_sep_v4 ctx H hHerm hDiag hConn a b c
      hab hbc hca (fun _ => 0) 1 one_ne_zero (by rwa [hG0_eq]) (by rwa [hG0_eq]) hTrPp hTrPm
      hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      hOneSitePassA hOneSitePassB hSixWordA hSixWordB
      (fun hEA hEB =>
        (hExistsSymW_tri hEA hEB).elim
          (fun ⟨g, hg, hAct, F, σ, hσ, hW⟩ => Or.inl ⟨g, hg, hAct, unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩)
          (fun ⟨h, hh, hAct, F, σ, hσ, hW⟩ => Or.inr ⟨h, hh, hAct, unliftForm F, σ, hσ, by simpa only [hG0_eq] using hW⟩))
      (fun g hg hAct Fg hIP hBeta hc hq hAnti =>
        hNoAntipodA_tri g hg hAct (liftForm Fg) hIP hBeta hc hq hAnti)
      (fun h hh hAct Fh hIP hBeta hc hp hAnti =>
        hNoAntipodB_tri h hh hAct (liftForm Fh) hIP hBeta hc hp hAnti)

/-- Direct PPT corollary of `ctx_connected_4vertex_involution_r2_typeI_sep_v5`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_v5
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
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen H g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen H h, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H))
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
  isPSDProductSum_ppt (ctx_connected_4vertex_involution_r2_typeI_sep_v5 ctx H hCard hHerm hDiag
    hSq hConn hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G)

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_v5`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_v5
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
    (hExistsSymW_tri :
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0) →
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0) →
      (∃ g, localLiftA g ∈ ctx.G ∧ ¬ IsPassiveColSlice g 0 ∧
        ∃ F : ActiveSliceFormGen H g, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H) ∨
      (∃ h, localLiftB h ∈ ctx.G ∧ ¬ IsPassiveColSlice h 0 ∧
        ∃ F : ActiveSliceFormGen H h, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ F.Wᴴ * H * F.W = (σ : ℂ) • H))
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
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_v5 ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM hOneSitePassA
    hOneSitePassB hSixWordA hSixWordB hExistsSymW_tri hNoAntipodA_tri hNoAntipodB_tri
    hNoBetaActiveB_G hNoBetaActiveA_G

/-! ### Section 3: Zero-`hSupp` Mixed-Component Structural Laws & Exact `g_cmix` Countermodel -/

/-- **Zero-`hSupp` Cross-Component Gram Orthogonality on Site `A`
(`active_col_grams_cross_comp_zero_siteA`):**
Directly from raw `ctx.hAnn` (ZERO `hSupp`, arbitrary mixed mediator `Qubit × B`!), for ANY
local site-`A` gate `g` (`localLiftA g ∈ ctx.G`), ANY rank-2 Type-I `ω`, ALL `r, s, a : Qubit`,
and ALL `m1, m2 : Qubit × B` in DISTINCT connected components of `H`
(`compOf H hH m1 ≠ compOf H hH m2`):
`((gBlk g r a)ᴴ * gBlk g s a) m1 m2 = 0`!
Hence distinct connected components of `H` map to **pairwise orthogonal subspaces**! -/
theorem active_col_grams_cross_comp_zero_siteA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (r s a : Qubit) (m1 m2 : Qubit × B)
    (hDiff : compOf H hH m1 ≠ compOf H hH m2) :
    ((gBlk g r a)ᴴ * gBlk g s a) m1 m2 = 0 := by
  have hInL : InStrictB2L H ((gBlk g r a)ᴴ * gBlk g s a) := by
    have hPair := localA_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg s r
    fin_cases a
    · exact hPair.1
    · exact hPair.2
  rcases hInL with ⟨d, c, hEq⟩
  have hne : m1 ≠ m2 := fun h => hDiff (congrArg (compOf H hH) h)
  have hH0 : H m1 m2 = 0 := H_eq_zero_across_comp H hH hDiff
  rw [hEq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply, hH0, smul_zero, add_zero]

/-- **Zero-`hSupp` Cross-Component Gram Orthogonality on Site `B`
(`active_col_grams_cross_comp_zero_siteB`):**
Exact site-`B` mirror of `active_col_grams_cross_comp_zero_siteA` directly from raw `ctx.hAnn`! -/
theorem active_col_grams_cross_comp_zero_siteB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (A0 A1 : CMatrix Qubit Qubit)
    (hIndepB : ∀ c0 c1 : ℂ, c0 • A0 + c1 • A1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2B : ∀ a1 b1 a2 b2 : Qubit,
      ctx.ω.matrix (a1, b1) (a2, b2) =
        if b1 = b2 then (if b1 = 0 then A0 a1 a2 else A1 a1 a2) else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (r s b : Qubit) (m1 m2 : Qubit × B)
    (hDiff : compOf H hH m1 ≠ compOf H hH m2) :
    ((gBlk h r b)ᴴ * gBlk h s b) m1 m2 = 0 := by
  have hInL : InStrictB2L H ((gBlk h r b)ᴴ * gBlk h s b) := by
    have hPair := localB_r2_typeI_slice_grams_in_L ctx H hDiag hNe hKern A0 A1 hIndepB hω_r2B h hh s r
    fin_cases b
    · exact hPair.1
    · exact hPair.2
  rcases hInL with ⟨d, c, hEq⟩
  have hne : m1 ≠ m2 := fun h => hDiff (congrArg (compOf H hH) h)
  have hH0 : H m1 m2 = 0 := H_eq_zero_across_comp H hH hDiff
  rw [hEq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply, hH0, smul_zero, add_zero]

/-- **Multi-Component `POP` Diagonalization Law (`multi_component_pop_purely_diagonal`):**
Whenever a matrix `Q ∈ InStrictB2L H` (for example `POP(g, k)` on a multi-component mediator `H`)
vanishes on ANY nontrivial edge `(u, v)` (`u ≠ v`, `H u v ≠ 0`, e.g., any edge in a different
connected component `c' ≠ c` where row `k` is unsupported!), `Q` is **PURELY DIAGONAL**
across the ENTIRE mediator `M` (`∀ i j, i ≠ j → Q i j = 0`)! -/
theorem multi_component_pop_purely_diagonal
    {M : Type*} [Fintype M] [DecidableEq M]
    (H Q : CMatrix M M) (hQL : InStrictB2L H Q)
    (u v : M) (huv : u ≠ v) (hHuv : H u v ≠ 0) (hQuv : Q u v = 0) :
    ∀ i j : M, i ≠ j → Q i j = 0 := by
  rcases hQL with ⟨d, α, hEq⟩
  have hα0 : α = 0 := by
    have h1 := congrFun (congrFun hEq u) v
    rw [hQuv, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv, zero_add, Matrix.smul_apply,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hHuv
  intro i j hij
  rw [hEq, hα0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]

set_option maxHeartbeats 500000 in
/-- **Sharp Mixed-Component Countermodel (`countermodel_mixed_comp_preservesZ_not_compMonomial`):**
On the disconnected 2-component mediator `M = Fin 4` with `H = X_2 ⊕ X_2` (components `{0, 1}`
and `{2, 3}`), at `p0 = p1 = 1/2`, the explicit unitary `PreservesZOnA` gate
`g_cmix := |0⟩⟨0| ⊗ V_+ + |1⟩⟨1| ⊗ V_-` (`V_± = s2 • [[I_2, ±I_2], [I_2, ∓I_2]]`, `s2^2 = 1/2`)
satisfies:
1. Unitarity: `g_cmixᴴ * g_cmix = 1` and `g_cmix * g_cmixᴴ = 1`;
2. `PreservesZOnA g_cmix` (so `oneSite_Z_invariance_sep` STILL certifies separability!);
3. `MAT(g_cmix)` (all col-0 & col-1 Grams), `ADJ(g_cmix)` (all row Grams), AND `POP(g_cmix, k)`
   (at `p0 = p1 = 1/2`, for ALL `k : Fin 4`) ALL lie in `InStrictB2L H` / `InStrictB2LReal H`!
4. **YET `g_cmix` MIXES DISTINCT CONNECTED COMPONENTS:** `gBlk g_cmix 0 0 0 2 ≠ 0` while
   `compOf H hH 0 ≠ compOf H hH 2`!

This sharp countermodel prevents overclaiming `IsCompMonomial` for arbitrary `PreservesZOnA`
gates on multi-component mediators at `p0 = p1 = 1/2` (Six Birds FS4/FS8 control)! -/
theorem countermodel_mixed_comp_preservesZ_not_compMonomial (s2 : ℝ) (hs2 : s2 ^ 2 = 1 / 2) :
    let H : CMatrix (Fin 4) (Fin 4) :=
      Matrix.of fun i j =>
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
    ∃ (hH : H.IsHermitian) (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)),
      gᴴ * g = 1 ∧ g * gᴴ = 1 ∧
      PreservesZOnA g ∧
      (∀ a r s : Qubit, InStrictB2L H ((gBlk g r a)ᴴ * gBlk g s a)) ∧
      (∀ r s : Qubit, InStrictB2L H (gBlk g r 0 * (gBlk g s 0)ᴴ) ∧
        InStrictB2L H (gBlk g r 1 * (gBlk g s 1)ᴴ)) ∧
      (∀ k : Fin 4, InStrictB2LReal H
        (((1 / 2 : ℝ) : ℂ) •
          (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
           ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         ((1 / 2 : ℝ) : ℂ) •
          (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
           ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) ∧
      compOf H hH 0 ≠ compOf H hH 2 ∧
      gBlk g 0 0 0 2 ≠ 0 := by
  intro H
  have hs2_ne : (s2 : ℂ) ≠ 0 := by
    intro h0
    have hr : s2 = 0 := Complex.ofReal_eq_zero.mp h0
    rw [hr] at hs2; norm_num at hs2
  have hs2C : (s2 : ℂ) * (s2 : ℂ) = (1 / 2 : ℂ) := by
    have h1 : ((s2 ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hs2
    simpa [sq] using h1
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  let Vp : CMatrix (Fin 4) (Fin 4) :=
    Matrix.of fun i j =>
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
         (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then (s2 : ℂ)
      else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then -(s2 : ℂ)
      else 0
  let Vm : CMatrix (Fin 4) (Fin 4) :=
    Matrix.of fun i j =>
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 2) ∨
         (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then (s2 : ℂ)
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then -(s2 : ℂ)
      else 0
  have hVp_l : Vpᴴ * Vp = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vp, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
      linear_combination 2 * hs2C
  have hVp_r : Vp * Vpᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vp, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
      linear_combination 2 * hs2C
  have hVm_l : Vmᴴ * Vm = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
      linear_combination 2 * hs2C
  have hVm_r : Vm * Vmᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
      linear_combination 2 * hs2C
  let g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
    Matrix.of fun x y =>
      if x.1 = y.1 then (if x.1 = 0 then Vp x.2 y.2 else Vm x.2 y.2) else 0
  have hgBlk00 : gBlk g 0 0 = Vp := by ext i j; simp [gBlk, g]
  have hgBlk10 : gBlk g 1 0 = 0 := by ext i j; simp [gBlk, g]
  have hgBlk01 : gBlk g 0 1 = 0 := by ext i j; simp [gBlk, g]
  have hgBlk11 : gBlk g 1 1 = Vm := by ext i j; simp [gBlk, g]
  have hOneL : InStrictB2L H (1 : CMatrix (Fin 4) (Fin 4)) :=
    ⟨fun _ => 1, 0, by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h]⟩
  have hZeroL : InStrictB2L H (0 : CMatrix (Fin 4) (Fin 4)) :=
    ⟨fun _ => 0, 0, by ext i j; simp⟩
  have hQubitCases : ∀ q : Qubit, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
  refine ⟨hH, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have h1 : ∑ x : Fin 4, star (Vp x m1) * Vp x m2 = (1 : CMatrix (Fin 4) (Fin 4)) m1 m2 := by
      have h := congrFun (congrFun hVp_l m1) m2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have h2 : ∑ x : Fin 4, star (Vm x m1) * Vm x m2 = (1 : CMatrix (Fin 4) (Fin 4)) m1 m2 := by
      have h := congrFun (congrFun hVm_l m1) m2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rcases hQubitCases a1 with rfl | rfl <;> rcases hQubitCases a2 with rfl | rfl
    · simp only [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero, star_zero,
        zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.one_apply] using h1
    · simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp only [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, star_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.one_apply] using h2
  · ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have h1 : ∑ x : Fin 4, Vp m1 x * star (Vp m2 x) = (1 : CMatrix (Fin 4) (Fin 4)) m1 m2 := by
      have h := congrFun (congrFun hVp_r m1) m2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have h2 : ∑ x : Fin 4, Vm m1 x * star (Vm m2 x) = (1 : CMatrix (Fin 4) (Fin 4)) m1 m2 := by
      have h := congrFun (congrFun hVm_r m1) m2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    rcases hQubitCases a1 with rfl | rfl <;> rcases hQubitCases a2 with rfl | rfl
    · simp only [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, zero_ne_one, star_zero,
        mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.one_apply] using h1
    · simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    · simp only [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, one_ne_zero, star_zero,
        mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.one_apply] using h2
  · refine ⟨Equiv.refl Qubit, fun a1 a2 m1 m2 ha => ?_⟩
    have hne : a1 ≠ a2 := ha
    simp [g, hne]
  · intro a r s
    rcases hQubitCases a with rfl | rfl <;> rcases hQubitCases r with rfl | rfl <;>
      rcases hQubitCases s with rfl | rfl
    · rw [hgBlk00, hVp_l]; exact hOneL
    · rw [hgBlk00, hgBlk10, Matrix.mul_zero]; exact hZeroL
    · rw [hgBlk10, Matrix.conjTranspose_zero, Matrix.zero_mul]; exact hZeroL
    · rw [hgBlk10, Matrix.conjTranspose_zero, Matrix.zero_mul]; exact hZeroL
    · rw [hgBlk01, Matrix.conjTranspose_zero, Matrix.zero_mul]; exact hZeroL
    · rw [hgBlk01, Matrix.conjTranspose_zero, Matrix.zero_mul]; exact hZeroL
    · rw [hgBlk11, hgBlk01, Matrix.mul_zero]; exact hZeroL
    · rw [hgBlk11, hVm_l]; exact hOneL
  · intro r s
    constructor
    · rcases hQubitCases r with rfl | rfl <;> rcases hQubitCases s with rfl | rfl
      · rw [hgBlk00, hVp_r]; exact hOneL
      · rw [hgBlk10, Matrix.conjTranspose_zero, Matrix.mul_zero]; exact hZeroL
      · rw [hgBlk10, Matrix.zero_mul]; exact hZeroL
      · rw [hgBlk10, Matrix.zero_mul]; exact hZeroL
    · rcases hQubitCases r with rfl | rfl <;> rcases hQubitCases s with rfl | rfl
      · rw [hgBlk01, Matrix.zero_mul]; exact hZeroL
      · rw [hgBlk01, Matrix.zero_mul]; exact hZeroL
      · rw [hgBlk01, Matrix.conjTranspose_zero, Matrix.mul_zero]; exact hZeroL
      · rw [hgBlk11, hVm_r]; exact hOneL
  · intro k
    let dK : Fin 4 → ℝ := fun i =>
      if i = k ∨ (k = 0 ∧ i = 2) ∨ (k = 2 ∧ i = 0) ∨ (k = 1 ∧ i = 3) ∨ (k = 3 ∧ i = 1)
      then 1 / 2 else 0
    refine ⟨dK, 0, ?_⟩
    ext i j
    rw [hgBlk00, hgBlk10, hgBlk01, hgBlk11]
    have hSimpl :
        (((1 / 2 : ℝ) : ℂ) •
          (ketBra (fun m => star (Vp k m)) (fun m => star (Vp k m)) +
           ketBra (fun m => star ((0 : CMatrix (Fin 4) (Fin 4)) k m))
             (fun m => star ((0 : CMatrix (Fin 4) (Fin 4)) k m))) +
         ((1 / 2 : ℝ) : ℂ) •
          (ketBra (fun m => star ((0 : CMatrix (Fin 4) (Fin 4)) k m))
             (fun m => star ((0 : CMatrix (Fin 4) (Fin 4)) k m)) +
           ketBra (fun m => star (Vm k m)) (fun m => star (Vm k m)))) i j =
        ((1 / 2 : ℝ) : ℂ) * (star (Vp k i) * Vp k j + star (Vm k i) * Vm k j) := by
      simp only [ketBra, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.zero_apply, smul_eq_mul, star_zero, zero_mul, add_zero, zero_add, star_star]; ring
    rw [hSimpl]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul,
      add_zero]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [dK, Vp, Vm] <;>
      first | rfl | linear_combination 2 * hs2C
  · intro hEq
    have hReach : graphReach H 0 2 := (compOf_eq_iff H hH 0 2).mp hEq
    have hInv : ∀ u : Fin 4, graphReach H 0 u → u = 0 ∨ u = 1 := by
      intro u hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail x y _ hE ih =>
        rcases ih with rfl | rfl
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (by simp [H] : H 0 2 = 0) hE.2
          · exact absurd (by simp [H] : H 0 3 = 0) hE.2
        · fin_cases y
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (by simp [H] : H 1 2 = 0) hE.2
          · exact absurd (by simp [H] : H 1 3 = 0) hE.2
    rcases hInv 2 hReach with h0 | h1 <;> contradiction
  · rw [hgBlk00]; simpa [Vp] using hs2_ne

/-! ### Section 4: Literal-`ctx` Wiring of `max(r_+, r_-) ≥ 3`, `r = 1`, and `r = 2` Type II on Mixed Mediators -/

/-- **Zero-`hSupp` Literal-`ctx` Mixed-Mediator `max(r_+, r_-) ≥ 3` Kill
(`ctx_strictB2_mixed_rank_ge3_kill`):**
Direct zero-`hSupp` export wrapping `ctx_mixed_diagA_rank_ge3_kill` for ANY single connected
component `c : GraphComp H hH` with `max(r_+, r_-) ≥ 3` (covering `K_4` and ALL `|J_c| ≥ 5`!)
embedded inside an arbitrary mixed mediator `Qubit × B`! -/
theorem ctx_strictB2_mixed_rank_ge3_kill
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j, i ≠ j ∧ Gtilde i j ≠ 0)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMarg : ∀ a1 a2 : Qubit,
      matterMarginalA ctx.ω.matrix a1 a2 =
        if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (ρ0 ρ1 : ℝ) (hρ0 : 0 < ρ0) (hρ1 : 0 < ρ1)
    (c0 c1 : ℂ) (hc0 : ‖c0‖ < 1 / 2) (hc1 : ‖c1‖ < 1 / 2)
    (hCirc0 : ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4) (hCirc1 : ρ1 ^ 2 + ‖c1‖ ^ 2 = 1 / 4)
    (hM0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 0 0) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ0 : ℂ) • Gtilde)
    (hC0 : restrictToComp H hH c ((gBlk g 0 0)ᴴ * gBlk g 1 0) = c0 • 1)
    (hM1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 0 1) =
      ((1 / 2 : ℝ) : ℂ) • 1 + (ρ1 : ℂ) • Gtilde)
    (hC1 : restrictToComp H hH c ((gBlk g 0 1)ᴴ * gBlk g 1 1) = c1 • 1) :
    False :=
  ctx_mixed_diagA_rank_ge3_kill ctx H hH hDiag hNe hKern c Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
    hG_off hMaxRank p0 p1 hp0 hp1 hpSum hMarg g hg ρ0 ρ1 hρ0 hρ1 c0 c1 hc0 hc1 hCirc0 hCirc1
    hM0 hC0 hM1 hC1

/-- **Literal-`ctx` `r = 1` Straddling-Component Diagonal Collapse
(`ctx_strictB2_r1_straddling_diag_collapse`):**
Wires `r1_straddling_component_diag_collapse` (`GraphsExt`) directly to `QuantumContext B` on any
mediator `Qubit × B` where `H` has an edge `H m0 m1 ≠ 0` straddling `sector : (Qubit × B) → Qubit`! -/
theorem ctx_strictB2_r1_straddling_diag_collapse
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (sector : (Qubit × B) → Qubit)
    (m0 m1 : Qubit × B) (hm0 : sector m0 = 0) (hm1 : sector m1 = 1) (hEdge : H m0 m1 ≠ 0)
    (B00 B01 : CMatrix Qubit Qubit)
    (hNotProp : ∀ μ : ℂ, B00 ≠ μ • B01)
    (M_00 M_01 : CMatrix (Qubit × B) (Qubit × B))
    (hCtxInL : ∀ OB : CMatrix Qubit Qubit,
      ∃ (Q : CMatrix (Qubit × B) (Qubit × B)),
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → Matrix.trace (Q * X) = 0) ∧
        (∀ i j : Qubit × B, sector i = 0 → sector j = 0 →
          Q i j = Matrix.trace (OB * B00) * M_00 i j) ∧
        Q m0 m1 = Matrix.trace (OB * B01) * M_01 m0 m1) :
    ∃ d0 : (Qubit × B) → ℂ, ∀ i j : Qubit × B, sector i = 0 → sector j = 0 →
      M_00 i j = if i = j then d0 i else 0 := by
  have hm01_ne : m0 ≠ m1 := fun h => by rw [h, hm1] at hm0; exact absurd hm0 (by decide)
  apply r1_straddling_component_diag_collapse H sector m0 m1 hm0 hm1 hEdge B00 B01 hNotProp M_00 M_01
  intro OB
  obtain ⟨Q, hQ_ann, hQ00, hQ01⟩ := hCtxInL OB
  have hQL : InStrictB2L H Q :=
    mem_L_complex_of_ann_kern H hDiag hNe Q fun X hXd hTrH => hQ_ann X ((hKern X).mpr ⟨hXd, hTrH⟩)
  rcases hQL with ⟨d, c, hQ_eq⟩
  refine ⟨d, c, ?_, ?_⟩
  · intro i j hi hj
    rw [← hQ00 i j hi hj, hQ_eq, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [← hQ01, hQ_eq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hm01_ne, zero_add,
      Matrix.smul_apply, smul_eq_mul]

/-- **Literal-`ctx` `r = 2` Type II Pauli-Triple Kill on Connected Component `c`
(`ctx_strictB2_r2_typeII_pauli_kill`):**
Wires `r2_typeII_case2_pauli_triple_kill` directly to `InStrictB2L H` restricted to ANY connected
component `c : GraphComp H hH` with involution `Gtilde = δ⁻¹ • (restrictH H hH c + diag Δ')`! -/
theorem ctx_strictB2_r2_typeII_pauli_kill
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (c : GraphComp H hH)
    (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (Gtilde J1 J2 J3 : CMatrix {i : Qubit × B // compOf H hH i = c} {i : Qubit × B // compOf H hH i = c})
    (hG_eq : Gtilde = ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ))))
    (hSq1 : J1 * J1 = 1) (hSq2 : J2 * J2 = 1) (hSq3 : J3 * J3 = 1)
    (hA12 : J1 * J2 + J2 * J1 = 0) (hA13 : J1 * J3 + J3 * J1 = 0) (hA23 : J2 * J3 + J3 * J2 = 0)
    (s r mu u v : ℝ) (hr : r ≠ 0) (hmu : mu ≠ 0) (hu : u ≠ 0)
    (MA MRe MIm : CMatrix (Qubit × B) (Qubit × B))
    (hMA_L : InStrictB2LReal H MA) (hMRe_L : InStrictB2LReal H MRe) (hMIm_L : InStrictB2LReal H MIm)
    (hMA_eq : restrictToComp H hH c MA = ((mu * u / 2 : ℝ) : ℂ) • J1)
    (hMRe_eq : restrictToComp H hH c MRe =
      ((s * mu / 2 : ℝ) : ℂ) • (1 : CMatrix _ _) + ((u / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2))
    (hMIm_eq : restrictToComp H hH c MIm =
      ((v / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2) - ((r * mu / 2 : ℝ) : ℂ) • J3) :
    False := by
  haveI : Nonempty {i : Qubit × B // compOf H hH i = c} := by
    obtain ⟨i, hi⟩ := compSet_nonempty H hH c
    exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩⟩
  have hConv : ∀ M : CMatrix (Qubit × B) (Qubit × B), InStrictB2LReal H M →
      ∃ (d : {i : Qubit × B // compOf H hH i = c} → ℂ) (α : ℝ),
        restrictToComp H hH c M = Matrix.diagonal d + (α : ℂ) • Gtilde := by
    rintro M ⟨dM, αM, hM⟩
    refine ⟨fun i => ((dM i.1 - αM * Δ' i : ℝ) : ℂ), αM * δ, ?_⟩
    ext i j
    have hEnt := congrFun (congrFun hM i.1) j.1
    have hGE := congrFun (congrFun hG_eq i) j
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
    simp only [restrictToComp, restrictH, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul] at hEnt hGE ⊢
    rw [hEnt, hGE]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; field_simp [hδC]; ring
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp only [hij, hne, ↓reduceIte, zero_add]; push_cast; field_simp [hδC]; ring
  obtain ⟨dA, cA, h1⟩ := hConv MA hMA_L
  obtain ⟨dRe, cRe, h2⟩ := hConv MRe hMRe_L
  obtain ⟨dIm, cIm, h3⟩ := hConv MIm hMIm_L
  rw [hMA_eq] at h1
  rw [hMRe_eq] at h2
  rw [hMIm_eq] at h3
  exact r2_typeII_case2_pauli_triple_kill Gtilde J1 J2 J3 hSq1 hSq2 hSq3 hA12 hA13 hA23
    s r mu u v hr hmu hu dA dRe dIm cA cRe cIm h1 h2 h3

/-- **Literal-`ctx` `r = 2` Type II (`u0 = u1 = 0`) Bipartite Lock on Connected Component `c`
(`ctx_strictB2_r2_typeII_u0_u1_zero_bipartite_lock`):**
Wires `r2_typeII_case2_u0_u1_zero_bipartite_lock` (`FinalBridges`) directly to `InStrictB2LReal H`
on ANY connected component `c : GraphComp H hH`, proving that ANY non-bipartite component is
IMMEDIATELY ruled out in `r = 2` Type II `u0 = u1 = 0`! -/
theorem ctx_strictB2_r2_typeII_u0_u1_zero_bipartite_lock
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (c : GraphComp H hH)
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
    (hM0_L : InStrictB2LReal H M0) (hM1_L : InStrictB2LReal H M1)
    (hM0_eq : restrictToComp H hH c M0 = (w0 : ℂ) • Gtilde + ((-lam * by0 : ℝ) : ℂ) • Yop)
    (hM1_eq : restrictToComp H hH c M1 = (w1 : ℂ) • Gtilde + ((-lam * by1 : ℝ) : ℂ) • Yop) :
    ∃ ε : {i : Qubit × B // compOf H hH i = c} → ℝ,
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i j, i ≠ j → restrictH H hH c i j ≠ 0 → ε i = -ε j) := by
  have hConv : ∀ M : CMatrix (Qubit × B) (Qubit × B), InStrictB2LReal H M →
      ∃ (d : {i : Qubit × B // compOf H hH i = c} → ℝ) (α : ℝ),
        restrictToComp H hH c M = Matrix.diagonal (fun i => (d i : ℂ)) + (α : ℂ) • Gtilde := by
    rintro M ⟨dM, αM, hM⟩
    refine ⟨fun i => dM i.1 - αM * Δ' i, αM * δ, ?_⟩
    ext i j
    have hEnt := congrFun (congrFun hM i.1) j.1
    have hGE := congrFun (congrFun hG_eq i) j
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
    simp only [restrictToComp, restrictH, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul] at hEnt hGE ⊢
    rw [hEnt, hGE]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; push_cast; field_simp [hδC]; ring
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp only [hij, hne, ↓reduceIte, zero_add]; push_cast; field_simp [hδC]; ring
  obtain ⟨d0, c0, h0⟩ := hConv M0 hM0_L
  obtain ⟨d1, c1, h1⟩ := hConv M1 hM1_L
  rw [hM0_eq] at h0
  rw [hM1_eq] at h1
  exact r2_typeII_case2_u0_u1_zero_bipartite_lock (restrictH H hH c)
    (fun i => (Δ' i : ℂ)) (δ : ℂ) (Complex.ofReal_ne_zero.mpr hδ)
    Gtilde Yop hG_eq hG_sq hG_off hY_sq hGY lam mu bx0 by0 bz0 bx1 by1 bz1 w0 w1
    hlam hmu hLM hNorm0 hNorm1 hOv_gt hOv_lt hu0 hu1 d0 d1 c0 c1 h0 h1

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Unconditional
