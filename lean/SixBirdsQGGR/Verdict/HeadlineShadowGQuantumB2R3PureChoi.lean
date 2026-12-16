import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Classify

/-! # Rank-3 Strict B2 Master One-Site Classification & Universal Pure-Choi Closure (`|c| ≥ 3` Kill + Pair Form)

Imports frozen `HeadlineShadowGQuantumB2R3Classify` (preserving `B2R3`, `B2R4`, `B2R3Repair`, and
`B2R3Classify` byte-identical) and establishes:
1. **Section 1 (`MasterOneSiteClassificationComplete`, Block 5B):**
   - `r3_rank0_Splus_dichotomy_by_adj`: closes the `c ⊆ S₊` half of `r3_rank0_theorem_R1` via
     `r3_universal_ker_cK_B_comm_normal` on `gᴴ`, proving that either `gᴴ` is exact Control D
     on EVERY non-isolated component, OR every non-isolated `c ⊆ S₊` admits an exact Hermitian
     involution `Gtilde = δ⁻¹ (restrictH H hH c + diag Δ')` (`Gtilde² = 1`).
   - `R3OneSiteClass` and `r3_oneSite_gate_classification`: complete, exhaustive 4-way global
     classification of EVERY equatorial (`lamA = -1`) one-site gate `g` (`localLiftA g ∈ ctx.G`):
     `globalClassD`, `compPureChoi`, `controlD`, or `involutionGraph`.
2. **Section 2 (`R3PureChoiKillGe3`):**
   - `strict_cauchy_schwarz_of_posDef` for `2×2` strictly positive definite `ρ_A`,
   - `two_projector_isometry_factorization` (15-line Schur-lemma factorization `g_J = (1_A ⊗ V_g) C_J`),
   - `r3_pureChoi_core_kill_ge3`: unconditional `|c| ≥ 3` kill using ONLY `reducedA_r3_posDef_of_finrank_ge2`
     + `compressedEffect_in_L_real`, yielding BOTH `r3_tilted_active_kills_ge3` (for tilted `lamA ≠ -1`)
     AND `r3_compPureChoi_kills_ge3` (for equatorial `compPureChoi`).
3. **Section 3 (`R3InactiveAndMonomialClosure`):**
   - `non_monomial_V_forces_single_edge_H` (15-line rank-1 `L_ℝ(H)` clique-sign contradiction),
   - `diagonal_orbit_factorization_r3` & `all_monomial_word_ppt` (arbitrary-depth monomial word PPT).
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Classify
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-! ### Section 1: Block 5B — `r3_rank0_Splus_dichotomy_by_adj` & Master 4-Way One-Site Classification -/

section MasterOneSiteClassificationComplete

private lemma commute_pauli_tensor_one_eq_r3 {M : Type*} [Fintype M] [DecidableEq M]
    (R : CMatrix (Qubit × M) (Qubit × M))
    (hX : R * (pauliX ⊗ₖ (1 : CMatrix M M)) = (pauliX ⊗ₖ (1 : CMatrix M M)) * R)
    (hZ : R * (pauliZ ⊗ₖ (1 : CMatrix M M)) = (pauliZ ⊗ₖ (1 : CMatrix M M)) * R) :
    R = (1 : CMatrix Qubit Qubit) ⊗ₖ (fun m1 m2 => R (0, m1) (0, m2)) := by
  have hZ_ent : ∀ a b m1 m2,
      (if b = 0 then (1 : ℂ) else -1) * R (a, m1) (b, m2) =
      (if a = 0 then (1 : ℂ) else -1) * R (a, m1) (b, m2) := by
    intro a b m1 m2
    have h := congrFun (congrFun hZ (a, m1)) (b, m2)
    have hL : (R * (pauliZ ⊗ₖ (1 : CMatrix M M))) (a, m1) (b, m2) =
        (if b = 0 then (1 : ℂ) else -1) * R (a, m1) (b, m2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ x : M, R (a, m1) (0, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (0, x) (b, m2) =
          if b = 0 then R (a, m1) (0, m2) else 0 := by
        rw [Finset.sum_eq_single m2]
        · fin_cases b <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
        · intro h0; exact (h0 (Finset.mem_univ m2)).elim
      have h1 : ∑ x : M, R (a, m1) (1, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (1, x) (b, m2) =
          if b = 1 then -R (a, m1) (1, m2) else 0 := by
        rw [Finset.sum_eq_single m2]
        · fin_cases b <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
        · intro h0; exact (h0 (Finset.mem_univ m2)).elim
      rw [h0, h1]; fin_cases b <;> simp
    have hR : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * R) (a, m1) (b, m2) =
        (if a = 0 then (1 : ℂ) else -1) * R (a, m1) (b, m2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (a, m1) (0, x) * R (0, x) (b, m2) =
          if a = 0 then R (0, m1) (b, m2) else 0 := by
        rw [Finset.sum_eq_single m1]
        · fin_cases a <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ m1)).elim
      have h1 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (a, m1) (1, x) * R (1, x) (b, m2) =
          if a = 1 then -R (1, m1) (b, m2) else 0 := by
        rw [Finset.sum_eq_single m1]
        · fin_cases a <;> simp [pauliZ]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ m1)).elim
      rw [h0, h1]; fin_cases a <;> simp
    rw [hL, hR] at h; exact h
  have hX_ent : ∀ m1 m2, R (0, m1) (0, m2) = R (1, m1) (1, m2) := by
    intro m1 m2
    have h := congrFun (congrFun hX (0, m1)) (1, m2)
    have hL : (R * (pauliX ⊗ₖ (1 : CMatrix M M))) (0, m1) (1, m2) = R (0, m1) (0, m2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ x : M, R (0, m1) (0, x) * (pauliX ⊗ₖ (1 : CMatrix M M)) (0, x) (1, m2) = R (0, m1) (0, m2) := by
        rw [Finset.sum_eq_single m2]
        · simp [pauliX]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
        · intro h0; exact (h0 (Finset.mem_univ m2)).elim
      have h1 : ∑ x : M, R (0, m1) (1, x) * (pauliX ⊗ₖ (1 : CMatrix M M)) (1, x) (1, m2) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [pauliX]
      rw [h0, h1, add_zero]
    have hR : ((pauliX ⊗ₖ (1 : CMatrix M M)) * R) (0, m1) (1, m2) = R (1, m1) (1, m2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ x : M, (pauliX ⊗ₖ (1 : CMatrix M M)) (0, m1) (0, x) * R (0, x) (1, m2) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [pauliX]
      have h1 : ∑ x : M, (pauliX ⊗ₖ (1 : CMatrix M M)) (0, m1) (1, x) * R (1, x) (1, m2) = R (1, m1) (1, m2) := by
        rw [Finset.sum_eq_single m1]
        · simp [pauliX]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
        · intro h0; exact (h0 (Finset.mem_univ m1)).elim
      rw [h0, h1, zero_add]
    rw [hL, hR] at h; exact h
  ext ⟨a, m1⟩ ⟨b, m2⟩
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [Matrix.kroneckerMap_apply]
  · have h := hZ_ent 0 1 m1 m2; simp only [one_ne_zero, ite_false, ite_true] at h
    have h0 : R (0, m1) (1, m2) = 0 := by linear_combination -h / 2
    simp [Matrix.kroneckerMap_apply, h0]
  · have h := hZ_ent 1 0 m1 m2; simp only [one_ne_zero, ite_false, ite_true] at h
    have h0 : R (1, m1) (0, m2) = 0 := by linear_combination h / 2
    simp [Matrix.kroneckerMap_apply, h0]
  · simp [Matrix.kroneckerMap_apply, hX_ent m1 m2]

/-- **Control-D Predicate (Equatorial `lamA = -1`, Uniform Across Every Non-Isolated Component):**
A local `A`-gate `g` (with `F := (r3BlockFamily_of_ctx_localA ... g hg).1`) is `IsR3ControlD` if
there exists an oriented ONB `(v₁, v₂, v₃)` with `F.cK v₁ = F.cK v₂ = 0`, `F.cK v₃ ≠ 0`,
`F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0`, and on EVERY non-isolated component `c` of `H`, the exact Control-D
2-point spectrum equations of `r3_commuting_B_comp_dichotomy` Subcase II hold! -/
def IsR3ControlDFamily {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1)) : Prop :=
  ∃ (v₁ v₂ v₃ : Fin 3 → ℝ), IsOrientedONB v₁ v₂ v₃ ∧
    F.cK v₁ = 0 ∧ F.cK v₂ = 0 ∧ F.cK v₃ ≠ 0 ∧ (F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0) ∧
    ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      let J := {k : M // compOf H F.hH_herm k = c}
      ∃ (z₁ z₂ z₃ : ℂ) (κ₃ lam₀ lam₁ : ℝ) (α : M → ℝ),
        let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H F.hH_herm c
        (∀ i, compOf H F.hH_herm i = c →
          F.DK v₁ i = 0 ∧ F.DK v₂ i = 0 ∧
          F.DB v₁ i = z₁ + F.b v₁ * (α i : ℂ) ∧
          F.DB v₂ i = z₂ + F.b v₂ * (α i : ℂ) ∧
          F.DK v₃ i = κ₃ + F.cK v₃ * α i ∧
          F.DB v₃ i = z₃ + F.b v₃ * (α i : ℂ)) ∧
        lam₀ ≠ lam₁ ∧
        (M₀ - (lam₀ : ℂ) • (1 : CMatrix J J)) * (M₀ - (lam₁ : ℂ) • (1 : CMatrix J J)) = 0 ∧
        κ₃ + F.cK v₃ * lam₀ = 0 ∧
        (κ₃ + F.cK v₃ * lam₁) ^ 2 = 4 ∧
        z₁ + F.b v₁ * (lam₁ : ℂ) = 0 ∧
        z₂ + F.b v₂ * (lam₁ : ℂ) = 0 ∧
        z₃ + F.b v₃ * (lam₁ : ℂ) = 0

private lemma exists_neighbor_of_comp_edge {M : Type*} {H : CMatrix M M} (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) {c : GraphComp H hH} {i₀ j₀ : M}
    (hi₀ : compOf H hH i₀ = c) (hj₀ : compOf H hH j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0)
    (i : M) (hi : compOf H hH i = c) : ∃ j : M, i ≠ j ∧ H i j ≠ 0 := by
  have hij₀_ne : i₀ ≠ j₀ := fun h => by subst h; exact hHij₀ (hDiag i₀)
  by_cases h1 : i = i₀
  · subst h1; exact ⟨j₀, hij₀_ne, hHij₀⟩
  · have hReach : graphReach H i₀ i := (compOf_eq_iff H hH i₀ i).mp (hi₀.trans hi.symm)
    cases hReach with
    | refl => exact (h1 rfl).elim
    | @tail x _ _ hStep =>
      have hSym : H i x ≠ 0 := by
        have hS := congrFun (congrFun hH.eq i) x
        simp only [Matrix.conjTranspose_apply] at hS
        intro h0; rw [h0] at hS; exact hStep.2 (star_eq_zero.mp hS)
      exact ⟨x, Ne.symm hStep.1, hSym⟩

/-- Helper: whenever `F : R3BlockFamily M H (-1)` has an oriented ONB `(v₁, v₂, v₃)` with
`F.cK v₁ = F.cK v₂ = 0`, `F.cK v₃ ≠ 0`, and `F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0`, then `IsR3ControlDFamily F`
holds unconditionally across ALL non-isolated components! -/
theorem isR3ControlDFamily_of_cK3_ne_and_bP_ne
    {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0) (hc3 : F.cK v₃ ≠ 0)
    (hbP : F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0) :
    IsR3ControlDFamily F := by
  by_cases hR2 : (F.b v₁ * star (F.b v₂)).im ≠ 0
  · obtain ⟨hAff_all, hB1n, hB2n, hB12c⟩ :=
      r3_rank2_B1_B2_affine_and_commuting_normal F v₁ v₂ v₃ hONB hc1 hc2 hR2
    refine ⟨v₁, v₂, v₃, hONB, hc1, hc2, hc3, hbP, ?_⟩
    intro c i₀ j₀ hi₀ hj₀ hHij₀
    obtain ⟨z₁, z₂, α, hAff⟩ := hAff_all c i₀ j₀ hi₀ hj₀ hHij₀
    have hDK0 : ∀ i, compOf H F.hH_herm i = c → F.DK v₁ i = 0 ∧ F.DK v₂ i = 0 := fun i hi => by
      obtain ⟨j, hij, hHij⟩ := exists_neighbor_of_comp_edge F.hH_herm F.hH_diag hi₀ hj₀ hHij₀ i hi
      exact r3_rank2_kill_Splus F v₁ v₂ v₃ hONB hc1 hc2 hR2 i j hij hHij
    obtain ⟨κ₃, z₃, lam₀, lam₁, h3, hNe, hQuad, hDich⟩ :=
      r3_commuting_B_comp_dichotomy F v₁ v₂ v₃ hONB hc1 hc2 hB1n hB2n hB12c hbP
        c i₀ j₀ hi₀ hj₀ hHij₀ (fun i hi => (hDK0 i hi).1) (fun i hi => (hDK0 i hi).2) z₁ z₂ α hAff
    rcases hDich with ⟨hc3_0, _⟩ | ⟨_, hZero, hFour, hz1, hz2, hz3⟩
    · exact (hc3 hc3_0).elim
    · exact ⟨z₁, z₂, z₃, κ₃, lam₀, lam₁, α,
        fun i hi => ⟨(hDK0 i hi).1, (hDK0 i hi).2, (hAff i hi).1, (hAff i hi).2, (h3 i hi).1, (h3 i hi).2⟩,
        hNe, hQuad, hZero, hFour, hz1, hz2, hz3⟩
  · push_neg at hR2
    -- Rank 1: rotate `(v₁, v₂)` to `(w₁, w₂)` with `b w₁ = 0, b w₂ ≠ 0`, phase-rotate `B` by `u`!
    have hNormSqPos : 0 < Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂) := by
      rcases hbP with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (F.b v₂)]
      · linarith [Complex.normSq_nonneg (F.b v₁), Complex.normSq_pos.mpr h2]
    let R : ℝ := Real.sqrt (Complex.normSq (F.b v₁) + Complex.normSq (F.b v₂))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hNormSqPos
    have hPhase : ∃ u : ℂ, u * star u = 1 ∧ (u * F.b v₁).im = 0 ∧ (u * F.b v₂).im = 0 := by
      by_cases h1 : F.b v₁ = 0
      · have h2 : F.b v₂ ≠ 0 := hbP.resolve_left (not_not.mpr h1)
        let n2 : ℝ := Real.sqrt (Complex.normSq (F.b v₂))
        have hn2_pos : 0 < n2 := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr h2)
        let u : ℂ := star (F.b v₂) / (n2 : ℂ)
        have hu : u * star u = 1 := by
          dsimp only [u]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          have hM : (starRingEnd ℂ) (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
            rw [mul_comm]; exact Complex.mul_conj _
          have hn2_sq : (n2 : ℂ) * (n2 : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₂))
          rw [div_mul_div_comm, hM, hn2_sq, div_self (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr h2).ne')]
        refine ⟨u, hu, by simp [h1], ?_⟩
        have hVal : u * F.b v₂ = (n2 : ℂ) := by
          dsimp only [u]
          have hM : star (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
            rw [mul_comm, Complex.star_def]; exact Complex.mul_conj _
          have hsq : (n2 : ℂ) * (n2 : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₂))
          rw [div_mul_eq_mul_div, hM, ← hsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn2_pos.ne')]
        rw [hVal, Complex.ofReal_im]
      · let n1 : ℝ := Real.sqrt (Complex.normSq (F.b v₁))
        have hn1_pos : 0 < n1 := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr h1)
        let u : ℂ := star (F.b v₁) / (n1 : ℂ)
        have hu : u * star u = 1 := by
          dsimp only [u]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
          have hM : (starRingEnd ℂ) (F.b v₁) * F.b v₁ = (Complex.normSq (F.b v₁) : ℂ) := by
            rw [mul_comm]; exact Complex.mul_conj _
          have hn1_sq : (n1 : ℂ) * (n1 : ℂ) = (Complex.normSq (F.b v₁) : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₁))
          rw [div_mul_div_comm, hM, hn1_sq, div_self (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr h1).ne')]
        have hVal1 : u * F.b v₁ = (n1 : ℂ) := by
          dsimp only [u]
          have hM : star (F.b v₁) * F.b v₁ = (Complex.normSq (F.b v₁) : ℂ) := by
            rw [mul_comm, Complex.star_def]; exact Complex.mul_conj _
          have hsq : (n1 : ℂ) * (n1 : ℂ) = (Complex.normSq (F.b v₁) : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₁))
          rw [div_mul_eq_mul_div, hM, ← hsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn1_pos.ne')]
        have hIm2 : (u * F.b v₂).im = 0 := by
          have hC : (star (F.b v₁) * F.b v₂).im = -(F.b v₁ * star (F.b v₂)).im := by
            have hS : star (F.b v₁ * star (F.b v₂)) = star (F.b v₁) * F.b v₂ := by rw [star_mul', star_star]
            rw [← hS, Complex.star_def, Complex.conj_im]
          dsimp only [u]
          rw [div_mul_eq_mul_div, Complex.div_ofReal_im, hC, hR2, neg_zero, zero_div]
        exact ⟨u, hu, by rw [hVal1, Complex.ofReal_im], hIm2⟩
    obtain ⟨u, hu, hIm1, hIm2⟩ := hPhase
    have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact zero_ne_one hu
    let G := phaseRotateB F u hu
    let x1 : ℝ := (G.b v₁).re
    let x2 : ℝ := (G.b v₂).re
    have hGb1 : G.b v₁ = (x1 : ℂ) := Complex.ext rfl (by simpa [G, phaseRotateB] using hIm1)
    have hGb2 : G.b v₂ = (x2 : ℂ) := Complex.ext rfl (by simpa [G, phaseRotateB] using hIm2)
    have huN : Complex.normSq u = 1 := by
      have h := congrArg Complex.re hu
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h; exact h
    have hXsq : x1 ^ 2 + x2 ^ 2 = R ^ 2 := by
      have h1 : Complex.normSq (G.b v₁) = Complex.normSq (F.b v₁) := by
        change Complex.normSq (u * F.b v₁) = _; rw [Complex.normSq_mul, huN, one_mul]
      have h2 : Complex.normSq (G.b v₂) = Complex.normSq (F.b v₂) := by
        change Complex.normSq (u * F.b v₂) = _; rw [Complex.normSq_mul, huN, one_mul]
      rw [hGb1, Complex.normSq_ofReal] at h1; rw [hGb2, Complex.normSq_ofReal] at h2
      linarith [Real.sq_sqrt hNormSqPos.le]
    let cθ : ℝ := x2 / R
    let sθ : ℝ := -x1 / R
    have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
      dsimp only [cθ, sθ]; field_simp [hR_pos.ne']; linarith
    let w₁ : Fin 3 → ℝ := cθ • v₁ + sθ • v₂
    let w₂ : Fin 3 → ℝ := (-sθ) • v₁ + cθ • v₂
    have hwONB : IsOrientedONB w₁ w₂ v₃ := isOrientedONB_rotate_plane hONB cθ sθ hcs
    have hGw1_cK : G.cK w₁ = 0 := by simp [G, phaseRotateB, w₁, map_add, map_smul, hc1, hc2]
    have hGw2_cK : G.cK w₂ = 0 := by simp [G, phaseRotateB, w₂, map_add, map_smul, hc1, hc2]
    have hGw3_cK : G.cK v₃ ≠ 0 := hc3
    have hGw1_b : G.b w₁ = 0 := by
      simp only [w₁, map_add, map_smul, hGb1, hGb2, Complex.real_smul]
      dsimp only [cθ, sθ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']; ring
    have hGw2_b : G.b w₂ = (R : ℂ) := by
      simp only [w₂, map_add, map_smul, hGb1, hGb2, Complex.real_smul]
      have hXsqC : (x1 : ℂ) ^ 2 + (x2 : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hXsq
      dsimp only [cθ, sθ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']
      linear_combination hXsqC
    have hFw1_cK : F.cK w₁ = 0 := hGw1_cK
    have hFw2_cK : F.cK w₂ = 0 := hGw2_cK
    have hFw1_b : F.b w₁ = 0 := by
      have h : u * F.b w₁ = 0 := hGw1_b
      exact (mul_eq_zero.mp h).resolve_left hu_ne
    have hFw2_b : F.b w₂ ≠ 0 := by
      intro h0
      have h : u * F.b w₂ = (R : ℂ) := hGw2_b
      rw [h0, mul_zero] at h
      exact Complex.ofReal_ne_zero.mpr hR_pos.ne' h.symm
    obtain ⟨hGN1, hGN2, hGC12⟩ :=
      r3_rank1_B1_B2_commuting_normal G w₁ w₂ v₃ hwONB hGw1_cK hGw2_cK R hR_pos hGw1_b hGw2_b
    refine ⟨w₁, w₂, v₃, hwONB, hFw1_cK, hFw2_cK, hc3, Or.inr hFw2_b, ?_⟩
    intro c i₀ j₀ hi₀ hj₀ hHij₀
    obtain ⟨hDK1_c, z₁G, hz₁G⟩ :=
      r3_rank1_comp_DK1_zero_DB1_const G w₁ w₂ v₃ hwONB hGw1_cK hGw2_cK hGw1_b
        (by rw [hGw2_b]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne') c i₀ j₀ hi₀ hj₀ hHij₀
    rcases r3_rank1_subcaseB2_structure G w₁ w₂ v₃ hwONB hGw1_cK hGw2_cK R hR_pos hGw1_b hGw2_b
        c i₀ j₀ hi₀ hj₀ hHij₀ with ⟨hDK2_c, y₂, hy₂⟩ | ⟨hc3_0, _⟩
    · -- Subcase A: `hAff` for `G` with `α i := (G.DB w₂ i).re / R`, `z₂G := I * y₂`!
      let α : M → ℝ := fun i => (G.DB w₂ i).re / R
      let z₂G : ℂ := Complex.I * (y₂ : ℂ)
      have hAffG : ∀ i, compOf H G.hH_herm i = c →
          G.DB w₁ i = z₁G + G.b w₁ * (α i : ℂ) ∧ G.DB w₂ i = z₂G + G.b w₂ * (α i : ℂ) := by
        intro i hi
        refine ⟨by rw [hGw1_b, zero_mul, add_zero]; exact hz₁G i hi, ?_⟩
        rw [hGw2_b]; dsimp only [z₂G, α]
        have hRe : ((R : ℂ) * (((G.DB w₂ i).re / R : ℝ) : ℂ)) = ((G.DB w₂ i).re : ℂ) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']
        rw [hRe]; apply Complex.ext <;> simp [hy₂ i hi]
      obtain ⟨κ₃, z₃G, lam₀, lam₁, h3G, hNe, hQuad, hDich⟩ :=
        r3_commuting_B_comp_dichotomy G w₁ w₂ v₃ hwONB hGw1_cK hGw2_cK hGN1 hGN2 hGC12
          (Or.inr (by rw [hGw2_b]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne'))
          c i₀ j₀ hi₀ hj₀ hHij₀ hDK1_c hDK2_c z₁G z₂G α hAffG
      rcases hDich with ⟨hc3_0, _⟩ | ⟨_, hZero, hFour, hz1G0, hz2G0, hz3G0⟩
      · exact (hGw3_cK hc3_0).elim
      · -- Unwrap `u` (`F.DB v i = star u * G.DB v i`, `F.b v = star u * G.b v`)!
        have hu_inv : star u * u = 1 := by rw [mul_comm, hu]
        have hUnDB : ∀ v i, F.DB v i = star u * G.DB v i := fun v i => by
          change F.DB v i = star u * (u * F.DB v i); rw [← mul_assoc, hu_inv, one_mul]
        have hUnb : ∀ v, F.b v = star u * G.b v := fun v => by
          change F.b v = star u * (u * F.b v); rw [← mul_assoc, hu_inv, one_mul]
        refine ⟨star u * z₁G, star u * z₂G, star u * z₃G, κ₃, lam₀, lam₁, α, ?_, hNe, hQuad,
          hZero, hFour, ?_, ?_, ?_⟩
        · intro i hi
          refine ⟨hDK1_c i hi, hDK2_c i hi, ?_, ?_, (h3G i hi).1, ?_⟩
          · rw [hUnDB w₁ i, hUnb w₁, (hAffG i hi).1]; ring
          · rw [hUnDB w₂ i, hUnb w₂, (hAffG i hi).2]; ring
          · rw [hUnDB v₃ i, hUnb v₃, (h3G i hi).2]; ring
        · rw [hUnb w₁]; linear_combination star u * hz1G0
        · rw [hUnb w₂]; linear_combination star u * hz2G0
        · rw [hUnb v₃]; linear_combination star u * hz3G0
    · exact (hGw3_cK hc3_0).elim

private lemma blk_kron_left_r3 {M : Type*} [Fintype M] [DecidableEq M]
    (P : CMatrix M M) (Z : CMatrix (Qubit × M) (Qubit × M)) (a b : Qubit) (m1 m2 : M) :
    (((1 : CMatrix Qubit Qubit) ⊗ₖ P) * Z) (a, m1) (b, m2) =
    (P * Matrix.of (fun r c => Z (a, r) (b, c))) m1 m2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply]
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · have h1 : ∑ x : M, ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (0, m1) (1, x) * Z (1, x) (b, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h1, add_zero]; refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]
  · have h0 : ∑ x : M, ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (1, m1) (0, x) * Z (0, x) (b, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h0, zero_add]; refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]

private lemma blk_kron_right_r3 {M : Type*} [Fintype M] [DecidableEq M]
    (P : CMatrix M M) (Z : CMatrix (Qubit × M) (Qubit × M)) (a b : Qubit) (m1 m2 : M) :
    (Z * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) (a, m1) (b, m2) =
    (Matrix.of (fun r c => Z (a, r) (b, c)) * P) m1 m2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply]
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · have h1 : ∑ x : M, Z (a, m1) (1, x) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (1, x) (0, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h1, add_zero]; refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]
  · have h0 : ∑ x : M, Z (a, m1) (0, x) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) (0, x) (1, m2) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [Matrix.kroneckerMap_apply]
    rw [h0, zero_add]; refine Finset.sum_congr rfl fun x _ => by simp [Matrix.kroneckerMap_apply]

/-- Helper for Block 5B: once `Finv.B v * Pout = 0` for all `v`, `gᴴ (Z_A ⊗ Pout) g = 1_A ⊗ W`
with `W² = Pplus` forces `F.cK eZ ≠ 0` and produces an exact Hermitian involution on every
non-isolated component `c ⊆ Splus`! -/
private lemma r3_rank0_Splus_of_Bv_zero {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F Finv : R3BlockFamily M H (-1))
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hFA : ∀ v m1 m2, F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2))
    (hFE : ∀ v m1 m2, F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2))
    (hFinvB : ∀ v, Finv.B v = Matrix.of (fun r c => (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, r) (1, c)))
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : F.cK v₁ = 0) (hc2 : F.cK v₂ = 0) (hc3 : F.cK v₃ ≠ 0)
    (Pout : CMatrix M M) (hPout_h : Pout.IsHermitian) (hPout_sq : Pout * Pout = Pout)
    (hPout_conj : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ
      Matrix.diagonal (fun i => if i ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set M) then (1 : ℂ) else 0)) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ Pout)
    (hCommU : ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (Matrix.single a a (1 : ℂ) ⊗ₖ
        Matrix.diagonal (fun i => if i ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set M) then (1 : ℂ) else 0)) *
        (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) *
      (Matrix.single a a (1 : ℂ) ⊗ₖ
        Matrix.diagonal (fun i => if i ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set M) then (1 : ℂ) else 0)))
    (hBv0 : ∀ v : Fin 3 → ℝ, Finv.B v * Pout = 0)
    (c : GraphComp H F.hH_herm) (i₀ j₀ : M)
    (_hi₀ : compOf H F.hH_herm i₀ = c) (hj₀ : compOf H F.hH_herm j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0)
    (hcSp : ∀ i, compOf H F.hH_herm i = c → i ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set M)) :
    ∃ (Δ' : {i : M // compOf H F.hH_herm i = c} → ℝ) (δ : ℝ), 0 < δ ∧
      let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
      Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
  let Splus : Set M := {k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0}
  let Pplus : CMatrix M M := Matrix.diagonal (fun i => if i ∈ Splus then (1 : ℂ) else 0)
  change g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Pout at hPout_conj
  change ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) at hCommU
  change ∀ i, compOf H F.hH_herm i = c → i ∈ Splus at hcSp
  have hPplus_sq : Pplus * Pplus = Pplus := by
    ext i j; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : i ∈ Splus <;> simp [hs]
    · simp [h]
  let eX : Fin 3 → ℝ := ![1, 0, 0]
  let eZ : Fin 3 → ℝ := ![0, 0, 1]
  have heX_p : pauliVec eX = pauliX := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, eX, pauliX, pauliY, pauliZ]
  have heZ_p : pauliVec eZ = pauliZ := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, eZ, pauliX, pauliY, pauliZ]
  have hOne_sum : (1 : CMatrix Qubit Qubit) =
      Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  let Zout : CMatrix (Qubit × M) (Qubit × M) := gᴴ * (pauliZ ⊗ₖ Pout) * g
  have hCommZout : ∀ v : Fin 3 → ℝ,
      Zout * (pauliVec v ⊗ₖ (1 : CMatrix M M)) = (pauliVec v ⊗ₖ (1 : CMatrix M M)) * Zout := by
    intro v
    have hMid : (pauliZ ⊗ₖ Pout) * (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
        (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (pauliZ ⊗ₖ Pout) := by
      let Gv := g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ
      have hGv_h : Gv.IsHermitian := by
        rw [Matrix.IsHermitian]; dsimp only [Gv]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pauliVec_herm v).eq, Matrix.mul_assoc]
      have hCommPout_Gv : ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * Gv = Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) := by
        dsimp only [Gv]; rw [← hPout_conj]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
          ← Matrix.mul_assoc ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_assoc (pauliVec v ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      have hPZ : pauliZ ⊗ₖ Pout = (pauliZ ⊗ₖ (1 : CMatrix M M)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have hPZ' : pauliZ ⊗ₖ Pout = ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      have h01_zero : ∀ r c, (Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) (0, r) (1, c) = 0 := by
        intro r c; rw [blk_kron_right_r3 Pout Gv 0 1 r c, ← hFinvB v, hBv0 v]; rfl
      have h10_zero : ∀ r c, (Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) (1, r) (0, c) = 0 := by
        intro r c
        have hH' : (Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one, hPout_h.eq, hGv_h.eq, hCommPout_Gv]
        have hCT : (Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) (1, r) (0, c) =
            star ((Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) (0, c) (1, r)) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH'.eq (1, r)) (0, c)).symm
        rw [hCT, h01_zero c r, star_zero]
      let Mv := Gv * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)
      have hCommZ_Mv : (pauliZ ⊗ₖ (1 : CMatrix M M)) * Mv = Mv * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
        ext ⟨a, r⟩ ⟨b, c⟩
        have hL' : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Mv) (a, r) (b, c) =
            (if a = 0 then (1 : ℂ) else -1) * Mv (a, r) (b, c) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (a, r) (0, x) * Mv (0, x) (b, c) =
              if a = 0 then Mv (0, r) (b, c) else 0 := by
            rw [Finset.sum_eq_single r]
            · fin_cases a <;> simp [pauliZ]
            · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
            · intro h0; exact (h0 (Finset.mem_univ r)).elim
          have h1 : ∑ x : M, (pauliZ ⊗ₖ (1 : CMatrix M M)) (a, r) (1, x) * Mv (1, x) (b, c) =
              if a = 1 then -Mv (1, r) (b, c) else 0 := by
            rw [Finset.sum_eq_single r]
            · fin_cases a <;> simp [pauliZ]
            · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
            · intro h0; exact (h0 (Finset.mem_univ r)).elim
          rw [h0, h1]; fin_cases a <;> simp
        have hR' : (Mv * (pauliZ ⊗ₖ (1 : CMatrix M M))) (a, r) (b, c) =
            (if b = 0 then (1 : ℂ) else -1) * Mv (a, r) (b, c) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : ∑ x : M, Mv (a, r) (0, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (0, x) (b, c) =
              if b = 0 then Mv (a, r) (0, c) else 0 := by
            rw [Finset.sum_eq_single c]
            · fin_cases b <;> simp [pauliZ]
            · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
            · intro h0; exact (h0 (Finset.mem_univ c)).elim
          have h1 : ∑ x : M, Mv (a, r) (1, x) * (pauliZ ⊗ₖ (1 : CMatrix M M)) (1, x) (b, c) =
              if b = 1 then -Mv (a, r) (1, c) else 0 := by
            rw [Finset.sum_eq_single c]
            · fin_cases b <;> simp [pauliZ]
            · intro x _ hx; simp [Matrix.kroneckerMap_apply, hx]
            · intro h0; exact (h0 (Finset.mem_univ c)).elim
          rw [h0, h1]; fin_cases b <;> simp
        rw [hL', hR']
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · simp [Mv, h01_zero r c]
        · simp [Mv, h10_zero r c]
        · rfl
      calc (pauliZ ⊗ₖ Pout) * Gv
          = (pauliZ ⊗ₖ (1 : CMatrix M M)) * (((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * Gv) := by
              rw [hPZ, Matrix.mul_assoc]
        _ = (pauliZ ⊗ₖ (1 : CMatrix M M)) * Mv := by rw [hCommPout_Gv]
        _ = Mv * (pauliZ ⊗ₖ (1 : CMatrix M M)) := hCommZ_Mv
        _ = Gv * (pauliZ ⊗ₖ Pout) := by rw [hPZ']; simp only [Mv, Matrix.mul_assoc]
    have h1 := congrArg (fun X => gᴴ * X * g) hMid
    dsimp only [Zout]
    calc gᴴ * (pauliZ ⊗ₖ Pout) * g * (pauliVec v ⊗ₖ (1 : CMatrix M M))
        = gᴴ * ((pauliZ ⊗ₖ Pout) * (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (gᴴ * g))) := by
            simp only [Matrix.mul_assoc, hgl, Matrix.mul_one]
      _ = gᴴ * ((g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (pauliZ ⊗ₖ Pout)) * g := by
            simpa only [Matrix.mul_assoc] using h1
      _ = (gᴴ * g) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliZ ⊗ₖ Pout) * g) := by
            simp only [Matrix.mul_assoc]
      _ = (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliZ ⊗ₖ Pout) * g) := by rw [hgl, Matrix.one_mul]
  let W : CMatrix M M := fun m1 m2 => Zout (0, m1) (0, m2)
  have hZout_eq : Zout = (1 : CMatrix Qubit Qubit) ⊗ₖ W :=
    commute_pauli_tensor_one_eq_r3 Zout
      (by rw [← heX_p]; exact hCommZout eX) (by rw [← heZ_p]; exact hCommZout eZ)
  have hZout_sq : Zout * Zout = (1 : CMatrix Qubit Qubit) ⊗ₖ Pplus := by
    have hPZ2 : (pauliZ ⊗ₖ Pout) * (pauliZ ⊗ₖ Pout) = (1 : CMatrix Qubit Qubit) ⊗ₖ Pout := by
      rw [← Matrix.mul_kronecker_mul, pauliZ_mul_pauliZ, hPout_sq]
    calc Zout * Zout
        = gᴴ * ((pauliZ ⊗ₖ Pout) * (g * gᴴ) * (pauliZ ⊗ₖ Pout)) * g := by simp only [Zout, Matrix.mul_assoc]
      _ = gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * g := by rw [hgr, Matrix.mul_one, hPZ2]
      _ = gᴴ * (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * gᴴ) * g := by rw [← hPout_conj]
      _ = (gᴴ * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * (gᴴ * g) := by simp only [Matrix.mul_assoc]
      _ = (1 : CMatrix Qubit Qubit) ⊗ₖ Pplus := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
  have hW_sq : W * W = Pplus := by
    rw [hZout_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hZout_sq
    ext m1 m2; simpa using congrFun (congrFun hZout_sq (0, m1)) (0, m2)
  have hZout_A : Zout = (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := by
    have h1 : gᴴ * (pauliZ ⊗ₖ Pout) * g =
        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * g) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul,
        ← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have h2 : gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * g = (1 : CMatrix Qubit Qubit) ⊗ₖ Pplus := by
      rw [← hPout_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, Matrix.mul_one]
    rw [heZ_p, ← h2]; exact h1
  have hAW : F.A eZ * Pplus = W := by
    ext r s
    have h := congrFun (congrFun (hZout_eq.symm.trans hZout_A) (0, r)) (0, s)
    rw [blk_kron_right_r3 Pplus _ 0 0 r s] at h
    have hA_of : Matrix.of (fun m1 m2 => (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2)) = F.A eZ := by
      ext m1 m2; exact (hFA eZ m1 m2).symm
    rw [hA_of] at h; simpa [Matrix.kroneckerMap_apply] using h.symm
  have hEW : F.E eZ * Pplus = W := by
    ext r s
    have h := congrFun (congrFun (hZout_eq.symm.trans hZout_A) (1, r)) (1, s)
    rw [blk_kron_right_r3 Pplus _ 1 1 r s] at h
    have hE_of : Matrix.of (fun m1 m2 => (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2)) = F.E eZ := by
      ext m1 m2; exact (hFE eZ m1 m2).symm
    rw [hE_of] at h; simpa [Matrix.kroneckerMap_apply] using h.symm
  have hKW : (F.E eZ + F.A eZ) * Pplus = (2 : ℂ) • W := by
    rw [Matrix.add_mul, hEW, hAW]; ext r s; simp; ring
  by_cases hFeZ : F.cK eZ = 0
  · have heZ_v3 : vec3Dot v₃ eZ = 0 := by
      have hc := congrArg F.cK (vec3_onb_expand hONB eZ)
      simp only [map_add, map_smul, smul_eq_mul, hc1, hc2, mul_zero, zero_add, hFeZ] at hc
      rw [vec3Dot_comm]; exact (mul_eq_zero.mp hc.symm).resolve_right hc3
    have hW_diag : W = Matrix.diagonal (fun i => if i ∈ Splus then ((F.DK eZ i / 2 : ℝ) : ℂ) else 0) := by
      have hK := F.hK eZ
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        hFeZ, Complex.ofReal_zero, zero_smul, add_zero] at hK
      rw [hK] at hKW
      ext r s
      have h := congrFun (congrFun hKW r) s
      simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
      by_cases hrs : r = s
      · subst hrs; by_cases hr : r ∈ Splus
        · simp only [ite_true, hr, mul_one] at h ⊢; push_cast; linear_combination -h / 2
        · simp only [ite_true, hr, ite_false, mul_zero] at h ⊢; linear_combination -h / 2
      · simp only [hrs, ite_false] at h ⊢; linear_combination -h / 2
    let w : Fin 3 → ℝ := vec3Cross eZ v₃
    have hw_dot_v3 : vec3Dot w v₃ = 0 := by rw [vec3Dot_comm]; exact vec3Dot_cross_right eZ v₃
    have hw_dot_Z : vec3Dot eZ w = 0 := vec3Dot_cross_left eZ v₃
    have hw_cK : F.cK w = 0 := by
      rw [vec3_onb_expand hONB w, map_add, map_add, map_smul, map_smul, map_smul, hc1, hc2, hw_dot_v3]; simp
    have hCross_w : vec3Cross eZ w = -v₃ := by
      have hZ3 : v₃ 2 = 0 := by simpa [eZ, vec3Dot] using heZ_v3
      ext k; fin_cases k
      · simp [w, vec3Cross, eZ]
      · simp [w, vec3Cross, eZ]
      · simp [w, vec3Cross, eZ, hZ3]
    have hPcomm : ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) =
        (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := by
      have hK : (1 : CMatrix Qubit Qubit) ⊗ₖ Pplus =
          Matrix.single 0 0 1 ⊗ₖ Pplus + Matrix.single 1 1 1 ⊗ₖ Pplus := by
        rw [hOne_sum]; ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hK, Matrix.add_mul, Matrix.mul_add, hCommU 0 w, hCommU 1 w]
    have hAntiW : W * (F.A w * Pplus) + (F.A w * Pplus) * W = 0 ∧
        W * (F.E w * Pplus) + (F.E w * Pplus) * W = 0 := by
      have hPA : pauliVec eZ * pauliVec w + pauliVec w * pauliVec eZ = 0 := by
        rw [pauliVec_mul, pauliVec_mul, hw_dot_Z, vec3Dot_comm w eZ, hw_dot_Z]
        have hCr : vec3Cross w eZ = -(vec3Cross eZ w) := by ext k; fin_cases k <;> simp [vec3Cross] <;> ring
        have hNeg : pauliVec (-(vec3Cross eZ w)) = -pauliVec (vec3Cross eZ w) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring
        rw [hCr, hNeg, smul_neg]; simp
      have hUG : Zout * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) +
          (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * Zout = 0 := by
        have hG0 : (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) +
            (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) = 0 := by
          have h1 : ∀ P Q : CMatrix Qubit Qubit,
              (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (Q ⊗ₖ (1 : CMatrix M M)) * g) =
              gᴴ * ((P * Q) ⊗ₖ (1 : CMatrix M M)) * g := fun P Q => by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul,
              ← Matrix.mul_assoc (P ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
          rw [h1 (pauliVec eZ) (pauliVec w), h1 (pauliVec w) (pauliVec eZ), ← Matrix.add_mul, ← Matrix.mul_add]
          have hK : (pauliVec eZ * pauliVec w) ⊗ₖ (1 : CMatrix M M) +
              (pauliVec w * pauliVec eZ) ⊗ₖ (1 : CMatrix M M) = 0 := by
            have hA : (pauliVec eZ * pauliVec w + pauliVec w * pauliVec eZ) ⊗ₖ (1 : CMatrix M M) = 0 := by
              rw [hPA, Matrix.zero_kronecker]
            ext ⟨a1, m1⟩ ⟨a2, m2⟩
            simpa [Matrix.kroneckerMap_apply, add_mul] using congrFun (congrFun hA (a1, m1)) (a2, m2)
          rw [hK, Matrix.mul_zero, Matrix.zero_mul]
        rw [hZout_A]
        have hT1 : (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) *
              (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) =
            ((gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g)) *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := by
          rw [Matrix.mul_assoc (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g), hPcomm, ← Matrix.mul_assoc]
        have hT2 : (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) *
              ((gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) =
            ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g)) *
              ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := (Matrix.mul_assoc _ _ _).symm
        rw [hT1, hT2, ← Matrix.add_mul, hG0, Matrix.zero_mul]
      have hZP : ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * Zout = Zout := by
        rw [hZout_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hPW : Pplus * W = W := by
          rw [hW_diag]; ext u v; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : u = v
          · subst h; by_cases hs : u ∈ Splus <;> simp [hs]
          · simp [h]
        rw [hPW]
      have hZP' : Zout * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) = Zout := by
        rw [hZout_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        have hWP : W * Pplus = W := by
          rw [hW_diag]; ext u v; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
          by_cases h : u = v
          · subst h; by_cases hs : u ∈ Splus <;> simp [hs]
          · simp [h]
        rw [hWP]
      have hMul : Zout * ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) +
          ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) * Zout = 0 := by
        calc _ = (Zout * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) +
                  (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * Zout) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := by
                rw [Matrix.add_mul, Matrix.mul_assoc Zout, Matrix.mul_assoc _ ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus),
                  hZP, Matrix.mul_assoc _ Zout, hZP']
          _ = 0 := by rw [hUG, Matrix.zero_mul]
      have hA_of : Matrix.of (fun m1 m2 => ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (0, m1) (0, m2)) = F.A w * Pplus := by
        ext r s; simp only [Matrix.of_apply]; rw [blk_kron_right_r3 Pplus _ 0 0 r s]
        have hM : Matrix.of (fun r c => (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) (0, r) (0, c)) = F.A w := by
          ext m1 m2; exact (hFA w m1 m2).symm
        rw [hM]
      have hE_of : Matrix.of (fun m1 m2 => ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (1, m1) (1, m2)) = F.E w * Pplus := by
        ext r s; simp only [Matrix.of_apply]; rw [blk_kron_right_r3 Pplus _ 1 1 r s]
        have hM : Matrix.of (fun r c => (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) (1, r) (1, c)) = F.E w := by
          ext m1 m2; exact (hFE w m1 m2).symm
        rw [hM]
      constructor
      · ext r s
        have h := congrFun (congrFun hMul (0, r)) (0, s)
        rw [Matrix.add_apply, hZout_eq, blk_kron_left_r3 W _ 0 0 r s, blk_kron_right_r3 W _ 0 0 r s, hA_of] at h
        exact h
      · ext r s
        have h := congrFun (congrFun hMul (1, r)) (1, s)
        rw [Matrix.add_apply, hZout_eq, blk_kron_left_r3 W _ 1 1 r s, blk_kron_right_r3 W _ 1 1 r s, hE_of] at h
        exact h
    have hEw_neg_Aw : F.E w * Pplus = -(F.A w * Pplus) := by
      have hKw_diag : (F.E w + F.A w) * Pplus = Matrix.diagonal (fun i => if i ∈ Splus then (F.DK w i : ℂ) else 0) := by
        have hK := F.hK w
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
          hw_cK, Complex.ofReal_zero, zero_smul, add_zero] at hK
        rw [hK]; ext r s; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases h : r = s
        · subst h; by_cases hs : r ∈ Splus <;> simp [hs]
        · simp [h]
      have hDKw0 : ∀ i ∈ Splus, F.DK w i = 0 := by
        intro i hi
        have hWi_sq : W i i * W i i = 1 := by
          have h := congrFun (congrFun hW_sq i) i
          rw [hW_diag, Matrix.diagonal_mul_diagonal] at h
          rw [hW_diag]; simpa [Pplus, hi] using h
        have hWi_ne : W i i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hWi_sq; exact zero_ne_one hWi_sq
        have hAa := congrFun (congrFun hAntiW.1 i) i
        have hEa := congrFun (congrFun hAntiW.2 i) i
        rw [hW_diag] at hAa hEa
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply,
          Pplus, hi, ite_true, mul_one] at hAa hEa
        have hAii : F.A w i i = 0 := by
          have h2 : (2 : ℂ) * W i i * F.A w i i = 0 := by
            rw [hW_diag]; simp only [Matrix.diagonal_apply, ite_true, hi]; linear_combination hAa
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hWi_ne)
        have hEii : F.E w i i = 0 := by
          have h2 : (2 : ℂ) * W i i * F.E w i i = 0 := by
            rw [hW_diag]; simp only [Matrix.diagonal_apply, ite_true, hi]; linear_combination hEa
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hWi_ne)
        have hSum := congrFun (congrFun hKw_diag i) i
        simp only [Matrix.add_apply, Pplus, Matrix.mul_diagonal,
          Matrix.diagonal_apply, ite_true, hi, mul_one, hAii, hEii, add_zero] at hSum
        exact Complex.ofReal_eq_zero.mp hSum.symm
      have hZero : (F.E w + F.A w) * Pplus = 0 := by
        rw [hKw_diag]; ext r s; simp only [Matrix.diagonal_apply, Matrix.zero_apply]
        by_cases h : r = s
        · subst h; by_cases hs : r ∈ Splus <;> simp [hs, hDKw0]
        · simp [h]
      rw [Matrix.add_mul] at hZero
      exact eq_neg_of_add_eq_zero_left hZero
    have hProdV3_P : Zout * ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) =
        (-Complex.I) • ((gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) := by
      have hPw : pauliVec eZ * pauliVec w = (-Complex.I) • pauliVec v₃ := by
        rw [pauliVec_mul, hw_dot_Z, Complex.ofReal_zero, zero_smul, zero_add, hCross_w]
        have hNeg : pauliVec (-v₃) = -pauliVec v₃ := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring
        rw [hNeg, smul_neg, neg_smul]
      have hMul : (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) =
          (-Complex.I) • (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul,
          ← Matrix.mul_assoc (pauliVec eZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPw]
        have hKs : ((-Complex.I) • pauliVec v₃) ⊗ₖ (1 : CMatrix M M) =
            (-Complex.I) • (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) := by
          ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hKs, Matrix.smul_mul, Matrix.mul_smul]
      calc Zout * ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus))
          = (gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * (((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) *
              (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) := by
              rw [hZout_A]; simp only [Matrix.mul_assoc]
        _ = ((gᴴ * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g)) *
              (((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) := by
              rw [hPcomm]; simp only [Matrix.mul_assoc]
        _ = (-Complex.I) • ((gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) := by
              rw [hMul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPplus_sq, Matrix.smul_mul]
    have hA_v3 : W * (F.A w * Pplus) = (-Complex.I) • (F.A v₃ * Pplus) := by
      ext r s
      have h := congrFun (congrFun hProdV3_P (0, r)) (0, s)
      rw [hZout_eq, blk_kron_left_r3 W _ 0 0 r s] at h
      have hAw_of : Matrix.of (fun m1 m2 => ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (0, m1) (0, m2)) = F.A w * Pplus := by
        ext a b; simp only [Matrix.of_apply]; rw [blk_kron_right_r3 Pplus _ 0 0 a b]
        have hM : Matrix.of (fun x y => (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) (0, x) (0, y)) = F.A w := by
          ext x y; exact (hFA w x y).symm
        rw [hM]
      have hAv3_of : ((gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (0, r) (0, s) = (F.A v₃ * Pplus) r s := by
        rw [blk_kron_right_r3 Pplus _ 0 0 r s]
        have hM : Matrix.of (fun x y => (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (0, x) (0, y)) = F.A v₃ := by
          ext x y; exact (hFA v₃ x y).symm
        rw [hM]
      rw [hAw_of, Matrix.smul_apply, hAv3_of] at h; exact h
    have hE_v3 : W * (F.E w * Pplus) = (-Complex.I) • (F.E v₃ * Pplus) := by
      ext r s
      have h := congrFun (congrFun hProdV3_P (1, r)) (1, s)
      rw [hZout_eq, blk_kron_left_r3 W _ 1 1 r s] at h
      have hEw_of : Matrix.of (fun m1 m2 => ((gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (1, m1) (1, m2)) = F.E w * Pplus := by
        ext a b; simp only [Matrix.of_apply]; rw [blk_kron_right_r3 Pplus _ 1 1 a b]
        have hM : Matrix.of (fun x y => (gᴴ * (pauliVec w ⊗ₖ (1 : CMatrix M M)) * g) (1, x) (1, y)) = F.E w := by
          ext x y; exact (hFE w x y).symm
        rw [hM]
      have hEv3_of : ((gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) *
          ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus)) (1, r) (1, s) = (F.E v₃ * Pplus) r s := by
        rw [blk_kron_right_r3 Pplus _ 1 1 r s]
        have hM : Matrix.of (fun x y => (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (1, x) (1, y)) = F.E v₃ := by
          ext x y; exact (hFE v₃ x y).symm
        rw [hM]
      rw [hEw_of, Matrix.smul_apply, hEv3_of] at h; exact h
    have hKv3_zero : (F.E v₃ + F.A v₃) * Pplus = 0 := by
      have hSum : (-Complex.I) • ((F.E v₃ + F.A v₃) * Pplus) = 0 := by
        rw [Matrix.add_mul, smul_add, ← hE_v3, ← hA_v3, hEw_neg_Aw, Matrix.mul_neg, neg_add_cancel]
      ext r s
      have h := congrFun (congrFun hSum r) s
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    have hK3 := congrFun (congrFun (F.hK v₃) i₀) j₀
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK3
    have hij_ne : i₀ ≠ j₀ := fun h => by subst h; exact hHij₀ (F.hH_diag i₀)
    have hEnt := congrFun (congrFun hKv3_zero i₀) j₀
    simp only [Pplus, Matrix.mul_diagonal, Matrix.zero_apply, hcSp j₀ hj₀, ite_true, mul_one] at hEnt
    rw [hK3, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij_ne, zero_add,
      Matrix.smul_apply, smul_eq_mul] at hEnt
    rcases mul_eq_zero.mp hEnt with h | h
    · exact (hc3 (Complex.ofReal_eq_zero.mp h)).elim
    · exact (hHij₀ h).elim
  · let Δ' : {i : M // compOf H F.hH_herm i = c} → ℝ := fun x => F.DK eZ x.1 / F.cK eZ
    let δ : ℝ := 2 / |F.cK eZ|
    have hδ_pos : 0 < δ := div_pos (by norm_num) (abs_pos.mpr hFeZ)
    refine ⟨Δ', δ, hδ_pos, ?_, ?_⟩
    · let M₁ := restrictH H F.hH_herm c + Matrix.diagonal (fun i : {i : M // compOf H F.hH_herm i = c} => (Δ' i : ℂ))
      change (((δ : ℂ)⁻¹) • M₁).IsHermitian
      have hM₁_h : M₁.IsHermitian := by
        ext a b; simp only [M₁, restrictH, restrictToComp, Matrix.conjTranspose_apply, Matrix.add_apply,
          Matrix.diagonal_apply, star_add]
        have h1 := congrFun (congrFun F.hH_herm.eq a.1) b.1
        simp only [Matrix.conjTranspose_apply] at h1
        rw [h1]; congr 1
        by_cases hab : b = a
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM₁_h.eq, Complex.star_def,
        map_inv₀, Complex.conj_ofReal]
    · let J := {i : M // compOf H F.hH_herm i = c}
      let sgn : ℝ := if 0 < F.cK eZ then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hFeZ_abs : F.cK eZ = sgn * |F.cK eZ| := by
        dsimp only [sgn]
        by_cases hp : 0 < F.cK eZ
        · rw [if_pos hp, one_mul, abs_of_pos hp]
        · rw [if_neg hp, neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hFeZ), neg_neg]
      have hW_entry : ∀ a b : J, W a.1 b.1 =
          (sgn : ℂ) * (((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i : J => (Δ' i : ℂ)))) a b := by
        intro a b
        have hK := congrFun (congrFun (F.hK eZ) a.1) b.1
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
        have hKW_ab := congrFun (congrFun hKW a.1) b.1
        simp only [Pplus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hcSp b.1 b.2,
          ite_true, mul_one] at hKW_ab
        rw [hK] at hKW_ab
        have hCoef : (F.cK eZ : ℂ) / 2 = (sgn : ℂ) * (δ : ℂ)⁻¹ := by
          have hR : F.cK eZ / 2 = sgn * δ⁻¹ := by
            dsimp only [δ]; rw [inv_div]
            calc F.cK eZ / 2 = (sgn * |F.cK eZ|) / 2 := by rw [← hFeZ_abs]
              _ = sgn * (|F.cK eZ| / 2) := by ring
          exact_mod_cast hR
        have hWab : W a.1 b.1 = ((F.DK eZ a.1 : ℂ) * (if a.1 = b.1 then 1 else 0) +
            (F.cK eZ : ℂ) * H a.1 b.1) / 2 := by
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hKW_ab
          by_cases hab : a.1 = b.1
          · rw [if_pos hab] at hKW_ab ⊢; linear_combination -hKW_ab / 2
          · rw [if_neg hab] at hKW_ab ⊢; linear_combination -hKW_ab / 2
        rw [hWab]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, restrictH, restrictToComp, smul_eq_mul]
        by_cases hab : a = b
        · subst hab
          simp only [ite_true, mul_one, F.hH_diag a.1, mul_zero, zero_add]
          dsimp only [Δ']
          have hD : F.DK eZ a.1 / 2 = sgn * δ⁻¹ * (F.DK eZ a.1 / F.cK eZ) := by
            dsimp only [δ]; rw [inv_div]
            have hAbs_ne : |F.cK eZ| ≠ 0 := abs_ne_zero.mpr hFeZ
            have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
            have hInv : sgn * (|F.cK eZ| / 2) * (F.DK eZ a.1 / (sgn * |F.cK eZ|)) = F.DK eZ a.1 / 2 := by
              field_simp [hAbs_ne, hsgn_ne]
            calc F.DK eZ a.1 / 2
                = sgn * (|F.cK eZ| / 2) * (F.DK eZ a.1 / (sgn * |F.cK eZ|)) := hInv.symm
              _ = sgn * (|F.cK eZ| / 2) * (F.DK eZ a.1 / F.cK eZ) := by rw [← hFeZ_abs]
          have hDC : ((F.DK eZ a.1 / 2 : ℝ) : ℂ) =
              ((sgn * δ⁻¹ * (F.DK eZ a.1 / F.cK eZ) : ℝ) : ℂ) := by rw [hD]
          push_cast at hDC ⊢
          linear_combination hDC
        · have habM : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          simp only [hab, habM, ite_false, mul_zero, zero_add, add_zero]
          rw [mul_div_right_comm, hCoef]; ring
      have hW_cross : ∀ (a : J) (k : M), compOf H F.hH_herm k ≠ c → W a.1 k = 0 ∧ W k a.1 = 0 := by
        intro a k hk
        have hne1 : a.1 ≠ k := fun h => hk (h ▸ a.2)
        have hH1 : H a.1 k = 0 := H_eq_zero_across_comp H F.hH_herm (fun h => hk (h.symm.trans a.2))
        have hH2 : H k a.1 = 0 := H_eq_zero_across_comp H F.hH_herm (fun h => hk (h.trans a.2))
        have hW_ak : W a.1 k = 0 := by
          by_cases hkSp : k ∈ Splus
          · have hKW_ak := congrFun (congrFun hKW a.1) k
            have hK := congrFun (congrFun (F.hK eZ) a.1) k
            simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
            simp only [Pplus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hkSp, ite_true, mul_one,
              hK, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne1, zero_add, hH1, mul_zero] at hKW_ak
            linear_combination -hKW_ak / 2
          · have hKW_ak := congrFun (congrFun hKW a.1) k
            simp only [Pplus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hkSp, ite_false, mul_zero] at hKW_ak
            linear_combination -hKW_ak / 2
        have hW_ka : W k a.1 = 0 := by
          have hKW_ka := congrFun (congrFun hKW k) a.1
          have hK := congrFun (congrFun (F.hK eZ) k) a.1
          simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
          simp only [Pplus, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hcSp a.1 a.2, ite_true, mul_one,
            hK, Matrix.add_apply, Matrix.diagonal_apply_ne _ (Ne.symm hne1), zero_add, hH2, mul_zero] at hKW_ka
          linear_combination -hKW_ka / 2
        exact ⟨hW_ak, hW_ka⟩
      let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i : J => (Δ' i : ℂ)))
      change Gtilde * Gtilde = 1
      ext a b
      have hSq := congrFun (congrFun hW_sq a.1) b.1
      rw [Matrix.mul_apply] at hSq
      have hFilt : ∑ k : M, W a.1 k * W k b.1 =
          ∑ k ∈ Finset.univ.filter (fun z => compOf H F.hH_herm z = c), W a.1 k * W k b.1 := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk; have hkc : compOf H F.hH_herm k ≠ c := by simpa using hk
        rw [(hW_cross a k hkc).1, zero_mul]
      rw [hFilt, Finset.sum_subtype (p := fun z => compOf H F.hH_herm z = c)
        (Finset.univ.filter (fun z => compOf H F.hH_herm z = c)) (fun _ => by simp)] at hSq
      have hSumG : ∑ k : J, W a.1 k.1 * W k.1 b.1 = (Gtilde * Gtilde) a b := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hW_entry a k, hW_entry k b]
        have hs2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by exact_mod_cast (by rw [← sq]; exact hsgn_sq)
        linear_combination (Gtilde a k * Gtilde k b) * hs2
      rw [hSumG] at hSq
      simp only [Pplus, Matrix.diagonal_apply, Matrix.one_apply] at hSq ⊢
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos (hcSp a.1 a.2)] at hSq; rw [if_pos rfl]; exact hSq
      · have habM : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        rw [if_neg habM] at hSq; rw [if_neg hab]; exact hSq

/-- Helper for `r3_rank0_Splus_dichotomy_by_adj` Step 5 (Cases 7a, 7b, 7c):
from `Pout, Q` satisfying the equatorial `Z`-commutation/anticommutation relations with `Finv`,
either `Finv` is `IsR3ControlDFamily` or `Finv.B u * Pout = 0`! -/
private lemma r3_rank0_Pout_Q_split {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (Finv : R3BlockFamily M H (-1))
    (Pout Q : CMatrix M M) (u u_perp eZ : Fin 3 → ℝ)
    (hONB_u : IsOrientedONB u u_perp eZ)
    (hu_cK : Finv.cK u = 0) (hu_dot_Z : vec3Dot eZ u = 0)
    (hPout_h : Pout.IsHermitian) (hPout_sq : Pout * Pout = Pout)
    (hQ_h : Q.IsHermitian) (hQ_sq : Q * Q = Pout)
    (hPout_comm_B : ∀ v, Pout * Finv.B v = Finv.B v * Pout)
    (hBeZ_Pout : Finv.B eZ * Pout = 0)
    (hKeZ_Pout : (Finv.E eZ + Finv.A eZ) * Pout = (2 : ℂ) • Q)
    (hQ_Bu_rels : ∀ w, vec3Dot eZ w = 0 →
      Q * (Finv.B w * Pout) = Complex.I • (Finv.B (vec3Cross eZ w) * Pout) ∧
      (Finv.B w * Pout) * Q = (-Complex.I) • (Finv.B (vec3Cross eZ w) * Pout))
    (hCross_eu : vec3Cross eZ u = u_perp) :
    IsR3ControlDFamily Finv ∨ Finv.B u * Pout = 0 := by
  have hKill_of_norm_commQ :
      let X := Finv.B u * Pout
      X * Xᴴ = Xᴴ * X → X * (Q * X) = (Q * X) * X → Finv.B u * Pout = 0 := by
    intro X hX_norm hX_commQ
    have hQX_anti : Q * X = -(X * Q) := by
      have h1 := (hQ_Bu_rels u hu_dot_Z).1
      have h2 := (hQ_Bu_rels u hu_dot_Z).2
      dsimp only [X]; rw [h1, h2, neg_smul, neg_neg]
    have hQX2 : (2 : ℂ) • (Q * (X * X)) = 0 := by
      have h1 : Q * (X * X) = (Q * X) * X := (Matrix.mul_assoc Q X X).symm
      have h2 : (Q * X) * X = X * (Q * X) := hX_commQ.symm
      have h4 : X * (Q * X) = -(Q * (X * X)) := by
        rw [← Matrix.mul_assoc X Q X, ← neg_eq_iff_eq_neg.mpr hQX_anti, Matrix.neg_mul, Matrix.mul_assoc]
      have hEq : Q * (X * X) = -(Q * (X * X)) := h1.trans (h2.trans h4)
      ext r c; have h := congrFun (congrFun hEq r) c; simp only [Matrix.smul_apply, Matrix.neg_apply,
        Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
    have hX2 : X * X = 0 := by
      have hQ0 : Q * ((2 : ℂ) • (Q * (X * X))) = 0 := by rw [hQX2, Matrix.mul_zero]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc Q Q, hQ_sq] at hQ0
      have hPX : Pout * X = X := by
        dsimp only [X]; rw [← Matrix.mul_assoc, hPout_comm_B u, Matrix.mul_assoc, hPout_sq]
      rw [← Matrix.mul_assoc Pout X X, hPX] at hQ0
      ext r c; have h := congrFun (congrFun hQ0 r) c
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    ext r c
    have hMv : X.mulVec (Pi.single c (1 : ℂ)) = 0 :=
      normal_sq_mulVec_zero X hX_norm (Pi.single c (1 : ℂ))
        (by rw [Matrix.mulVec_mulVec, hX2, Matrix.zero_mulVec])
    have hr := congrFun hMv r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c] at hr
    · simpa [Pi.single_eq_same] using hr
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact (h0 (Finset.mem_univ c)).elim
  have hX_norm_of_Bu_norm : Finv.B u * (Finv.B u)ᴴ = (Finv.B u)ᴴ * Finv.B u →
      (Finv.B u * Pout) * (Finv.B u * Pout)ᴴ = (Finv.B u * Pout)ᴴ * (Finv.B u * Pout) := by
    intro hN
    have hP_BH : Pout * (Finv.B u)ᴴ = (Finv.B u)ᴴ * Pout := by
      have h := congrArg Matrix.conjTranspose (hPout_comm_B u)
      simpa [Matrix.conjTranspose_mul, hPout_h.eq] using h.symm
    rw [Matrix.conjTranspose_mul, hPout_h.eq]
    calc Finv.B u * Pout * (Pout * (Finv.B u)ᴴ)
        = Finv.B u * (Pout * Pout) * (Finv.B u)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Finv.B u * (Pout * (Finv.B u)ᴴ) := by rw [hPout_sq, Matrix.mul_assoc]
      _ = (Finv.B u * (Finv.B u)ᴴ) * Pout := by rw [hP_BH, Matrix.mul_assoc]
      _ = ((Finv.B u)ᴴ * Finv.B u) * Pout := by rw [hN]
      _ = (Finv.B u)ᴴ * (Pout * Finv.B u) := by rw [Matrix.mul_assoc, hPout_comm_B u]
      _ = (Finv.B u)ᴴ * ((Pout * Pout) * Finv.B u) := by rw [hPout_sq]
      _ = ((Finv.B u)ᴴ * Pout) * (Pout * Finv.B u) := by simp only [Matrix.mul_assoc]
      _ = (Pout * (Finv.B u)ᴴ) * (Finv.B u * Pout) := by rw [← hP_BH, hPout_comm_B u]
  by_cases hup_cK : Finv.cK u_perp = 0
  · obtain ⟨hNu, _, hC_u_up⟩ := r3_universal_ker_cK_B_comm_normal Finv u u_perp eZ hONB_u hu_cK hup_cK
    refine Or.inr (hKill_of_norm_commQ (hX_norm_of_Bu_norm hNu) ?_)
    have h1 := (hQ_Bu_rels u hu_dot_Z).1
    rw [hCross_eu] at h1
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (Complex.I • ·) (by
      calc (Finv.B u * Pout) * (Finv.B u_perp * Pout)
          = (Finv.B u * Finv.B u_perp) * (Pout * Pout) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.B u_perp), hPout_comm_B u_perp,
                Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.B u)]
        _ = (Finv.B u_perp * Finv.B u) * (Pout * Pout) := by rw [hC_u_up]
        _ = (Finv.B u_perp * Pout) * (Finv.B u * Pout) := by
              symm; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.B u), hPout_comm_B u,
                Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.B u_perp)])
  · by_cases heZ_cK : Finv.cK eZ = 0
    · have hONB_c : IsOrientedONB u eZ (-u_perp) := isOrientedONB_13m2 hONB_u
      have hmup_cK : Finv.cK (-u_perp) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr hup_cK
      by_cases hbP : Finv.b u ≠ 0 ∨ Finv.b eZ ≠ 0
      · exact Or.inl (isR3ControlDFamily_of_cK3_ne_and_bP_ne Finv u eZ (-u_perp) hONB_c hu_cK heZ_cK hmup_cK hbP)
      · push_neg at hbP
        have hBu_diag : Finv.B u = Matrix.diagonal (Finv.DB u) := by rw [Finv.hB u, hbP.1, zero_smul, add_zero]
        have hKZ_diag : Finv.E eZ + Finv.A eZ = Matrix.diagonal (fun i => (Finv.DK eZ i : ℂ)) := by
          have hK := Finv.hK eZ
          simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
            heZ_cK, Complex.ofReal_zero, zero_smul, add_zero] at hK
          exact hK
        have hComm_diag : (Finv.E eZ + Finv.A eZ) * Finv.B u = Finv.B u * (Finv.E eZ + Finv.A eZ) := by
          rw [hKZ_diag, hBu_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext r c; simp only [Matrix.diagonal_apply]; by_cases h : r = c <;> simp [h, mul_comm]
        have hPout_comm_K : Pout * (Finv.E eZ + Finv.A eZ) = (Finv.E eZ + Finv.A eZ) * Pout := by
          have h1 := congrArg Matrix.conjTranspose hKeZ_Pout
          have hKh : (Finv.E eZ + Finv.A eZ).IsHermitian := (Finv.E_herm eZ).add (Finv.A_herm eZ)
          rw [Matrix.conjTranspose_mul, hPout_h.eq, hKh.eq, Matrix.conjTranspose_smul, hQ_h.eq] at h1
          simpa [hKeZ_Pout] using h1
        have hCommQ : (2 : ℂ) • (Q * (Finv.B u * Pout)) = (2 : ℂ) • ((Finv.B u * Pout) * Q) := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hKeZ_Pout]
          calc (Finv.E eZ + Finv.A eZ) * Pout * (Finv.B u * Pout)
              = ((Finv.E eZ + Finv.A eZ) * Finv.B u) * (Pout * Pout) := by
                  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.B u), hPout_comm_B u,
                    Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.E eZ + Finv.A eZ)]
            _ = (Finv.B u * (Finv.E eZ + Finv.A eZ)) * (Pout * Pout) := by rw [hComm_diag]
            _ = Finv.B u * Pout * ((Finv.E eZ + Finv.A eZ) * Pout) := by
                  symm; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.E eZ + Finv.A eZ), hPout_comm_K,
                    Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.B u)]
        have hAntiQ : Q * (Finv.B u * Pout) = -((Finv.B u * Pout) * Q) := by
          rw [(hQ_Bu_rels u hu_dot_Z).1, (hQ_Bu_rels u hu_dot_Z).2, neg_smul, neg_neg]
        have hQX0 : Q * (Finv.B u * Pout) = 0 := by
          ext r c
          have h1 := congrFun (congrFun hCommQ r) c
          have h2 := congrFun (congrFun hAntiQ r) c
          simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul] at h1 h2 ⊢
          linear_combination (h1 + 2 * h2) / 4
        refine Or.inr ?_
        calc Finv.B u * Pout
            = Finv.B u * (Pout * Pout) := by rw [hPout_sq]
          _ = (Finv.B u * Pout) * Pout := by rw [Matrix.mul_assoc]
          _ = (Pout * Finv.B u) * Pout := by rw [hPout_comm_B u]
          _ = Pout * (Finv.B u * Pout) := by rw [Matrix.mul_assoc]
          _ = (Q * Q) * (Finv.B u * Pout) := by rw [hQ_sq]
          _ = Q * (Q * (Finv.B u * Pout)) := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hQX0, Matrix.mul_zero]
    · let α := Finv.cK u_perp
      let β := Finv.cK eZ
      have hPos : 0 < α ^ 2 + β ^ 2 := by linarith [sq_pos_of_ne_zero hup_cK, sq_pos_of_ne_zero heZ_cK]
      let r := Real.sqrt (α ^ 2 + β ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hPos
      have hRsq : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hPos.le
      let cθ : ℝ := -β / r
      let sθ : ℝ := α / r
      have hcs : cθ ^ 2 + sθ ^ 2 = 1 := by
        dsimp only [cθ, sθ]
        rw [div_pow, div_pow, ← add_div, neg_sq, add_comm, ← hRsq, div_self (pow_ne_zero 2 hr.ne')]
      have hcθ_ne : cθ ≠ 0 := div_ne_zero (neg_ne_zero.mpr heZ_cK) hr.ne'
      have hRot := isOrientedONB_rotate_plane (isOrientedONB_cycle1 hONB_u) cθ sθ hcs
      have hONB_w : IsOrientedONB u (cθ • u_perp + sθ • eZ) ((-sθ) • u_perp + cθ • eZ) :=
        isOrientedONB_cycle2 hRot
      let w : Fin 3 → ℝ := cθ • u_perp + sθ • eZ
      have hw_cK : Finv.cK w = 0 := by
        simp only [w, map_add, map_smul, smul_eq_mul]
        change (-β / r) * α + (α / r) * β = 0; ring
      obtain ⟨hNu, _, hC_uw⟩ := r3_universal_ker_cK_B_comm_normal Finv u w _ hONB_w hu_cK hw_cK
      have hBw_Pout : Finv.B w * Pout = (cθ : ℂ) • (Finv.B u_perp * Pout) := by
        simp only [w, map_add, map_smul, Matrix.add_mul, Matrix.smul_mul, hBeZ_Pout, smul_zero, add_zero]
        ext a b; simp [Complex.real_smul]
      refine Or.inr (hKill_of_norm_commQ (hX_norm_of_Bu_norm hNu) ?_)
      have h1 := (hQ_Bu_rels u hu_dot_Z).1
      rw [hCross_eu] at h1
      rw [h1, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (Complex.I • ·) (by
        have hComm_w : (Finv.B u * Pout) * (Finv.B w * Pout) = (Finv.B w * Pout) * (Finv.B u * Pout) := by
          calc (Finv.B u * Pout) * (Finv.B w * Pout)
              = (Finv.B u * Finv.B w) * (Pout * Pout) := by
                  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.B w), hPout_comm_B w,
                    Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.B u)]
            _ = (Finv.B w * Finv.B u) * (Pout * Pout) := by rw [hC_uw]
            _ = (Finv.B w * Pout) * (Finv.B u * Pout) := by
                  symm; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pout (Finv.B u), hPout_comm_B u,
                    Matrix.mul_assoc, ← Matrix.mul_assoc (Finv.B w)]
        rw [hBw_Pout, Matrix.mul_smul, Matrix.smul_mul] at hComm_w
        have hcθC : (cθ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcθ_ne
        ext a b
        have h := congrFun (congrFun hComm_w a) b
        simp only [Matrix.smul_apply, smul_eq_mul] at h
        exact mul_left_cancel₀ hcθC h)

/-- **Block 5B — Exact `S₊` Dichotomy by Adjoint (`r3_rank0_Splus_dichotomy_by_adj`):**
When an equatorial `g` (`localLiftA g ∈ ctx.G`) lands in `r3_rank0_theorem_R1` with
`F.cK v₁ = F.cK v₂ = 0`, `F.b v₁ = F.b v₂ = F.b v₃ = 0`, `F.cK v₃ ≠ 0`, and some non-isolated
component `c` lies inside `S₊ := {i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0}`, then:
- EITHER `Finv` (the `R3BlockFamily` of `gᴴ`) satisfies `IsR3ControlDFamily Finv` (global Control D
  across EVERY non-isolated component of `H`),
- OR on EVERY non-isolated component `c ⊆ S₊`, `F.cK ![0, 0, 1] ≠ 0` and
  `Gtilde := (|F.cK ![0, 0, 1]| / 2)⁻¹ • (restrictH H hH c + diag(F.DK ![0, 0, 1] / F.cK ![0, 0, 1]))`
  is a Hermitian involution (`Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1`)! -/
theorem r3_rank0_Splus_dichotomy_by_adj {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (v₁ v₂ v₃ : Fin 3 → ℝ) (hONB : IsOrientedONB v₁ v₂ v₃)
    (hc1 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK v₁ = 0)
    (hc2 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK v₂ = 0)
    (hb1 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.b v₁ = 0)
    (hb2 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.b v₂ = 0)
    (hb3 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.b v₃ = 0)
    (hc3 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK v₃ ≠ 0) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    let hg_inv : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    let Finv := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv).1
    let Splus : Set (Qubit × B) := {i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0}
    IsR3ControlDFamily Finv ∨
    (∀ (c : GraphComp H hH) (i₀ j₀ : Qubit × B),
      compOf H hH i₀ = c → compOf H hH j₀ = c → H i₀ j₀ ≠ 0 →
      (∀ i, compOf H hH i = c → i ∈ Splus) →
      ∃ (Δ' : {i : Qubit × B // compOf H hH i = c} → ℝ) (δ : ℝ), 0 < δ ∧
        let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
        Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1) := by
  let M := Qubit × B
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  have hg_inv : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  let FinvPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv
  let Finv := FinvPkg.1
  let Splus : Set M := {i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0}
  change IsR3ControlDFamily Finv ∨
    (∀ (c : GraphComp H hH) (i₀ j₀ : M),
      compOf H hH i₀ = c → compOf H hH j₀ = c → H i₀ j₀ ≠ 0 →
      (∀ i, compOf H hH i = c → i ∈ Splus) →
      ∃ (Δ' : {i : M // compOf H hH i = c} → ℝ) (δ : ℝ), 0 < δ ∧
        let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
        Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1)
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
  have hR1 := r3_rank0_theorem_R1 F v₁ v₂ v₃ hONB hc1 hc2 hb1 hb2
  -- Step 1: `F.B v` vanishes on `Splus` for EVERY `v : Fin 3 → ℝ`, and `A, E, B` have zero cross-entries!
  have hB_Splus_all : ∀ (v : Fin 3 → ℝ) (i j : M), (i ∈ Splus ∨ j ∈ Splus) → F.B v i j = 0 := by
    have hB_left : ∀ (v : Fin 3 → ℝ) (i : M), i ∈ Splus → ∀ j : M, F.B v i j = 0 := by
      intro v i hi j
      have hv := vec3_onb_expand hONB v
      rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
      have h1 : F.B v₁ i j = 0 := by
        rw [F.hB v₁, hb1, zero_smul, add_zero, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simpa using (hR1.1 i hi).1
        · simp [hij]
      have h2 : F.B v₂ i j = 0 := by
        rw [F.hB v₂, hb2, zero_smul, add_zero, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simpa using (hR1.1 i hi).2.1
        · simp [hij]
      have h3 : F.B v₃ i j = 0 := (hR1.1 i hi).2.2 j
      simp [h1, h2, h3]
    intro v i j hij
    rcases hij with hi | hj
    · exact hB_left v i hi j
    · by_cases hi : i ∈ Splus
      · exact hB_left v i hi j
      · -- `i ∉ Splus, j ∈ Splus`: since `F.b v = 0` (`hb1, hb2, hb3`), `F.B v` is diagonal!
        have hbv : F.b v = 0 := by
          rw [vec3_onb_expand hONB v, map_add, map_add, map_smul, map_smul, map_smul, hb1, hb2, hb3]
          simp
        rw [F.hB v, hbv, zero_smul, add_zero, Matrix.diagonal_apply]
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hne]
  have hAE_cross_all : ∀ (v : Fin 3 → ℝ) (i j : M),
      ((i ∈ Splus ∧ j ∉ Splus) ∨ (i ∉ Splus ∧ j ∈ Splus)) → F.A v i j = 0 ∧ F.E v i j = 0 := by
    intro v i j h
    rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨(hR1.2.1 v i hi j hj).1, (hR1.2.1 v i hi j hj).2.1⟩
    · have hA : F.A v i j = star (F.A v j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (F.A_herm v).eq i) j).symm
      have hE : F.E v i j = star (F.E v j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (F.E_herm v).eq i) j).symm
      rw [hA, hE, (hR1.2.1 v j hj i hi).1, (hR1.2.1 v j hj i hi).2.1, star_zero]
      exact ⟨rfl, rfl⟩
  -- Step 2: `Pplus := diag(1_{Splus})`, `R₀ = g (E_{00} ⊗ Pplus) gᴴ = 1_A ⊗ P₀`, `R₁ = 1_A ⊗ P₁`!
  let Pplus : CMatrix M M := Matrix.diagonal (fun i => if i ∈ Splus then (1 : ℂ) else 0)
  have hPplus_h : Pplus.IsHermitian := by
    ext i j; simp only [Pplus, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; by_cases hs : j ∈ Splus <;> simp [hs]
    · simp [h, Ne.symm h]
  have hPplus_sq : Pplus * Pplus = Pplus := by
    ext i j; simp only [Pplus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : i ∈ Splus <;> simp [hs]
    · simp [h]
  have hCommU : ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) =
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) := by
    intro a v
    have hEntry : ∀ q1 q2 m1 m2,
        (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) =
        match q1, q2 with
        | 0, 0 => F.A v m1 m2
        | 0, 1 => F.B v m1 m2
        | 1, 0 => star (F.B v m2 m1)
        | 1, 1 => F.E v m1 m2 := by
      intro q1 q2 m1 m2
      have hUh : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          (pauliVec_herm v).eq, Matrix.mul_assoc]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · exact (Fpkg.2.1 v m1 m2).symm
      · exact (Fpkg.2.2.1 v m1 m2).symm
      · have hCT : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (0, m2) =
            star ((gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m2) (1, m1)) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hUh.eq (1, m1)) (0, m2)).symm
        rw [hCT, ← Fpkg.2.2.1 v m2 m1]
      · exact (Fpkg.2.2.2 v m1 m2).symm
    ext ⟨q1, m1⟩ ⟨q2, m2⟩
    have hL : ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (q1, m1) (q2, m2) =
        if q1 = a ∧ m1 ∈ Splus then (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (q1, m1)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply, ite_true]
        by_cases hq : q1 = a
        · subst hq; by_cases hm : m1 ∈ Splus <;> simp [hm]
        · have hq' : a ≠ q1 := Ne.symm hq
          by_cases hm : m1 ∈ Splus <;> simp [hq, hq', hm]
      · rintro ⟨q, m⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
        by_cases hm : m1 = m
        · subst hm; have hq : q1 ≠ q := fun h => hne (by subst h; rfl)
          have hq' : ¬(a = q1 ∧ a = q) := fun ⟨h1, h2⟩ => hq (h1.symm.trans h2)
          simp [hq']
        · simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ((gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus)) (q1, m1) (q2, m2) =
        if q2 = a ∧ m2 ∈ Splus then (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (q1, m1) (q2, m2) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (q2, m2)]
      · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply, ite_true]
        by_cases hq : q2 = a
        · subst hq; by_cases hm : m2 ∈ Splus <;> simp [hm]
        · have hq' : a ≠ q2 := Ne.symm hq
          by_cases hm : m2 ∈ Splus <;> simp [hq, hq', hm]
      · rintro ⟨q, m⟩ _ hne
        simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, Pplus, Matrix.diagonal_apply]
        by_cases hm : m = m2
        · subst hm; have hq : q ≠ q2 := fun h => hne (by subst h; rfl)
          have hq' : ¬(a = q ∧ a = q2) := fun ⟨h1, h2⟩ => hq (h1.symm.trans h2)
          simp [hq']
        · simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    by_cases h1 : q1 = a ∧ m1 ∈ Splus <;> by_cases h2 : q2 = a ∧ m2 ∈ Splus
    · rw [if_pos h1, if_pos h2]
    · rw [if_pos h1, if_neg h2, hEntry q1 q2 m1 m2]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hm2 : m2 ∉ Splus := fun hm => h2 ⟨h1.1, hm⟩
        simp [(hAE_cross_all v m1 m2 (Or.inl ⟨h1.2, hm2⟩)).1]
      · simp [hB_Splus_all v m1 m2 (Or.inl h1.2)]
      · simp [hB_Splus_all v m2 m1 (Or.inr h1.2)]
      · have hm2 : m2 ∉ Splus := fun hm => h2 ⟨h1.1, hm⟩
        simp [(hAE_cross_all v m1 m2 (Or.inl ⟨h1.2, hm2⟩)).2]
    · rw [if_neg h1, if_pos h2, hEntry q1 q2 m1 m2]
      have hq1 : q1 = 0 ∨ q1 = 1 := by fin_cases q1 <;> simp
      have hq2 : q2 = 0 ∨ q2 = 1 := by fin_cases q2 <;> simp
      rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
      · have hm1 : m1 ∉ Splus := fun hm => h1 ⟨h2.1, hm⟩
        simp [(hAE_cross_all v m1 m2 (Or.inr ⟨hm1, h2.2⟩)).1]
      · simp [hB_Splus_all v m1 m2 (Or.inr h2.2)]
      · simp [hB_Splus_all v m2 m1 (Or.inl h2.2)]
      · have hm1 : m1 ∉ Splus := fun hm => h1 ⟨h2.1, hm⟩
        simp [(hAE_cross_all v m1 m2 (Or.inr ⟨hm1, h2.2⟩)).2]
    · rw [if_neg h1, if_neg h2]
  let eX : Fin 3 → ℝ := ![1, 0, 0]
  let eY : Fin 3 → ℝ := ![0, 1, 0]
  let eZ : Fin 3 → ℝ := ![0, 0, 1]
  have heX_p : pauliVec eX = pauliX := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, eX, pauliX, pauliY, pauliZ]
  have heY_p : pauliVec eY = pauliY := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, eY, pauliX, pauliY, pauliZ]
  have heZ_p : pauliVec eZ = pauliZ := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, eZ, pauliX, pauliY, pauliZ]
  let R0 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  let R1 : CMatrix (Qubit × M) (Qubit × M) := g * (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) ⊗ₖ Pplus) * gᴴ
  let P0 : CMatrix M M := fun m1 m2 => R0 (0, m1) (0, m2)
  let P1 : CMatrix M M := fun m1 m2 => R1 (0, m1) (0, m2)
  have hR_comm : ∀ (a : Qubit) (v : Fin 3 → ℝ),
      (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) =
      (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) := by
    intro a v
    have h1 := congrArg (fun X => g * X * gᴴ) (hCommU a v)
    have hL : (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) =
        g * ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * (gᴴ * ((pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * gᴴ)))) := by
      simp only [Matrix.mul_assoc, hgr, Matrix.mul_one]
    have hR' : (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * (Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ) =
        (g * gᴴ) * ((pauliVec v ⊗ₖ (1 : CMatrix M M)) * (g * ((Matrix.single a a (1 : ℂ) ⊗ₖ Pplus) * gᴴ))) := by
      rw [hgr, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [hL, hR']; simpa only [Matrix.mul_assoc] using h1
  have hR0_eq : R0 = (1 : CMatrix Qubit Qubit) ⊗ₖ P0 :=
    commute_pauli_tensor_one_eq_r3 R0 (by simpa [heX_p] using hR_comm 0 eX) (by simpa [heZ_p] using hR_comm 0 eZ)
  have hR1_eq : R1 = (1 : CMatrix Qubit Qubit) ⊗ₖ P1 :=
    commute_pauli_tensor_one_eq_r3 R1 (by simpa [heX_p] using hR_comm 1 eX) (by simpa [heZ_p] using hR_comm 1 eZ)
  have hR0_h : R0.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [R0]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      hPplus_h.eq, Matrix.mul_assoc]
    have hS0 : (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ))ᴴ = Matrix.single 0 0 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hS0]
  have hR1_h : R1.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [R1]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      hPplus_h.eq, Matrix.mul_assoc]
    have hS1 : (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ))ᴴ = Matrix.single 1 1 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hS1]
  have hP0_h : P0.IsHermitian := by
    ext m1 m2; simpa [P0, Matrix.conjTranspose_apply] using congrFun (congrFun hR0_h.eq (0, m1)) (0, m2)
  have hP1_h : P1.IsHermitian := by
    ext m1 m2; simpa [P1, Matrix.conjTranspose_apply] using congrFun (congrFun hR1_h.eq (0, m1)) (0, m2)
  have hP0_sq : P0 * P0 = P0 := by
    have hSq : R0 * R0 = R0 := by
      simp only [R0, Matrix.mul_assoc]; rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, hPplus_sq]
      have hS : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS]
    rw [hR0_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hSq
    ext m1 m2; simpa using congrFun (congrFun hSq (0, m1)) (0, m2)
  have hP1_sq : P1 * P1 = P1 := by
    have hSq : R1 * R1 = R1 := by
      simp only [R1, Matrix.mul_assoc]; rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 1 1 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, hPplus_sq]
      have hS : Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = Matrix.single 1 1 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS]
    rw [hR1_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hSq
    ext m1 m2; simpa using congrFun (congrFun hSq (0, m1)) (0, m2)
  have hP01 : P0 * P1 = 0 := by
    have h01 : R0 * R1 = 0 := by
      simp only [R0, R1, Matrix.mul_assoc]; rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.single 0 0 1 ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul]
      have hS : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) * Matrix.single 1 1 1 = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hS, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
    rw [hR0_eq, hR1_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h01
    ext m1 m2; simpa using congrFun (congrFun h01 (0, m1)) (0, m2)
  have hP10 : P1 * P0 = 0 := by
    have h := congrArg Matrix.conjTranspose hP01
    simpa [Matrix.conjTranspose_mul, hP0_h.eq, hP1_h.eq] using h
  -- Step 3: `Pout := P0 + P1`, `Q := P0 - P1` (`Pout` Hermitian projection, `Q² = Pout`, `Pout` commutes with `Finv.B v`)!
  let Pout : CMatrix M M := P0 + P1
  let Q : CMatrix M M := P0 - P1
  have hPout_h : Pout.IsHermitian := hP0_h.add hP1_h
  have hPout_sq : Pout * Pout = Pout := by
    dsimp only [Pout]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP0_sq, hP1_sq, hP01, hP10]
    ext a b; simp
  have hQ_sq : Q * Q = Pout := by
    dsimp only [Q, Pout]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP0_sq, hP1_sq, hP01, hP10]
    ext a b; simp [sub_neg_eq_add]
  have hQPout : Q * Pout = Q := by
    dsimp only [Q, Pout]; rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hP0_sq, hP1_sq, hP01, hP10]
    ext a b; simp
  have hPoutQ : Pout * Q = Q := by
    dsimp only [Q, Pout]; rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hP0_sq, hP1_sq, hP01, hP10]
    ext a b; simp [sub_eq_add_neg]
  have hOne_sum : (1 : CMatrix Qubit Qubit) =
      Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hZ_diff : pauliZ =
      Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) - Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
  have hPout_conj : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Pout := by
    have hK : (1 : CMatrix Qubit Qubit) ⊗ₖ Pplus =
        Matrix.single 0 0 1 ⊗ₖ Pplus + Matrix.single 1 1 1 ⊗ₖ Pplus := by
      rw [hOne_sum]; ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hK, Matrix.mul_add, Matrix.add_mul]
    change R0 + R1 = _
    rw [hR0_eq, hR1_eq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Pout, Matrix.kroneckerMap_apply]; ring
  have hQ_conj : g * (pauliZ ⊗ₖ Pplus) * gᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ Q := by
    have hK : pauliZ ⊗ₖ Pplus = Matrix.single 0 0 1 ⊗ₖ Pplus - Matrix.single 1 1 1 ⊗ₖ Pplus := by
      rw [hZ_diff]; ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    rw [hK, Matrix.mul_sub, Matrix.sub_mul]
    change R0 - R1 = _
    rw [hR0_eq, hR1_eq]
    ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Q, Matrix.kroneckerMap_apply]; ring
  -- Helper: `(1 ⊗ P) * Z` and `Z * (1 ⊗ P)` block extraction on `(0, 1)`, `(0, 0)`, `(1, 1)`!
  have hBlk_left := @blk_kron_left_r3 M _ _
  have hBlk_right := @blk_kron_right_r3 M _ _
  have hFinv_B_eq : ∀ v : Fin 3 → ℝ,
      Finv.B v = Matrix.of (fun r c => (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, r) (1, c)) := fun v => by
    ext r c; simpa [Finv, Matrix.conjTranspose_conjTranspose] using FinvPkg.2.2.1 v r c
  have hFinv_A_eq : ∀ v : Fin 3 → ℝ,
      Finv.A v = Matrix.of (fun r c => (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) (0, r) (0, c)) := fun v => by
    ext r c; simpa [Finv, Matrix.conjTranspose_conjTranspose] using FinvPkg.2.1 v r c
  have hFinv_E_eq : ∀ v : Fin 3 → ℝ,
      Finv.E v = Matrix.of (fun r c => (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) (1, r) (1, c)) := fun v => by
    ext r c; simpa [Finv, Matrix.conjTranspose_conjTranspose] using FinvPkg.2.2.2 v r c
  -- `1 ⊗ Pout` commutes with `g (pauliVec v ⊗ 1) gᴴ`, hence `Pout` commutes with `Finv.B v`!
  have hPout_comm_B : ∀ v : Fin 3 → ℝ, Pout * Finv.B v = Finv.B v * Pout := by
    intro v
    have hCommG : ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) * (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
        (g * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) := by
      rw [← hPout_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc ((1 : CMatrix Qubit Qubit) ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_assoc (pauliVec v ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    ext r c
    rw [hFinv_B_eq v, ← hBlk_left Pout _ 0 1 r c, ← hBlk_right Pout _ 0 1 r c, hCommG]
  -- On `Pout`: `Finv.B eZ * Pout = 0`, `Finv.K eZ * Pout = 2 • Q`!
  have hBeZ_Pout : Finv.B eZ * Pout = 0 := by
    have hProd : (g * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) =
        (1 : CMatrix Qubit Qubit) ⊗ₖ Q := by
      rw [← hPout_conj, ← hQ_conj, heZ_p]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext r c
    rw [hFinv_B_eq eZ, ← hBlk_right Pout _ 0 1 r c, hProd]; simp [Matrix.kroneckerMap_apply]
  have hKeZ_Pout : (Finv.E eZ + Finv.A eZ) * Pout = (2 : ℂ) • Q := by
    have hProd : (g * (pauliVec eZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout) =
        (1 : CMatrix Qubit Qubit) ⊗ₖ Q := by
      rw [← hPout_conj, ← hQ_conj, heZ_p]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext r c
    rw [Matrix.add_mul, Matrix.add_apply, hFinv_E_eq eZ, hFinv_A_eq eZ,
      ← hBlk_right Pout _ 1 1 r c, ← hBlk_right Pout _ 0 0 r c, hProd]
    simp [Matrix.kroneckerMap_apply]; ring
  -- For any `u ⊥ eZ`: `u_⊥ = eZ × u` satisfies `Q * Finv.B u * Pout = i Finv.B u_⊥ * Pout` and `Q (B u Pout) = -(B u Pout) Q`!
  have hQ_Bu_rels : ∀ u : Fin 3 → ℝ, vec3Dot eZ u = 0 →
      Q * (Finv.B u * Pout) = Complex.I • (Finv.B (vec3Cross eZ u) * Pout) ∧
      (Finv.B u * Pout) * Q = (-Complex.I) • (Finv.B (vec3Cross eZ u) * Pout) := by
    intro u huZ
    have hZ_u : pauliZ * pauliVec u = Complex.I • pauliVec (vec3Cross eZ u) := by
      rw [← heZ_p, pauliVec_mul, huZ, Complex.ofReal_zero, zero_smul, zero_add]
    have hu_Z : pauliVec u * pauliZ = (-Complex.I) • pauliVec (vec3Cross eZ u) := by
      rw [← heZ_p, pauliVec_mul, vec3Dot_comm u eZ, huZ, Complex.ofReal_zero, zero_smul, zero_add]
      have hCr : vec3Cross u eZ = -(vec3Cross eZ u) := by ext k; fin_cases k <;> simp [vec3Cross] <;> ring
      have hNeg : pauliVec (-(vec3Cross eZ u)) = -pauliVec (vec3Cross eZ u) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring
      rw [hCr, hNeg, smul_neg, neg_smul]
    have hL : ((1 : CMatrix Qubit Qubit) ⊗ₖ Q) * (g * (pauliVec u ⊗ₖ (1 : CMatrix M M)) * gᴴ) =
        Complex.I • ((g * (pauliVec (vec3Cross eZ u) ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) := by
      rw [← hQ_conj, ← hPout_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (pauliZ ⊗ₖ Pplus), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hZ_u,
        ← Matrix.mul_assoc (pauliVec (vec3Cross eZ u) ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
      have hKs : (Complex.I • pauliVec (vec3Cross eZ u)) ⊗ₖ Pplus =
          Complex.I • (pauliVec (vec3Cross eZ u) ⊗ₖ Pplus) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hKs, Matrix.smul_mul, Matrix.mul_smul]
    have hR : (g * (pauliVec u ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Q) =
        (-Complex.I) • ((g * (pauliVec (vec3Cross eZ u) ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pout)) := by
      rw [← hQ_conj, ← hPout_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul,
        ← Matrix.mul_assoc (pauliVec u ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hu_Z,
        ← Matrix.mul_assoc (pauliVec (vec3Cross eZ u) ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
      have hKs : ((-Complex.I) • pauliVec (vec3Cross eZ u)) ⊗ₖ Pplus =
          (-Complex.I) • (pauliVec (vec3Cross eZ u) ⊗ₖ Pplus) := by
        ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hKs, Matrix.smul_mul, Matrix.mul_smul]
    constructor
    · rw [← hPout_comm_B u, ← Matrix.mul_assoc, hQPout]
      ext r c
      rw [hFinv_B_eq u, ← hBlk_left Q _ 0 1 r c, hL]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hBlk_right Pout _ 0 1 r c, ← hFinv_B_eq (vec3Cross eZ u)]
    · rw [Matrix.mul_assoc, hPoutQ]
      ext r c
      rw [hFinv_B_eq u, ← hBlk_right Q _ 0 1 r c, hR]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [hBlk_right Pout _ 0 1 r c, ← hFinv_B_eq (vec3Cross eZ u)]
  -- Step 4: Pick unit `u ∈ span{eX, eY}` with `Finv.cK u = 0`, `u_⊥ := eZ × u`!
  have hExU : ∃ (c1 c2 : ℝ), c1 ^ 2 + c2 ^ 2 = 1 ∧ Finv.cK (c1 • eX + c2 • eY) = 0 := by
    let α := Finv.cK eX
    let β := Finv.cK eY
    by_cases h0 : α = 0 ∧ β = 0
    · exact ⟨1, 0, by norm_num, by simp [α, h0.1]⟩
    · have hPos : 0 < α ^ 2 + β ^ 2 := by
        by_cases h1 : α = 0
        · have h2 : β ≠ 0 := fun h2 => h0 ⟨h1, h2⟩
          linarith [sq_nonneg α, sq_pos_of_ne_zero h2]
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg β]
      let r := Real.sqrt (α ^ 2 + β ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr hPos
      refine ⟨-β / r, α / r, ?_, ?_⟩
      · field_simp [hr.ne']; linarith [Real.sq_sqrt hPos.le]
      · simp only [map_add, map_smul, smul_eq_mul]; change (-β / r) * α + (α / r) * β = 0; ring
  obtain ⟨c1, c2, hcsU, hu_cK⟩ := hExU
  let u : Fin 3 → ℝ := c1 • eX + c2 • eY
  let u_perp : Fin 3 → ℝ := vec3Cross eZ u
  have hu_perp_eq : u_perp = (-c2) • eX + c1 • eY := by
    ext k; fin_cases k <;> simp [u_perp, u, eX, eY, eZ, vec3Cross]
  have hu_dot_Z : vec3Dot eZ u = 0 := by simp [u, eX, eY, eZ, vec3Dot]
  have hu_perp_dot_Z : vec3Dot eZ u_perp = 0 := by rw [hu_perp_eq]; simp [eX, eY, eZ, vec3Dot]
  have hONB_u : IsOrientedONB u u_perp eZ := by
    have hE : IsOrientedONB eX eY eZ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [eX, vec3Dot]
      · simp [eY, vec3Dot]
      · simp [eZ, vec3Dot]
      · simp [eX, eY, vec3Dot]
      · simp [eX, eZ, vec3Dot]
      · simp [eY, eZ, vec3Dot]
      · ext k; fin_cases k <;> simp [eX, eY, eZ, vec3Cross]
    simpa [u, hu_perp_eq] using isOrientedONB_rotate_plane hE c1 c2 hcsU
  -- Helper: from `Finv.B u * Pout = 0`, prove `Or.inr` (involution on every non-isolated `c ⊆ Splus`)!
  have hFinish_of_Bu_zero : Finv.B u * Pout = 0 →
      ∀ (c : GraphComp H hH) (i₀ j₀ : M),
        compOf H hH i₀ = c → compOf H hH j₀ = c → H i₀ j₀ ≠ 0 →
        (∀ i, compOf H hH i = c → i ∈ Splus) →
        ∃ (Δ' : {i : M // compOf H hH i = c} → ℝ) (δ : ℝ), 0 < δ ∧
          let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
          Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1 := by
    intro hBu0
    have hBup0 : Finv.B u_perp * Pout = 0 := by
      have h1 := (hQ_Bu_rels u hu_dot_Z).1
      rw [hBu0, Matrix.mul_zero] at h1
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      ext a b
      have h := congrFun (congrFun h1.symm a) b
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hI
    have hBv0 : ∀ v : Fin 3 → ℝ, Finv.B v * Pout = 0 := by
      intro v
      rw [vec3_onb_expand hONB_u v, map_add, map_add, map_smul, map_smul, map_smul,
        Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        hBu0, hBup0, hBeZ_Pout]
      simp
    intro c i₀ j₀ hi₀ hj₀ hHij₀ hcSp
    exact r3_rank0_Splus_of_Bv_zero F Finv g hgl hgr Fpkg.2.1 Fpkg.2.2.2 hFinv_B_eq
      v₁ v₂ v₃ hONB hc1 hc2 hc3 Pout hPout_h hPout_sq hPout_conj hCommU hBv0 c i₀ j₀ hi₀ hj₀ hHij₀ hcSp
  -- Step 5: Split on `Finv.cK u_perp` and `Finv.cK eZ` via `r3_rank0_Pout_Q_split`!
  have hCross_eu : vec3Cross eZ u = u_perp := rfl
  rcases r3_rank0_Pout_Q_split Finv Pout Q u u_perp eZ hONB_u hu_cK hu_dot_Z
      hPout_h hPout_sq (hP0_h.sub hP1_h) hQ_sq hPout_comm_B hBeZ_Pout hKeZ_Pout hQ_Bu_rels hCross_eu with
      hCtrl | hBu0
  · exact Or.inl hCtrl
  · exact Or.inr (hFinish_of_Bu_zero hBu0)

/-- **Component-Wise Active Pure-Choi Predicate (`lamA = -1`):**
`F` has `∃ v, F.b v ≠ 0` AND on EVERY non-isolated component `c` of `H`:
1. `F.A v, F.E v` have zero cross-entries out of `c` and restrict into `InStrictB2L (restrictH c)` for all `v`,
2. There is a 2-point spectrum Hermitian `M₀ = diag(α) + restrictH c` (`lam₀ ≠ lam₁`, `(M₀ - lam₀)(M₀ - lam₁) = 0`)
   with `F.DB v_k = z_k + F.b v_k * α` on `c` (for an oriented ONB `(v₁, v₂, v₃)` with `F.cK ≡ 0` and `F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0`)! -/
def IsR3CompPureChoiFamily {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1)) : Prop :=
  ∃ (v₁ v₂ v₃ : Fin 3 → ℝ), IsOrientedONB v₁ v₂ v₃ ∧
    F.cK v₁ = 0 ∧ F.cK v₂ = 0 ∧ F.cK v₃ = 0 ∧ (F.b v₁ ≠ 0 ∨ F.b v₂ ≠ 0) ∧
    ∀ (c : GraphComp H F.hH_herm) (i₀ j₀ : M),
      compOf H F.hH_herm i₀ = c → compOf H F.hH_herm j₀ = c → H i₀ j₀ ≠ 0 →
      let J := {k : M // compOf H F.hH_herm k = c}
      ∃ (z₁ z₂ z₃ : ℂ) (lam₀ lam₁ : ℝ) (α : M → ℝ),
        let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H F.hH_herm c
        (∀ i, compOf H F.hH_herm i = c →
          F.DK v₁ i = 0 ∧ F.DK v₂ i = 0 ∧ F.DK v₃ i = 0 ∧
          F.DB v₁ i = z₁ + F.b v₁ * (α i : ℂ) ∧
          F.DB v₂ i = z₂ + F.b v₂ * (α i : ℂ) ∧
          F.DB v₃ i = z₃ + F.b v₃ * (α i : ℂ)) ∧
        lam₀ ≠ lam₁ ∧
        (M₀ - (lam₀ : ℂ) • (1 : CMatrix J J)) * (M₀ - (lam₁ : ℂ) • (1 : CMatrix J J)) = 0 ∧
        (∀ v : Fin 3 → ℝ,
          (∀ i j, compOf H F.hH_herm i = c → compOf H F.hH_herm j ≠ c →
            F.A v i j = 0 ∧ F.E v i j = 0) ∧
          InStrictB2L (restrictH H F.hH_herm c) (restrictToComp H F.hH_herm c (F.A v)) ∧
          InStrictB2L (restrictH H F.hH_herm c) (restrictToComp H F.hH_herm c (F.E v)))

/-- **Hermitian-Involution Graph Predicate (Unifying `Subcase 1c` + `Control B`):**
Every non-isolated component `c` of `H` admits an exact Hermitian involution
`Gtilde = δ⁻¹ • (restrictH H hH c + diag Δ')` (`δ > 0`, `Gtilde² = 1`). -/
def IsR3InvolutionGraph {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) : Prop :=
  ∀ (c : GraphComp H hH) (i₀ j₀ : M),
    compOf H hH i₀ = c → compOf H hH j₀ = c → H i₀ j₀ ≠ 0 →
    ∃ (Δ' : {i : M // compOf H hH i = c} → ℝ) (δ : ℝ), 0 < δ ∧
      let Gtilde := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (Δ' i : ℂ)))
      Gtilde.IsHermitian ∧ Gtilde * Gtilde = 1

/-- **Master 4-Way One-Site Gate Classification for Equatorial `r = 3` (`lamA = -1`):**
EVERY local `A`-gate `g` with `localLiftA g ∈ ctx.G` falls globally across ALL non-isolated
components of `H` into one of 4 exhaustive classes:
1. **Global Class D:** `∀ v, F.cK v = 0 ∧ F.b v = 0`,
2. **Component-Wise Active Pure-Choi:** `IsR3CompPureChoiFamily F`,
3. **Global Control D:** `IsR3ControlDFamily F ∨ IsR3ControlDFamily Finv`,
4. **Involution Graph (`Subcase 1c` / `Control B`):** `IsR3InvolutionGraph H hH` (with `∃ v, F.cK v ≠ 0 ∨ F.b v ≠ 0`)! -/
theorem r3_oneSite_gate_classification {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1
    let hg_inv : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    let Finv := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv).1
    (∀ v, F.cK v = 0 ∧ F.b v = 0) ∨
    IsR3CompPureChoiFamily F ∨
    (IsR3ControlDFamily F ∨ IsR3ControlDFamily Finv) ∨
    ((∃ v, F.cK v ≠ 0 ∨ F.b v ≠ 0) ∧ IsR3InvolutionGraph H hH) := by
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := Fpkg.1
  have hg_inv : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  let Finv := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice gᴴ hg_inv).1
  change (∀ v, F.cK v = 0 ∧ F.b v = 0) ∨ IsR3CompPureChoiFamily F ∨
    (IsR3ControlDFamily F ∨ IsR3ControlDFamily Finv) ∨
    ((∃ v, F.cK v ≠ 0 ∨ F.b v ≠ 0) ∧ IsR3InvolutionGraph H hH)
  obtain ⟨v₁, v₂, v₃, hONB, hc1, hc2, hTri⟩ := exists_ker_cK_onb_rank_trichotomy F.cK F.b
  rcases hTri with ⟨hb1, hb2⟩ | ⟨hb1, hb2_ne⟩ | hR2
  · -- Case 1 (Rank 0: `F.b v₁ = 0 ∧ F.b v₂ = 0`)!
    by_cases h3 : F.cK v₃ = 0 ∧ F.b v₃ = 0
    · left; intro v
      rw [vec3_onb_expand hONB v]
      simp [map_add, map_smul, hc1, hc2, h3.1, hb1, hb2, h3.2]
    · have h3ne : F.cK v₃ ≠ 0 ∨ F.b v₃ ≠ 0 := not_and_or.mp h3
      have hR1 := r3_rank0_theorem_R1 F v₁ v₂ v₃ hONB hc1 hc2 hb1 hb2
      by_cases hb3 : F.b v₃ = 0
      · have hc3 : F.cK v₃ ≠ 0 := h3ne.resolve_right (not_not.mpr hb3)
        rcases r3_rank0_Splus_dichotomy_by_adj ctx H hH hDiag hNe hKern hSlice g hg
            v₁ v₂ v₃ hONB hc1 hc2 hb1 hb2 hb3 hc3 with hCtrlInv | hSplusInv
        · exact Or.inr (Or.inr (Or.inl (Or.inr hCtrlInv)))
        · refine Or.inr (Or.inr (Or.inr ⟨⟨v₃, Or.inl hc3⟩, ?_⟩))
          intro c i₀ j₀ hi₀ hj₀ hHij₀
          by_cases hIn : i₀ ∈ ({i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0} : Set (Qubit × B))
          · -- Since `H` has zero edges between `Splus` and `Sminus`, `c ⊆ Splus`!
            have hcSp : ∀ i, compOf H hH i = c → i ∈ ({i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0} : Set (Qubit × B)) := by
              intro i hi
              have hEq := const_on_comp_of_edge_eq hH
                (fun x => (x ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set (Qubit × B))))
                (fun a b _ hHab => propext ⟨fun ha => by
                  by_contra hb; exact hHab (hR1.2.2.1 h3ne a ha b hb),
                  fun hb => by
                    by_contra ha
                    have hHba : H b a ≠ 0 := by
                      have hS := congrFun (congrFun hH.eq a) b
                      simp only [Matrix.conjTranspose_apply] at hS
                      intro h0; rw [h0, star_zero] at hS; exact hHab hS.symm
                    exact hHba (hR1.2.2.1 h3ne b hb a ha)⟩)
                (hi.trans hi₀.symm)
              exact hEq.mpr hIn
            exact hSplusInv c i₀ j₀ hi₀ hj₀ hHij₀ hcSp
          · -- `c ⊆ Sminus`!
            have hcSm : ∀ i, compOf H hH i = c → i ∉ ({i | F.DK v₁ i ≠ 0 ∨ F.DK v₂ i ≠ 0} : Set (Qubit × B)) := by
              intro i hi
              have hEq := const_on_comp_of_edge_eq hH
                (fun x => (x ∈ ({k | F.DK v₁ k ≠ 0 ∨ F.DK v₂ k ≠ 0} : Set (Qubit × B))))
                (fun a b _ hHab => propext ⟨fun ha => by
                  by_contra hb; exact hHab (hR1.2.2.1 h3ne a ha b hb),
                  fun hb => by
                    by_contra ha
                    have hHba : H b a ≠ 0 := by
                      have hS := congrFun (congrFun hH.eq a) b
                      simp only [Matrix.conjTranspose_apply] at hS
                      intro h0; rw [h0, star_zero] at hS; exact hHab hS.symm
                    exact hHba (hR1.2.2.1 h3ne b hb a ha)⟩)
                (hi.trans hi₀.symm)
              exact fun h => hIn (hEq.mp h)
            exact hR1.2.2.2.2 h3ne c i₀ j₀ hi₀ hj₀ hHij₀ hcSm
      · -- `F.b v₃ ≠ 0` → `hR1.2.2.2.1` puts EVERY non-isolated `c ⊆ Sminus` automatically!
        refine Or.inr (Or.inr (Or.inr ⟨⟨v₃, Or.inr hb3⟩, ?_⟩))
        intro c i₀ j₀ hi₀ hj₀ hHij₀
        exact hR1.2.2.2.2 (Or.inr hb3) c i₀ j₀ hi₀ hj₀ hHij₀ (hR1.2.2.2.1 hb3 c i₀ j₀ hi₀ hj₀ hHij₀)
  · -- Case 2 (Rank 1: `F.b v₁ = 0 ∧ F.b v₂ ≠ 0`)!
    by_cases hc3 : F.cK v₃ ≠ 0
    · exact Or.inr (Or.inr (Or.inl (Or.inl
        (isR3ControlDFamily_of_cK3_ne_and_bP_ne F v₁ v₂ v₃ hONB hc1 hc2 hc3 (Or.inr hb2_ne)))))
    · push_neg at hc3
      -- Phase-rotate `F` so `G.b v₂ = R > 0`!
      let R : ℝ := Real.sqrt (Complex.normSq (F.b v₂))
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hb2_ne)
      let u : ℂ := star (F.b v₂) / (R : ℂ)
      have hu : u * star u = 1 := by
        dsimp only [u]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
        have hM : (starRingEnd ℂ) (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj _
        have hRsq : (R : ℂ) * (R : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₂))
        rw [div_mul_div_comm, hM, hRsq, div_self (Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hb2_ne).ne')]
      have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at hu; exact zero_ne_one hu
      have hu_inv : star u * u = 1 := by rw [mul_comm, hu]
      let G := phaseRotateB F u hu
      have hGb1 : G.b v₁ = 0 := by change u * F.b v₁ = 0; rw [hb1, mul_zero]
      have hGb2 : G.b v₂ = (R : ℂ) := by
        change u * F.b v₂ = (R : ℂ); dsimp only [u]
        have hM : star (F.b v₂) * F.b v₂ = (Complex.normSq (F.b v₂) : ℂ) := by
          rw [mul_comm, Complex.star_def]; exact Complex.mul_conj _
        have hRsq : (R : ℂ) * (R : ℂ) = (Complex.normSq (F.b v₂) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Complex.normSq_nonneg (F.b v₂))
        rw [div_mul_eq_mul_div, hM, ← hRsq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]
      by_cases hb3_im : (G.b v₃).im = 0
      · -- Control B → unified into `IsR3InvolutionGraph` via `r3_controlB_comp_involution`!
        refine Or.inr (Or.inr (Or.inr ⟨⟨v₂, Or.inr hb2_ne⟩, ?_⟩))
        intro c i₀ j₀ hi₀ hj₀ hHij₀
        exact r3_controlB_comp_involution G v₁ v₂ v₃ hONB hc1 hc2 hc3 R hR_pos hGb1 hGb2 hb3_im c i₀ j₀ hi₀ hj₀ hHij₀
      · -- `(G.b v₃).im ≠ 0` → Subcase B2 impossible, so EVERY non-isolated `c` is Component-Wise Pure-Choi!
        obtain ⟨hGN1, hGN2, hGC12⟩ :=
          r3_rank1_B1_B2_commuting_normal G v₁ v₂ v₃ hONB hc1 hc2 R hR_pos hGb1 hGb2
        refine Or.inr (Or.inl ⟨v₁, v₂, v₃, hONB, hc1, hc2, hc3, Or.inr hb2_ne, ?_⟩)
        intro c i₀ j₀ hi₀ hj₀ hHij₀
        obtain ⟨hDK1_c, z₁G, hz₁G⟩ :=
          r3_rank1_comp_DK1_zero_DB1_const G v₁ v₂ v₃ hONB hc1 hc2 hGb1
            (by rw [hGb2]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne') c i₀ j₀ hi₀ hj₀ hHij₀
        rcases r3_rank1_subcaseB2_structure G v₁ v₂ v₃ hONB hc1 hc2 R hR_pos hGb1 hGb2
            c i₀ j₀ hi₀ hj₀ hHij₀ with ⟨hDK2_c, y₂, hy₂⟩ | ⟨_, hb3_0, _⟩
        · let α : (Qubit × B) → ℝ := fun i => (G.DB v₂ i).re / R
          let z₂G : ℂ := Complex.I * (y₂ : ℂ)
          have hAffG : ∀ i, compOf H G.hH_herm i = c →
              G.DB v₁ i = z₁G + G.b v₁ * (α i : ℂ) ∧ G.DB v₂ i = z₂G + G.b v₂ * (α i : ℂ) := by
            intro i hi
            refine ⟨by rw [hGb1, zero_mul, add_zero]; exact hz₁G i hi, ?_⟩
            rw [hGb2]; dsimp only [z₂G, α]
            have hRe : ((R : ℂ) * (((G.DB v₂ i).re / R : ℝ) : ℂ)) = ((G.DB v₂ i).re : ℂ) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne']
            rw [hRe]; apply Complex.ext <;> simp [hy₂ i hi]
          obtain ⟨κ₃, z₃G, lam₀, lam₁, h3G, hNe, hQuad, hDich⟩ :=
            r3_commuting_B_comp_dichotomy G v₁ v₂ v₃ hONB hc1 hc2 hGN1 hGN2 hGC12
              (Or.inr (by rw [hGb2]; exact Complex.ofReal_ne_zero.mpr hR_pos.ne'))
              c i₀ j₀ hi₀ hj₀ hHij₀ hDK1_c hDK2_c z₁G z₂G α hAffG
          rcases hDich with ⟨hc3G, hκ3_0, hAE_inL⟩ | ⟨hc3_ne, _⟩
          · have hUnDB : ∀ v i, F.DB v i = star u * G.DB v i := fun v i => by
              change F.DB v i = star u * (u * F.DB v i); rw [← mul_assoc, hu_inv, one_mul]
            have hUnb : ∀ v, F.b v = star u * G.b v := fun v => by
              change F.b v = star u * (u * F.b v); rw [← mul_assoc, hu_inv, one_mul]
            refine ⟨star u * z₁G, star u * z₂G, star u * z₃G, lam₀, lam₁, α, ?_, hNe, hQuad, hAE_inL⟩
            intro i hi
            refine ⟨hDK1_c i hi, hDK2_c i hi, ?_, ?_, ?_, ?_⟩
            · have h := (h3G i hi).1; rw [hκ3_0, hc3G] at h; simpa using h
            · rw [hUnDB v₁ i, hUnb v₁, (hAffG i hi).1]; ring
            · rw [hUnDB v₂ i, hUnb v₂, (hAffG i hi).2]; ring
            · rw [hUnDB v₃ i, hUnb v₃, (h3G i hi).2]; ring
          · exact (hc3_ne hc3).elim
        · exact (hb3_im hb3_0).elim
  · -- Case 3 (Rank 2: `(F.b v₁ * star (F.b v₂)).im ≠ 0`)!
    have hb1_ne : F.b v₁ ≠ 0 := fun h => hR2 (by simp [h])
    by_cases hc3 : F.cK v₃ ≠ 0
    · exact Or.inr (Or.inr (Or.inl (Or.inl
        (isR3ControlDFamily_of_cK3_ne_and_bP_ne F v₁ v₂ v₃ hONB hc1 hc2 hc3 (Or.inl hb1_ne)))))
    · push_neg at hc3
      obtain ⟨hAff_all, hB1n, hB2n, hB12c⟩ :=
        r3_rank2_B1_B2_affine_and_commuting_normal F v₁ v₂ v₃ hONB hc1 hc2 hR2
      refine Or.inr (Or.inl ⟨v₁, v₂, v₃, hONB, hc1, hc2, hc3, Or.inl hb1_ne, ?_⟩)
      intro c i₀ j₀ hi₀ hj₀ hHij₀
      obtain ⟨z₁, z₂, α, hAff⟩ := hAff_all c i₀ j₀ hi₀ hj₀ hHij₀
      have hDK0 : ∀ i, compOf H hH i = c → F.DK v₁ i = 0 ∧ F.DK v₂ i = 0 := fun i hi => by
        obtain ⟨j, hij, hHij⟩ := exists_neighbor_of_comp_edge hH hDiag hi₀ hj₀ hHij₀ i hi
        exact r3_rank2_kill_Splus F v₁ v₂ v₃ hONB hc1 hc2 hR2 i j hij hHij
      obtain ⟨κ₃, z₃, lam₀, lam₁, h3, hNe, hQuad, hDich⟩ :=
        r3_commuting_B_comp_dichotomy F v₁ v₂ v₃ hONB hc1 hc2 hB1n hB2n hB12c (Or.inl hb1_ne)
          c i₀ j₀ hi₀ hj₀ hHij₀ (fun i hi => (hDK0 i hi).1) (fun i hi => (hDK0 i hi).2) z₁ z₂ α hAff
      rcases hDich with ⟨_, hκ3_0, hAE_inL⟩ | ⟨hc3_ne, _⟩
      · refine ⟨z₁, z₂, z₃, lam₀, lam₁, α, ?_, hNe, hQuad, hAE_inL⟩
        intro i hi
        refine ⟨(hDK0 i hi).1, (hDK0 i hi).2, ?_, (hAff i hi).1, (hAff i hi).2, (h3 i hi).2⟩
        have h := (h3 i hi).1; rw [hκ3_0, hc3] at h; simpa using h
      · exact (hc3_ne hc3).elim

end MasterOneSiteClassificationComplete

/-! ### Section 2: Universal Two-Projector Factorization & `|c| ≤ 2` Kill for ALL Active Pure-Choi Gates (Equatorial & Tilted) -/

section R3PureChoiKillGe3

private lemma vec3Cross_self_r3 (v : Fin 3 → ℝ) : vec3Cross v v = 0 := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> simp [vec3Cross] <;> ring

private lemma vec3Cross_anticomm_r3 (u v : Fin 3 → ℝ) : vec3Cross u v = -vec3Cross v u := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;> simp [vec3Cross] <;> ring

/-- Explicit `SU(2)` unitary mapping an oriented orthonormal frame `(w₁, w₂, w₃)` in `ℝ³`
to `(pauliX, pauliY, pauliZ)` via `Uᴴ * pauliVec w_k * U = pauli_{X,Y,Z}` (zero spectral theorem!). -/
theorem su2_of_orientedONB (w₁ w₂ w₃ : Fin 3 → ℝ) (hONB : IsOrientedONB w₁ w₂ w₃) :
    ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * pauliVec w₁ * U = pauliX ∧
      Uᴴ * pauliVec w₂ * U = pauliY ∧
      Uᴴ * pauliVec w₃ * U = pauliZ := by
  -- Step 1: Explicit unit `+1`-eigenvector `ψ₀` of `pauliVec w₃`!
  have hw3_norm : w₃ 0 ^ 2 + w₃ 1 ^ 2 + w₃ 2 ^ 2 = 1 := by
    have h := hONB.2.2.1; simp only [vec3Dot] at h; linarith
  have hExPsi0 : ∃ ψ₀ : Qubit → ℂ, star ψ₀ ⬝ᵥ ψ₀ = 1 ∧ (pauliVec w₃).mulVec ψ₀ = ψ₀ := by
    by_cases hneg : w₃ 2 = -1
    · have h01 : w₃ 0 = 0 ∧ w₃ 1 = 0 := by
        have hsum : w₃ 0 ^ 2 + w₃ 1 ^ 2 = 0 := by rw [hneg] at hw3_norm; linarith
        exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₃ 1)]) (sq_nonneg _)),
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₃ 0)]) (sq_nonneg _))⟩
      refine ⟨![0, 1], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_two]
      · ext a; fin_cases a <;>
          simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hneg, h01.1, h01.2]
    · have h1p_pos : 0 < 1 + w₃ 2 := by
        have hle : w₃ 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w₃ 0), sq_nonneg (w₃ 1)]
        have hge : -1 ≤ w₃ 2 := by nlinarith
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact (hneg heq.symm).elim
        · linarith
      let s : ℝ := Real.sqrt (2 * (1 + w₃ 2))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : s ^ 2 = 2 * (1 + w₃ 2) := Real.sq_sqrt (by linarith)
      let ψ₀ : Qubit → ℂ := fun a =>
        if a = 0 then (((1 + w₃ 2) / s : ℝ) : ℂ)
        else ((w₃ 0 : ℂ) + Complex.I * (w₃ 1 : ℂ)) / (s : ℂ)
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hNorm : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, ψ₀, ite_true, ite_false,
          one_ne_zero, Fin.isValue]
        simp only [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hNum : (1 + (w₃ 2 : ℂ)) * (1 + (w₃ 2 : ℂ)) +
            ((w₃ 0 : ℂ) + -Complex.I * (w₃ 1 : ℂ)) * ((w₃ 0 : ℂ) + Complex.I * (w₃ 1 : ℂ)) =
            ((2 * (1 + w₃ 2) : ℝ) : ℂ) := by
          have h1 : (w₃ 0 : ℂ) ^ 2 + (w₃ 1 : ℂ) ^ 2 + (w₃ 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hw3_norm
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          push_cast; linear_combination h1 - (w₃ 1 : ℂ) ^ 2 * hI
        have hS2 : (s : ℂ) * (s : ℂ) = ((2 * (1 + w₃ 2) : ℝ) : ℂ) := by
          have : s * s = 2 * (1 + w₃ 2) := by rw [← sq, hs_sq]
          exact_mod_cast this
        push_cast
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hNum, hS2,
          div_self (hS2 ▸ mul_ne_zero hsC hsC)]
      have hEig : (pauliVec w₃).mulVec ψ₀ = ψ₀ := by
        ext a
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have h1 : (w₃ 0 : ℂ) ^ 2 + (w₃ 1 : ℂ) ^ 2 + (w₃ 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hw3_norm
        have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliVec, pauliX, pauliY, pauliZ,
            Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, Fin.isValue, ψ₀, ite_true, ite_false, one_ne_zero]
          push_cast; field_simp [hsC]
          linear_combination h1 - (w₃ 1 : ℂ) ^ 2 * hI
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliVec, pauliX, pauliY, pauliZ,
            Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, Fin.isValue, ψ₀, ite_true, ite_false, one_ne_zero]
          push_cast; field_simp [hsC]; ring
      exact ⟨ψ₀, hNorm, hEig⟩
  obtain ⟨ψ₀, hψ0_n, hψ0_e⟩ := hExPsi0
  -- Step 2: Set `ψ₁ := (pauliVec w₁) *ᵥ ψ₀` and `U := [ψ₀ | ψ₁]`!
  let ψ₁ : Qubit → ℂ := (pauliVec w₁).mulVec ψ₀
  have hP1_sq : pauliVec w₁ * pauliVec w₁ = 1 := by
    rw [pauliVec_mul, hONB.1, vec3Cross_self_r3]; simp [pauliVec]
  have hP1_ψ1 : (pauliVec w₁).mulVec ψ₁ = ψ₀ := by
    simp only [ψ₁, Matrix.mulVec_mulVec, hP1_sq, Matrix.one_mulVec]
  have hP3_P1 : pauliVec w₃ * pauliVec w₁ = Complex.I • pauliVec w₂ := by
    have hC := isOrientedONB_cycle2 hONB
    rw [pauliVec_mul, hC.2.2.2.1, hC.2.2.2.2.2.2]; simp
  have hP1_P3 : pauliVec w₁ * pauliVec w₃ = -(Complex.I • pauliVec w₂) := by
    have hC := isOrientedONB_cycle2 hONB
    rw [pauliVec_mul, vec3Dot_comm, hC.2.2.2.1, vec3Cross_anticomm_r3, hC.2.2.2.2.2.2]
    ext a b; simp [pauliVec]; ring
  have hP3_ψ1 : (pauliVec w₃).mulVec ψ₁ = -ψ₁ := by
    simp only [ψ₁, Matrix.mulVec_mulVec]
    have hAnti : pauliVec w₃ * pauliVec w₁ = -(pauliVec w₁ * pauliVec w₃) := by
      rw [hP3_P1, hP1_P3, neg_neg]
    rw [hAnti, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hψ0_e]
  have hψ1_n : star ψ₁ ⬝ᵥ ψ₁ = 1 := by
    calc star ψ₁ ⬝ᵥ ψ₁
        = star ψ₀ ⬝ᵥ ((pauliVec w₁)ᴴ * pauliVec w₁).mulVec ψ₀ := by
            simp only [ψ₁, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star ψ₀ ⬝ᵥ ψ₀ := by rw [(pauliVec_herm w₁).eq, hP1_sq, Matrix.one_mulVec]
      _ = 1 := hψ0_n
  have hψ01 : star ψ₀ ⬝ᵥ ψ₁ = 0 := by
    have h1 : star ψ₀ ⬝ᵥ ψ₁ = star ψ₀ ⬝ᵥ ((pauliVec w₃).mulVec ψ₁) := by
      calc star ψ₀ ⬝ᵥ ψ₁
          = star ((pauliVec w₃).mulVec ψ₀) ⬝ᵥ ψ₁ := by rw [hψ0_e]
        _ = star ψ₀ ⬝ᵥ ((pauliVec w₃)ᴴ).mulVec ψ₁ := by
              simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        _ = star ψ₀ ⬝ᵥ (pauliVec w₃).mulVec ψ₁ := by rw [(pauliVec_herm w₃).eq]
    rw [hP3_ψ1, dotProduct_neg] at h1
    linear_combination h1 / 2
  have hψ10 : star ψ₁ ⬝ᵥ ψ₀ = 0 := by
    have h := congrArg star hψ01
    simpa [dotProduct, star_sum, star_mul', mul_comm] using h
  let U : CMatrix Qubit Qubit := fun r a => if a = 0 then ψ₀ r else ψ₁ r
  have hU_mulVec : ∀ (M : CMatrix Qubit Qubit) (a b : Qubit),
      (Uᴴ * M * U) a b = star (if a = 0 then ψ₀ else ψ₁) ⬝ᵥ M.mulVec (if b = 0 then ψ₀ else ψ₁) := by
    intro M a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, U, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> ring
  have hUL : Uᴴ * U = 1 := by
    ext a b
    have h := hU_mulVec 1 a b
    rw [Matrix.mul_one, Matrix.one_mulVec] at h
    rw [h]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [hψ0_n, hψ1_n, hψ01, hψ10]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hUX : Uᴴ * pauliVec w₁ * U = pauliX := by
    ext a b
    rw [hU_mulVec]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [ite_true, pauliX, Matrix.of_apply, Matrix.cons_val_zero]; exact hψ01
    · simp only [ite_true, ite_false, one_ne_zero, pauliX, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hP1_ψ1]; exact hψ0_n
    · simp only [ite_true, ite_false, one_ne_zero, pauliX, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; exact hψ1_n
    · simp only [ite_false, one_ne_zero, pauliX, Matrix.of_apply, Matrix.cons_val_one, hP1_ψ1]; exact hψ10
  have hUZ : Uᴴ * pauliVec w₃ * U = pauliZ := by
    ext a b
    rw [hU_mulVec]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [pauliZ, hψ0_e, hψ0_n]
    · simp [pauliZ, hP3_ψ1, dotProduct_neg, hψ01]
    · simp [pauliZ, hψ0_e, hψ10]
    · simp [pauliZ, hP3_ψ1, dotProduct_neg, hψ1_n]
  have hUY : Uᴴ * pauliVec w₂ * U = pauliY := by
    have hW2 : pauliVec w₂ = (-Complex.I) • (pauliVec w₃ * pauliVec w₁) := by
      rw [hP3_P1, smul_smul]; simp
    calc Uᴴ * pauliVec w₂ * U
        = (-Complex.I) • (Uᴴ * (pauliVec w₃ * pauliVec w₁) * U) := by
            rw [hW2, Matrix.mul_smul, Matrix.smul_mul]
      _ = (-Complex.I) • ((Uᴴ * pauliVec w₃ * U) * (Uᴴ * pauliVec w₁ * U)) := by
            congr 1; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc U Uᴴ, hUR, Matrix.one_mul]
      _ = (-Complex.I) • (pauliZ * pauliX) := by rw [hUZ, hUX]
      _ = pauliY := by rw [pauliZ_mul_pauliX, smul_smul]; simp
  exact ⟨U, hUL, hUR, hUX, hUY, hUZ⟩

/-- Every unital `*-homomorphism` `Φ : M_2(ℂ) → M_2(ℂ)` is inner: `∃ A` unitary with `Φ O = Aᴴ * O * A`. -/
theorem unitary_of_pauli_starHom (Φ : CMatrix Qubit Qubit → CMatrix Qubit Qubit)
    (hAdd : ∀ O₁ O₂, Φ (O₁ + O₂) = Φ O₁ + Φ O₂)
    (hSmul : ∀ (c : ℂ) O, Φ (c • O) = c • Φ O)
    (hMul : ∀ O₁ O₂, Φ (O₁ * O₂) = Φ O₁ * Φ O₂)
    (hOne : Φ 1 = 1)
    (hAdj : ∀ O, Φ Oᴴ = (Φ O)ᴴ) :
    ∃ A : CMatrix Qubit Qubit, Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧ ∀ O, Φ O = Aᴴ * O * A := by
  -- Helper: any `2×2` Hermitian `P` with `P² = 1` and `Tr(P) = 0` is `pauliVec w` with `‖w‖ = 1`!
  have hPauli_of_herm_inv : ∀ P : CMatrix Qubit Qubit, Pᴴ = P → P * P = 1 → Matrix.trace P = 0 →
      ∃ w : Fin 3 → ℝ, P = pauliVec w ∧ vec3Dot w w = 1 := by
    intro P hPh hP2 hPtr
    have h00_re : (P 0 0).im = 0 := by
      have h := congrFun (congrFun hPh 0) 0; simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have hi := congrArg Complex.im h; simp at hi; linarith
    have h11_eq : P 1 1 = -P 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hPtr
      linear_combination hPtr
    have h10_eq : P 1 0 = star (P 0 1) := by
      have h := congrFun (congrFun hPh 1) 0; simpa [Matrix.conjTranspose_apply] using h.symm
    let w : Fin 3 → ℝ := ![(P 0 1).re, -(P 0 1).im, (P 0 0).re]
    have hPeq : P = pauliVec w := by
      ext a b
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ, w, h00_re]
      · apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ, w]
      · rw [h10_eq]; apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ, w]
      · rw [h11_eq]; apply Complex.ext <;> simp [pauliVec, pauliX, pauliY, pauliZ, w, h00_re]
    have hwn : vec3Dot w w = 1 := by
      have h := congrFun (congrFun (hPeq ▸ hP2) 0) 0
      rw [pauliVec_mul, vec3Cross_self_r3] at h
      simp only [pauliVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, mul_one, Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, mul_zero] at h
      exact Complex.ofReal_eq_one.mp h
    exact ⟨w, hPeq, hwn⟩
  have hTr0_of_anti : ∀ (P Q : CMatrix Qubit Qubit), P * Q = -(Q * P) → Q * Q = 1 → Matrix.trace P = 0 := by
    intro P Q hAnti hQ2
    have h1 : Matrix.trace P = Matrix.trace (Q * P * Q) := by
      calc Matrix.trace P = Matrix.trace (P * (Q * Q)) := by rw [hQ2, Matrix.mul_one]
        _ = Matrix.trace ((P * Q) * Q) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Q * (P * Q)) := Matrix.trace_mul_comm (P * Q) Q
        _ = Matrix.trace (Q * P * Q) := by rw [Matrix.mul_assoc]
    have h2 : Q * P * Q = -P := by
      rw [Matrix.mul_assoc, hAnti, Matrix.mul_neg, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
    rw [h2, Matrix.trace_neg] at h1
    linear_combination h1 / 2
  have hPX_h : (Φ pauliX)ᴴ = Φ pauliX := by rw [← hAdj, pauliX_herm.eq]
  have hPY_h : (Φ pauliY)ᴴ = Φ pauliY := by rw [← hAdj, pauliY_herm.eq]
  have hPZ_h : (Φ pauliZ)ᴴ = Φ pauliZ := by rw [← hAdj, pauliZ_herm.eq]
  have hPX_sq : Φ pauliX * Φ pauliX = 1 := by rw [← hMul, pauliX_mul_pauliX, hOne]
  have hPY_sq : Φ pauliY * Φ pauliY = 1 := by rw [← hMul, pauliY_mul_pauliY, hOne]
  have hPZ_sq : Φ pauliZ * Φ pauliZ = 1 := by rw [← hMul, pauliZ_mul_pauliZ, hOne]
  have hXY : Φ pauliX * Φ pauliY = Complex.I • Φ pauliZ := by rw [← hMul, pauliX_mul_pauliY, hSmul]
  have hYX : Φ pauliY * Φ pauliX = (-Complex.I) • Φ pauliZ := by rw [← hMul, pauliY_mul_pauliX, hSmul]
  have hYZ : Φ pauliY * Φ pauliZ = Complex.I • Φ pauliX := by rw [← hMul, pauliY_mul_pauliZ, hSmul]
  have hZY : Φ pauliZ * Φ pauliY = (-Complex.I) • Φ pauliX := by rw [← hMul, pauliZ_mul_pauliY, hSmul]
  have hZX : Φ pauliZ * Φ pauliX = Complex.I • Φ pauliY := by rw [← hMul, pauliZ_mul_pauliX, hSmul]
  have hXZ : Φ pauliX * Φ pauliZ = (-Complex.I) • Φ pauliY := by rw [← hMul, pauliX_mul_pauliZ, hSmul]
  obtain ⟨w₁, hw₁, hw1n⟩ := hPauli_of_herm_inv (Φ pauliX) hPX_h hPX_sq
    (hTr0_of_anti _ _ (by rw [hXY, hYX, neg_smul, neg_neg]) hPY_sq)
  obtain ⟨w₂, hw₂, hw2n⟩ := hPauli_of_herm_inv (Φ pauliY) hPY_h hPY_sq
    (hTr0_of_anti _ _ (by rw [hYZ, hZY, neg_smul, neg_neg]) hPZ_sq)
  obtain ⟨w₃, hw₃, hw3n⟩ := hPauli_of_herm_inv (Φ pauliZ) hPZ_h hPZ_sq
    (hTr0_of_anti _ _ (by rw [hZX, hXZ, neg_smul, neg_neg]) hPX_sq)
  have hDot0_of_anti : ∀ u v : Fin 3 → ℝ, pauliVec u * pauliVec v = -(pauliVec v * pauliVec u) →
      vec3Dot u v = 0 := by
    intro u v hA
    have hSum : pauliVec u * pauliVec v + pauliVec v * pauliVec u = 0 := by rw [hA, neg_add_cancel]
    rw [pauliVec_mul, pauliVec_mul, vec3Dot_comm v u, vec3Cross_anticomm_r3 v u] at hSum
    have h0 := congrFun (congrFun hSum 0) 0
    have h1 := congrFun (congrFun hSum 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true, mul_one,
      Matrix.zero_apply, pauliVec, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.neg_apply] at h0 h1
    have h2 : ((2 * vec3Dot u v : ℝ) : ℂ) = 0 := by push_cast; linear_combination (h0 + h1) / 2
    linarith [Complex.ofReal_eq_zero.mp h2]
  have h12 : vec3Dot w₁ w₂ = 0 := hDot0_of_anti w₁ w₂ (by rw [← hw₁, ← hw₂, hXY, hYX, neg_smul, neg_neg])
  have h13 : vec3Dot w₁ w₃ = 0 := hDot0_of_anti w₁ w₃ (by rw [← hw₁, ← hw₃, hXZ, hZX, neg_smul])
  have h23 : vec3Dot w₂ w₃ = 0 := hDot0_of_anti w₂ w₃ (by rw [← hw₂, ← hw₃, hYZ, hZY, neg_smul, neg_neg])
  have hCross12 : w₃ = vec3Cross w₁ w₂ := by
    have h := hXY; rw [hw₁, hw₂, hw₃, pauliVec_mul, h12, Complex.ofReal_zero, zero_smul, zero_add] at h
    have hEq : pauliVec (vec3Cross w₁ w₂) = pauliVec w₃ := by
      ext a b; have hab := congrFun (congrFun h a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at hab
      exact mul_left_cancel₀ Complex.I_ne_zero hab
    have h00 := congrFun (congrFun hEq 0) 0
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [pauliVec, pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h00 h01
    ext k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · have := congrArg Complex.re h01; simpa using this.symm
    · have := congrArg Complex.im h01; simp at this; linarith
    · have := congrArg Complex.re h00; simpa using this.symm
  obtain ⟨U, hUL, hUR, hUX, hUY, hUZ⟩ := su2_of_orientedONB w₁ w₂ w₃ ⟨hw1n, hw2n, hw3n, h12, h13, h23, hCross12⟩
  refine ⟨Uᴴ, by rwa [Matrix.conjTranspose_conjTranspose], by rwa [Matrix.conjTranspose_conjTranspose], ?_⟩
  intro O
  rw [Matrix.conjTranspose_conjTranspose]
  have hO : O = ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
      ((O 0 1 + O 1 0) / 2) • pauliX +
      (Complex.I * (O 0 1 - O 1 0) / 2) • pauliY +
      ((O 0 0 - O 1 1) / 2) • pauliZ := by
    ext a b
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hU_pauli : U * pauliX * Uᴴ = Φ pauliX ∧ U * pauliY * Uᴴ = Φ pauliY ∧ U * pauliZ * Uᴴ = Φ pauliZ := by
    refine ⟨?_, ?_, ?_⟩
    · calc U * pauliX * Uᴴ = U * (Uᴴ * pauliVec w₁ * U) * Uᴴ := by rw [hUX]
        _ = (U * Uᴴ) * pauliVec w₁ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Φ pauliX := by rw [hUR, Matrix.one_mul, Matrix.mul_one, hw₁]
    · calc U * pauliY * Uᴴ = U * (Uᴴ * pauliVec w₂ * U) * Uᴴ := by rw [hUY]
        _ = (U * Uᴴ) * pauliVec w₂ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Φ pauliY := by rw [hUR, Matrix.one_mul, Matrix.mul_one, hw₂]
    · calc U * pauliZ * Uᴴ = U * (Uᴴ * pauliVec w₃ * U) * Uᴴ := by rw [hUZ]
        _ = (U * Uᴴ) * pauliVec w₃ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Φ pauliZ := by rw [hUR, Matrix.one_mul, Matrix.mul_one, hw₃]
  rw [hO]
  simp only [hAdd, hSmul, hOne, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hUR, hU_pauli.1, hU_pauli.2.1, hU_pauli.2.2]

/-- **15-Line Universal Schur-Lemma Two-Projector Factorization on Component `J`:**
If `g` is unitary and on a component `J := {k : M // compOf H hH k = c}`,
`(gᴴ * (O ⊗ₖ 1_M) * g)|_{Qubit × J} = (A_+ᴴ O A_+) ⊗ P_+ + (A_-ᴴ O A_-) ⊗ P_-` for all `O`,
then there is an exact isometry `V_J : Matrix M J ℂ` (`V_Jᴴ * V_J = 1_J`) such that
`g (r, m) (a, j.1) = ∑ k : J, V_J m k * (A_+ r a * P_+ k j + A_- r a * P_- k j)`! -/
theorem two_projector_isometry_factorization {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} {hH : H.IsHermitian} (c : GraphComp H hH)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (G_J : CMatrix {k : M // compOf H hH k = c} {k : M // compOf H hH k = c})
    (hG_h : G_J.IsHermitian) (hG_sq : G_J * G_J = 1)
    (Ap Am : CMatrix Qubit Qubit)
    (hApL : Apᴴ * Ap = 1) (hApR : Ap * Apᴴ = 1)
    (hAmL : Amᴴ * Am = 1) (hAmR : Am * Amᴴ = 1)
    (hHeis : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (j1 j2 : {k : M // compOf H hH k = c}),
      let Pp := (1 / 2 : ℂ) • (1 + G_J)
      let Pm := (1 / 2 : ℂ) • (1 - G_J)
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        (Apᴴ * O * Ap) a1 a2 * Pp j1 j2 + (Amᴴ * O * Am) a1 a2 * Pm j1 j2) :
    ∃ V_J : Matrix M {k : M // compOf H hH k = c} ℂ,
      V_Jᴴ * V_J = 1 ∧
      ∀ (r a : Qubit) (m : M) (j : {k : M // compOf H hH k = c}),
        let Pp := (1 / 2 : ℂ) • (1 + G_J)
        let Pm := (1 / 2 : ℂ) • (1 - G_J)
        g (r, m) (a, j.1) = ∑ k, V_J m k * (Ap r a * Pp k j + Am r a * Pm k j) := by
  let J := {k : M // compOf H hH k = c}
  let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G_J)
  let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G_J)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG_sq]
    ext a b; simp; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG_sq]
    ext a b; simp; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG_sq]
    ext a b; simp; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG_sq]
    ext a b; simp; ring
  have hPsum : Pp + Pm = 1 := by ext a b; simp [Pp, Pm]; ring
  let g_J : Matrix (Qubit × M) (Qubit × J) ℂ := fun p q => g p (q.1, q.2.1)
  let C_J : CMatrix (Qubit × J) (Qubit × J) := Ap ⊗ₖ Pp + Am ⊗ₖ Pm
  have hC_adj : C_Jᴴ = Apᴴ ⊗ₖ Pp + Amᴴ ⊗ₖ Pm := by
    simp only [C_J, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, hPp_h, hPm_h]
  have hC_L : C_Jᴴ * C_J = 1 := by
    rw [hC_adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hApL, hAmL, hPp_sq, hPm_sq, hPpPm, hPmPp]
    ext ⟨a1, j1⟩ ⟨a2, j2⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, mul_zero,
      add_zero, zero_add, Matrix.one_apply]
    have hP := congrFun (congrFun hPsum j1) j2
    simp only [Matrix.add_apply, Matrix.one_apply] at hP
    by_cases ha : a1 = a2
    · subst ha; simp [hP]
    · simp [ha]
  have hC_R : C_J * C_Jᴴ = 1 := mul_eq_one_comm.mp hC_L
  have hgJ_L : g_Jᴴ * g_J = 1 := by
    ext ⟨a1, j1⟩ ⟨a2, j2⟩
    have h := congrFun (congrFun hgl (a1, j1.1)) (a2, j2.1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, g_J, Matrix.one_apply, Prod.mk.injEq] at h ⊢
    rw [h]; by_cases ha : a1 = a2 <;> by_cases hj : j1 = j2 <;> simp [ha, hj, Subtype.coe_injective.ne]
  let W : Matrix (Qubit × M) (Qubit × J) ℂ := g_J * C_Jᴴ
  have hKZ : ∀ A : CMatrix Qubit Qubit, A ⊗ₖ (0 : CMatrix J J) = 0 := fun A => by
    ext ⟨a1, j1⟩ ⟨a2, j2⟩; simp [Matrix.kroneckerMap_apply]
  have hW_heis : ∀ O : CMatrix Qubit Qubit, Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W = O ⊗ₖ (1 : CMatrix J J) := by
    intro O
    have hgJ_O : g_Jᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g_J = (Apᴴ * O * Ap) ⊗ₖ Pp + (Amᴴ * O * Am) ⊗ₖ Pm := by
      ext ⟨a1, j1⟩ ⟨a2, j2⟩
      have h := hHeis O a1 a2 j1 j2
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Pp, Pm]
      simpa [g_J, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    calc Wᴴ * (O ⊗ₖ (1 : CMatrix M M)) * W
        = C_J * (g_Jᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g_J) * C_Jᴴ := by
            simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Ap ⊗ₖ Pp + Am ⊗ₖ Pm) * ((Apᴴ * O * Ap) ⊗ₖ Pp + (Amᴴ * O * Am) ⊗ₖ Pm) *
            (Apᴴ ⊗ₖ Pp + Amᴴ ⊗ₖ Pm) := by rw [hgJ_O, hC_adj]
      _ = ((Ap * (Apᴴ * O * Ap)) ⊗ₖ Pp + (Am * (Amᴴ * O * Am)) ⊗ₖ Pm) * (Apᴴ ⊗ₖ Pp + Amᴴ ⊗ₖ Pm) := by
            congr 1
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
              hPp_sq, hPm_sq, hPpPm, hPmPp, hKZ, add_zero, zero_add]
      _ = (Ap * (Apᴴ * O * Ap) * Apᴴ) ⊗ₖ Pp + (Am * (Amᴴ * O * Am) * Amᴴ) ⊗ₖ Pm := by
            simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
              hPp_sq, hPm_sq, hPpPm, hPmPp, hKZ, add_zero, zero_add]
      _ = O ⊗ₖ Pp + O ⊗ₖ Pm := by
            have h1 : Ap * (Apᴴ * O * Ap) * Apᴴ = O := by
              calc Ap * (Apᴴ * O * Ap) * Apᴴ = (Ap * Apᴴ) * O * (Ap * Apᴴ) := by simp only [Matrix.mul_assoc]
                _ = O := by rw [hApR, Matrix.one_mul, Matrix.mul_one]
            have h2 : Am * (Amᴴ * O * Am) * Amᴴ = O := by
              calc Am * (Amᴴ * O * Am) * Amᴴ = (Am * Amᴴ) * O * (Am * Amᴴ) := by simp only [Matrix.mul_assoc]
                _ = O := by rw [hAmR, Matrix.one_mul, Matrix.mul_one]
            rw [h1, h2]
      _ = O ⊗ₖ (1 : CMatrix J J) := by
            ext ⟨a1, j1⟩ ⟨a2, j2⟩
            have hP := congrFun (congrFun hPsum j1) j2
            simp only [Matrix.add_apply, Matrix.kroneckerMap_apply] at hP ⊢
            rw [← mul_add, hP]
  -- Commutation with Hermitian `O`: `Δᴴ * Δ = 0 → Δ = 0`!
  have hW_comm : ∀ O : CMatrix Qubit Qubit, Oᴴ = O →
      (O ⊗ₖ (1 : CMatrix M M)) * W = W * (O ⊗ₖ (1 : CMatrix J J)) := by
    intro O hOh
    let OM := O ⊗ₖ (1 : CMatrix M M)
    let OJ := O ⊗ₖ (1 : CMatrix J J)
    let Δ := OM * W - W * OJ
    have hOMh : OMᴴ = OM := by
      simp only [OM, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hOh]
    have hOJh : OJᴴ = OJ := by
      simp only [OJ, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hOh]
    have hWL : Wᴴ * W = 1 := by
      have h := hW_heis 1
      rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
    have hΔ2 : Δᴴ * Δ = 0 := by
      have hT1 : Wᴴ * OM * OM * W = OJ * OJ := by
        have hOM2 : OM * OM = (O * O) ⊗ₖ (1 : CMatrix M M) := by
          simp only [OM, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hOJ2 : OJ * OJ = (O * O) ⊗ₖ (1 : CMatrix J J) := by
          simp only [OJ, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        calc Wᴴ * OM * OM * W = Wᴴ * (OM * OM) * W := by simp only [Matrix.mul_assoc]
          _ = OJ * OJ := by rw [hOM2, hW_heis (O * O), hOJ2]
      calc Δᴴ * Δ
          = (Wᴴ * OM - OJ * Wᴴ) * (OM * W - W * OJ) := by
              simp only [Δ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hOMh, hOJh]
        _ = Wᴴ * OM * OM * W - Wᴴ * OM * W * OJ - OJ * (Wᴴ * OM * W) + OJ * (Wᴴ * W) * OJ := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
              ext a b; simp; ring
        _ = OJ * OJ - OJ * OJ - OJ * OJ + OJ * OJ := by
              rw [hT1, hW_heis O, hWL, Matrix.mul_one]
        _ = 0 := by ext a b; simp
    have hΔ0 : Δ = 0 := by
      ext p q
      have h0 := congrFun (congrFun hΔ2 q) q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at h0
      have hRe := congrArg Complex.re h0
      rw [Complex.re_sum, Complex.zero_re] at hRe
      have hNN : ∀ r : Qubit × M, 0 ≤ (star (Δ r q) * Δ r q).re := fun r => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hNN r)).mp hRe p (Finset.mem_univ p)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hp
      exact Complex.normSq_eq_zero.mp hp
    exact sub_eq_zero.mp hΔ0
  have hCZ := hW_comm pauliZ pauliZ_herm.eq
  have hCX := hW_comm pauliX pauliX_herm.eq
  let V_J : Matrix M J ℂ := fun m j => W (0, m) (0, j)
  have hW_eq : ∀ (r a : Qubit) (m : M) (j : J), W (r, m) (a, j) = if r = a then V_J m j else 0 := by
    intro r a m j
    have hL : ∀ (O : CMatrix Qubit Qubit) (r a : Qubit) (m : M) (j : J),
        ((O ⊗ₖ (1 : CMatrix M M)) * W) (r, m) (a, j) = ∑ x : Qubit, O r x * W (x, m) (a, j) := by
      intro O r a m j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]
      · intro y _ hy; simp [Matrix.kroneckerMap_apply, Ne.symm hy]
      · intro h0; exact (h0 (Finset.mem_univ m)).elim
    have hR : ∀ (O : CMatrix Qubit Qubit) (r a : Qubit) (m : M) (j : J),
        (W * (O ⊗ₖ (1 : CMatrix J J))) (r, m) (a, j) = ∑ x : Qubit, W (r, m) (x, j) * O x a := by
      intro O r a m j
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.kroneckerMap_apply]
      · intro y _ hy; simp [Matrix.kroneckerMap_apply, hy]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases hr with rfl | rfl <;> rcases ha with rfl | rfl
    · simp [V_J]
    · have h := congrFun (congrFun hCZ (0, m)) (1, j)
      rw [hL, hR] at h; simp [Fin.sum_univ_two, pauliZ] at h ⊢; linear_combination h / 2
    · have h := congrFun (congrFun hCZ (1, m)) (0, j)
      rw [hL, hR] at h; simp [Fin.sum_univ_two, pauliZ] at h ⊢; linear_combination -h / 2
    · have h := congrFun (congrFun hCX (0, m)) (1, j)
      rw [hL, hR] at h; simp [Fin.sum_univ_two, pauliX] at h ⊢; exact h
  refine ⟨V_J, ?_, ?_⟩
  · ext j1 j2
    have hWL : Wᴴ * W = 1 := by
      have h := hW_heis 1
      rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
    have h := congrFun (congrFun hWL (0, j1)) (0, j2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp only [Matrix.conjTranspose_apply, hW_eq, ite_true, ite_false, one_ne_zero, star_zero,
      zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · intro r a m j
    have hg_eq : g_J = W * C_J := by simp only [W, Matrix.mul_assoc, hC_L, Matrix.mul_one]
    have h := congrFun (congrFun hg_eq (r, m)) (a, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single r] at h
    · dsimp only
      refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
      simp only [hW_eq, ite_true, C_J, Pp, Pm, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul]
    · intro x _ hx; refine Finset.sum_eq_zero fun k _ => ?_; simp [hW_eq, Ne.symm hx]
    · intro h0; exact (h0 (Finset.mem_univ r)).elim

/-- **20-Line Strict Cauchy-Schwarz Bound under Positive-Definite `ρ_A`:**
If `ρ` is `2×2` Hermitian positive definite with `Tr(ρ) = 1` and `Ap, Am` are `2×2` unitaries with
`∀ μ : ℂ, Apᴴ * Am ≠ μ • 1`, then `‖Matrix.trace (ρ * (Apᴴ * Am))‖ < 1`! -/
theorem strict_cauchy_schwarz_of_posDef (ρ : CMatrix Qubit Qubit)
    (hρ_h : ρ.IsHermitian) (hρ_tr : Matrix.trace ρ = 1)
    (hρ_pd : ∀ v : Qubit → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ ρ.mulVec v).re)
    (Ap Am : CMatrix Qubit Qubit)
    (_hApL : Apᴴ * Ap = 1) (hApR : Ap * Apᴴ = 1)
    (hAmL : Amᴴ * Am = 1) (_hAmR : Am * Amᴴ = 1)
    (hNonScalar : ∀ μ : ℂ, Apᴴ * Am ≠ μ • 1) :
    ‖Matrix.trace (ρ * (Apᴴ * Am))‖ < 1 := by
  let U := Apᴴ * Am
  have hUL : Uᴴ * U = 1 := by
    calc Uᴴ * U = Amᴴ * (Ap * Apᴴ) * Am := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hApR, Matrix.mul_one, hAmL]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  let γ : ℂ := Matrix.trace (ρ * U)
  by_contra hGe
  push_neg at hGe
  change 1 ≤ ‖γ‖ at hGe
  have hγ_ne : γ ≠ 0 := fun h => by rw [h, norm_zero] at hGe; linarith
  let α : ℂ := γ / (‖γ‖ : ℂ)
  have hα_n : star α * α = 1 := by
    dsimp only [α]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
    push_cast
    exact div_self (mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne)))
  have hα_γ : star α * γ = (‖γ‖ : ℂ) := by
    dsimp only [α]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
    push_cast
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ_ne))
  let M := U - α • (1 : CMatrix Qubit Qubit)
  have hM_ne : M ≠ 0 := sub_ne_zero.mpr (hNonScalar α)
  -- `Tr(ρ * Mᴴ * M) = 2 - 2 ‖γ‖ ≤ 0`!
  have hTr_le : (Matrix.trace (M * ρ * Mᴴ)).re ≤ 0 := by
    have hEq1 : Matrix.trace (M * ρ * Mᴴ) = Matrix.trace (ρ * (Mᴴ * M)) := by
      calc Matrix.trace (M * ρ * Mᴴ) = Matrix.trace (Mᴴ * (M * ρ)) := Matrix.trace_mul_comm (M * ρ) Mᴴ
        _ = Matrix.trace ((Mᴴ * M) * ρ) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (ρ * (Mᴴ * M)) := Matrix.trace_mul_comm _ _
    have hMM : Mᴴ * M = (2 : ℂ) • (1 : CMatrix Qubit Qubit) - star α • U - α • Uᴴ := by
      simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hUL]
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (1 : CMatrix Qubit Qubit) a b * hα_n
    have hTrUH : Matrix.trace (ρ * Uᴴ) = star γ := by
      have h1 : (ρ * Uᴴ)ᴴ = U * ρ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ_h.eq]
      have h2 := congrArg Matrix.trace h1
      rw [Matrix.trace_conjTranspose, Matrix.trace_mul_comm U ρ] at h2
      simpa [γ] using congrArg star h2
    have hVal : Matrix.trace (M * ρ * Mᴴ) = (2 : ℂ) - star α * γ - α * star γ := by
      rw [hEq1, hMM, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, hρ_tr, hTrUH]
      simp [γ]
    have hVal2 : Matrix.trace (M * ρ * Mᴴ) = ((2 - 2 * ‖γ‖ : ℝ) : ℂ) := by
      rw [hVal, hα_γ]
      have hConj : α * star γ = (‖γ‖ : ℂ) := by
        have h := congrArg star hα_γ
        simpa [star_mul', mul_comm] using h
      rw [hConj]; push_cast; ring
    rw [hVal2, Complex.ofReal_re]; linarith
  -- Meanwhile `Tr(M * ρ * Mᴴ) = ∑ a, (Mᴴ e_a)ᴴ ρ (Mᴴ e_a) > 0`!
  have hTr_pos : 0 < (Matrix.trace (M * ρ * Mᴴ)).re := by
    have hSum : (Matrix.trace (M * ρ * Mᴴ)).re =
        ∑ a : Qubit, (star (Mᴴ.mulVec (Pi.single a (1 : ℂ))) ⬝ᵥ ρ.mulVec (Mᴴ.mulVec (Pi.single a (1 : ℂ)))).re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      have hSimp1 : ∀ c : Qubit, ∑ x : Qubit, star (M x c) * (Pi.single a (1 : ℂ) : Qubit → ℂ) x = star (M a c) := by
        intro c; rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
        · intro h0; exact (h0 (Finset.mem_univ a)).elim
      have hSimp2 : ∀ c : Qubit, ∑ x : Qubit, M x c * star ((Pi.single a (1 : ℂ) : Qubit → ℂ) x) = M a c := by
        intro c; rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
        · intro h0; exact (h0 (Finset.mem_univ a)).elim
      simp_rw [hSimp1, hSimp2]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hSum]
    have hNN : ∀ a : Qubit, 0 ≤ (star (Mᴴ.mulVec (Pi.single a (1 : ℂ))) ⬝ᵥ ρ.mulVec (Mᴴ.mulVec (Pi.single a (1 : ℂ)))).re := by
      intro a
      by_cases hv : Mᴴ.mulVec (Pi.single a (1 : ℂ)) = 0
      · rw [hv, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
      · exact (hρ_pd _ hv).le
    have hEx : ∃ a b : Qubit, M a b ≠ 0 := by
      by_contra hAll; push_neg at hAll; exact hM_ne (by ext a b; exact hAll a b)
    obtain ⟨a0, b0, hab0⟩ := hEx
    have hv0 : Mᴴ.mulVec (Pi.single a0 1) ≠ 0 := by
      intro h0
      have hb := congrFun h0 b0
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at hb
      rw [Finset.sum_eq_single a0] at hb
      · simp only [Pi.single_eq_same, mul_one] at hb
        exact hab0 (star_eq_zero.mp hb)
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact (h (Finset.mem_univ a0)).elim
    exact lt_of_lt_of_le (hρ_pd _ hv0)
      (Finset.single_le_sum (fun a _ => hNN a) (Finset.mem_univ a0))
  linarith

/-- Helper for `r3_pureChoi_core_kill_ge3`: when `2 ≤ finrank (range Pm)` on connected `|J| ≥ 3`,
the two-projector compressed-effect constraints in `L_ℝ(H_J)` yield `False`! -/
private lemma r3_pureChoi_core_kill_ge3_aux {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    (hCard : 3 ≤ Fintype.card J)
    (H_J : CMatrix J J) (hH_herm : H_J.IsHermitian)
    (hConn : IsConnectedGraph H_J)
    (w : ι → J → ℂ)
    (hw_complete : ∀ i j : J, ∑ k : ι, w k i * star (w k j) = if i = j then 1 else 0)
    (G : CMatrix J J) (hGherm : G.IsHermitian) (hG2 : G * G = 1)
    (s : ℝ) (hs : s ≠ 0) (hGoff : ∀ i j : J, i ≠ j → G i j = (s : ℂ) * H_J i j)
    (γ' : ℂ) (hγ' : ‖γ'‖ < 1)
    (hInL : ∀ k : ι,
      let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G)
      let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G)
      let u : J → ℂ := Pp.mulVec (w k)
      let z : J → ℂ := Pm.mulVec (w k)
      let Mk : CMatrix J J := fun i j =>
        u i * star (u j) + z i * star (z j) + γ' * u i * star (z j) + star γ' * z i * star (u j)
      ∃ (Dk : J → ℝ) (ck : ℝ), Mk = Matrix.diagonal (fun i => (Dk i : ℂ)) + (ck : ℂ) • G)
    (hPm_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((1 / 2 : ℂ) • (1 - G))))) :
    False := by
  let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G)
  let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G)
  have hPp_herm : Pp.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hGherm.eq]; ext i j; simp
  have hPm_herm : Pm.IsHermitian := by
    rw [Matrix.IsHermitian]; simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hGherm.eq]; ext i j; simp
  have hPp_idem : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG2]; ext i j; simp; ring
  have hPm_idem : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG2]; ext i j; simp; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG2]; ext i j; simp; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG2]; ext i j; simp; ring
  have hPsum : Pp + Pm = 1 := by ext i j; simp [Pp, Pm]; ring
  have hG_eq : G = (2 : ℂ) • Pp - 1 := by ext i j; simp [Pp]
  have hPp_psd : Pp.PosSemidef := by
    have hEq : Pp = Ppᴴ * Pp := by rw [hPp_herm.eq, hPp_idem]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self Pp
  let u : ι → J → ℂ := fun k => Pp.mulVec (w k)
  let z : ι → J → ℂ := fun k => Pm.mulVec (w k)
  let Mk : ι → CMatrix J J := fun k i j =>
    u k i * star (u k j) + z k i * star (z k j) + γ' * u k i * star (z k j) + star γ' * z k i * star (u k j)
  choose Dk ck hMk_eq using hInL
  have hMk_quad : ∀ (k : ι) (x : J → ℂ),
      star x ⬝ᵥ (Mk k).mulVec x =
        star (star (u k) ⬝ᵥ x) * (star (u k) ⬝ᵥ x) +
        star (star (z k) ⬝ᵥ x) * (star (z k) ⬝ᵥ x) +
        γ' * star (star (u k) ⬝ᵥ x) * (star (z k) ⬝ᵥ x) +
        star γ' * star (star (z k) ⬝ᵥ x) * (star (u k) ⬝ᵥ x) := by
    intro k x
    have hFactor : ∀ (p q : J → ℂ),
        (∑ i : J, ∑ j : J, star (x i) * (p i * star (q j) * x j)) =
          star (star p ⬝ᵥ x) * (star q ⬝ᵥ x) := by
      intro p q
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hExpand : star x ⬝ᵥ (Mk k).mulVec x =
        (∑ i : J, ∑ j : J, star (x i) * (u k i * star (u k j) * x j)) +
        (∑ i : J, ∑ j : J, star (x i) * (z k i * star (z k j) * x j)) +
        (∑ i : J, ∑ j : J, star (x i) * (γ' * u k i * star (z k j) * x j)) +
        (∑ i : J, ∑ j : J, star (x i) * (star γ' * z k i * star (u k j) * x j)) := by
      simp only [dotProduct, Matrix.mulVec, Mk, Pi.star_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hExpand]
    have h1 := hFactor (u k) (u k)
    have h2 := hFactor (z k) (z k)
    have h3 : (∑ i : J, ∑ j : J, star (x i) * (γ' * u k i * star (z k j) * x j)) =
        γ' * star (star (u k) ⬝ᵥ x) * (star (z k) ⬝ᵥ x) := by
      rw [mul_assoc, ← hFactor (u k) (z k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h4 : (∑ i : J, ∑ j : J, star (x i) * (star γ' * z k i * star (u k j) * x j)) =
        star γ' * star (star (z k) ⬝ᵥ x) * (star (u k) ⬝ᵥ x) := by
      rw [mul_assoc, ← hFactor (z k) (u k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3, h4]
  have hMk_nonneg : ∀ (k : ι) (x : J → ℂ),
      0 ≤ (star x ⬝ᵥ (Mk k).mulVec x).re ∧
      ((star x ⬝ᵥ (Mk k).mulVec x).re = 0 → star (u k) ⬝ᵥ x = 0 ∧ star (z k) ⬝ᵥ x = 0) := by
    intro k x
    rw [hMk_quad k x]
    set a := star (u k) ⬝ᵥ x
    set b := star (z k) ⬝ᵥ x
    have hRe : (star a * a + star b * b + γ' * star a * b + star γ' * star b * a).re =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (γ' * star a * b).re := by
      have hA : (star a * a).re = ‖a‖ ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hB : (star b * b).re = ‖b‖ ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hConj : (star γ' * star b * a).re = (γ' * star a * b).re := by
        have hEq : star (γ' * star a * b) = star γ' * star b * a := by
          simp only [star_mul', star_star]; ring
        rw [← hEq, Complex.star_def, Complex.conj_re]
      simp only [Complex.add_re, hA, hB, hConj]; ring
    rw [hRe]
    have hCS : |(γ' * star a * b).re| ≤ ‖γ'‖ * ‖a‖ * ‖b‖ := by
      calc |(γ' * star a * b).re| ≤ ‖γ' * star a * b‖ := Complex.abs_re_le_norm _
        _ = ‖γ'‖ * ‖star a‖ * ‖b‖ := by rw [norm_mul, norm_mul]
        _ = ‖γ'‖ * ‖a‖ * ‖b‖ := by rw [Complex.star_def, Complex.norm_conj]
    have hLow : (1 - ‖γ'‖) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (γ' * star a * b).re := by
      have hNeg : -(‖γ'‖ * ‖a‖ * ‖b‖) ≤ (γ' * star a * b).re := neg_le_of_abs_le hCS
      have hAM : 2 * ‖a‖ * ‖b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      nlinarith [norm_nonneg γ']
    have hPos : 0 < 1 - ‖γ'‖ := by linarith
    refine ⟨by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖], ?_⟩
    intro h0
    have hSum0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
    have ha0 : ‖a‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖b‖]) (sq_nonneg _))
    have hb0 : ‖b‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖a‖]) (sq_nonneg _))
    exact ⟨norm_eq_zero.mp ha0, norm_eq_zero.mp hb0⟩
  -- Step 3: For every `k` with `w k ≠ 0`, `ck k ≠ 0`!
  have hck_ne : ∀ k : ι, w k ≠ 0 → ck k ≠ 0 := by
    intro k hwk hck0
    have hMkDiag : Mk k = Matrix.diagonal (fun i => (Dk k i : ℂ)) := by
      have h := hMk_eq k; rw [hck0, Complex.ofReal_zero, zero_smul, add_zero] at h; exact h
    let S : Finset J := Finset.univ.filter (fun i => Dk k i ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hD0 : ∀ i : J, Dk k i = 0 := fun i => by
        by_contra hi
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hEmp] at hm; exact Finset.notMem_empty i hm
      have hMk0 : Mk k = 0 := by rw [hMkDiag]; ext i j; by_cases h : i = j <;> simp [h, hD0]
      have huz0 : ∀ x : J → ℂ, star (u k) ⬝ᵥ x = 0 ∧ star (z k) ⬝ᵥ x = 0 := fun x =>
        (hMk_nonneg k x).2 (by rw [hMk0, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re])
      have hDotS : ∀ (v : J → ℂ) (i : J), star v ⬝ᵥ (Pi.single i (1 : ℂ) : J → ℂ) = star (v i) := by
        intro v i; simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hu0 : u k = 0 := by ext i; have h1 := (huz0 (Pi.single i 1)).1; rw [hDotS] at h1; exact star_eq_zero.mp h1
      have hz0 : z k = 0 := by ext i; have h1 := (huz0 (Pi.single i 1)).2; rw [hDotS] at h1; exact star_eq_zero.mp h1
      apply hwk
      calc w k = (1 : CMatrix J J).mulVec (w k) := (Matrix.one_mulVec _).symm
        _ = (Pp + Pm).mulVec (w k) := by rw [hPsum]
        _ = u k + z k := Matrix.add_mulVec Pp Pm (w k)
        _ = 0 := by rw [hu0, hz0, add_zero]
    have hOutZero : ∀ i : J, i ∉ S → u k i = 0 ∧ z k i = 0 := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      have hEval : star (Pi.single i (1 : ℂ) : J → ℂ) ⬝ᵥ (Mk k).mulVec (Pi.single i (1 : ℂ)) = 0 := by
        rw [hMkDiag]; simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have h1 := (hMk_nonneg k (Pi.single i (1 : ℂ))).2 (by rw [hEval]; simp)
      have hDotS : ∀ (v : J → ℂ), star v ⬝ᵥ (Pi.single i (1 : ℂ) : J → ℂ) = star (v i) := by
        intro v; simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hDotS, hDotS] at h1
      exact ⟨star_eq_zero.mp h1.1, star_eq_zero.mp h1.2⟩
    have hInSpan : ∀ i ∈ S, (Pi.single i (1 : ℂ) : J → ℂ) ∈ Submodule.span ℂ ({u k, z k} : Set (J → ℂ)) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hCol : (Mk k).mulVec (Pi.single i (1 : ℂ) : J → ℂ) = (Dk k i : ℂ) • (Pi.single i (1 : ℂ) : J → ℂ) := by
        rw [hMkDiag]; ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        · intro r _ hri; simp [Pi.single_eq_of_ne hri]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hIn : (Mk k).mulVec (Pi.single i (1 : ℂ) : J → ℂ) ∈ Submodule.span ℂ ({u k, z k} : Set (J → ℂ)) := by
        have hExpr : (Mk k).mulVec (Pi.single i (1 : ℂ) : J → ℂ) =
            (star (u k i) + γ' * star (z k i)) • u k +
            (star (z k i) + star γ' * star (u k i)) • z k := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro r _ hri; simp [Pi.single_eq_of_ne hri]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hExpr]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rw [hCol] at hIn
      have hNe : (Dk k i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
      have h1 := Submodule.smul_mem _ (Dk k i : ℂ)⁻¹ hIn
      rwa [smul_smul, inv_mul_cancel₀ hNe, one_smul] at h1
    have hS_le2 : S.card ≤ 2 := by
      let V := Submodule.span ℂ ({u k, z k} : Set (J → ℂ))
      have hV_le2 : Module.finrank ℂ V ≤ 2 := by
        have h1 := finrank_span_le_card (R := ℂ) (M := J → ℂ) ({u k, z k} : Set (J → ℂ))
        have h2 : (({u k, z k} : Set (J → ℂ)).toFinset).card ≤ 2 := by
          have hSub : ({u k, z k} : Set (J → ℂ)).toFinset ⊆ ({u k, z k} : Finset (J → ℂ)) := by
            intro v hv; simp at hv ⊢; exact hv
          exact le_trans (Finset.card_le_card hSub) Finset.card_le_two
        exact le_trans h1 h2
      let f : S → V := fun i => ⟨Pi.single i.1 (1 : ℂ), hInSpan i.1 i.2⟩
      have hf_li : LinearIndependent ℂ f := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 := congrFun (congrArg Subtype.val hg) i.1
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, f, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa using h0
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hCardLe := hf_li.fintype_card_le_finrank
      simp only [Fintype.card_coe] at hCardLe
      omega
    have hSc_ne : ∃ j : J, j ∉ S := by
      by_contra hAll; push_neg at hAll
      have hEq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hAll
      rw [hEq, Finset.card_univ] at hS_le2; omega
    have hG_inv : ∀ i ∈ S, ∀ j : J, j ∉ S → G j i = 0 := by
      intro i hi j hj
      have hG_pres : ∀ x ∈ Submodule.span ℂ ({u k, z k} : Set (J → ℂ)),
          G.mulVec x ∈ Submodule.span ℂ ({u k, z k} : Set (J → ℂ)) := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · have hGPp : G * Pp = Pp := by
              simp only [Pp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG2, add_comm]
            have hGu : G.mulVec (u k) = u k := by simp only [u, Matrix.mulVec_mulVec, hGPp]
            rw [hGu]; exact Submodule.subset_span (by simp)
          · have hGPm : G * Pm = -Pm := by
              simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hG2]; ext a b; simp; ring
            have hGz : G.mulVec (z k) = -(z k) := by simp only [z, Matrix.mulVec_mulVec, hGPm, Matrix.neg_mulVec]
            rw [hGz]; exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
        · simp
        · intro x1 x2 _ _ hx1 hx2; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx1 hx2
        · intro c x1 _ hx1; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx1
      have hZeroAtJ : ∀ x ∈ Submodule.span ℂ ({u k, z k} : Set (J → ℂ)), x j = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact (hOutZero j hj).1
          · exact (hOutZero j hj).2
        · simp
        · intro x1 x2 _ _ hx1 hx2; simp [hx1, hx2]
        · intro c x1 _ hx1; simp [hx1]
      have h0 := hZeroAtJ _ (hG_pres _ (hInSpan i hi))
      simp only [Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro r _ hri; simp [Pi.single_eq_of_ne hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    obtain ⟨i0, hi0⟩ := hS_ne
    obtain ⟨j0, hj0⟩ := hSc_ne
    have hReachS : ∀ x : J, Relation.ReflTransGen (fun a b : J => a ≠ b ∧ H_J a b ≠ 0) i0 x → x ∈ S := by
      intro x hx
      induction hx with
      | refl => exact hi0
      | @tail a b _ hstep ih =>
        by_contra hb
        have hG0 := hG_inv a ih b hb
        rw [hGoff b a (Ne.symm hstep.1)] at hG0
        have hHba : H_J b a ≠ 0 := by
          have hS := congrFun (congrFun hH_herm.eq b) a
          simp only [Matrix.conjTranspose_apply] at hS
          intro h0; rw [h0] at hS; exact hstep.2 (star_eq_zero.mp hS)
        exact hHba ((mul_eq_zero.mp hG0).resolve_left (Complex.ofReal_ne_zero.mpr hs))
    exact hj0 (hReachS j0 (hConn i0 j0))
  -- Step 4: `∑ k, Mk k = 1` → `∑ k, ck k = 0` → `∃ k0, ck k0 < 0`!
  have hSumMk : ∑ k : ι, Mk k = 1 := by
    have hAB : ∀ (A B : CMatrix J J) (i j : J),
        ∑ k : ι, (A.mulVec (w k) i) * star (B.mulVec (w k) j) = (A * Bᴴ) i j := by
      intro A B i j
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      have hStep : ∑ t : J, ∑ k : ι, A i t * w k t * (star (B j r) * star (w k r)) =
          ∑ t : J, A i t * star (B j r) * (if t = r then 1 else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← hw_complete t r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc ∑ y : J, ∑ x : ι, A i y * w x y * (star (B j r) * star (w x r))
          = ∑ t : J, A i t * star (B j r) * (if t = r then 1 else 0) := hStep
        _ = A i r * star (B j r) := by
            rw [Finset.sum_eq_single r]
            · simp
            · intro t _ htr; simp [htr]
            · intro h; exact (h (Finset.mem_univ r)).elim
    ext i j
    simp only [Matrix.sum_apply, Mk, Finset.sum_add_distrib]
    have h1 : ∑ k : ι, u k i * star (u k j) = Pp i j := by
      have h := hAB Pp Pp i j; rw [hPp_herm.eq, hPp_idem] at h; exact h
    have h2 : ∑ k : ι, z k i * star (z k j) = Pm i j := by
      have h := hAB Pm Pm i j; rw [hPm_herm.eq, hPm_idem] at h; exact h
    have h3 : ∑ k : ι, γ' * u k i * star (z k j) = 0 := by
      calc ∑ k : ι, γ' * u k i * star (z k j)
          = γ' * ∑ k : ι, u k i * star (z k j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = γ' * (Pp * Pmᴴ) i j := by rw [hAB Pp Pm i j]
        _ = 0 := by rw [hPm_herm.eq, hPpPm, Matrix.zero_apply, mul_zero]
    have h4 : ∑ k : ι, star γ' * z k i * star (u k j) = 0 := by
      calc ∑ k : ι, star γ' * z k i * star (u k j)
          = star γ' * ∑ k : ι, z k i * star (u k j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = star γ' * (Pm * Ppᴴ) i j := by rw [hAB Pm Pp i j]
        _ = 0 := by rw [hPp_herm.eq, hPmPp, Matrix.zero_apply, mul_zero]
    rw [h1, h2, h3, h4, add_zero, add_zero]
    exact congrFun (congrFun hPsum i) j
  have hEdge : ∃ a0 b0 : J, a0 ≠ b0 ∧ G a0 b0 ≠ 0 := by
    have h1 : 1 < Fintype.card J := by omega
    obtain ⟨a0, b0, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
    cases hR : hConn a0 b0 with
    | refl => exact (hab rfl).elim
    | tail _ hstep =>
      refine ⟨_, b0, hstep.1, ?_⟩
      rw [hGoff _ b0 hstep.1]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) hstep.2
  obtain ⟨a0, b0, hab0, hGab0⟩ := hEdge
  have hSumCk : ∑ k : ι, ck k = 0 := by
    have h0 : (∑ k : ι, Mk k) a0 b0 = 0 := by rw [hSumMk, Matrix.one_apply_ne hab0]
    have h1 : (∑ k : ι, Mk k) a0 b0 = ((∑ k : ι, ck k : ℝ) : ℂ) * G a0 b0 := by
      simp only [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : Mk k a0 b0 = (Matrix.diagonal (fun i => (Dk k i : ℂ)) + (ck k : ℂ) • G) a0 b0 :=
        congrFun (congrFun (hMk_eq k) a0) b0
      rw [hk, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab0, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [h1] at h0
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hGab0)
  have hExNeg : ∃ k0 : ι, ck k0 < 0 := by
    have hExW : ∃ k1 : ι, w k1 ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h1 := hw_complete a0 a0; simp only [ite_true] at h1
      have h0 : ∑ k : ι, w k a0 * star (w k a0) = 0 := Finset.sum_eq_zero fun k _ => by simp [hAll k]
      rw [h0] at h1; exact zero_ne_one h1
    obtain ⟨k1, hk1⟩ := hExW
    have hck1 : ck k1 ≠ 0 := hck_ne k1 hk1
    by_contra hAllNonneg; push_neg at hAllNonneg
    exact hck1 ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hAllNonneg k)).mp hSumCk k1 (Finset.mem_univ k1))
  obtain ⟨k0, hck0⟩ := hExNeg
  -- Step 5: `Ek := diag(Dk k0 - ck k0) = Mk k0 + (2 * (-ck k0)) • Pp ≽ 0` kills `Pp e_{i0}`!
  let Ek : CMatrix J J := Matrix.diagonal (fun i => ((Dk k0 i - ck k0 : ℝ) : ℂ))
  have hEk_eq : Ek = Mk k0 + (((2 * (-ck k0) : ℝ) : ℂ)) • Pp := by
    have hMk0 : Mk k0 = Matrix.diagonal (fun i => (Dk k0 i : ℂ)) + (ck k0 : ℂ) • G := hMk_eq k0
    rw [hMk0, hG_eq]; ext i j
    by_cases hij : i = j
    · subst hij; simp [Ek]; ring
    · simp [Ek, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]; ring
  let R := LinearMap.range (Matrix.toLin' Pm)
  let fz : R →ₗ[ℂ] ℂ :=
    { toFun := fun x => star (z k0) ⬝ᵥ x.1
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hKerPos : 0 < Module.finrank ℂ (LinearMap.ker fz) := by
    have hRN := LinearMap.finrank_range_add_finrank_ker fz
    have hRangeLe : Module.finrank ℂ (LinearMap.range fz) ≤ 1 :=
      (Submodule.finrank_le _).trans (le_of_eq (Module.finrank_self ℂ))
    have hR_ge2 : 2 ≤ Module.finrank ℂ R := hPm_ge2
    omega
  have hKerNeBot : LinearMap.ker fz ≠ ⊥ := fun hBot => by rw [hBot, finrank_bot] at hKerPos; omega
  obtain ⟨⟨x, hxR⟩, hxKer, hxNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  have hx_ne0 : x ≠ 0 := fun h => hxNe (Subtype.ext h)
  have hx_Pm : Pm.mulVec x = x := by
    obtain ⟨y, rfl⟩ := hxR; change Pm.mulVec (Pm.mulVec y) = Pm.mulVec y; rw [Matrix.mulVec_mulVec, hPm_idem]
  have hx_Pp0 : Pp.mulVec x = 0 := by rw [← hx_Pm, Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
  have hx_u0 : star (u k0) ⬝ᵥ x = 0 := by
    have h1 : star (u k0) ⬝ᵥ x = star (w k0) ⬝ᵥ (Pp.mulVec x) := by
      simp only [u, Matrix.star_mulVec, Matrix.dotProduct_mulVec, hPp_herm.eq]
    rw [h1, hx_Pp0, dotProduct_zero]
  have hx_z0 : star (z k0) ⬝ᵥ x = 0 := hxKer
  have hx_Ek0 : star x ⬝ᵥ Ek.mulVec x = 0 := by
    rw [hEk_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      hx_Pp0, dotProduct_zero, smul_zero, add_zero, hMk_quad k0 x, hx_u0, hx_z0]; simp
  have hEk_eval_single : ∀ i : J,
      star (Pi.single i (1 : ℂ) : J → ℂ) ⬝ᵥ Ek.mulVec (Pi.single i (1 : ℂ)) =
        ((Dk k0 i - ck k0 : ℝ) : ℂ) := by
    intro i; simp only [Ek, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.star_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hEk_diag_nonneg : ∀ i : J, 0 ≤ Dk k0 i - ck k0 := by
    intro i
    have h1 : (star (Pi.single i (1 : ℂ) : J → ℂ) ⬝ᵥ Ek.mulVec (Pi.single i (1 : ℂ))).re =
        Dk k0 i - ck k0 := by rw [hEk_eval_single i, Complex.ofReal_re]
    rw [← h1, hEk_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hM0 := (hMk_nonneg k0 (Pi.single i (1 : ℂ))).1
    have hP0 : 0 ≤ (star (Pi.single i (1 : ℂ) : J → ℂ) ⬝ᵥ Pp.mulVec (Pi.single i (1 : ℂ))).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPp_psd).2 _)).1
    nlinarith
  have hExI0 : ∃ i0 : J, x i0 ≠ 0 := by by_contra hAll; push_neg at hAll; exact hx_ne0 (funext hAll)
  obtain ⟨i0, hi0⟩ := hExI0
  have hEk_i0_zero : Dk k0 i0 - ck k0 = 0 := by
    have hRe := congrArg Complex.re hx_Ek0
    have hSumEq : (star x ⬝ᵥ Ek.mulVec x).re = ∑ i : J, ‖x i‖ ^ 2 * (Dk k0 i - ck k0) := by
      simp only [dotProduct, Matrix.mulVec, Ek, Matrix.diagonal_apply, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        have h1 : star (x i) * (((Dk k0 i - ck k0 : ℝ) : ℂ) * x i) =
            ((Dk k0 i - ck k0 : ℝ) : ℂ) * (star (x i) * x i) := by ring
        rw [h1, mul_comm (star (x i)), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hSumEq, Complex.zero_re] at hRe
    have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (sq_nonneg _) (hEk_diag_nonneg i))).mp hRe i0 (Finset.mem_univ i0)
    exact (mul_eq_zero.mp hTerm0).resolve_left (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hi0)))
  have hPp_i0_zero : Pp.mulVec (Pi.single i0 (1 : ℂ) : J → ℂ) = 0 := by
    have hQuad0 : (star (Pi.single i0 (1 : ℂ) : J → ℂ) ⬝ᵥ Ek.mulVec (Pi.single i0 (1 : ℂ))).re = 0 := by
      rw [hEk_eval_single i0, hEk_i0_zero]; simp
    rw [hEk_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hQuad0
    have hM0 := (hMk_nonneg k0 (Pi.single i0 (1 : ℂ))).1
    have hP0 : 0 ≤ (star (Pi.single i0 (1 : ℂ) : J → ℂ) ⬝ᵥ Pp.mulVec (Pi.single i0 (1 : ℂ))).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPp_psd).2 _)).1
    have hPRe0 : (star (Pi.single i0 (1 : ℂ) : J → ℂ) ⬝ᵥ Pp.mulVec (Pi.single i0 (1 : ℂ))).re = 0 := by
      have hPos2 : 0 < 2 * (-ck k0) := by linarith
      exact (mul_eq_zero.mp (by nlinarith)).resolve_left (ne_of_gt hPos2)
    have hPIm0 : (star (Pi.single i0 (1 : ℂ) : J → ℂ) ⬝ᵥ Pp.mulVec (Pi.single i0 (1 : ℂ))).im = 0 :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPp_psd).2 _)).2.symm
    exact (hPp_psd.dotProduct_mulVec_zero_iff (Pi.single i0 (1 : ℂ))).mp (Complex.ext hPRe0 hPIm0)
  have hG_i0 : ∀ j : J, j ≠ i0 → G j i0 = 0 := by
    intro j hji0
    have hEqVec : G.mulVec (Pi.single i0 (1 : ℂ) : J → ℂ) = -(Pi.single i0 (1 : ℂ) : J → ℂ) := by
      calc G.mulVec (Pi.single i0 (1 : ℂ) : J → ℂ)
          = ((2 : ℂ) • Pp - 1).mulVec (Pi.single i0 (1 : ℂ)) := by rw [hG_eq]
        _ = (2 : ℂ) • Pp.mulVec (Pi.single i0 (1 : ℂ)) - (1 : CMatrix J J).mulVec (Pi.single i0 (1 : ℂ)) := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        _ = -(Pi.single i0 (1 : ℂ) : J → ℂ) := by rw [hPp_i0_zero, smul_zero, Matrix.one_mulVec, zero_sub]
    have h1 := congrFun hEqVec j
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.single_eq_of_ne hji0, neg_zero] at h1
    rw [Finset.sum_eq_single i0] at h1
    · simpa using h1
    · intro r _ hri; simp [Pi.single_eq_of_ne hri]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  have hExOther : ∃ j1 : J, j1 ≠ i0 := by
    have h1 : 1 < Fintype.card J := by omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
    by_cases ha : a = i0
    · subst ha; exact ⟨b, Ne.symm hab⟩
    · exact ⟨a, ha⟩
  obtain ⟨j1, hj1⟩ := hExOther
  cases hConn j1 i0 with
  | refl => exact (hj1 rfl).elim
  | @tail m _ _ hstep =>
    have hGm := hG_i0 m hstep.1
    rw [hGoff m i0 hstep.1] at hGm
    exact hstep.2 ((mul_eq_zero.mp hGm).resolve_left (Complex.ofReal_ne_zero.mpr hs))

/-- **Universal `|c| ≤ 2` Kill for ANY Active Two-Projector Pure-Choi Component (`r ≥ 2`):**
Given `ctx : QuantumContext B` with `2 ≤ finrank (sliceSubspaceA_r3 ctx.ω.matrix)`, `localLiftA g ∈ ctx.G`,
and a component `c : GraphComp H hH` on which `g` has non-scalar two-projector Heisenberg form
`(gᴴ (O ⊗ 1) g)|_c = (A_+ᴴ O A_+) ⊗ P_+ + (A_-ᴴ O A_-) ⊗ P_-` (`G_J = δ⁻¹ (H_c + diag f)`, `δ > 0`),
the component MUST satisfy `(compSet H hH c).card ≤ 2`! -/
theorem r3_pureChoi_core_kill_ge3 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (c : GraphComp H hH)
    (f : {k : Qubit × B // compOf H hH k = c} → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hG_sq :
      let G_J := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (f i : ℂ)))
      G_J * G_J = 1)
    (Ap Am : CMatrix Qubit Qubit)
    (hApL : Apᴴ * Ap = 1) (hApR : Ap * Apᴴ = 1)
    (hAmL : Amᴴ * Am = 1) (hAmR : Am * Amᴴ = 1)
    (hNonScalar : ∀ μ : ℂ, Apᴴ * Am ≠ μ • 1)
    (hHeis : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit)
      (j1 j2 : {k : Qubit × B // compOf H hH k = c}),
      let G_J := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (f i : ℂ)))
      let Pp := (1 / 2 : ℂ) • (1 + G_J)
      let Pm := (1 / 2 : ℂ) • (1 - G_J)
      (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a1, j1.1) (a2, j2.1) =
        (Apᴴ * O * Ap) a1 a2 * Pp j1 j2 + (Amᴴ * O * Am) a1 a2 * Pm j1 j2) :
    (compSet H hH c).card ≤ 2 := by
  by_contra hGt
  push_neg at hGt
  let M := Qubit × B
  let J := {k : M // compOf H hH k = c}
  have hCard : 3 ≤ Fintype.card J := by
    have hEq : Fintype.card J = (compSet H hH c).card := by
      simpa [J, compSet] using Fintype.card_subtype (fun k : M => compOf H hH k = c)
    omega
  let H_J := restrictH H hH c
  have hH_J_h : H_J.IsHermitian := restrictH_isHermitian H hH c
  let G_J : CMatrix J J := ((δ : ℂ)⁻¹) • (H_J + Matrix.diagonal (fun i => (f i : ℂ)))
  have hG_h : G_J.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [G_J, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hH_J_h.eq,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
    congr 2; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hG_off : ∀ i j : J, i ≠ j → G_J i j = ((δ⁻¹ : ℝ) : ℂ) * H_J i j := by
    intro i j hij
    simp only [G_J, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hij, ite_false,
      add_zero, smul_eq_mul, Complex.ofReal_inv]
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨V_J, hV_iso, hg_fac⟩ :=
    two_projector_isometry_factorization c g hgl G_J hG_h hG_sq Ap Am hApL hApR hAmL hAmR hHeis
  let ρA := reducedA_r3 ctx.ω.matrix
  have hρ_h : ρA.IsHermitian := (reducedA_r3_posSemidef ctx.ω).isHermitian
  have hρ_tr : Matrix.trace ρA = 1 := reducedA_r3_trace_one ctx.ω
  have hρ_pd := reducedA_r3_posDef_of_finrank_ge2 ctx.ω hr
  let γ : ℂ := Matrix.trace (ρA * (Apᴴ * Am))
  have hγ : ‖γ‖ < 1 :=
    strict_cauchy_schwarz_of_posDef ρA hρ_h hρ_tr hρ_pd Ap Am hApL hApR hAmL hAmR hNonScalar
  let w : M → J → ℂ := fun k j => star (V_J k j)
  have hw_comp : ∀ i j : J, ∑ k : M, w k i * star (w k j) = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hV_iso i) j
    simpa [w, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G_J)
  let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G_J)
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  -- Show `compressedEffect ctx.ω.matrix (localLiftA g) k` restricted to `J` equals `Mk` and lies in `L_ℝ(G_J)`!
  have hInL : ∀ k : M,
      let u := Pp.mulVec (w k)
      let z := Pm.mulVec (w k)
      let Mk : CMatrix J J := fun i j =>
        u i * star (u j) + z i * star (z j) + γ * u i * star (z j) + star γ * z i * star (u j)
      ∃ (Dk : J → ℝ) (ck : ℝ), Mk = Matrix.diagonal (fun i => (Dk i : ℂ)) + (ck : ℂ) • G_J := by
    intro k u z Mk
    have hEff := inStrictB2LReal_restrictToComp H hH c
      (compressedEffect_in_L_real ctx H hH hDiag hNe hKern (localLiftA g) hg k)
    rcases hEff with ⟨dk, ck0, hEffEq⟩
    -- Express `dk_i + ck0 H_J = (dk_i - ck0 f_i) + (ck0 * δ) G_J`!
    have hMk_eq_Eff : Mk = restrictToComp H hH c (compressedEffect ctx.ω.matrix (localLiftA g) k) := by
      ext j1 j2
      have hLoc := congrFun (congrFun (compressedEffect_localLiftA_eq ctx.ω.matrix g k) j1.1) j2.1
      simp only [restrictToComp, hLoc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra,
        Matrix.vecMulVec_apply, Pi.star_apply, star_star, gBlk]
      have hg_eval : ∀ (r a : Qubit) (j : J),
          g (r, k) (a, j.1) = Ap r a * star (u j) + Am r a * star (z j) := by
        intro r a j
        rw [hg_fac r a k j]
        have hu : star (u j) = ∑ m : J, V_J k m * Pp m j := by
          simp only [u, Matrix.mulVec, dotProduct, w, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hP := congrFun (congrFun hPp_h m) j
          simp only [Matrix.conjTranspose_apply] at hP
          rw [hP, mul_comm]
        have hz : star (z j) = ∑ m : J, V_J k m * Pm m j := by
          simp only [z, Matrix.mulVec, dotProduct, w, star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hP := congrFun (congrFun hPm_h m) j
          simp only [Matrix.conjTranspose_apply] at hP
          rw [hP, mul_comm]
        rw [hu, hz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hg_eval]
      have hInner : ∀ a1 a2 : Qubit,
          ∑ r : Qubit, star (Ap r a2 * star (u j1) + Am r a2 * star (z j1)) *
            (Ap r a1 * star (u j2) + Am r a1 * star (z j2)) =
          (if a2 = a1 then (1 : ℂ) else 0) * (u j1 * star (u j2) + z j1 * star (z j2)) +
          (Apᴴ * Am) a2 a1 * (u j1 * star (z j2)) +
          (Amᴴ * Ap) a2 a1 * (z j1 * star (u j2)) := by
        intro a1 a2
        have hpp : ∑ r : Qubit, star (Ap r a2) * Ap r a1 = if a2 = a1 then 1 else 0 := by
          have h := congrFun (congrFun hApL a2) a1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
        have hmm : ∑ r : Qubit, star (Am r a2) * Am r a1 = if a2 = a1 then 1 else 0 := by
          have h := congrFun (congrFun hAmL a2) a1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
        have hpm : ∑ r : Qubit, star (Ap r a2) * Am r a1 = (Apᴴ * Am) a2 a1 := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        have hmp : ∑ r : Qubit, star (Am r a2) * Ap r a1 = (Amᴴ * Ap) a2 a1 := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp only [star_add, star_mul', star_star]
        calc ∑ r : Qubit, (star (Ap r a2) * u j1 + star (Am r a2) * z j1) *
              (Ap r a1 * star (u j2) + Am r a1 * star (z j2))
            = (∑ r : Qubit, star (Ap r a2) * Ap r a1) * (u j1 * star (u j2)) +
              (∑ r : Qubit, star (Am r a2) * Am r a1) * (z j1 * star (z j2)) +
              (∑ r : Qubit, star (Ap r a2) * Am r a1) * (u j1 * star (z j2)) +
              (∑ r : Qubit, star (Am r a2) * Ap r a1) * (z j1 * star (u j2)) := by
                simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by ring
          _ = _ := by rw [hpp, hmm, hpm, hmp]; ring
      simp_rw [hInner]
      have hρEq : matterMarginalA ctx.ω.matrix = ρA := rfl
      rw [hρEq]
      have hTr1 : ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (if a2 = a1 then (1 : ℂ) else 0) = 1 := by
        have h : ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (if a2 = a1 then (1 : ℂ) else 0) = Matrix.trace ρA := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Finset.sum_eq_single a1]
          · simp
          · intro a2 _ ha2; simp [ha2]
          · intro h0; exact (h0 (Finset.mem_univ a1)).elim
        rw [h, hρ_tr]
      have hTrPM : ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (Apᴴ * Am) a2 a1 = γ := by
        simp [γ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hTrMP : ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (Amᴴ * Ap) a2 a1 = star γ := by
        have hEq : ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (Amᴴ * Ap) a2 a1 =
            Matrix.trace (ρA * (Apᴴ * Am)ᴴ) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        rw [hEq]
        have h1 : (ρA * (Apᴴ * Am)ᴴ)ᴴ = (Apᴴ * Am) * ρA := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ_h.eq]
        have h2 := congrArg Matrix.trace h1
        rw [Matrix.trace_conjTranspose, Matrix.trace_mul_comm (Apᴴ * Am) ρA] at h2
        simpa [γ] using congrArg star h2
      calc Mk j1 j2
          = 1 * (u j1 * star (u j2) + z j1 * star (z j2)) +
            γ * (u j1 * star (z j2)) + star γ * (z j1 * star (u j2)) := by simp [Mk]; ring
        _ = (∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (if a2 = a1 then (1 : ℂ) else 0)) *
              (u j1 * star (u j2) + z j1 * star (z j2)) +
            (∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (Apᴴ * Am) a2 a1) * (u j1 * star (z j2)) +
            (∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 * (Amᴴ * Ap) a2 a1) * (z j1 * star (u j2)) := by
              rw [hTr1, hTrPM, hTrMP]
        _ = ∑ a1 : Qubit, ∑ a2 : Qubit, ρA a1 a2 *
              ((if a2 = a1 then (1 : ℂ) else 0) * (u j1 * star (u j2) + z j1 * star (z j2)) +
                (Apᴴ * Am) a2 a1 * (u j1 * star (z j2)) + (Amᴴ * Ap) a2 a1 * (z j1 * star (u j2))) := by
              simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
    refine ⟨fun i => dk i - ck0 * f i, ck0 * δ, ?_⟩
    rw [hMk_eq_Eff, hEffEq]
    ext a b
    simp only [G_J, H_J, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    by_cases hab : a = b
    · subst hab; simp [restrictH, restrictToComp, hDiag a.1]; field_simp [hδC]; ring
    · simp only [hab, ite_false, zero_add, add_zero]; push_cast; field_simp [hδC]
  -- Split on `2 ≤ finrank (range Pm)` vs `2 ≤ finrank (range Pp)`!
  have hSumFinrank : Module.finrank ℂ (LinearMap.range (Matrix.toLin' Pp)) +
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' Pm)) ≥ Fintype.card J := by
    have hSup : LinearMap.range (Matrix.toLin' Pp) ⊔ LinearMap.range (Matrix.toLin' Pm) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hPsum : Pp + Pm = 1 := by ext i j; simp [Pp, Pm]; ring
      have hDecomp : x = Matrix.toLin' Pp x + Matrix.toLin' Pm x := by
        simp only [Matrix.toLin'_apply, ← Matrix.add_mulVec, hPsum, Matrix.one_mulVec]
      rw [hDecomp]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Matrix.toLin' Pp)) (LinearMap.range (Matrix.toLin' Pm))
    rw [hSup, finrank_top, Module.finrank_pi] at h1
    omega
  by_cases hPm2 : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' Pm))
  · exact r3_pureChoi_core_kill_ge3_aux hCard H_J hH_J_h (restrictH_isConnectedGraph H hH c)
      w hw_comp G_J hG_h hG_sq δ⁻¹ (inv_ne_zero hδ.ne') hG_off γ hγ hInL hPm2
  · have hPp2 : 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' Pp)) := by omega
    have hNeg_h : (-G_J).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hG_h.eq]
    have hNeg_sq : (-G_J) * (-G_J) = 1 := by
      have hG2' : G_J * G_J = 1 := hG_sq
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hG2']
    have hNeg_off : ∀ i j : J, i ≠ j → (-G_J) i j = ((-δ⁻¹ : ℝ) : ℂ) * H_J i j := fun i j hij => by
      simp [hG_off i j hij]
    have hNeg_L : ∀ k : M,
        let Pp' := (1 / 2 : ℂ) • (1 + (-G_J))
        let Pm' := (1 / 2 : ℂ) • (1 - (-G_J))
        let u := Pp'.mulVec (w k)
        let z := Pm'.mulVec (w k)
        let Mk : CMatrix J J := fun i j =>
          u i * star (u j) + z i * star (z j) + star γ * u i * star (z j) + star (star γ) * z i * star (u j)
        ∃ (Dk : J → ℝ) (ck : ℝ), Mk = Matrix.diagonal (fun i => (Dk i : ℂ)) + (ck : ℂ) • (-G_J) := by
      intro k
      obtain ⟨Dk, ck, hMk⟩ := hInL k
      refine ⟨Dk, -ck, ?_⟩
      have hPp' : (1 / 2 : ℂ) • (1 + (-G_J)) = Pm := by ext a b; simp [Pm]; ring
      have hPm' : (1 / 2 : ℂ) • (1 - (-G_J)) = Pp := by ext a b; simp [Pp]; ring
      change (fun i j =>
          (((1 / 2 : ℂ) • (1 + (-G_J))).mulVec (w k) i * star (((1 / 2 : ℂ) • (1 + (-G_J))).mulVec (w k) j) +
            ((1 / 2 : ℂ) • (1 - (-G_J))).mulVec (w k) i * star (((1 / 2 : ℂ) • (1 - (-G_J))).mulVec (w k) j) +
            star γ * ((1 / 2 : ℂ) • (1 + (-G_J))).mulVec (w k) i * star (((1 / 2 : ℂ) • (1 - (-G_J))).mulVec (w k) j) +
            star (star γ) * ((1 / 2 : ℂ) • (1 - (-G_J))).mulVec (w k) i * star (((1 / 2 : ℂ) • (1 + (-G_J))).mulVec (w k) j))) = _
      rw [hPp', hPm', star_star]
      have hSwap : (fun i j =>
          (Pm.mulVec (w k) i * star (Pm.mulVec (w k) j) +
            Pp.mulVec (w k) i * star (Pp.mulVec (w k) j) +
            star γ * Pm.mulVec (w k) i * star (Pp.mulVec (w k) j) +
            γ * Pp.mulVec (w k) i * star (Pm.mulVec (w k) j))) =
          (fun i j =>
            (Pp.mulVec (w k) i * star (Pp.mulVec (w k) j) +
              Pm.mulVec (w k) i * star (Pm.mulVec (w k) j) +
              γ * Pp.mulVec (w k) i * star (Pm.mulVec (w k) j) +
              star γ * Pm.mulVec (w k) i * star (Pp.mulVec (w k) j))) := by
        ext a b; ring
      rw [hSwap, hMk]; ext a b; simp
    have hPm'_eq : (1 / 2 : ℂ) • (1 - (-G_J)) = Pp := by ext a b; simp [Pp]; ring
    exact r3_pureChoi_core_kill_ge3_aux hCard H_J hH_J_h (restrictH_isConnectedGraph H hH c)
      w hw_comp (-G_J) hNeg_h hNeg_sq (-δ⁻¹) (neg_ne_zero.mpr (inv_ne_zero hδ.ne')) hNeg_off
      (star γ) (by simpa [Complex.star_def, Complex.norm_conj] using hγ) hNeg_L (hPm'_eq.symm ▸ hPp2)

/-- Helper (Part 1 of `r3_compPureChoi_two_projector_data`): on any non-isolated component `c`,
`IsR3CompPureChoiFamily F` produces `f, δ > 0`, `G_J² = 1`, and two `2×2`-valued Pauli maps
`M1, M0` with `M1 v₁ ≠ M0 v₁ ∨ M1 v₂ ≠ M0 v₂` such that
`(gᴴ (pauliVec v ⊗ 1) g)|_c = M1 v ⊗ Pp + M0 v ⊗ Pm`! -/
private lemma r3_compPureChoi_pauli_heis {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hFA : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2))
    (hFB : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2))
    (hFE : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2))
    (hCPC : IsR3CompPureChoiFamily F)
    (c : GraphComp H F.hH_herm) (i₀ j₀ : M)
    (hi₀ : compOf H F.hH_herm i₀ = c) (hj₀ : compOf H F.hH_herm j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0) :
    ∃ (f : {k : M // compOf H F.hH_herm k = c} → ℝ) (δ : ℝ), 0 < δ ∧
      (let G_J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (f i : ℂ)))
       G_J * G_J = 1) ∧
      ∃ (M1 M0 : (Fin 3 → ℝ) → CMatrix Qubit Qubit),
        (∀ v : Fin 3 → ℝ, M1 v = (v 0 : ℂ) • M1 ![1, 0, 0] + (v 1 : ℂ) • M1 ![0, 1, 0] + (v 2 : ℂ) • M1 ![0, 0, 1]) ∧
        (∀ v : Fin 3 → ℝ, M0 v = (v 0 : ℂ) • M0 ![1, 0, 0] + (v 1 : ℂ) • M0 ![0, 1, 0] + (v 2 : ℂ) • M0 ![0, 0, 1]) ∧
        (∃ v : Fin 3 → ℝ, M1 v ≠ M0 v) ∧
        (∀ (v : Fin 3 → ℝ) (m1 m2 : M), compOf H F.hH_herm m1 = c → compOf H F.hH_herm m2 ≠ c →
          F.A v m1 m2 = 0 ∧ F.E v m1 m2 = 0) ∧
        ∀ (v : Fin 3 → ℝ) (a1 a2 : Qubit) (j1 j2 : {k : M // compOf H F.hH_herm k = c}),
          let G_J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (f i : ℂ)))
          let Pp := (1 / 2 : ℂ) • (1 + G_J)
          let Pm := (1 / 2 : ℂ) • (1 - G_J)
          (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
            M1 v a1 a2 * Pp j1 j2 + M0 v a1 a2 * Pm j1 j2 := by
  obtain ⟨v₁, v₂, v₃, hONB, hc1, hc2, hc3, hbP_ne, hAllC⟩ := hCPC
  obtain ⟨z₁, z₂, z₃, lamA, lamB, α, hComp, hNeAB, hQuadAB, hAE_all⟩ := hAllC c i₀ j₀ hi₀ hj₀ hHij₀
  let J := {k : M // compOf H F.hH_herm k = c}
  let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H F.hH_herm c
  change (M₀ - (lamA : ℂ) • (1 : CMatrix J J)) * (M₀ - (lamB : ℂ) • (1 : CMatrix J J)) = 0 at hQuadAB
  let lam₀ : ℝ := min lamA lamB
  let lam₁ : ℝ := max lamA lamB
  have hlt : lam₀ < lam₁ := by
    rcases lt_or_gt_of_ne hNeAB with h | h
    · simp [lam₀, lam₁, min_eq_left h.le, max_eq_right h.le, h]
    · simp [lam₀, lam₁, min_eq_right h.le, max_eq_left h.le, h]
  have hQuad : (M₀ - (lam₀ : ℂ) • (1 : CMatrix J J)) * (M₀ - (lam₁ : ℂ) • (1 : CMatrix J J)) = 0 := by
    rcases lt_or_gt_of_ne hNeAB with h | h
    · simpa [lam₀, lam₁, min_eq_left h.le, max_eq_right h.le] using hQuadAB
    · have hComm : (M₀ - (lamB : ℂ) • (1 : CMatrix J J)) * (M₀ - (lamA : ℂ) • (1 : CMatrix J J)) =
          (M₀ - (lamA : ℂ) • (1 : CMatrix J J)) * (M₀ - (lamB : ℂ) • (1 : CMatrix J J)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one]; ext a b; simp; ring
      rw [← hComm] at hQuadAB
      simpa [lam₀, lam₁, min_eq_right h.le, max_eq_left h.le] using hQuadAB
  let mid : ℝ := (lam₀ + lam₁) / 2
  let δ : ℝ := (lam₁ - lam₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let f : J → ℝ := fun k => α k.1 - mid
  let G_J : CMatrix J J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun k => (f k : ℂ)))
  have hG_eq_M0 : G_J = ((δ : ℂ)⁻¹) • (M₀ - (mid : ℂ) • (1 : CMatrix J J)) := by
    ext a b
    simp only [G_J, M₀, f, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [ite_true, mul_one, restrictH, restrictToComp, F.hH_diag a.1, zero_add, add_zero]
      push_cast; ring
    · simp only [hab, ite_false, mul_zero, add_zero, zero_add, sub_zero]
  have hG_sq : G_J * G_J = 1 := by
    have hQuad_mid : (M₀ - (mid : ℂ) • (1 : CMatrix J J)) * (M₀ - (mid : ℂ) • (1 : CMatrix J J)) =
        ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) := by
      have hDiff : (M₀ - (mid : ℂ) • (1 : CMatrix J J)) * (M₀ - (mid : ℂ) • (1 : CMatrix J J)) -
          ((δ ^ 2 : ℝ) : ℂ) • (1 : CMatrix J J) =
          (M₀ - (lam₀ : ℂ) • (1 : CMatrix J J)) * (M₀ - (lam₁ : ℂ) • (1 : CMatrix J J)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, mid, δ]; ext a b; simp; ring
      exact sub_eq_zero.mp (hDiff.trans hQuad)
    rw [hG_eq_M0, Matrix.smul_mul, Matrix.mul_smul, hQuad_mid, smul_smul, smul_smul]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hCoef : (δ : ℂ)⁻¹ * (δ : ℂ)⁻¹ * ((δ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [hδC]
    rw [hCoef, one_smul]
  have hM₀_h : M₀.IsHermitian := by
    rw [Matrix.IsHermitian]; ext a b
    simp only [M₀, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply,
      restrictH, restrictToComp, star_add]
    have hH := congrFun (congrFun F.hH_herm.eq a.1) b.1
    simp only [Matrix.conjTranspose_apply] at hH
    rw [hH]; by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  let Q : CMatrix J J := (hM₀_h.eigenvectorUnitary : CMatrix J J)
  let μ : J → ℝ := hM₀_h.eigenvalues
  have hQ_L : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM₀_h.eigenvectorUnitary
  have hQ_R : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM₀_h.eigenvectorUnitary
  have hSpec : M₀ = Q * Matrix.diagonal (fun k : J => (μ k : ℂ)) * Qᴴ := by
    have h := hM₀_h.spectral_theorem
    simpa [Q, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hμ_dich : ∀ k : J, μ k = lam₁ ∨ μ k = lam₀ := by
    intro k
    have hM0_d : Qᴴ * M₀ * Q = Matrix.diagonal (fun r : J => (μ r : ℂ)) := by
      calc Qᴴ * M₀ * Q = (Qᴴ * Q) * Matrix.diagonal (fun r : J => (μ r : ℂ)) * (Qᴴ * Q) := by
              rw [hSpec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r : J => (μ r : ℂ)) := by rw [hQ_L, Matrix.one_mul, Matrix.mul_one]
    have hConjSub : ∀ lam : ℂ, Qᴴ * (M₀ - lam • (1 : CMatrix J J)) * Q =
        Matrix.diagonal (fun r : J => (μ r : ℂ)) - lam • (1 : CMatrix J J) := fun lam => by
      rw [Matrix.mul_sub, Matrix.sub_mul, hM0_d, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]
    have h1 : (Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q) k k = 0 := by
      rw [hQuad, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    have hFac : Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q =
        (Qᴴ * (M₀ - (lam₀ : ℂ) • 1) * Q) * (Qᴴ * (M₀ - (lam₁ : ℂ) • 1) * Q) := by
      calc Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q
          = Qᴴ * (M₀ - (lam₀ : ℂ) • 1) * (Q * Qᴴ) * (M₀ - (lam₁ : ℂ) • 1) * Q := by
              rw [hQ_R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Qᴴ * (M₀ - (lam₀ : ℂ) • 1) * Q) * (Qᴴ * (M₀ - (lam₁ : ℂ) • 1) * Q) := by
              simp only [Matrix.mul_assoc]
    rw [hFac, hConjSub, hConjSub] at h1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h1
    rw [Finset.sum_eq_single k] at h1
    · simp only [ite_true, mul_one] at h1
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact Or.inr (Complex.ofReal_inj.mp (sub_eq_zero.mp h0))
      · exact Or.inl (Complex.ofReal_inj.mp (sub_eq_zero.mp h0))
    · intro r _ hrk; simp [hrk, Ne.symm hrk]
    · intro h0; exact (h0 (Finset.mem_univ k)).elim
  obtain ⟨hB1_norm, hB2_norm, hB12_comm⟩ :=
    r3_universal_ker_cK_B_comm_normal F v₁ v₂ v₃ hONB hc1 hc2
  let z1of : ℝ → ℂ := fun t => z₁ + F.b v₁ * (t : ℂ)
  let z2of : ℝ → ℂ := fun t => z₂ + F.b v₂ * (t : ℂ)
  let z3of : ℝ → ℂ := fun t => z₃ + F.b v₃ * (t : ℂ)
  let ηof : ℝ → ℝ := fun t => (z1of t * star (z2of t)).im
  let f1of : ℝ → ℂ := fun t =>
    if ηof t ^ 2 = 1 then 0 else
      (-Complex.I * (z2of t * star (z3of t)) + (ηof t : ℂ) * (z1of t * star (z3of t))) /
        ((1 - ηof t ^ 2 : ℝ) : ℂ)
  let f2of : ℝ → ℂ := fun t =>
    if ηof t ^ 2 = 1 then 0 else
      (Complex.I * (z1of t * star (z3of t)) + (ηof t : ℂ) * (z2of t * star (z3of t))) /
        ((1 - ηof t ^ 2 : ℝ) : ℂ)
  have hM0_col : ∀ (k j : J), (M₀ *ᵥ (fun x : J => Q x k)) j = (μ k : ℂ) * Q j k := by
    intro k j
    have h1 : (M₀ * Q) j k = (Q * Matrix.diagonal (fun r : J => (μ r : ℂ))) j k := by
      rw [hSpec]; simp only [Matrix.mul_assoc, hQ_L, Matrix.mul_one]
    rw [Matrix.mul_diagonal] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1.trans (mul_comm _ _)
  have hMain_eig : ∀ (k : J) (d : M → ℂ) (zv bv : ℂ),
      (∀ i, compOf H F.hH_herm i = c → d i = zv + bv * (α i : ℂ)) →
      let ψM : M → ℂ := fun m => if hm : compOf H F.hH_herm m = c then Q ⟨m, hm⟩ k else 0
      (Matrix.diagonal d + bv • H) *ᵥ ψM = (zv + bv * (μ k : ℂ)) • ψM := by
    intro k d zv bv hd ψM
    ext m
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.smul_apply]
    by_cases hm : compOf H F.hH_herm m = c
    · have hSumJ : ∑ x : M, ((if m = x then d m else 0) + bv * H m x) * ψM x =
          ∑ x : J, ((if (⟨m, hm⟩ : J) = x then d m else 0) + bv * restrictH H F.hH_herm c ⟨m, hm⟩ x) * Q x k := by
        symm
        calc ∑ x : J, ((if (⟨m, hm⟩ : J) = x then d m else 0) + bv * restrictH H F.hH_herm c ⟨m, hm⟩ x) * Q x k
            = ∑ x ∈ Finset.univ.filter (fun r : M => compOf H F.hH_herm r = c),
                ((if m = x then d m else 0) + bv * H m x) * ψM x := by
                  refine Finset.sum_bij (fun (x : J) _ => x.1)
                    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                    (fun a _ b _ hab => Subtype.ext hab)
                    (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) ?_
                  intro x _; simp [ψM, x.2, restrictH, restrictToComp, Subtype.ext_iff]
          _ = ∑ x : M, ((if m = x then d m else 0) + bv * H m x) * ψM x := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
                have hne : compOf H F.hH_herm r ≠ c := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [ψM, hne]
      rw [hSumJ]
      have hSplit : ∑ x : J, ((if (⟨m, hm⟩ : J) = x then d m else 0) + bv * restrictH H F.hH_herm c ⟨m, hm⟩ x) * Q x k =
          zv * Q ⟨m, hm⟩ k + bv * (M₀ *ᵥ (fun x : J => Q x k)) ⟨m, hm⟩ := by
        simp only [Matrix.mulVec, dotProduct, M₀, Matrix.add_apply, Matrix.diagonal_apply, Finset.mul_sum]
        have hD1 : zv * Q ⟨m, hm⟩ k = ∑ x : J, (if (⟨m, hm⟩ : J) = x then zv else 0) * Q x k := by
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hD1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmx : (⟨m, hm⟩ : J) = x
        · subst hmx; simp [hd m hm]; ring
        · simp [hmx]; ring
      rw [hSplit, hM0_col k ⟨m, hm⟩]; simp [ψM, hm]; ring
    · simp only [ψM, hm, dite_false, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : compOf H F.hH_herm x = c
      · have hmx : m ≠ x := fun h => hm (h ▸ hx)
        have hH0 : H m x = 0 := H_eq_zero_across_comp H F.hH_herm (fun h => hm (h.trans hx))
        simp [hmx, hH0]
      · simp [hx]
  have hB_eig_all : ∀ (k : J) (v : Fin 3 → ℝ) (zv : ℂ),
      (∀ i, compOf H F.hH_herm i = c → F.DB v i = zv + F.b v * (α i : ℂ)) →
      let ψM : M → ℂ := fun m => if hm : compOf H F.hH_herm m = c then Q ⟨m, hm⟩ k else 0
      F.B v *ᵥ ψM = (zv + F.b v * (μ k : ℂ)) • ψM ∧
      (F.B v)ᴴ *ᵥ ψM = star (zv + F.b v * (μ k : ℂ)) • ψM := by
    intro k v zv hDBv ψM
    refine ⟨by rw [F.hB v]; exact hMain_eig k (F.DB v) zv (F.b v) hDBv, ?_⟩
    have hBH : (F.B v)ᴴ = Matrix.diagonal (fun i => star (F.DB v i)) + star (F.b v) • H := by
      rw [F.hB v, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F.hH_herm.eq]
      congr 1; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hBH]
    have hStarEq : star (zv + F.b v * (μ k : ℂ)) = star zv + star (F.b v) * (μ k : ℂ) := by
      simp [star_add, star_mul', mul_comm]
    rw [hStarEq]
    exact hMain_eig k (fun i => star (F.DB v i)) (star zv) (star (F.b v))
      (fun i hi => by dsimp only; rw [hDBv i hi]; simp [star_add, star_mul', mul_comm])
  have hEigAction : ∀ k : J,
      let ψM : M → ℂ := fun m => if hm : compOf H F.hH_herm m = c then Q ⟨m, hm⟩ k else 0
      F.A v₁ *ᵥ ψM = f1of (μ k) • ψM ∧ F.E v₁ *ᵥ ψM = (-f1of (μ k)) • ψM ∧
      F.A v₂ *ᵥ ψM = f2of (μ k) • ψM ∧ F.E v₂ *ᵥ ψM = (-f2of (μ k)) • ψM ∧
      F.A v₃ *ᵥ ψM = (ηof (μ k) : ℂ) • ψM ∧ F.E v₃ *ᵥ ψM = (-(ηof (μ k) : ℂ)) • ψM ∧
      F.B v₁ *ᵥ ψM = z1of (μ k) • ψM ∧ F.B v₂ *ᵥ ψM = z2of (μ k) • ψM ∧
      F.B v₃ *ᵥ ψM = z3of (μ k) • ψM := by
    intro k ψM
    have hψ_norm : ∑ x : M, star (ψM x) * ψM x = 1 := by
      have h1 := congrFun (congrFun hQ_L k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
      rw [← h1]; symm
      calc ∑ x : J, star (Q x k) * Q x k
          = ∑ x ∈ (Finset.univ.filter (fun m : M => compOf H F.hH_herm m = c)),
              star (ψM x) * ψM x := by
                refine Finset.sum_bij (fun (x : J) _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                  (fun a _ b _ hab => Subtype.ext hab)
                  (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩) ?_
                intro x _; simp [ψM, x.2]
        _ = ∑ x : M, star (ψM x) * ψM x := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
              have hne : compOf H F.hH_herm m ≠ c := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [ψM, hne]
    have hB1 := hB_eig_all k v₁ z₁ (fun i hi => (hComp i hi).2.2.2.1)
    have hB2 := hB_eig_all k v₂ z₂ (fun i hi => (hComp i hi).2.2.2.2.1)
    have hB3 := hB_eig_all k v₃ z₃ (fun i hi => (hComp i hi).2.2.2.2.2)
    have hK_zero : ∀ (v : Fin 3 → ℝ), (∀ i, compOf H F.hH_herm i = c → F.DK v i = 0) →
        Matrix.diagonal (fun x => (F.DK v x : ℂ)) *ᵥ ψM = 0 := by
      intro v hDK0; ext m; simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hm : compOf H F.hH_herm m = c
      · simp [hDK0 m hm]
      · simp [ψM, hm]
    have hK1 := hK_zero v₁ (fun i hi => (hComp i hi).1)
    have hK2 := hK_zero v₂ (fun i hi => (hComp i hi).2.1)
    have hK3 := hK_zero v₃ (fun i hi => (hComp i hi).2.2.1)
    have hIds := r3_joint_eigenspace_identities F v₁ v₂ v₃ hONB hc1 hc2 hB1_norm hB2_norm hB12_comm
      ψM (z1of (μ k)) (z2of (μ k)) hK1 hK2 hB1.1 hB2.1
    have hSum3 : (F.A v₃ + F.E v₃) *ᵥ ψM = 0 := by
      have hK := F.hK v₃
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add,
        hc3, Complex.ofReal_zero, zero_smul, add_zero] at hK
      rw [add_comm, hK, hK3]
    have hA3 : F.A v₃ *ᵥ ψM = (ηof (μ k) : ℂ) • ψM := by
      have hD := hIds.2.2.1
      ext m
      have h1 := congrFun hSum3 m; have h2 := congrFun hD m
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
      push_cast at h2; linear_combination (h1 + h2) / 2
    have hE3 : F.E v₃ *ᵥ ψM = (-(ηof (μ k) : ℂ)) • ψM := by
      have hD := hIds.2.2.1
      ext m
      have h1 := congrFun hSum3 m; have h2 := congrFun hD m
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
      push_cast at h2; linear_combination (h1 - h2) / 2
    have hA3_0 : F.A v₃ *ᵥ ψM = (((0 / 2 + (z1of (μ k) * star (z2of (μ k))).im : ℝ) : ℂ)) • ψM := by
      simpa [ηof, zero_div, zero_add] using hA3
    have hE3_0 : F.E v₃ *ᵥ ψM = (((0 / 2 - (z1of (μ k) * star (z2of (μ k))).im : ℝ) : ℂ)) • ψM := by
      simpa [ηof, zero_div, zero_sub] using hE3
    have hSc := r3_joint_eigenspace_scalars F hONB hB1_norm hB2_norm ψM
      (z1of (μ k)) (z2of (μ k)) (z3of (μ k)) 0 hψ_norm hB1.1 hB2.1 hB3.1 hB3.2
      hA3_0 hE3_0 hIds.2.2.2.1
    have hSum1 : ((z₁ + F.b v₁ * (μ k : ℂ)) * star (z₂ + F.b v₂ * (μ k : ℂ))).im ^ 2 +
        Complex.normSq (z₃ + F.b v₃ * (μ k : ℂ)) = 1 := by
      have h := hSc.2.2.1; dsimp only [z1of, z2of, z3of] at h; linarith
    have hQuadS : Complex.normSq (z₁ + F.b v₁ * (μ k : ℂ)) + Complex.normSq (z₂ + F.b v₂ * (μ k : ℂ)) +
        Complex.normSq (z₃ + F.b v₃ * (μ k : ℂ)) = 2 := by
      have h := hSc.2.2.2.2.1; dsimp only [z1of, z2of, z3of] at h; linarith
    have hAE := r3_comp_pureChoi_A_eigs F hONB hc1 hc2 hB1_norm hB2_norm z₁ z₂ z₃ (μ k) ψM
      hB1.1 hB2.1 hB3.2 hK1 hK2 hA3 hE3 hSum1 hQuadS hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2
    exact ⟨hAE.1, hAE.2.1, hAE.2.2.1, hAE.2.2.2.1, hAE.2.2.2.2.1, hAE.2.2.2.2.2, hB1.1, hB2.1, hB3.1⟩
  let Mof : ℝ → (Fin 3 → ℝ) → CMatrix Qubit Qubit := fun t v =>
    let M1 : CMatrix Qubit Qubit := ![![f1of t, z1of t], ![star (z1of t), -f1of t]]
    let M2 : CMatrix Qubit Qubit := ![![f2of t, z2of t], ![star (z2of t), -f2of t]]
    let M3 : CMatrix Qubit Qubit := ![![(ηof t : ℂ), z3of t], ![star (z3of t), -(ηof t : ℂ)]]
    (vec3Dot v₁ v : ℂ) • M1 + (vec3Dot v₂ v : ℂ) • M2 + (vec3Dot v₃ v : ℂ) • M3
  let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G_J)
  let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G_J)
  have hG_spec : G_J = Q * Matrix.diagonal (fun k : J => if μ k = lam₁ then (1 : ℂ) else -1) * Qᴴ := by
    have hSub : M₀ - (mid : ℂ) • (1 : CMatrix J J) =
        Q * (Matrix.diagonal (fun k : J => (μ k : ℂ)) - (mid : ℂ) • (1 : CMatrix J J)) * Qᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hSpec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_R]
    rw [hG_eq_M0, hSub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [ite_true, mul_one]
      have h1m0 : (lam₁ : ℂ) - (lam₀ : ℂ) ≠ 0 := fun h0 =>
        hlt.ne (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
      rcases hμ_dich a with h1 | h0
      · rw [if_pos h1, h1]; dsimp only [δ, mid]; push_cast; field_simp [h1m0]; ring
      · rw [if_neg (by rw [h0]; exact hlt.ne), h0]; dsimp only [δ, mid]; push_cast; field_simp [h1m0]; ring
    · simp [hab]
  have hPp_spec : Pp = Q * Matrix.diagonal (fun k : J => if μ k = lam₁ then (1 : ℂ) else 0) * Qᴴ := by
    have hAdd : (1 : CMatrix J J) + G_J =
        Q * ((1 : CMatrix J J) + Matrix.diagonal (fun k : J => if μ k = lam₁ then (1 : ℂ) else -1)) * Qᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ_R, hG_spec]
    rw [show Pp = (1 / 2 : ℂ) • ((1 : CMatrix J J) + G_J) from rfl, hAdd, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases h : μ a = lam₁
      · simp [h]; ring
      · simp [h]
    · simp [hab]
  have hPm_spec : Pm = Q * Matrix.diagonal (fun k : J => if μ k = lam₁ then (0 : ℂ) else 1) * Qᴴ := by
    have hSub : (1 : CMatrix J J) - G_J =
        Q * ((1 : CMatrix J J) - Matrix.diagonal (fun k : J => if μ k = lam₁ then (1 : ℂ) else -1)) * Qᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ_R, hG_spec]
    rw [show Pm = (1 / 2 : ℂ) • ((1 : CMatrix J J) - G_J) from rfl, hSub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext a b; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; by_cases h : μ a = lam₁
      · simp [h]
      · simp [h]; ring
    · simp [hab]
  have hBlk_of_eig : ∀ (X : CMatrix M M) (c1 c0 : ℂ),
      (∀ k : J,
        let ψM : M → ℂ := fun m => if hm : compOf H F.hH_herm m = c then Q ⟨m, hm⟩ k else 0
        X *ᵥ ψM = (if μ k = lam₁ then c1 else c0) • ψM) →
      ∀ j1 j2 : J, X j1.1 j2.1 = c1 * Pp j1 j2 + c0 * Pm j1 j2 := by
    intro X c1 c0 hEig j1 j2
    let XJ : CMatrix J J := restrictToComp H F.hH_herm c X
    have hXQ : XJ * Q = Q * Matrix.diagonal (fun k : J => if μ k = lam₁ then c1 else c0) := by
      ext j k
      have hk := congrFun (hEig k) j.1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, j.2, dite_true] at hk
      have hSumJ : ∑ x : M, X j.1 x * (if hx : compOf H F.hH_herm x = c then Q ⟨x, hx⟩ k else 0) =
          (XJ * Q) j k := by
        simp only [Matrix.mul_apply, XJ, restrictToComp]
        symm
        calc ∑ x : J, X j.1 x.1 * Q x k
            = ∑ x ∈ Finset.univ.filter (fun m : M => compOf H F.hH_herm m = c),
                X j.1 x * (if hx : compOf H F.hH_herm x = c then Q ⟨x, hx⟩ k else 0) := by
                  refine Finset.sum_bij (fun (x : J) _ => x.1)
                    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                    (fun a _ b _ hab => Subtype.ext hab)
                    (fun m hm => ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩) ?_
                  intro x _; simp [x.2]
          _ = ∑ x : M, X j.1 x * (if hx : compOf H F.hH_herm x = c then Q ⟨x, hx⟩ k else 0) := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm => ?_
                have hne : compOf H F.hH_herm m ≠ c := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [hne]
      rw [hSumJ] at hk
      rw [hk, Matrix.mul_diagonal]; ring
    have hXJ : XJ = c1 • Pp + c0 • Pm := by
      calc XJ = (XJ * Q) * Qᴴ := by rw [Matrix.mul_assoc, hQ_R, Matrix.mul_one]
        _ = Q * Matrix.diagonal (fun k : J => if μ k = lam₁ then c1 else c0) * Qᴴ := by rw [hXQ]
        _ = Q * (c1 • Matrix.diagonal (fun k : J => if μ k = lam₁ then (1 : ℂ) else 0) +
              c0 • Matrix.diagonal (fun k : J => if μ k = lam₁ then (0 : ℂ) else 1)) * Qᴴ := by
              congr 2; ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              by_cases hab : a = b
              · subst hab; by_cases h : μ a = lam₁ <;> simp [h]
              · simp [hab]
        _ = c1 • Pp + c0 • Pm := by
              rw [hPp_spec, hPm_spec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_smul, Matrix.smul_mul]
    have h := congrFun (congrFun hXJ j1) j2
    simpa [XJ, restrictToComp] using h
  have hMof_basis : ∀ t : ℝ,
      Mof t v₁ = ![![f1of t, z1of t], ![star (z1of t), -f1of t]] ∧
      Mof t v₂ = ![![f2of t, z2of t], ![star (z2of t), -f2of t]] ∧
      Mof t v₃ = ![![(ηof t : ℂ), z3of t], ![star (z3of t), -(ηof t : ℂ)]] := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [Mof, hONB.1, hONB.2.2.2.1, hONB.2.2.2.2.1, vec3Dot_comm]
    · simp [Mof, hONB.2.1, hONB.2.2.2.1, hONB.2.2.2.2.2.1, vec3Dot_comm]
    · simp [Mof, hONB.2.2.1, hONB.2.2.2.2.1, hONB.2.2.2.2.2.1]
  have hBH_apply : ∀ v m1 m2, (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (0, m2) =
      (F.B v)ᴴ m1 m2 := by
    intro v m1 m2
    have hHerm : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)ᴴ = gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pauliVec_herm v).eq, Matrix.mul_assoc]
    have h1 := congrFun (congrFun hHerm (1, m1)) (0, m2)
    rw [Matrix.conjTranspose_apply, ← hFB v m2 m1] at h1
    simpa [Matrix.conjTranspose_apply] using h1.symm
  have hBasis1 : ∀ (a1 a2 : Qubit) (j1 j2 : J),
      (gᴴ * (pauliVec v₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        Mof lam₁ v₁ a1 a2 * Pp j1 j2 + Mof lam₀ v₁ a1 a2 * Pm j1 j2 := by
    intro a1 a2 j1 j2
    have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
    have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
    · rw [← hFA v₁, (hMof_basis lam₁).1, (hMof_basis lam₀).1]
      simpa using hBlk_of_eig (F.A v₁) (f1of lam₁) (f1of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).1]) j1 j2
    · rw [← hFB v₁, (hMof_basis lam₁).1, (hMof_basis lam₀).1]
      simpa using hBlk_of_eig (F.B v₁) (z1of lam₁) (z1of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.2.2.2.1]) j1 j2
    · rw [hBH_apply v₁, (hMof_basis lam₁).1, (hMof_basis lam₀).1]
      simpa using hBlk_of_eig (F.B v₁)ᴴ (star (z1of lam₁)) (star (z1of lam₀))
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, z1of, (hB_eig_all k v₁ z₁ (fun i hi => (hComp i hi).2.2.2.1)).2]) j1 j2
    · rw [← hFE v₁, (hMof_basis lam₁).1, (hMof_basis lam₀).1]
      simpa using hBlk_of_eig (F.E v₁) (-f1of lam₁) (-f1of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.1]) j1 j2
  have hBasis2 : ∀ (a1 a2 : Qubit) (j1 j2 : J),
      (gᴴ * (pauliVec v₂ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        Mof lam₁ v₂ a1 a2 * Pp j1 j2 + Mof lam₀ v₂ a1 a2 * Pm j1 j2 := by
    intro a1 a2 j1 j2
    have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
    have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
    · rw [← hFA v₂, (hMof_basis lam₁).2.1, (hMof_basis lam₀).2.1]
      simpa using hBlk_of_eig (F.A v₂) (f2of lam₁) (f2of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.1]) j1 j2
    · rw [← hFB v₂, (hMof_basis lam₁).2.1, (hMof_basis lam₀).2.1]
      simpa using hBlk_of_eig (F.B v₂) (z2of lam₁) (z2of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.2.2.2.2.1]) j1 j2
    · rw [hBH_apply v₂, (hMof_basis lam₁).2.1, (hMof_basis lam₀).2.1]
      simpa using hBlk_of_eig (F.B v₂)ᴴ (star (z2of lam₁)) (star (z2of lam₀))
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, z2of, (hB_eig_all k v₂ z₂ (fun i hi => (hComp i hi).2.2.2.2.1)).2]) j1 j2
    · rw [← hFE v₂, (hMof_basis lam₁).2.1, (hMof_basis lam₀).2.1]
      simpa using hBlk_of_eig (F.E v₂) (-f2of lam₁) (-f2of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.1]) j1 j2
  have hBasis3 : ∀ (a1 a2 : Qubit) (j1 j2 : J),
      (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        Mof lam₁ v₃ a1 a2 * Pp j1 j2 + Mof lam₀ v₃ a1 a2 * Pm j1 j2 := by
    intro a1 a2 j1 j2
    have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
    have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
    · rw [← hFA v₃, (hMof_basis lam₁).2.2, (hMof_basis lam₀).2.2]
      simpa using hBlk_of_eig (F.A v₃) (ηof lam₁ : ℂ) (ηof lam₀ : ℂ)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.2.1]) j1 j2
    · rw [← hFB v₃, (hMof_basis lam₁).2.2, (hMof_basis lam₀).2.2]
      simpa using hBlk_of_eig (F.B v₃) (z3of lam₁) (z3of lam₀)
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.2.2.2.2.2]) j1 j2
    · rw [hBH_apply v₃, (hMof_basis lam₁).2.2, (hMof_basis lam₀).2.2]
      simpa using hBlk_of_eig (F.B v₃)ᴴ (star (z3of lam₁)) (star (z3of lam₀))
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, z3of, (hB_eig_all k v₃ z₃ (fun i hi => (hComp i hi).2.2.2.2.2)).2]) j1 j2
    · rw [← hFE v₃, (hMof_basis lam₁).2.2, (hMof_basis lam₀).2.2]
      simpa using hBlk_of_eig (F.E v₃) (-(ηof lam₁ : ℂ)) (-(ηof lam₀ : ℂ))
        (fun k => by rcases hμ_dich k with h | h <;> simp [h, hlt.ne, (hEigAction k).2.2.2.2.2.1]) j1 j2
  have hMof_std : ∀ (t : ℝ) (v : Fin 3 → ℝ),
      Mof t v = (v 0 : ℂ) • Mof t ![1, 0, 0] + (v 1 : ℂ) • Mof t ![0, 1, 0] + (v 2 : ℂ) • Mof t ![0, 0, 1] := by
    intro t v
    have hd : ∀ u : Fin 3 → ℝ, (vec3Dot u v : ℂ) =
        (v 0 : ℂ) * (vec3Dot u ![1, 0, 0] : ℂ) + (v 1 : ℂ) * (vec3Dot u ![0, 1, 0] : ℂ) +
        (v 2 : ℂ) * (vec3Dot u ![0, 0, 1] : ℂ) := by
      intro u; simp only [vec3Dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero, zero_add]
      push_cast; ring
    dsimp only [Mof]
    rw [hd v₁, hd v₂, hd v₃]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hMof_ne : ∃ v : Fin 3 → ℝ, Mof lam₁ v ≠ Mof lam₀ v := by
    have hDiffNe : ((lam₁ : ℂ) - (lam₀ : ℂ)) ≠ 0 := fun h0 =>
      hlt.ne (Complex.ofReal_inj.mp (sub_eq_zero.mp h0)).symm
    rcases hbP_ne with hb1 | hb2
    · refine ⟨v₁, fun hEq => ?_⟩
      have h1 := congrFun (congrFun hEq 0) 1
      rw [(hMof_basis lam₁).1, (hMof_basis lam₀).1] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z1of] at h1
      exact hb1 ((mul_eq_zero.mp (by linear_combination h1 : F.b v₁ * ((lam₁ : ℂ) - (lam₀ : ℂ)) = 0)).resolve_right hDiffNe)
    · refine ⟨v₂, fun hEq => ?_⟩
      have h2 := congrFun (congrFun hEq 0) 1
      rw [(hMof_basis lam₁).2.1, (hMof_basis lam₀).2.1] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z2of] at h2
      exact hb2 ((mul_eq_zero.mp (by linear_combination h2 : F.b v₂ * ((lam₁ : ℂ) - (lam₀ : ℂ)) = 0)).resolve_right hDiffNe)
  refine ⟨f, δ, hδ, hG_sq, Mof lam₁, Mof lam₀, hMof_std lam₁, hMof_std lam₀, hMof_ne,
    fun v m1 m2 h1 h2 => (hAE_all v).1 m1 m2 h1 h2, ?_⟩
  intro v a1 a2 j1 j2
  have hExp : pauliVec v = (vec3Dot v₁ v : ℂ) • pauliVec v₁ + (vec3Dot v₂ v : ℂ) • pauliVec v₂ +
      (vec3Dot v₃ v : ℂ) • pauliVec v₃ := by
    have hV := vec3_onb_expand hONB v
    rw [vec3Dot_comm v v₁, vec3Dot_comm v v₂, vec3Dot_comm v v₃] at hV
    conv_lhs => rw [hV]
    ext a b; simp only [pauliVec, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hKronAdd : ∀ A B : CMatrix Qubit Qubit, (A + B) ⊗ₖ (1 : CMatrix M M) = A ⊗ₖ 1 + B ⊗ₖ 1 := fun A B => by
    ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hKronSmul : ∀ (s : ℂ) (A : CMatrix Qubit Qubit), (s • A) ⊗ₖ (1 : CMatrix M M) = s • (A ⊗ₖ 1) := fun s A => by
    ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
  rw [hExp, hKronAdd, hKronAdd, hKronSmul, hKronSmul, hKronSmul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [hBasis1 a1 a2 j1 j2, hBasis2 a1 a2 j1 j2, hBasis3 a1 a2 j1 j2]
  have hMof_lin : ∀ t : ℝ, Mof t v a1 a2 =
      (vec3Dot v₁ v : ℂ) * Mof t v₁ a1 a2 + (vec3Dot v₂ v : ℂ) * Mof t v₂ a1 a2 +
      (vec3Dot v₃ v : ℂ) * Mof t v₃ a1 a2 := fun t => by
    rw [(hMof_basis t).1, (hMof_basis t).2.1, (hMof_basis t).2.2]; simp [Mof]
  change _ = Mof lam₁ v a1 a2 * Pp j1 j2 + Mof lam₀ v a1 a2 * Pm j1 j2
  rw [hMof_lin lam₁, hMof_lin lam₀]; ring

/-- **Equatorial Component-Wise Pure-Choi → Exact Two-Projector Data on Every Non-Isolated Component `c`:**
Combines `r3_compPureChoi_pauli_heis` with `unitary_of_pauli_starHom` to extract `(f, δ, Ap, Am)` directly! -/
theorem r3_compPureChoi_two_projector_data {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (F : R3BlockFamily M H (-1))
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hFA : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2))
    (hFB : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2))
    (hFE : ∀ (v : Fin 3 → ℝ) (m1 m2 : M), F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2))
    (hCPC : IsR3CompPureChoiFamily F)
    (c : GraphComp H F.hH_herm) (i₀ j₀ : M)
    (hi₀ : compOf H F.hH_herm i₀ = c) (hj₀ : compOf H F.hH_herm j₀ = c) (hHij₀ : H i₀ j₀ ≠ 0) :
    ∃ (f : {k : M // compOf H F.hH_herm k = c} → ℝ) (δ : ℝ), 0 < δ ∧
      (let G_J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (f i : ℂ)))
       G_J * G_J = 1) ∧
      ∃ (Ap Am : CMatrix Qubit Qubit),
        Apᴴ * Ap = 1 ∧ Ap * Apᴴ = 1 ∧ Amᴴ * Am = 1 ∧ Am * Amᴴ = 1 ∧
        (∀ μ : ℂ, Apᴴ * Am ≠ μ • 1) ∧
        ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (j1 j2 : {k : M // compOf H F.hH_herm k = c}),
          let G_J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (f i : ℂ)))
          let Pp := (1 / 2 : ℂ) • (1 + G_J)
          let Pm := (1 / 2 : ℂ) • (1 - G_J)
          (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
            (Apᴴ * O * Ap) a1 a2 * Pp j1 j2 + (Amᴴ * O * Am) a1 a2 * Pm j1 j2 := by
  let J := {k : M // compOf H F.hH_herm k = c}
  obtain ⟨f, δ, hδ, hG_sq, M1, M0, hM1_std, hM0_std, ⟨vDiff, hvDiff⟩, hAE_cross, hPauli_heis⟩ :=
    r3_compPureChoi_pauli_heis F g hFA hFB hFE hCPC c i₀ j₀ hi₀ hj₀ hHij₀
  let G_J : CMatrix J J := ((δ : ℂ)⁻¹) • (restrictH H F.hH_herm c + Matrix.diagonal (fun i => (f i : ℂ)))
  let Pp : CMatrix J J := (1 / 2 : ℂ) • (1 + G_J)
  let Pm : CMatrix J J := (1 / 2 : ℂ) • (1 - G_J)
  let Φ1 : CMatrix Qubit Qubit → CMatrix Qubit Qubit := fun O =>
    ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
    ((O 0 1 + O 1 0) / 2) • M1 ![1, 0, 0] +
    (Complex.I * (O 0 1 - O 1 0) / 2) • M1 ![0, 1, 0] +
    ((O 0 0 - O 1 1) / 2) • M1 ![0, 0, 1]
  let Φ0 : CMatrix Qubit Qubit → CMatrix Qubit Qubit := fun O =>
    ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
    ((O 0 1 + O 1 0) / 2) • M0 ![1, 0, 0] +
    (Complex.I * (O 0 1 - O 1 0) / 2) • M0 ![0, 1, 0] +
    ((O 0 0 - O 1 1) / 2) • M0 ![0, 0, 1]
  have hAllO_heis : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (j1 j2 : J),
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        Φ1 O a1 a2 * Pp j1 j2 + Φ0 O a1 a2 * Pm j1 j2 := by
    intro O a1 a2 j1 j2
    have hO : O = ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
        ((O 0 1 + O 1 0) / 2) • pauliVec ![1, 0, 0] +
        (Complex.I * (O 0 1 - O 1 0) / 2) • pauliVec ![0, 1, 0] +
        ((O 0 0 - O 1 1) / 2) • pauliVec ![0, 0, 1] := by
      ext a b
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hKronAdd : ∀ A B : CMatrix Qubit Qubit, (A + B) ⊗ₖ (1 : CMatrix M M) = A ⊗ₖ 1 + B ⊗ₖ 1 := fun A B => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hKronSmul : ∀ (s : ℂ) (A : CMatrix Qubit Qubit), (s • A) ⊗ₖ (1 : CMatrix M M) = s • (A ⊗ₖ 1) := fun s A => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hPsum : Pp j1 j2 + Pm j1 j2 = (1 : CMatrix J J) j1 j2 := by
      simp only [Pp, Pm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hId : (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        (1 : CMatrix Qubit Qubit) a1 a2 * Pp j1 j2 + (1 : CMatrix Qubit Qubit) a1 a2 * Pm j1 j2 := by
      rw [Matrix.one_kronecker_one, Matrix.mul_one, hgl, ← mul_add, hPsum]
      simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hj : j1 = j2 <;> simp [ha, hj, Subtype.coe_injective.ne]
    conv_lhs => rw [hO]
    rw [hKronAdd, hKronAdd, hKronAdd, hKronSmul, hKronSmul, hKronSmul, hKronSmul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Φ1, Φ0]
    rw [hId, hPauli_heis ![1, 0, 0], hPauli_heis ![0, 1, 0], hPauli_heis ![0, 0, 1]]
    ring
  have hPp_ne : ∃ j1 j2 : J, Pp j1 j2 ≠ 0 := by
    have hij_ne : (⟨i₀, hi₀⟩ : J) ≠ ⟨j₀, hj₀⟩ := fun h => by
      have hEq : i₀ = j₀ := congrArg Subtype.val h
      rw [hEq, F.hH_diag j₀] at hHij₀; exact hHij₀ rfl
    refine ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, ?_⟩
    simp only [Pp, G_J, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
      hij_ne, ite_false, zero_add, add_zero, restrictH, restrictToComp, smul_eq_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne')) hHij₀)
  have hPm_ne : ∃ j1 j2 : J, Pm j1 j2 ≠ 0 := by
    have hij_ne : (⟨i₀, hi₀⟩ : J) ≠ ⟨j₀, hj₀⟩ := fun h => by
      have hEq : i₀ = j₀ := congrArg Subtype.val h
      rw [hEq, F.hH_diag j₀] at hHij₀; exact hHij₀ rfl
    refine ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, ?_⟩
    simp only [Pm, G_J, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, hij_ne, ite_false, zero_sub, add_zero, restrictH, restrictToComp, smul_eq_mul]
    exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr
      (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne')) hHij₀))
  have hNoCrossO : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (m1 m2 : M),
      compOf H F.hH_herm m1 = c → compOf H F.hH_herm m2 ≠ c →
      (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = 0 := by
    intro O a1 a2 m1 m2 hm1 hm2
    have hO : O = ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
        ((O 0 1 + O 1 0) / 2) • pauliVec ![1, 0, 0] +
        (Complex.I * (O 0 1 - O 1 0) / 2) • pauliVec ![0, 1, 0] +
        ((O 0 0 - O 1 1) / 2) • pauliVec ![0, 0, 1] := by
      ext a b
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [pauliVec, pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hPauli0 : ∀ v : Fin 3 → ℝ, (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = 0 := by
      intro v
      have hne : m1 ≠ m2 := fun h => hm2 (h ▸ hm1)
      have ha1 : a1 = 0 ∨ a1 = 1 := by fin_cases a1 <;> simp
      have ha2 : a2 = 0 ∨ a2 = 1 := by fin_cases a2 <;> simp
      rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
      · rw [← hFA v]; exact (hAE_cross v m1 m2 hm1 hm2).1
      · rw [← hFB v, F.hB v]; simp [hne, H_eq_zero_across_comp H F.hH_herm (fun h => hm2 (h.symm.trans hm1))]
      · have hHerm : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)ᴴ = gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pauliVec_herm v).eq, Matrix.mul_assoc]
        have h1 := congrFun (congrFun hHerm (1, m1)) (0, m2)
        rw [Matrix.conjTranspose_apply, ← hFB v m2 m1, F.hB v] at h1
        have hH0 : H m2 m1 = 0 := H_eq_zero_across_comp H F.hH_herm (fun h => hm2 (h.trans hm1))
        simpa [Ne.symm hne, hH0] using h1.symm
      · rw [← hFE v]; exact (hAE_cross v m1 m2 hm1 hm2).2
    have hKronAdd : ∀ A B : CMatrix Qubit Qubit, (A + B) ⊗ₖ (1 : CMatrix M M) = A ⊗ₖ 1 + B ⊗ₖ 1 := fun A B => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hKronSmul : ∀ (s : ℂ) (A : CMatrix Qubit Qubit), (s • A) ⊗ₖ (1 : CMatrix M M) = s • (A ⊗ₖ 1) := fun s A => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hId0 : (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = 0 := by
      rw [Matrix.one_kronecker_one, Matrix.mul_one, hgl, Matrix.one_apply]
      have hne : m1 ≠ m2 := fun h => hm2 (h ▸ hm1)
      simp [hne]
    rw [hO, hKronAdd, hKronAdd, hKronAdd, hKronSmul, hKronSmul, hKronSmul, hKronSmul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hId0, hPauli0, mul_zero, add_zero]
  have hG2' : G_J * G_J = 1 := hG_sq
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG2']; ext a b; simp; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG2']; ext a b; simp; ring
  have hPpPm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hG2']; ext a b; simp; ring
  have hPmPp : Pm * Pp = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hG2']; ext a b; simp; ring
  have hG_h : G_J.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [G_J, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, (restrictH_isHermitian H F.hH_herm c).eq,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
    congr 2; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hPp_h : Ppᴴ = Pp := by
    simp only [Pp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  have hPm_h : Pmᴴ = Pm := by
    simp only [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hG_h.eq]
    ext a b; simp
  have hProj_inj : ∀ A B : CMatrix Qubit Qubit,
      (∀ a1 a2 j1 j2, A a1 a2 * Pp j1 j2 + B a1 a2 * Pm j1 j2 = 0) → A = 0 ∧ B = 0 := by
    intro A B hAB
    have hMat : A ⊗ₖ Pp + B ⊗ₖ Pm = 0 := by
      ext ⟨a1, j1⟩ ⟨a2, j2⟩; simpa [Matrix.kroneckerMap_apply] using hAB a1 a2 j1 j2
    have hA : A = 0 := by
      have h1 : (A ⊗ₖ Pp + B ⊗ₖ Pm) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pp) = 0 := by rw [hMat, Matrix.zero_mul]
      rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, hPp_sq, hPmPp] at h1
      obtain ⟨j1, j2, hj⟩ := hPp_ne
      ext a1 a2
      have h2 := congrFun (congrFun h1 (a1, j1)) (a2, j2)
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, mul_zero, add_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right hj
    have hB : B = 0 := by
      have h1 : (A ⊗ₖ Pp + B ⊗ₖ Pm) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pm) = 0 := by rw [hMat, Matrix.zero_mul]
      rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, hPpPm, hPm_sq] at h1
      obtain ⟨j1, j2, hj⟩ := hPm_ne
      ext a1 a2
      have h2 := congrFun (congrFun h1 (a1, j1)) (a2, j2)
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply, mul_zero, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_right hj
    exact ⟨hA, hB⟩
  have hAdd1 : ∀ O₁ O₂, Φ1 (O₁ + O₂) = Φ1 O₁ + Φ1 O₂ := fun O₁ O₂ => by ext a b; simp [Φ1]; ring
  have hAdd0 : ∀ O₁ O₂, Φ0 (O₁ + O₂) = Φ0 O₁ + Φ0 O₂ := fun O₁ O₂ => by ext a b; simp [Φ0]; ring
  have hSmul1 : ∀ (s : ℂ) O, Φ1 (s • O) = s • Φ1 O := fun s O => by ext a b; simp [Φ1]; ring
  have hSmul0 : ∀ (s : ℂ) O, Φ0 (s • O) = s • Φ0 O := fun s O => by ext a b; simp [Φ0]; ring
  have hOne1 : Φ1 1 = 1 := by ext a b; simp [Φ1]
  have hOne0 : Φ0 1 = 1 := by ext a b; simp [Φ0]
  have hMul : ∀ O₁ O₂, Φ1 (O₁ * O₂) = Φ1 O₁ * Φ1 O₂ ∧ Φ0 (O₁ * O₂) = Φ0 O₁ * Φ0 O₂ := by
    intro O₁ O₂
    have hProd : ∀ a1 a2 j1 j2,
        (gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
        (Φ1 O₁ * Φ1 O₂) a1 a2 * Pp j1 j2 + (Φ0 O₁ * Φ0 O₂) a1 a2 * Pm j1 j2 := by
      intro a1 a2 j1 j2
      have hGprod : gᴴ * ((O₁ * O₂) ⊗ₖ (1 : CMatrix M M)) * g =
          (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul, ← Matrix.mul_assoc (O₁ ⊗ₖ (1 : CMatrix M M)),
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hGprod, Matrix.mul_apply, Fintype.sum_prod_type]
      have hRestrict : ∀ x : Qubit,
          ∑ m : M, (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (x, m) *
            (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m) (a2, j2.1) =
          ∑ m : J, (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (x, m.1) *
            (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m.1) (a2, j2.1) := by
        intro x; symm
        calc ∑ m : J, (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (x, m.1) *
              (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m.1) (a2, j2.1)
            = ∑ m ∈ Finset.univ.filter (fun r : M => compOf H F.hH_herm r = c),
                (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (x, m) *
                (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m) (a2, j2.1) := by
              refine Finset.sum_bij (fun (m : J) _ => m.1)
                (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
                (fun a _ b _ hab => Subtype.ext hab)
                (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ = ∑ m : M, (gᴴ * (O₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (x, m) *
                (gᴴ * (O₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m) (a2, j2.1) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
              have hne : compOf H F.hH_herm r ≠ c := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [hNoCrossO O₁ a1 x j1.1 r j1.2 hne, zero_mul]
      simp_rw [hRestrict, hAllO_heis]
      have hSum : ∑ x : Qubit, ∑ m : J,
          (Φ1 O₁ a1 x * Pp j1 m + Φ0 O₁ a1 x * Pm j1 m) *
          (Φ1 O₂ x a2 * Pp m j2 + Φ0 O₂ x a2 * Pm m j2) =
          (Φ1 O₁ * Φ1 O₂) a1 a2 * (Pp * Pp) j1 j2 +
          (Φ1 O₁ * Φ0 O₂) a1 a2 * (Pp * Pm) j1 j2 +
          (Φ0 O₁ * Φ1 O₂) a1 a2 * (Pm * Pp) j1 j2 +
          (Φ0 O₁ * Φ0 O₂) a1 a2 * (Pm * Pm) j1 j2 := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hSum, hPp_sq, hPm_sq, hPpPm, hPmPp]; simp
    have hDiff := hProj_inj (Φ1 (O₁ * O₂) - Φ1 O₁ * Φ1 O₂)
      (Φ0 (O₁ * O₂) - Φ0 O₁ * Φ0 O₂) (fun a1 a2 j1 j2 => by
        have h1 := hAllO_heis (O₁ * O₂) a1 a2 j1 j2
        have h2 := hProd a1 a2 j1 j2
        simp only [Matrix.sub_apply]; linear_combination h2 - h1)
    exact ⟨sub_eq_zero.mp hDiff.1, sub_eq_zero.mp hDiff.2⟩
  have hAdj : ∀ O, Φ1 Oᴴ = (Φ1 O)ᴴ ∧ Φ0 Oᴴ = (Φ0 O)ᴴ := by
    intro O
    have hDiff := hProj_inj (Φ1 Oᴴ - (Φ1 O)ᴴ) (Φ0 Oᴴ - (Φ0 O)ᴴ) (fun a1 a2 j1 j2 => by
      have h1 := hAllO_heis Oᴴ a1 a2 j1 j2
      have h2 := congrArg star (hAllO_heis O a2 a1 j2 j1)
      have hGadj : star ((gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a2, j2.1) (a1, j1.1)) =
          (gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) := by
        have hH : (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g)ᴴ = gᴴ * (Oᴴ ⊗ₖ (1 : CMatrix M M)) * g := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH (a1, j1.1)) (a2, j2.1)
      have hPph : star (Pp j2 j1) = Pp j1 j2 := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h j1) j2
      have hPmh : star (Pm j2 j1) = Pm j1 j2 := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h j1) j2
      rw [hGadj, star_add, star_mul', star_mul', hPph, hPmh] at h2
      simp only [Matrix.sub_apply, Matrix.conjTranspose_apply]
      linear_combination h2 - h1)
    exact ⟨sub_eq_zero.mp hDiff.1, sub_eq_zero.mp hDiff.2⟩
  obtain ⟨Ap, hApL, hApR, hAp_eq⟩ := unitary_of_pauli_starHom Φ1 hAdd1 hSmul1 (fun O₁ O₂ => (hMul O₁ O₂).1) hOne1 (fun O => (hAdj O).1)
  obtain ⟨Am, hAmL, hAmR, hAm_eq⟩ := unitary_of_pauli_starHom Φ0 hAdd0 hSmul0 (fun O₁ O₂ => (hMul O₁ O₂).2) hOne0 (fun O => (hAdj O).2)
  have hNonScalar : ∀ μs : ℂ, Apᴴ * Am ≠ μs • 1 := by
    intro μs hSc
    have hAm_eq_Ap : Am = μs • Ap := by
      calc Am = (Ap * Apᴴ) * Am := by rw [hApR, Matrix.one_mul]
        _ = Ap * (Apᴴ * Am) := by rw [Matrix.mul_assoc]
        _ = Ap * (μs • 1) := by rw [hSc]
        _ = μs • Ap := by rw [Matrix.mul_smul, Matrix.mul_one]
    have hμn : star μs * μs = 1 := by
      have h1 : (μs • Ap)ᴴ * (μs • Ap) = 1 := by rw [← hAm_eq_Ap, hAmL]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hApL, smul_smul] at h1
      simpa using congrFun (congrFun h1 0) 0
    have hEqΦ : Φ1 (pauliVec vDiff) = Φ0 (pauliVec vDiff) := by
      rw [hAp_eq, hAm_eq, hAm_eq_Ap, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm μs (star μs), hμn, one_smul]
    have hP00 : pauliVec vDiff 0 0 = (vDiff 2 : ℂ) := by simp [pauliVec, pauliX, pauliY, pauliZ]
    have hP01 : pauliVec vDiff 0 1 = (vDiff 0 : ℂ) - Complex.I * (vDiff 1 : ℂ) := by
      simp [pauliVec, pauliX, pauliY, pauliZ]; ring
    have hP10 : pauliVec vDiff 1 0 = (vDiff 0 : ℂ) + Complex.I * (vDiff 1 : ℂ) := by
      simp [pauliVec, pauliX, pauliY, pauliZ]; ring
    have hP11 : pauliVec vDiff 1 1 = -(vDiff 2 : ℂ) := by simp [pauliVec, pauliX, pauliY, pauliZ]
    have hS0 : (pauliVec vDiff 0 0 + pauliVec vDiff 1 1) / 2 = 0 := by rw [hP00, hP11]; ring
    have hSx : (pauliVec vDiff 0 1 + pauliVec vDiff 1 0) / 2 = (vDiff 0 : ℂ) := by rw [hP01, hP10]; ring
    have hSy : Complex.I * (pauliVec vDiff 0 1 - pauliVec vDiff 1 0) / 2 = (vDiff 1 : ℂ) := by
      rw [hP01, hP10]; ring_nf; rw [Complex.I_sq]; ring
    have hSz : (pauliVec vDiff 0 0 - pauliVec vDiff 1 1) / 2 = (vDiff 2 : ℂ) := by rw [hP00, hP11]; ring
    have hΦ1v : Φ1 (pauliVec vDiff) = M1 vDiff := by
      rw [hM1_std vDiff]; dsimp only [Φ1]; rw [hS0, hSx, hSy, hSz, zero_smul, zero_add]
    have hΦ0v : Φ0 (pauliVec vDiff) = M0 vDiff := by
      rw [hM0_std vDiff]; dsimp only [Φ0]; rw [hS0, hSx, hSy, hSz, zero_smul, zero_add]
    exact hvDiff (hΦ1v.symm.trans (hEqΦ.trans hΦ0v))
  refine ⟨f, δ, hδ, hG_sq, Ap, Am, hApL, hApR, hAmL, hAmR, hNonScalar, ?_⟩
  intro O a1 a2 j1 j2
  dsimp only
  rw [← hAp_eq O, ← hAm_eq O]
  exact hAllO_heis O a1 a2 j1 j2

/-- **Equatorial `IsR3CompPureChoiFamily` Unconditionally Kills Every Component `|c| ≥ 3`:** -/
theorem r3_compPureChoi_kills_ge3 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hCPC : IsR3CompPureChoiFamily
      (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2 := by
  intro c
  have hCardEq : Fintype.card {i : Qubit × B // compOf H hH i = c} = (compSet H hH c).card := by
    simpa [compSet] using Fintype.card_subtype (fun k : Qubit × B => compOf H hH k = c)
  rcases comp_card_trichotomy H hH c with h1 | h2 | h3
  · omega
  · omega
  · have hGt1 : 1 < (compSet H hH c).card := by omega
    obtain ⟨i₀, hi₀, j₁, hj₁, hij₁⟩ := Finset.one_lt_card.mp hGt1
    have hi₀_c : compOf H hH i₀ = c := (Finset.mem_filter.mp hi₀).2
    have hj₁_c : compOf H hH j₁ = c := (Finset.mem_filter.mp hj₁).2
    have hReach : graphReach H i₀ j₁ := (compOf_eq_iff H hH i₀ j₁).mp (hi₀_c.trans hj₁_c.symm)
    have hEdge : ∃ a₀ b₀ : Qubit × B, compOf H hH a₀ = c ∧ compOf H hH b₀ = c ∧ H a₀ b₀ ≠ 0 := by
      cases hReach with
      | refl => exact (hij₁ rfl).elim
      | @tail m _ hpre hstep =>
        have hm_c : compOf H hH m = c := ((compOf_eq_iff H hH i₀ m).mpr hpre).symm.trans hi₀_c
        exact ⟨m, j₁, hm_c, hj₁_c, hstep.2⟩
    obtain ⟨a₀, b₀, ha₀_c, hb₀_c, hHab₀⟩ := hEdge
    let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
    have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp hgl
    obtain ⟨f, δ, hδ, hG_sq, Ap, Am, hApL, hApR, hAmL, hAmR, hNonScalar, hHeis⟩ :=
      r3_compPureChoi_two_projector_data Fpkg.1 g hgl hgr Fpkg.2.1 Fpkg.2.2.1 Fpkg.2.2.2 hCPC
        c a₀ b₀ ha₀_c hb₀_c hHab₀
    exact r3_pureChoi_core_kill_ge3 ctx hr H hH hDiag hNe hKern g hg c f δ hδ hG_sq
      Ap Am hApL hApR hAmL hAmR hNonScalar hHeis

/-! ### Part 2B-tilted: 20-Line Bloch Unification of Tilted `IsPureChoiA` into Equatorial `IsR3CompPureChoiFamily`

Any unitary `g` satisfying `IsPureChoiA H g` directly induces an `R3BlockFamily M H (-1)`.
We prove:
1. `F.cK v = 0` for all `v : Fin 3 → ℝ` (otherwise right-rotating `g` to make `b|_P ≠ 0` triggers
   `isR3ControlDFamily_of_cK3_ne_and_bP_ne`, whose `±2` eigenspace forces `A₃ = E₃ = ±1` on
   `ker(M₀ - lam₁)` while `A₀` preserves `ker(M₀ - lam₁)` and anticommutes with `A₃`, contradiction!).
2. If `g` is active (`∃ O a1 a2 i j, i ≠ j ∧ (gᴴ (O ⊗ 1) g) (a1, i) (a2, j) ≠ 0`), then the linear map
   `T : ℝ³ → ℝ³` with `Cmap(pauliVec v) = pauliVec (T v)` has `rank_ℝ(T) ≥ 2`, so right-multiplying
   by an explicit `U_R ∈ SU(2)` (`su2_of_orientedONB`) yields a Rank-2 `IsR3CompPureChoiFamily`!
3. Pulling `r3_compPureChoi_two_projector_data` back via `Ap := Ap_R * U_Rᴴ`, `Am := Am_R * U_Rᴴ`
   feeds directly into `r3_pureChoi_core_kill_ge3` → `r3_tilted_active_kills_ge3`! -/

private lemma vec3Dot_pos_of_ne_zero (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < vec3Dot w w := by
  have hnn : 0 ≤ vec3Dot w w := by
    simp only [vec3Dot]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  refine lt_of_le_of_ne hnn fun h0 => hw ?_
  have h0' : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by simpa [vec3Dot] using h0.symm
  ext i; fin_cases i
  · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 2 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private lemma exists_orientedONB_pair (u v : Fin 3 → ℝ) (hu : u ≠ 0)
    (hInd : ∀ r : ℝ, v ≠ r • u) :
    ∃ (w₁ w₂ w₃ : Fin 3 → ℝ) (a₁ a₂ a₃ : ℝ),
      IsOrientedONB w₁ w₂ w₃ ∧ 0 < a₁ ∧ 0 < a₃ ∧
      u = a₁ • w₁ ∧ v = a₂ • w₁ + a₃ • w₂ := by
  have hu_pos : 0 < vec3Dot u u := vec3Dot_pos_of_ne_zero u hu
  let a₁ : ℝ := Real.sqrt (vec3Dot u u)
  have ha₁_pos : 0 < a₁ := Real.sqrt_pos.mpr hu_pos
  have ha₁_sq : a₁ * a₁ = vec3Dot u u := Real.mul_self_sqrt hu_pos.le
  let w₁ : Fin 3 → ℝ := a₁⁻¹ • u
  have hw₁_n : vec3Dot w₁ w₁ = 1 := by
    simp only [vec3Dot, w₁, Pi.smul_apply, smul_eq_mul]
    have h1 : a₁⁻¹ * u 0 * (a₁⁻¹ * u 0) + a₁⁻¹ * u 1 * (a₁⁻¹ * u 1) + a₁⁻¹ * u 2 * (a₁⁻¹ * u 2) =
        (a₁ * a₁)⁻¹ * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) := by ring
    rw [h1, ha₁_sq]; exact inv_mul_cancel₀ hu_pos.ne'
  have hu_eq : u = a₁ • w₁ := by
    ext i; simp only [w₁, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ ha₁_pos.ne', one_mul]
  let a₂ : ℝ := vec3Dot w₁ v
  let perp : Fin 3 → ℝ := v - a₂ • w₁
  have hperp_ne : perp ≠ 0 := by
    intro h0
    apply hInd (a₂ * a₁⁻¹)
    ext i
    have hi := congrFun h0 i
    simp only [perp, w₁, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hperp_pos : 0 < vec3Dot perp perp := vec3Dot_pos_of_ne_zero perp hperp_ne
  let a₃ : ℝ := Real.sqrt (vec3Dot perp perp)
  have ha₃_pos : 0 < a₃ := Real.sqrt_pos.mpr hperp_pos
  have ha₃_sq : a₃ * a₃ = vec3Dot perp perp := Real.mul_self_sqrt hperp_pos.le
  let w₂ : Fin 3 → ℝ := a₃⁻¹ • perp
  have hw₂_n : vec3Dot w₂ w₂ = 1 := by
    simp only [vec3Dot, w₂, Pi.smul_apply, smul_eq_mul]
    have h1 : a₃⁻¹ * perp 0 * (a₃⁻¹ * perp 0) + a₃⁻¹ * perp 1 * (a₃⁻¹ * perp 1) +
        a₃⁻¹ * perp 2 * (a₃⁻¹ * perp 2) = (a₃ * a₃)⁻¹ * (perp 0 * perp 0 + perp 1 * perp 1 + perp 2 * perp 2) := by ring
    rw [h1, ha₃_sq]; exact inv_mul_cancel₀ hperp_pos.ne'
  have hw₁₂ : vec3Dot w₁ w₂ = 0 := by
    have hdot : vec3Dot w₁ perp = 0 := by
      have h0 : vec3Dot w₁ perp = vec3Dot w₁ v - a₂ * vec3Dot w₁ w₁ := by
        simp only [vec3Dot, perp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h0, hw₁_n]; simp [a₂]
    simp only [vec3Dot, w₂, Pi.smul_apply, smul_eq_mul]
    have h2 : w₁ 0 * (a₃⁻¹ * perp 0) + w₁ 1 * (a₃⁻¹ * perp 1) + w₁ 2 * (a₃⁻¹ * perp 2) =
        a₃⁻¹ * vec3Dot w₁ perp := by simp [vec3Dot]; ring
    rw [h2, hdot, mul_zero]
  let w₃ : Fin 3 → ℝ := vec3Cross w₁ w₂
  have hw₃_n : vec3Dot w₃ w₃ = 1 := by
    have hLag : vec3Dot w₃ w₃ = vec3Dot w₁ w₁ * vec3Dot w₂ w₂ - (vec3Dot w₁ w₂) ^ 2 := by
      simp only [w₃, vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring
    rw [hLag, hw₁_n, hw₂_n, hw₁₂]; ring
  have hw₁₃ : vec3Dot w₁ w₃ = 0 := by
    simp only [w₃, vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hw₂₃ : vec3Dot w₂ w₃ = 0 := by
    simp only [w₃, vec3Dot, vec3Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hv_eq : v = a₂ • w₁ + a₃ • w₂ := by
    ext i; simp only [w₂, perp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ ha₃_pos.ne', one_mul]; ring
  exact ⟨w₁, w₂, w₃, a₁, a₂, a₃, ⟨hw₁_n, hw₂_n, hw₃_n, hw₁₂, hw₁₃, hw₂₃, rfl⟩,
    ha₁_pos, ha₃_pos, hu_eq, hv_eq⟩

private lemma exists_orientedONB_first (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    ∃ (w₁ w₂ w₃ : Fin 3 → ℝ) (a₁ : ℝ),
      IsOrientedONB w₁ w₂ w₃ ∧ 0 < a₁ ∧ u = a₁ • w₁ := by
  have hExV : ∃ v : Fin 3 → ℝ, ∀ r : ℝ, v ≠ r • u := by
    by_cases h0 : u 0 = 0
    · refine ⟨![1, 0, 0], fun r hr => ?_⟩
      have h := congrFun hr 0; simp [h0] at h
    · refine ⟨![0, 1, 0], fun r hr => ?_⟩
      have h0' := congrFun hr 0; have h1' := congrFun hr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0' h1'
      have hr0 : r = 0 := (mul_eq_zero.mp h0'.symm).resolve_right h0
      rw [hr0, zero_mul] at h1'; norm_num at h1'
  obtain ⟨v, hv⟩ := hExV
  obtain ⟨w₁, w₂, w₃, a₁, _, _, hONB, ha₁, _, hu_eq, _⟩ := exists_orientedONB_pair u v hu hv
  exact ⟨w₁, w₂, w₃, a₁, hONB, ha₁, hu_eq⟩

/-- Construct an equatorial `R3BlockFamily M H (-1)` directly from any unitary `g` with `IsPureChoiA H g`. -/
noncomputable def r3BlockFamily_of_isPureChoiA {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hPC : IsPureChoiA H g) :
    { F : R3BlockFamily M H (-1) //
      (∀ v m1 m2, F.A v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2)) ∧
      (∀ v m1 m2, F.B v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2)) ∧
      (∀ v m1 m2, F.E v m1 m2 = (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2)) } := by
  let U : (Fin 3 → ℝ) → CMatrix (Qubit × M) (Qubit × M) := fun v => gᴴ * (pauliVec v ⊗ₖ 1) * g
  have hU_add : ∀ u v : Fin 3 → ℝ, U (u + v) = U u + U v := fun u v => by
    have hP : pauliVec (u + v) = pauliVec u + pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.add_apply] <;> ring
    have hK : (pauliVec u + pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        pauliVec u ⊗ₖ (1 : CMatrix M M) + pauliVec v ⊗ₖ (1 : CMatrix M M) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    simp only [U, hP, hK, Matrix.mul_add, Matrix.add_mul]
  have hU_smul : ∀ (r : ℝ) (v : Fin 3 → ℝ), U (r • v) = (r : ℂ) • U v := fun r v => by
    have hP : pauliVec (r • v) = (r : ℂ) • pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.smul_apply, smul_eq_mul] <;> ring
    have hK : ((r : ℂ) • pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        (r : ℂ) • (pauliVec v ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    simp only [U, hP, hK, Matrix.mul_smul, Matrix.smul_mul]
  have hU_herm : ∀ v : Fin 3 → ℝ, (U v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]
    have hPv : (pauliVec v)ᴴ = pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv, Matrix.mul_assoc]
  have hU_mul : ∀ u v : Fin 3 → ℝ,
      U u * U v = ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix (Qubit × M) (Qubit × M)) +
        Complex.I • U (vec3Cross u v) := fun u v => by
    have h1 : U u * U v = gᴴ * ((pauliVec u * pauliVec v) ⊗ₖ (1 : CMatrix M M)) * g := by
      simp only [U, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
      rw [← Matrix.mul_assoc (pauliVec u ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [h1, pauliVec_mul]
    have hK : (((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix Qubit Qubit) +
        Complex.I • pauliVec (vec3Cross u v)) ⊗ₖ (1 : CMatrix M M) =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix (Qubit × M) (Qubit × M)) +
        Complex.I • (pauliVec (vec3Cross u v) ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Prod.mk.injEq]
      by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp [ha, hm]
    rw [hK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hgl]
  let Afun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (0, m1) (0, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  let Bfun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (0, m1) (1, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  let Efun : (Fin 3 → ℝ) →ₗ[ℝ] CMatrix M M :=
    { toFun := fun v m1 m2 => U v (1, m1) (1, m2)
      map_add' := fun u v => by ext m1 m2; simp [hU_add]
      map_smul' := fun r v => by ext m1 m2; simp [hU_smul, Complex.real_smul] }
  have hBadj : ∀ v m1 m2, (Bfun v)ᴴ m1 m2 = U v (1, m1) (0, m2) := fun v m1 m2 => by
    simpa [Bfun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (1, m1)) (0, m2)
  have hAherm : ∀ v, (Afun v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]; ext m1 m2
    simpa [Afun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (0, m1)) (0, m2)
  have hEherm : ∀ v, (Efun v).IsHermitian := fun v => by
    rw [Matrix.IsHermitian]; ext m1 m2
    simpa [Efun, Matrix.conjTranspose_apply] using congrFun (congrFun (hU_herm v).eq (1, m1)) (1, m2)
  have hB_inL : ∀ v : Fin 3 → ℝ, InStrictB2L H (Bfun v) := fun v => hPC (pauliVec v) 0 1
  have hK_inLR : ∀ v : Fin 3 → ℝ, InStrictB2LReal H (Efun v - ((-1 : ℝ) : ℂ) • Afun v) := by
    intro v
    have hEq : Efun v - ((-1 : ℝ) : ℂ) • Afun v = Efun v + Afun v := by
      ext m1 m2; simp
    rw [hEq]
    have hInL : InStrictB2L H (Efun v + Afun v) :=
      inStrictB2L_add (hPC (pauliVec v) 1 1) (hPC (pauliVec v) 0 0)
    have hHermK : (Efun v + Afun v).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, (hEherm v).eq, (hAherm v).eq]
    exact mem_L_real_of_herm_ann_kern H hH hDiag hNe _ hHermK hInL
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h
    apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  let i0 : M := Classical.choose hPair
  let j0 : M := Classical.choose (Classical.choose_spec hPair)
  have hij0 : i0 ≠ j0 ∧ H i0 j0 ≠ 0 := Classical.choose_spec (Classical.choose_spec hPair)
  let DKlin : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℝ) :=
    { toFun := fun v i => ((Efun v - ((-1 : ℝ) : ℂ) • Afun v) i i).re
      map_add' := fun u v => by ext i; simp [map_add]; ring
      map_smul' := fun r v => by ext i; simp [map_smul, Complex.real_smul]; ring }
  let cKlin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => (((Efun v - ((-1 : ℝ) : ℂ) • Afun v) i0 j0) / H i0 j0).re
      map_add' := fun u v => by
        simp only [map_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_sub_add_comm, mul_add, add_div, Complex.add_re]
      map_smul' := fun r v => by
        simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
          RingHom.id_apply]
        have h1 : ((r : ℂ) * Efun v i0 j0 - ((-1 : ℝ) : ℂ) * ((r : ℂ) * Afun v i0 j0)) / H i0 j0 =
            (r : ℂ) * ((Efun v i0 j0 - ((-1 : ℝ) : ℂ) * Afun v i0 j0) / H i0 j0) := by ring
        rw [h1]; simp }
  let DBlin : (Fin 3 → ℝ) →ₗ[ℝ] (M → ℂ) :=
    { toFun := fun v i => Bfun v i i
      map_add' := fun u v => by ext i; simp [map_add]
      map_smul' := fun r v => by ext i; simp [map_smul, Complex.real_smul] }
  let blin : (Fin 3 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => Bfun v i0 j0 / H i0 j0
      map_add' := fun u v => by simp [map_add, add_div]
      map_smul' := fun r v => by simp [map_smul, Complex.real_smul, mul_div_assoc] }
  have hK_eq : ∀ v, Efun v - ((-1 : ℝ) : ℂ) • Afun v =
      Matrix.diagonal (fun i => (DKlin v i : ℂ)) + (cKlin v : ℂ) • H := by
    intro v
    obtain ⟨d, c, hdc⟩ := hK_inLR v
    have hd : ∀ i, DKlin v i = d i := fun i => by
      have h := congrFun (congrFun hdc i) i
      simp only [DKlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, ite_true, Matrix.smul_apply, hDiag i, smul_eq_mul, mul_zero,
        add_zero, Complex.ofReal_re]
    have hc : cKlin v = c := by
      have h := congrFun (congrFun hdc i0) j0
      simp only [cKlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, hij0.1, ite_false, zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_right₀ _ hij0.2, Complex.ofReal_re]
    simp_rw [hd, hc]; exact hdc
  have hB_eq : ∀ v, Bfun v = Matrix.diagonal (DBlin v) + blin v • H := by
    intro v
    obtain ⟨d, c, hdc⟩ := hB_inL v
    have hd : ∀ i, DBlin v i = d i := fun i => by
      have h := congrFun (congrFun hdc i) i
      simp only [DBlin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, ite_true, Matrix.smul_apply, hDiag i, smul_eq_mul, mul_zero, add_zero]
    have hc : blin v = c := by
      have h := congrFun (congrFun hdc i0) j0
      simp only [blin, LinearMap.coe_mk, AddHom.coe_mk, h, Matrix.add_apply,
        Matrix.diagonal_apply, hij0.1, ite_false, zero_add, Matrix.smul_apply, smul_eq_mul]
      rw [mul_div_cancel_right₀ _ hij0.2]
    have hd' : DBlin v = d := funext hd
    rw [hd', hc]; exact hdc
  have hBlk00 : ∀ u v : Fin 3 → ℝ,
      Afun u * Afun v + Bfun u * (Bfun v)ᴴ =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix M M) + Complex.I • Afun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (0, m1)) (0, m2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hBadj]
    simpa only [Afun, Bfun, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, true_and, smul_eq_mul] using h
  have hBlk11 : ∀ u v : Fin 3 → ℝ,
      (Bfun u)ᴴ * Bfun v + Efun u * Efun v =
        ((vec3Dot u v : ℝ) : ℂ) • (1 : CMatrix M M) + Complex.I • Efun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (1, m1)) (1, m2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hBadj]
    simpa only [Bfun, Efun, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Prod.mk.injEq, true_and, smul_eq_mul] using h
  have hBlk01 : ∀ u v : Fin 3 → ℝ,
      Afun u * Bfun v + Bfun u * Efun v = Complex.I • Bfun (vec3Cross u v) := by
    intro u v; ext m1 m2
    have h := congrFun (congrFun (hU_mul u v) (0, m1)) (1, m2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simpa only [Afun, Bfun, Efun, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, zero_ne_one, false_and, ite_false,
      mul_zero, zero_add, smul_eq_mul] using h
  refine ⟨{
    hH_herm := hH
    hH_diag := hDiag
    A := Afun
    B := Bfun
    E := Efun
    A_herm := hAherm
    E_herm := hEherm
    DK := DKlin
    cK := cKlin
    DB := DBlin
    b := blin
    hK := hK_eq
    hB := hB_eq
    hSq00 := fun v => by rw [hBlk00 v v, vec3Cross_self_r3, map_zero, smul_zero, add_zero]
    hSq11 := fun v => by rw [hBlk11 v v, vec3Cross_self_r3, map_zero, smul_zero, add_zero]
    hSq01 := fun v => by rw [hBlk01 v v, vec3Cross_self_r3, map_zero, smul_zero]
    hProd00 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk00 v₁ v₂, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add, hONB.2.2.2.2.2.2]
    hProd11 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk11 v₁ v₂, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add, hONB.2.2.2.2.2.2]
    hProd01 := fun v₁ v₂ v₃ hONB => by
      rw [hBlk01 v₁ v₂, hONB.2.2.2.2.2.2]
    hAnti00 := fun v₁ v₂ v₃ hONB => by
      have h1 := hBlk00 v₁ v₂
      have h2 := hBlk00 v₂ v₁
      rw [hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add] at h1
      rw [vec3Dot_comm, hONB.2.2.2.1, Complex.ofReal_zero, zero_smul, zero_add,
        vec3Cross_anticomm_r3 v₂ v₁, map_neg, smul_neg] at h2
      ext i j
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination e1 + e2
    hAnti01 := fun v₁ v₂ v₃ hONB => by
      have h1 := hBlk01 v₁ v₂
      have h2 := hBlk01 v₂ v₁
      rw [vec3Cross_anticomm_r3 v₂ v₁, map_neg, smul_neg] at h2
      ext i j
      have e1 := congrFun (congrFun h1 i) j
      have e2 := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at e1 e2 ⊢
      linear_combination e1 + e2
  }, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

lemma isPureChoiA_right_mul_qubit {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (g : CMatrix (Qubit × M) (Qubit × M)) (hPC : IsPureChoiA H g)
    (UR : CMatrix Qubit Qubit) :
    IsPureChoiA H (g * (UR ⊗ₖ (1 : CMatrix M M))) := by
  intro O a1 a2
  have hConj : (g * (UR ⊗ₖ (1 : CMatrix M M)))ᴴ * (O ⊗ₖ (1 : CMatrix M M)) * (g * (UR ⊗ₖ (1 : CMatrix M M))) =
      (URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) * (UR ⊗ₖ (1 : CMatrix M M)) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
  have hEntry : ∀ m1 m2,
      ((g * (UR ⊗ₖ (1 : CMatrix M M)))ᴴ * (O ⊗ₖ (1 : CMatrix M M)) * (g * (UR ⊗ₖ (1 : CMatrix M M)))) (a1, m1) (a2, m2) =
      ∑ x1 : Qubit, ∑ x2 : Qubit,
        (URᴴ a1 x1 * UR x2 a2) * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (x1, m1) (x2, m2) := by
    intro m1 m2
    rw [hConj, Matrix.mul_apply, Fintype.sum_prod_type]
    have hR : ∀ x2 : Qubit,
        ∑ y2 : M, ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g)) (a1, m1) (x2, y2) *
          (UR ⊗ₖ (1 : CMatrix M M)) (x2, y2) (a2, m2) =
        ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g)) (a1, m1) (x2, m2) * UR x2 a2 := by
      intro x2
      rw [Finset.sum_eq_single m2]
      · simp [Matrix.kroneckerMap_apply]
      · intro y2 _ hy2; simp [Matrix.kroneckerMap_apply, hy2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hR]
    have hL : ∀ x2 : Qubit,
        ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g)) (a1, m1) (x2, m2) =
        ∑ x1 : Qubit, URᴴ a1 x1 * (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (x1, m1) (x2, m2) := by
      intro x2
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_eq_single m1]
      · simp [Matrix.kroneckerMap_apply]
      · intro y1 _ hy1; simp [Matrix.kroneckerMap_apply, Ne.symm hy1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hL, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  have hMat : (fun m1 m2 =>
      ((g * (UR ⊗ₖ (1 : CMatrix M M)))ᴴ * (O ⊗ₖ (1 : CMatrix M M)) * (g * (UR ⊗ₖ (1 : CMatrix M M)))) (a1, m1) (a2, m2)) =
      (URᴴ a1 0 * UR 0 a2) • (fun m1 m2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (0, m2)) +
      (URᴴ a1 0 * UR 1 a2) • (fun m1 m2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (0, m1) (1, m2)) +
      (URᴴ a1 1 * UR 0 a2) • (fun m1 m2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (0, m2)) +
      (URᴴ a1 1 * UR 1 a2) • (fun m1 m2 => (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (1, m1) (1, m2)) := by
    ext m1 m2
    dsimp only
    rw [hEntry m1 m2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hMat]
  exact inStrictB2L_add (inStrictB2L_add (inStrictB2L_add
    (inStrictB2L_smul _ (hPC O 0 0)) (inStrictB2L_smul _ (hPC O 0 1)))
    (inStrictB2L_smul _ (hPC O 1 0))) (inStrictB2L_smul _ (hPC O 1 1))

private lemma controlD_on_lam1 {M : Type*} [Fintype M] [DecidableEq M]
    {H : CMatrix M M} (FR : R3BlockFamily M H (-1))
    (u₁ u₂ u₃ : Fin 3 → ℝ) (hONB_u : IsOrientedONB u₁ u₂ u₃)
    (c : GraphComp H FR.hH_herm)
    (z₁ z₂ z₃ : ℂ) (κ₃ lam₁ : ℝ) (α : M → ℝ)
    (hComp : ∀ i, compOf H FR.hH_herm i = c →
      FR.DK u₁ i = 0 ∧ FR.DK u₂ i = 0 ∧
      FR.DB u₁ i = z₁ + FR.b u₁ * (α i : ℂ) ∧
      FR.DB u₂ i = z₂ + FR.b u₂ * (α i : ℂ) ∧
      FR.DK u₃ i = κ₃ + FR.cK u₃ * α i ∧
      FR.DB u₃ i = z₃ + FR.b u₃ * (α i : ℂ))
    (hFour : (κ₃ + FR.cK u₃ * lam₁) ^ 2 = 4)
    (hz1 : z₁ + FR.b u₁ * (lam₁ : ℂ) = 0)
    (hz2 : z₂ + FR.b u₂ * (lam₁ : ℂ) = 0)
    (hz3 : z₃ + FR.b u₃ * (lam₁ : ℂ) = 0)
    (φ : M → ℂ)
    (hSupp : ∀ m, compOf H FR.hH_herm m ≠ c → φ m = 0)
    (hEig : ∀ j : {k : M // compOf H FR.hH_herm k = c},
      ((Matrix.diagonal (fun k : {k : M // compOf H FR.hH_herm k = c} => (α k.1 : ℂ)) +
        restrictH H FR.hH_herm c) *ᵥ (fun x => φ x.1)) j = (lam₁ : ℂ) * φ j.1) :
    FR.B u₁ *ᵥ φ = 0 ∧ (FR.B u₁)ᴴ *ᵥ φ = 0 ∧
    FR.B u₂ *ᵥ φ = 0 ∧ (FR.B u₂)ᴴ *ᵥ φ = 0 ∧
    FR.B u₃ *ᵥ φ = 0 ∧ (FR.B u₃)ᴴ *ᵥ φ = 0 ∧
    FR.A u₃ *ᵥ φ = ((((κ₃ + FR.cK u₃ * lam₁) / 2 : ℝ) : ℂ)) • φ := by
  let hH := FR.hH_herm
  let J := {k : M // compOf H hH k = c}
  let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H hH c
  let s : ℝ := κ₃ + FR.cK u₃ * lam₁
  have hM0_ext : ∀ (d : M → ℂ) (b0 z0 : ℂ),
      (∀ i, compOf H hH i = c → d i = z0 + b0 * (α i : ℂ)) →
      (Matrix.diagonal d + b0 • H) *ᵥ φ = (z0 + b0 * (lam₁ : ℂ)) • φ := by
    intro d b0 z0 hd
    ext m; simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hm : compOf H hH m = c
    · have hHmul : (H *ᵥ φ) m = (restrictH H hH c *ᵥ (fun x : J => φ x.1)) ⟨m, hm⟩ := by
        simp only [Matrix.mulVec, dotProduct, restrictH, restrictToComp]
        symm
        calc ∑ x : J, H m x.1 * φ x.1
            = ∑ x ∈ Finset.univ.filter (fun r : M => compOf H hH r = c), H m x * φ x := by
                refine Finset.sum_bij (fun (x : J) _ => x.1)
                  (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                  (fun a _ b _ hab => Subtype.ext hab)
                  (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
          _ = ∑ x : M, H m x * φ x := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
                have hne : compOf H hH r ≠ c := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                rw [hSupp r hne, mul_zero]
      have hE := hEig ⟨m, hm⟩
      simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply] at hE
      rw [hd m hm, hHmul]
      linear_combination b0 * hE
    · rw [hSupp m hm, mul_zero, zero_add, mul_zero]
      have hH0 : (H *ᵥ φ) m = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : compOf H hH r = c
        · have hHr : H m r = 0 := by
            by_contra hne
            have hmr : m ≠ r := fun h => by subst h; exact hm hr
            exact hm (((compOf_eq_iff H hH m r).mpr (Relation.ReflTransGen.single ⟨hmr, hne⟩)).trans hr)
          rw [hHr, zero_mul]
        · rw [hSupp r hr, mul_zero]
      rw [hH0, mul_zero]
  have hB_zero : ∀ (u : Fin 3 → ℝ) (z0 : ℂ),
      (∀ i, compOf H hH i = c → FR.DB u i = z0 + FR.b u * (α i : ℂ)) →
      z0 + FR.b u * (lam₁ : ℂ) = 0 →
      FR.B u *ᵥ φ = 0 ∧ (FR.B u)ᴴ *ᵥ φ = 0 := by
    intro u z0 hDB hz
    have h1 : FR.B u *ᵥ φ = 0 := by
      rw [FR.hB u, hM0_ext (FR.DB u) (FR.b u) z0 hDB, hz, zero_smul]
    have hBH : (FR.B u)ᴴ = Matrix.diagonal (fun i => star (FR.DB u i)) + star (FR.b u) • H := by
      rw [FR.hB u, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq]
      congr 1; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : b = a
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have h2 : (FR.B u)ᴴ *ᵥ φ = 0 := by
      rw [hBH, hM0_ext (fun i => star (FR.DB u i)) (star (FR.b u)) (star z0)
        (fun i hi => by dsimp only; rw [hDB i hi]; simp [star_add, star_mul', mul_comm])]
      have hz' : star z0 + star (FR.b u) * (lam₁ : ℂ) = 0 := by
        have := congrArg star hz; simpa [star_add, star_mul', mul_comm] using this
      rw [hz', zero_smul]
    exact ⟨h1, h2⟩
  have hB1 := hB_zero u₁ z₁ (fun i hi => (hComp i hi).2.2.1) hz1
  have hB2 := hB_zero u₂ z₂ (fun i hi => (hComp i hi).2.2.2.1) hz2
  have hB3 := hB_zero u₃ z₃ (fun i hi => (hComp i hi).2.2.2.2.2) hz3
  have hSum3 : (FR.A u₃ + FR.E u₃) *ᵥ φ = (s : ℂ) • φ := by
    have hK := FR.hK u₃
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
    rw [add_comm, hK]
    have h1 := hM0_ext (fun i => (FR.DK u₃ i : ℂ)) (FR.cK u₃ : ℂ) (κ₃ : ℂ)
      (fun i hi => by dsimp only; rw [(hComp i hi).2.2.2.2.1]; push_cast; ring)
    simpa [s] using h1
  have hA3_sq : FR.A u₃ *ᵥ (FR.A u₃ *ᵥ φ) = φ := by
    have h00 := FR.hSq00 u₃
    rw [hONB_u.2.2.1, Complex.ofReal_one, one_smul] at h00
    have h := congrArg (· *ᵥ φ) h00; dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB3.2, Matrix.mulVec_zero,
      add_zero, Matrix.one_mulVec] at h
    exact h
  have hE3_sq : FR.E u₃ *ᵥ (FR.E u₃ *ᵥ φ) = φ := by
    have h11 := FR.hSq11 u₃
    rw [hONB_u.2.2.1, Complex.ofReal_one, one_smul] at h11
    have h := congrArg (· *ᵥ φ) h11; dsimp only at h
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB3.1, Matrix.mulVec_zero,
      zero_add, Matrix.one_mulVec] at h
    exact h
  have hA3_eq : FR.A u₃ *ᵥ φ = (((s / 2 : ℝ) : ℂ)) • φ := by
    let t : ℝ := s / 2
    let rA : M → ℂ := FR.A u₃ *ᵥ φ - (t : ℂ) • φ
    let rE : M → ℂ := FR.E u₃ *ᵥ φ - (t : ℂ) • φ
    have hInA : ∑ m : M, star ((FR.A u₃ *ᵥ φ) m) * (FR.A u₃ *ᵥ φ) m = ∑ m : M, star (φ m) * φ m := by
      have h1 := inner_mulVec_eq_conjTranspose (FR.A u₃) (FR.A u₃ *ᵥ φ) φ
      rw [(FR.A_herm u₃).eq, hA3_sq] at h1; exact h1
    have hInE : ∑ m : M, star ((FR.E u₃ *ᵥ φ) m) * (FR.E u₃ *ᵥ φ) m = ∑ m : M, star (φ m) * φ m := by
      have h1 := inner_mulVec_eq_conjTranspose (FR.E u₃) (FR.E u₃ *ᵥ φ) φ
      rw [(FR.E_herm u₃).eq, hE3_sq] at h1; exact h1
    have hCross : ∑ m : M, star (φ m) * ((FR.A u₃ *ᵥ φ) m + (FR.E u₃ *ᵥ φ) m) =
        (s : ℂ) * ∑ m : M, star (φ m) * φ m := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      have hm := congrFun hSum3 m
      simp only [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
      rw [hm]; ring
    have hCross' : ∑ m : M, (star ((FR.A u₃ *ᵥ φ) m) + star ((FR.E u₃ *ᵥ φ) m)) * φ m =
        (s : ℂ) * ∑ m : M, star (φ m) * φ m := by
      have h := congrArg star hCross
      simp only [star_sum, star_mul', star_add, star_star] at h
      have hs_st : star (s : ℂ) = (s : ℂ) := by simp
      rw [hs_st] at h
      calc ∑ m : M, (star ((FR.A u₃ *ᵥ φ) m) + star ((FR.E u₃ *ᵥ φ) m)) * φ m
          = ∑ m : M, φ m * (star ((FR.A u₃ *ᵥ φ) m) + star ((FR.E u₃ *ᵥ φ) m)) :=
              Finset.sum_congr rfl fun m _ => mul_comm _ _
        _ = (s : ℂ) * ∑ m : M, φ m * star (φ m) := h
        _ = (s : ℂ) * ∑ m : M, star (φ m) * φ m := by
              congr 1; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hSumNorm : ∑ m : M, (star (rA m) * rA m + star (rE m) * rE m) = 0 := by
      have hExp : ∑ m : M, (star (rA m) * rA m + star (rE m) * rE m) =
          (∑ m : M, star ((FR.A u₃ *ᵥ φ) m) * (FR.A u₃ *ᵥ φ) m) +
          (∑ m : M, star ((FR.E u₃ *ᵥ φ) m) * (FR.E u₃ *ᵥ φ) m) +
          (2 * (t : ℂ) ^ 2) * (∑ m : M, star (φ m) * φ m) -
          (t : ℂ) * (∑ m : M, star (φ m) * ((FR.A u₃ *ᵥ φ) m + (FR.E u₃ *ᵥ φ) m)) -
          (t : ℂ) * (∑ m : M, (star ((FR.A u₃ *ᵥ φ) m) + star ((FR.E u₃ *ᵥ φ) m)) * φ m) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [rA, rE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hExp, hInA, hInE, hCross, hCross']
      have hCoef : (1 : ℂ) + 1 + 2 * (t : ℂ) ^ 2 - (t : ℂ) * (s : ℂ) - (t : ℂ) * (s : ℂ) = 0 := by
        have hR : (1 : ℝ) + 1 + 2 * t ^ 2 - t * s - t * s = 0 := by dsimp only [t, s]; nlinarith [hFour]
        exact_mod_cast hR
      linear_combination hCoef * (∑ m : M, star (φ m) * φ m)
    have hSumRe : ∑ m : M, (Complex.normSq (rA m) + Complex.normSq (rE m)) = 0 := by
      have h := congrArg Complex.re hSumNorm
      simp only [Complex.re_sum, Complex.add_re, Complex.zero_re] at h
      convert h using 1; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul']
      simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
    have hAll0 : ∀ m : M, Complex.normSq (rA m) + Complex.normSq (rE m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))).mp hSumRe |>
        fun h m => h m (Finset.mem_univ m)
    ext m
    have hm0 : Complex.normSq (rA m) = 0 := by linarith [hAll0 m, Complex.normSq_nonneg (rA m), Complex.normSq_nonneg (rE m)]
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hm0)
  exact ⟨hB1.1, hB1.2, hB2.1, hB2.2, hB3.1, hB3.2, hA3_eq⟩

private lemma cK_eq_zero_of_isPureChoiA {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hPC : IsPureChoiA H g) :
    ∀ v : Fin 3 → ℝ, (r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hgl hgr hPC).1.cK v = 0 := by
  let Fpkg := r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hgl hgr hPC
  let F := Fpkg.1
  by_contra hNotAll
  push_neg at hNotAll
  obtain ⟨vNe, hvNe⟩ := hNotAll
  -- Build ONB `(v₁, v₂, v₃)` with `F.cK v₁ = 0, F.cK v₂ = 0, F.cK v₃ ≠ 0`:
  let wK : Fin 3 → ℝ := ![F.cK ![1, 0, 0], F.cK ![0, 1, 0], F.cK ![0, 0, 1]]
  have hcK_dot : ∀ v : Fin 3 → ℝ, F.cK v = vec3Dot wK v := by
    intro v
    have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, vec3Dot, wK, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hwK_ne : wK ≠ 0 := fun h0 => hvNe (by rw [hcK_dot, h0]; simp [vec3Dot])
  obtain ⟨v₃, v₁, v₂, aK, hONB312, haK, hwK_eq⟩ := exists_orientedONB_first wK hwK_ne
  have hONB : IsOrientedONB v₁ v₂ v₃ := isOrientedONB_cycle1 hONB312
  have hc1 : F.cK v₁ = 0 := by
    rw [hcK_dot, hwK_eq]; simp [vec3Dot, Pi.smul_apply, smul_eq_mul]
    have h := hONB312.2.2.2.1; simp only [vec3Dot] at h; nlinarith
  have hc2 : F.cK v₂ = 0 := by
    rw [hcK_dot, hwK_eq]; simp [vec3Dot, Pi.smul_apply, smul_eq_mul]
    have h := hONB312.2.2.2.2.1; simp only [vec3Dot] at h; nlinarith
  have hc3 : F.cK v₃ ≠ 0 := by
    rw [hcK_dot, hwK_eq]
    have h1 : vec3Dot (aK • v₃) v₃ = aK * vec3Dot v₃ v₃ := by simp [vec3Dot]; ring
    rw [h1, hONB312.1, mul_one]; exact haK.ne'
  -- Fixed edge `(i0, j0)` of `H`:
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h; apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  obtain ⟨i0, j0, hij0_ne, hHij0⟩ := hPair
  let Cmap : (Fin 3 → ℝ) → CMatrix Qubit Qubit := fun v a1 a2 =>
    (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, i0) (a2, j0) / H i0 j0
  have hCmap_off : ∀ v a1 a2 m1 m2, m1 ≠ m2 →
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = Cmap v a1 a2 * H m1 m2 := by
    intro v a1 a2 m1 m2 hm
    obtain ⟨d, c, hdc⟩ := hPC (pauliVec v) a1 a2
    have h0 := congrFun (congrFun hdc i0) j0
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hij0_ne, ite_false, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h0
    have hc : Cmap v a1 a2 = c := by dsimp only [Cmap]; rw [h0, mul_div_cancel_right₀ _ hHij0]
    have h1 := congrFun (congrFun hdc m1) m2
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hm, ite_false, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h1
    rw [hc, h1]
  have hCmap_herm : ∀ v, (Cmap v).IsHermitian := by
    intro v; rw [Matrix.IsHermitian]; ext a1 a2
    have hPv : (pauliVec v)ᴴ = pauliVec v := by
      ext x y; fin_cases x <;> fin_cases y <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
    have hUh : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv, Matrix.mul_assoc]
    have h1 := congrFun (congrFun hUh.eq (a1, j0)) (a2, i0)
    simp only [Matrix.conjTranspose_apply] at h1
    have hHsym : star (H i0 j0) = H j0 i0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j0) i0
    have h2 := hCmap_off v a1 a2 j0 i0 hij0_ne.symm
    have hHji : H j0 i0 ≠ 0 := by rw [← hHsym]; exact star_ne_zero.mpr hHij0
    simp only [Matrix.conjTranspose_apply, Cmap, star_div₀, h1, h2, hHsym]
    exact mul_div_cancel_right₀ _ hHji
  have hCmap_tr : ∀ v, Cmap v 0 0 + Cmap v 1 1 = (F.cK v : ℂ) := by
    intro v
    have hK := congrFun (congrFun (F.hK v) i0) j0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      hij0_ne, ite_false, zero_add, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, sub_neg_eq_add] at hK
    have hA0 := Fpkg.2.1 v i0 j0
    have hE0 := Fpkg.2.2.2 v i0 j0
    have hSum : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, i0) (0, j0) +
        (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, i0) (1, j0) = (F.cK v : ℂ) * H i0 j0 := by
      rw [← hA0, ← hE0, add_comm]; exact hK
    dsimp only [Cmap]
    rw [← add_div, hSum, mul_div_cancel_right₀ _ hHij0]
  -- Case 1: `Cmap v₁ = 0 ∧ Cmap v₂ = 0` → `Φ(v₁), Φ(v₂)` diagonal in `M` → `Φ(v₃)` diagonal in `M` → `cK v₃ = 0`!
  by_cases hC12 : Cmap v₁ = 0 ∧ Cmap v₂ = 0
  · have hDiag12 : ∀ (k : Fin 3 → ℝ), Cmap k = 0 → ∀ a1 a2 m1 m2, m1 ≠ m2 →
        (gᴴ * (pauliVec k ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = 0 := by
      intro k hk a1 a2 m1 m2 hm
      rw [hCmap_off k a1 a2 m1 m2 hm, hk, Matrix.zero_apply, zero_mul]
    have hV3_mul : pauliVec v₁ * pauliVec v₂ = Complex.I • pauliVec v₃ := by
      rw [pauliVec_mul, hONB.2.2.2.1, hONB.2.2.2.2.2.2]; simp
    have hΦ3_eq : gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g =
        (-Complex.I) • ((gᴴ * (pauliVec v₁ ⊗ₖ (1 : CMatrix M M)) * g) *
                        (gᴴ * (pauliVec v₂ ⊗ₖ (1 : CMatrix M M)) * g)) := by
      have hProd : (gᴴ * (pauliVec v₁ ⊗ₖ (1 : CMatrix M M)) * g) *
          (gᴴ * (pauliVec v₂ ⊗ₖ (1 : CMatrix M M)) * g) =
          Complex.I • (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) := by
        calc _ = gᴴ * ((pauliVec v₁ * pauliVec v₂) ⊗ₖ (1 : CMatrix M M)) * g := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul,
                  ← Matrix.mul_assoc (pauliVec v₁ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = gᴴ * ((Complex.I • pauliVec v₃) ⊗ₖ (1 : CMatrix M M)) * g := by rw [hV3_mul]
          _ = Complex.I • (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) := by
                have hKs : (Complex.I • pauliVec v₃) ⊗ₖ (1 : CMatrix M M) =
                    Complex.I • (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) := by
                  ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
                rw [hKs, Matrix.mul_smul, Matrix.smul_mul]
      rw [hProd, smul_smul]; simp
    have hZero3 : ∀ a1 a2, (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g) (a1, i0) (a2, j0) = 0 := by
      intro a1 a2
      rw [hΦ3_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS : ∑ x : Qubit, ∑ m : M,
          (gᴴ * (pauliVec v₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, i0) (x, m) *
          (gᴴ * (pauliVec v₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m) (a2, j0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : i0 = m
        · subst h1; rw [hDiag12 v₂ hC12.2 x a2 i0 j0 hij0_ne, mul_zero]
        · rw [hDiag12 v₁ hC12.1 a1 x i0 m h1, zero_mul]
      rw [hS, mul_zero]
    have hC3 : Cmap v₃ = 0 := by ext a1 a2; simp [Cmap, hZero3 a1 a2]
    have hTr3 := hCmap_tr v₃; rw [hC3] at hTr3; simp at hTr3
    exact hc3 (Complex.ofReal_eq_zero.mp hTr3.symm)
  -- Case 2: `Cmap v₁ ≠ 0 ∨ Cmap v₂ ≠ 0` → right-rotate `g` by `UR ∈ SU(2)` so `F_R.b v₀ ≠ 0` → Control D contradiction!
  · have hEx0 : ∃ v₀ : Fin 3 → ℝ, (v₀ = v₁ ∨ v₀ = v₂) ∧ Cmap v₀ ≠ 0 := by
      by_cases h1 : Cmap v₁ = 0
      · exact ⟨v₂, Or.inr rfl, fun h2 => hC12 ⟨h1, h2⟩⟩
      · exact ⟨v₁, Or.inl rfl, h1⟩
    obtain ⟨v₀, hv₀_mem, hC0_ne⟩ := hEx0
    have hc0 : F.cK v₀ = 0 := by rcases hv₀_mem with rfl | rfl <;> assumption
    have hC0_tr : Cmap v₀ 0 0 + Cmap v₀ 1 1 = 0 := by rw [hCmap_tr v₀, hc0, Complex.ofReal_zero]
    -- Write traceless Hermitian `Cmap v₀ = pauliVec w₀` with `w₀ ≠ 0`:
    let w₀ : Fin 3 → ℝ := ![(Cmap v₀ 0 1).re, -(Cmap v₀ 0 1).im, (Cmap v₀ 0 0).re]
    have hC0_eq_p : Cmap v₀ = pauliVec w₀ := by
      have hH0 := hCmap_herm v₀
      have h00_im : (Cmap v₀ 0 0).im = 0 := by
        have h := congrFun (congrFun hH0.eq 0) 0; simp only [Matrix.conjTranspose_apply] at h
        have hi := congrArg Complex.im h; simp at hi; linarith
      have h10 : Cmap v₀ 1 0 = star (Cmap v₀ 0 1) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH0.eq 1) 0).symm
      ext a b; fin_cases a <;> fin_cases b
      · apply Complex.ext <;> simp [w₀, pauliVec, pauliX, pauliY, pauliZ, h00_im]
      · apply Complex.ext <;> simp [w₀, pauliVec, pauliX, pauliY, pauliZ]
      · change Cmap v₀ 1 0 = pauliVec w₀ 1 0
        rw [h10]; apply Complex.ext <;> simp [w₀, pauliVec, pauliX, pauliY, pauliZ]
      · change Cmap v₀ 1 1 = pauliVec w₀ 1 1
        have h11 : Cmap v₀ 1 1 = -Cmap v₀ 0 0 := eq_neg_of_add_eq_zero_right hC0_tr
        rw [h11]; apply Complex.ext <;> simp [w₀, pauliVec, pauliX, pauliY, pauliZ, h00_im]
    have hw₀_ne : w₀ ≠ 0 := fun h0 => hC0_ne (by rw [hC0_eq_p, h0]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauliVec, pauliX, pauliY, pauliZ])
    obtain ⟨w₁, w₂, w₃, r₀, hONB_w, hr₀_pos, hw₀_eq⟩ := exists_orientedONB_first w₀ hw₀_ne
    obtain ⟨UR, hURL, hURR, hURX, _, _⟩ := su2_of_orientedONB w₁ w₂ w₃ hONB_w
    let gR := g * (UR ⊗ₖ (1 : CMatrix M M))
    have hKR_L : (UR ⊗ₖ (1 : CMatrix M M))ᴴ * (UR ⊗ₖ (1 : CMatrix M M)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hURL, Matrix.one_mul, Matrix.one_kronecker_one]
    have hKR_R : (UR ⊗ₖ (1 : CMatrix M M)) * (UR ⊗ₖ (1 : CMatrix M M))ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hURR, Matrix.one_mul, Matrix.one_kronecker_one]
    have hgRL : gRᴴ * gR = 1 := by
      simp only [gR, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]; exact hKR_L
    have hgRR : gR * gRᴴ = 1 := by
      simp only [gR, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (UR ⊗ₖ (1 : CMatrix M M)), hKR_R, Matrix.one_mul]; exact hgr
    have hPC_R : IsPureChoiA H gR := isPureChoiA_right_mul_qubit H g hPC UR
    let FRpkg := r3BlockFamily_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR hPC_R
    let FR := FRpkg.1
    -- Express `(gRᴴ (pauliVec v ⊗ 1) gR) (a1, i0) (a2, j0) = (URᴴ * Cmap v * UR) a1 a2 * H i0 j0`:
    have hCmap_R : ∀ v a1 a2,
        (gRᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gR) (a1, i0) (a2, j0) =
        (URᴴ * Cmap v * UR) a1 a2 * H i0 j0 := by
      intro v a1 a2
      have hConj : gRᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gR =
          (URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (UR ⊗ₖ (1 : CMatrix M M)) := by
        simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc]
      rw [hConj, Matrix.mul_apply, Fintype.sum_prod_type]
      have hR : ∀ x2 : Qubit,
          ∑ y2 : M, ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (a1, i0) (x2, y2) *
            (UR ⊗ₖ (1 : CMatrix M M)) (x2, y2) (a2, j0) =
          ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (a1, i0) (x2, j0) * UR x2 a2 := by
        intro x2; rw [Finset.sum_eq_single j0]
        · simp [Matrix.kroneckerMap_apply]
        · intro y2 _ hy2; simp [Matrix.kroneckerMap_apply, hy2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hR]
      have hL : ∀ x2 : Qubit,
          ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (a1, i0) (x2, j0) =
          ∑ x1 : Qubit, URᴴ a1 x1 * (Cmap v x1 x2 * H i0 j0) := by
        intro x2; rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single i0]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one,
            hCmap_off v x1 x2 i0 j0 hij0_ne]
        · intro y1 _ hy1; simp [Matrix.kroneckerMap_apply, Ne.symm hy1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hL]; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => by ring
    have hcK_R : ∀ v, FR.cK v = F.cK v := by
      intro v
      have hKR := congrFun (congrFun (FR.hK v) i0) j0
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        hij0_ne, ite_false, zero_add, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
        neg_mul, one_mul, sub_neg_eq_add] at hKR
      rw [FRpkg.2.1 v i0 j0, FRpkg.2.2.2 v i0 j0, hCmap_R v 0 0, hCmap_R v 1 1] at hKR
      have hTr_eq : (URᴴ * Cmap v * UR) 0 0 + (URᴴ * Cmap v * UR) 1 1 = Cmap v 0 0 + Cmap v 1 1 := by
        have h1 : Matrix.trace (URᴴ * Cmap v * UR) = Matrix.trace (Cmap v) := by
          rw [Matrix.trace_mul_cycle, hURR, Matrix.one_mul]
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h1
      have hC : ((FR.cK v : ℝ) : ℂ) * H i0 j0 = ((F.cK v : ℝ) : ℂ) * H i0 j0 := by
        rw [← hCmap_tr v, ← hTr_eq]; linear_combination -hKR
      exact Complex.ofReal_inj.mp (mul_right_cancel₀ hHij0 hC)
    have hb_R0 : FR.b v₀ ≠ 0 := by
      have hBR := congrFun (congrFun (FR.hB v₀) i0) j0
      simp only [Matrix.add_apply, Matrix.diagonal_apply, hij0_ne, ite_false, zero_add,
        Matrix.smul_apply, smul_eq_mul] at hBR
      rw [FRpkg.2.2.1 v₀ i0 j0, hCmap_R v₀ 0 1] at hBR
      have hU0 : URᴴ * Cmap v₀ * UR = (r₀ : ℂ) • pauliX := by
        rw [hC0_eq_p, hw₀_eq]
        have hPs : pauliVec (r₀ • w₁) = (r₀ : ℂ) • pauliVec w₁ := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [pauliVec, pauliX, pauliY, pauliZ, Pi.smul_apply, smul_eq_mul] <;> ring
        rw [hPs, Matrix.mul_smul, Matrix.smul_mul, hURX]
      rw [hU0] at hBR
      have hEq : FR.b v₀ = (r₀ : ℂ) := by
        have h1 : (r₀ : ℂ) * H i0 j0 = FR.b v₀ * H i0 j0 := by
          simpa [pauliX] using hBR
        exact (mul_right_cancel₀ hHij0 h1).symm
      rw [hEq]; exact Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
    have hbP_R : FR.b v₁ ≠ 0 ∨ FR.b v₂ ≠ 0 := by
      rcases hv₀_mem with rfl | rfl
      · exact Or.inl hb_R0
      · exact Or.inr hb_R0
    -- Apply `isR3ControlDFamily_of_cK3_ne_and_bP_ne` to `FR`!
    obtain ⟨u₁, u₂, u₃, hONB_u, huc1, huc2, huc3, hubP, hAllC⟩ :=
      isR3ControlDFamily_of_cK3_ne_and_bP_ne FR v₁ v₂ v₃ hONB
        (by rw [hcK_R, hc1]) (by rw [hcK_R, hc2]) (by rw [hcK_R]; exact hc3) hbP_R
    let c := compOf H hH i0
    have hi0_c : compOf H hH i0 = c := rfl
    have hj0_c : compOf H hH j0 = c :=
      ((compOf_eq_iff H hH i0 j0).mpr (Relation.ReflTransGen.single ⟨hij0_ne, hHij0⟩)).symm
    obtain ⟨z₁, z₂, z₃, κ₃, lam₀, lam₁, α, hComp, hlamNe, hQuad, hZero, hFour, hz1, hz2, hz3⟩ :=
      hAllC c i0 j0 hi0_c hj0_c hHij0
    let J := {k : M // compOf H hH k = c}
    let M₀ : CMatrix J J := Matrix.diagonal (fun k : J => (α k.1 : ℂ)) + restrictH H hH c
    have hM₀_h : M₀.IsHermitian := by
      ext x y; simp only [M₀, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        restrictH, restrictToComp, star_add]
      have hSym := congrFun (congrFun hH.eq x.1) y.1
      simp only [Matrix.conjTranspose_apply] at hSym
      rw [hSym]; by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    let Q : CMatrix J J := (hM₀_h.eigenvectorUnitary : CMatrix J J)
    let μ : J → ℝ := hM₀_h.eigenvalues
    have hQ_L : Qᴴ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM₀_h.eigenvectorUnitary
    have hQ_R : Q * Qᴴ = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM₀_h.eigenvectorUnitary
    have hSpec : M₀ = Q * Matrix.diagonal (fun k : J => (μ k : ℂ)) * Qᴴ := by
      simpa only [Q, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM₀_h.spectral_theorem
    have hμ_dich : ∀ k : J, μ k = lam₀ ∨ μ k = lam₁ := by
      intro k
      have hMQ : M₀ * Q = Q * Matrix.diagonal (fun j : J => (μ j : ℂ)) := by
        rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hQ_L, Matrix.mul_one]
      have hQ0 : Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q = 0 := by
        rw [hQuad, Matrix.mul_zero, Matrix.zero_mul]
      have hDiagQ : Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q =
          Matrix.diagonal (fun j : J => ((μ j : ℂ) - (lam₀ : ℂ)) * ((μ j : ℂ) - (lam₁ : ℂ))) := by
        have hSub : ∀ t : ℝ, (M₀ - (t : ℂ) • 1) * Q = Q * Matrix.diagonal (fun j : J => (μ j : ℂ) - (t : ℂ)) := fun t => by
          rw [Matrix.sub_mul, hMQ, Matrix.smul_mul, Matrix.one_mul]
          ext a b; simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; ring
        calc Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * (M₀ - (lam₁ : ℂ) • 1)) * Q
            = Qᴴ * (M₀ - (lam₀ : ℂ) • 1) * ((M₀ - (lam₁ : ℂ) • 1) * Q) := by simp only [Matrix.mul_assoc]
          _ = Qᴴ * ((M₀ - (lam₀ : ℂ) • 1) * Q) * Matrix.diagonal (fun j : J => (μ j : ℂ) - (lam₁ : ℂ)) := by
                rw [hSub lam₁]; simp only [Matrix.mul_assoc]
          _ = (Qᴴ * Q) * (Matrix.diagonal (fun j : J => (μ j : ℂ) - (lam₀ : ℂ)) *
                Matrix.diagonal (fun j : J => (μ j : ℂ) - (lam₁ : ℂ))) := by
                rw [hSub lam₀]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQ_L, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      have hk := congrFun (congrFun (hDiagQ.symm.trans hQ0) k) k
      simp only [Matrix.diagonal_apply, ite_true, Matrix.zero_apply, mul_eq_zero, sub_eq_zero,
        Complex.ofReal_inj] at hk
      exact hk
    have hEx_lam1 : ∃ k₁ : J, μ k₁ = lam₁ := by
      by_contra hAll0; push_neg at hAll0
      have hM0_sc : M₀ = (lam₀ : ℂ) • 1 := by
        have hD : Matrix.diagonal (fun k : J => (μ k : ℂ)) = (lam₀ : ℂ) • 1 := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [(hμ_dich a).resolve_right (hAll0 a)]
          · simp [hab]
        rw [hSpec, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_R]
      have h0 := congrFun (congrFun hM0_sc ⟨i0, hi0_c⟩) ⟨j0, hj0_c⟩
      have hneJ : (⟨i0, hi0_c⟩ : J) ≠ ⟨j0, hj0_c⟩ := fun h => hij0_ne (congrArg Subtype.val h)
      simp only [M₀, restrictH, restrictToComp, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.one_apply, hneJ, ite_false, zero_add, smul_eq_mul, mul_zero] at h0
      exact hHij0 h0
    obtain ⟨k₁, hk₁⟩ := hEx_lam1
    let s : ℝ := κ₃ + FR.cK u₃ * lam₁
    have hs_sq : s ^ 2 = 4 := hFour
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h0 => by rw [h0] at hs_sq; norm_num at hs_sq)
    have hOnLam1 := controlD_on_lam1 FR u₁ u₂ u₃ hONB_u c z₁ z₂ z₃ κ₃ lam₁ α hComp hFour hz1 hz2 hz3
    -- Take unit eigenvector `ψ₁` for `lam₁`:
    let ψ₁ : M → ℂ := fun m => if hm : compOf H hH m = c then Q ⟨m, hm⟩ k₁ else 0
    have hψ₁_supp : ∀ m, compOf H hH m ≠ c → ψ₁ m = 0 := fun m hm => by simp [ψ₁, hm]
    have hψ₁_eig : ∀ j : J, (M₀ *ᵥ (fun x : J => ψ₁ x.1)) j = (lam₁ : ℂ) * ψ₁ j.1 := by
      intro j
      have hMQ := congrFun (congrFun (show M₀ * Q = Q * Matrix.diagonal (fun x : J => (μ x : ℂ)) by
        rw [hSpec, Matrix.mul_assoc, Matrix.mul_assoc, hQ_L, Matrix.mul_one]) j) k₁
      rw [Matrix.mul_diagonal, hk₁] at hMQ
      have hEqFun : (fun x : J => ψ₁ x.1) = fun x : J => Q x k₁ := funext fun x => by simp [ψ₁, x.2]
      rw [hEqFun, show ψ₁ j.1 = Q j k₁ by simp [ψ₁, j.2]]
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm (lam₁ : ℂ)] using hMQ
    have hψ₁_norm : ∑ m : M, star (ψ₁ m) * ψ₁ m = 1 := by
      have h1 := congrFun (congrFun hQ_L k₁) k₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h1
      rw [← h1]; symm
      calc ∑ x : J, star (Q x k₁) * Q x k₁
          = ∑ x ∈ Finset.univ.filter (fun r : M => compOf H hH r = c), star (ψ₁ x) * ψ₁ x := by
              refine Finset.sum_bij (fun (x : J) _ => x.1)
                (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                (fun a _ b _ hab => Subtype.ext hab)
                (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
                (fun x _ => by simp [ψ₁, x.2])
        _ = ∑ m : M, star (ψ₁ m) * ψ₁ m := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
              have hne : compOf H hH r ≠ c := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [ψ₁, hne]
    -- Pick `u₀ ∈ {u₁, u₂}` with `FR.b u₀ ≠ 0`:
    have hEx_u0 : ∃ (u₀ : Fin 3 → ℝ) (z₀ : ℂ),
        FR.b u₀ ≠ 0 ∧ FR.A u₀ * FR.A u₃ + FR.A u₃ * FR.A u₀ + FR.B u₀ * (FR.B u₃)ᴴ + FR.B u₃ * (FR.B u₀)ᴴ = 0 ∧
        vec3Dot u₀ u₀ = 1 ∧ FR.cK u₀ = 0 ∧
        (∀ i, compOf H hH i = c → FR.DK u₀ i = 0 ∧ FR.DB u₀ i = z₀ + FR.b u₀ * (α i : ℂ)) ∧
        z₀ + FR.b u₀ * (lam₁ : ℂ) = 0 ∧ FR.B u₀ *ᵥ ψ₁ = 0 ∧ (FR.B u₀)ᴴ *ᵥ ψ₁ = 0 := by
      have hAct1 := hOnLam1 ψ₁ hψ₁_supp hψ₁_eig
      rcases hubP with h1 | h2
      · exact ⟨u₁, z₁, h1, FR.hAnti00 u₁ u₃ (-u₂) (isOrientedONB_13m2 hONB_u), hONB_u.1, huc1,
          fun i hi => ⟨(hComp i hi).1, (hComp i hi).2.2.1⟩, hz1, hAct1.1, hAct1.2.1⟩
      · exact ⟨u₂, z₂, h2, FR.hAnti00 u₂ u₃ u₁ (isOrientedONB_cycle1 hONB_u), hONB_u.2.1, huc2,
          fun i hi => ⟨(hComp i hi).2.1, (hComp i hi).2.2.2.1⟩, hz2, hAct1.2.2.1, hAct1.2.2.2.1⟩
    obtain ⟨u₀, z₀, hb0_ne, hAnti, hdot00, hcK0, hComp0, hz0, hB0_ψ, hB0H_ψ⟩ := hEx_u0
    -- Show `φ := FR.A u₀ *ᵥ ψ₁` is ALSO supported on `c` and satisfies `M₀ *ᵥ φ|_J = lam₁ • φ|_J`!
    let φ : M → ℂ := FR.A u₀ *ᵥ ψ₁
    have hφ_supp : ∀ m, compOf H hH m ≠ c → φ m = 0 := by
      intro m hm
      obtain ⟨dA, cA, hA_eq⟩ := hPC_R (pauliVec u₀) 0 0
      have hA_eq' : FR.A u₀ = Matrix.diagonal dA + cA • H := by
        ext x y; rw [FRpkg.2.1 u₀ x y]; exact congrFun (congrFun hA_eq x) y
      simp only [φ, hA_eq', Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hψ₁_supp m hm, mul_zero, zero_add]
      have hH0 : (H *ᵥ ψ₁) m = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : compOf H hH r = c
        · have hHr : H m r = 0 := by
            by_contra hne
            have hmr : m ≠ r := fun h => by subst h; exact hm hr
            exact hm (((compOf_eq_iff H hH m r).mpr (Relation.ReflTransGen.single ⟨hmr, hne⟩)).trans hr)
          rw [hHr, zero_mul]
        · rw [hψ₁_supp r hr, mul_zero]
      rw [hH0, mul_zero]
    have hE0_ψ : FR.E u₀ *ᵥ ψ₁ = -φ := by
      have hK := FR.hK u₀
      simp only [hcK0, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_neg,
        Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add] at hK
      ext m
      have hm := congrFun (congrArg (· *ᵥ ψ₁) hK) m
      simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.neg_apply] at hm ⊢
      by_cases hc : compOf H hH m = c
      · rw [(hComp0 m hc).1] at hm; simp only [Complex.ofReal_zero, zero_mul] at hm
        exact eq_neg_of_add_eq_zero_left hm
      · rw [hψ₁_supp m hc, mul_zero] at hm; exact eq_neg_of_add_eq_zero_left hm
    have hB0_φ : FR.B u₀ *ᵥ φ = 0 := by
      have h01 := FR.hSq01 u₀
      have h := congrArg (· *ᵥ ψ₁) h01; dsimp only at h
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB0_ψ, Matrix.mulVec_zero,
        zero_add, hE0_ψ, Matrix.mulVec_neg, Matrix.zero_mulVec] at h
      exact neg_eq_zero.mp h
    have hφ_eig : ∀ j : J, (M₀ *ᵥ (fun x : J => φ x.1)) j = (lam₁ : ℂ) * φ j.1 := by
      intro j
      have hB0j := congrFun hB0_φ j.1
      rw [FR.hB u₀, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul] at hB0j
      simp only [Pi.zero_apply] at hB0j
      have hHmul : (H *ᵥ φ) j.1 = (restrictH H hH c *ᵥ (fun x : J => φ x.1)) j := by
        simp only [Matrix.mulVec, dotProduct, restrictH, restrictToComp]
        symm
        calc ∑ x : J, H j.1 x.1 * φ x.1
            = ∑ x ∈ Finset.univ.filter (fun r : M => compOf H hH r = c), H j.1 x * φ x := by
                refine Finset.sum_bij (fun (x : J) _ => x.1)
                  (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
                  (fun a _ b _ hab => Subtype.ext hab)
                  (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
          _ = ∑ x : M, H j.1 x * φ x := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
                have hne : compOf H hH r ≠ c := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                rw [hφ_supp r hne, mul_zero]
      rw [(hComp0 j.1 j.2).2, hHmul] at hB0j
      have hz0' : z₀ = -(FR.b u₀ * (lam₁ : ℂ)) := eq_neg_of_add_eq_zero_left hz0
      rw [hz0'] at hB0j
      have hFact : FR.b u₀ * ((M₀ *ᵥ (fun x : J => φ x.1)) j - (lam₁ : ℂ) * φ j.1) = 0 := by
        simp only [M₀, Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply]
        linear_combination hB0j
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFact).resolve_left hb0_ne)
    -- Apply `(A₀ A₃ + A₃ A₀) *ᵥ ψ₁ = 0` → `s • φ = 0` → `φ = 0` → `ψ₁ = 0`!
    have hA3_ψ := (hOnLam1 ψ₁ hψ₁_supp hψ₁_eig).2.2.2.2.2.2
    have hB3H_ψ := (hOnLam1 ψ₁ hψ₁_supp hψ₁_eig).2.2.2.2.2.1
    have hA3_φ := (hOnLam1 φ hφ_supp hφ_eig).2.2.2.2.2.2
    have hAnti_ψ := congrArg (· *ᵥ ψ₁) hAnti; dsimp only at hAnti_ψ
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hB3H_ψ, hB0H_ψ, Matrix.mulVec_zero,
      add_zero, Matrix.zero_mulVec] at hAnti_ψ
    rw [hA3_ψ, Matrix.mulVec_smul, show FR.A u₀ *ᵥ ψ₁ = φ from rfl, hA3_φ] at hAnti_ψ
    have hSφ : (s : ℂ) • φ = 0 := by
      ext m
      have hm := congrFun hAnti_ψ m
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hm ⊢
      dsimp only [s]; push_cast at hm ⊢; linear_combination hm
    have hφ0 : φ = 0 := (smul_eq_zero.mp hSφ).resolve_left hs_ne
    have h00_0 := FR.hSq00 u₀
    rw [hdot00, Complex.ofReal_one, one_smul] at h00_0
    have hψ0 : ψ₁ = 0 := by
      have h := congrArg (· *ᵥ ψ₁) h00_0; dsimp only at h
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show FR.A u₀ *ᵥ ψ₁ = φ from rfl,
        hφ0, hB0H_ψ, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h
      exact h.symm
    rw [hψ0] at hψ₁_norm; simp at hψ₁_norm

/-- **Bloch Unification Theorem (`r3_isPureChoiA_to_compPureChoi`):**
Any active unitary `g` with `IsPureChoiA H g` becomes a Rank-2 `IsR3CompPureChoiFamily` after right-multiplying
by an explicit `2×2` unitary `UR`! -/
theorem r3_isPureChoiA_to_compPureChoi {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (hgr : g * gᴴ = 1)
    (hPC : IsPureChoiA H g)
    (hAct : ∃ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (i j : M),
      i ≠ j ∧ (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, j) ≠ 0) :
    ∃ (UR : CMatrix Qubit Qubit) (hURL : URᴴ * UR = 1) (hURR : UR * URᴴ = 1),
      let gR := g * (UR ⊗ₖ (1 : CMatrix M M))
      have hgRL : gRᴴ * gR = 1 := by
        simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hURL, Matrix.one_mul,
          Matrix.one_kronecker_one]
      have hgRR : gR * gRᴴ = 1 := by
        simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (UR ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, hURR, Matrix.one_mul,
          Matrix.one_kronecker_one, Matrix.one_mul]; exact hgr
      IsR3CompPureChoiFamily (r3BlockFamily_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR
        (isPureChoiA_right_mul_qubit H g hPC UR)).1 := by
  let Fpkg := r3BlockFamily_of_isPureChoiA H hH hDiag hNe g hgl hgr hPC
  let F := Fpkg.1
  have hcK0 : ∀ v, F.cK v = 0 := cK_eq_zero_of_isPureChoiA H hH hDiag hNe g hgl hgr hPC
  have hPair : ∃ i0 j0 : M, i0 ≠ j0 ∧ H i0 j0 ≠ 0 := by
    by_contra h; push_neg at h; apply hNe; ext i j
    by_cases hij : i = j
    · subst hij; exact hDiag i
    · exact h i j hij
  obtain ⟨i0, j0, hij0_ne, hHij0⟩ := hPair
  let Cmap : (Fin 3 → ℝ) → CMatrix Qubit Qubit := fun v a1 a2 =>
    (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, i0) (a2, j0) / H i0 j0
  have hCmap_off : ∀ v a1 a2 m1 m2, m1 ≠ m2 →
      (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = Cmap v a1 a2 * H m1 m2 := by
    intro v a1 a2 m1 m2 hm
    obtain ⟨d, c, hdc⟩ := hPC (pauliVec v) a1 a2
    have h0 := congrFun (congrFun hdc i0) j0
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hij0_ne, ite_false, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h0
    have hc : Cmap v a1 a2 = c := by dsimp only [Cmap]; rw [h0, mul_div_cancel_right₀ _ hHij0]
    have h1 := congrFun (congrFun hdc m1) m2
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hm, ite_false, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h1
    rw [hc, h1]
  have hCmap_herm : ∀ v, (Cmap v).IsHermitian := by
    intro v; rw [Matrix.IsHermitian]; ext a1 a2
    have hPv : (pauliVec v)ᴴ = pauliVec v := by
      ext x y; fin_cases x <;> fin_cases y <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]
    have hUh : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
      rw [Matrix.IsHermitian]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPv, Matrix.mul_assoc]
    have h1 := congrFun (congrFun hUh.eq (a1, j0)) (a2, i0)
    simp only [Matrix.conjTranspose_apply] at h1
    have hHsym : star (H i0 j0) = H j0 i0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j0) i0
    have h2 := hCmap_off v a1 a2 j0 i0 hij0_ne.symm
    have hHji : H j0 i0 ≠ 0 := by rw [← hHsym]; exact star_ne_zero.mpr hHij0
    simp only [Matrix.conjTranspose_apply, Cmap, star_div₀, h1, h2, hHsym]
    exact mul_div_cancel_right₀ _ hHji
  have hCmap_tr : ∀ v, Cmap v 0 0 + Cmap v 1 1 = 0 := by
    intro v
    have hK := congrFun (congrFun (F.hK v) i0) j0
    simp only [hcK0 v, Complex.ofReal_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, hij0_ne, ite_false, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one,
      neg_mul, one_mul, sub_neg_eq_add] at hK
    have hSum : (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (0, i0) (0, j0) +
        (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (1, i0) (1, j0) = 0 := by
      rw [← Fpkg.2.1 v i0 j0, ← Fpkg.2.2.2 v i0 j0, add_comm]; exact hK
    dsimp only [Cmap]; rw [← add_div, hSum, zero_div]
  -- Define `ℝ`-linear Bloch map `T : ℝ³ →ₗ[ℝ] ℝ³` with `Cmap v = pauliVec (T v)`:
  let Tfun : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v => ![(Cmap v 0 1).re, -(Cmap v 0 1).im, (Cmap v 0 0).re]
  have hCmap_eq_T : ∀ v, Cmap v = pauliVec (Tfun v) := by
    intro v
    have hH0 := hCmap_herm v
    have h00_im : (Cmap v 0 0).im = 0 := by
      have h := congrFun (congrFun hH0.eq 0) 0; simp only [Matrix.conjTranspose_apply] at h
      have hi := congrArg Complex.im h; simp at hi; linarith
    have h10 : Cmap v 1 0 = star (Cmap v 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH0.eq 1) 0).symm
    ext a b; fin_cases a <;> fin_cases b
    · apply Complex.ext <;> simp [Tfun, pauliVec, pauliX, pauliY, pauliZ, h00_im]
    · apply Complex.ext <;> simp [Tfun, pauliVec, pauliX, pauliY, pauliZ]
    · change Cmap v 1 0 = pauliVec (Tfun v) 1 0
      rw [h10]; apply Complex.ext <;> simp [Tfun, pauliVec, pauliX, pauliY, pauliZ]
    · change Cmap v 1 1 = pauliVec (Tfun v) 1 1
      have h11 : Cmap v 1 1 = -Cmap v 0 0 := eq_neg_of_add_eq_zero_right (hCmap_tr v)
      rw [h11]; apply Complex.ext <;> simp [Tfun, pauliVec, pauliX, pauliY, pauliZ, h00_im]
  have hCmap_add : ∀ u v, Cmap (u + v) = Cmap u + Cmap v := fun u v => by
    have hP : pauliVec (u + v) = pauliVec u + pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.add_apply] <;> ring
    have hK : (pauliVec u + pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        pauliVec u ⊗ₖ (1 : CMatrix M M) + pauliVec v ⊗ₖ (1 : CMatrix M M) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    ext a1 a2; simp only [Cmap, hP, hK, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_div]
  have hCmap_smul : ∀ (r : ℝ) v, Cmap (r • v) = (r : ℂ) • Cmap v := fun r v => by
    have hP : pauliVec (r • v) = (r : ℂ) • pauliVec v := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.smul_apply, smul_eq_mul] <;> ring
    have hK : ((r : ℂ) • pauliVec v) ⊗ₖ (1 : CMatrix M M) =
        (r : ℂ) • (pauliVec v ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
    ext a1 a2; simp only [Cmap, hP, hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, mul_div_assoc]
  have hT_add : ∀ u v, Tfun (u + v) = Tfun u + Tfun v := fun u v => by
    ext k; fin_cases k
    · simp [Tfun, hCmap_add]
    · simp [Tfun, hCmap_add]; ring
    · simp [Tfun, hCmap_add]
  have hT_smul : ∀ (r : ℝ) v, Tfun (r • v) = r • Tfun v := fun r v => by
    ext k; fin_cases k <;> simp [Tfun, hCmap_smul]
  -- Step 1: `∃ va, Tfun va ≠ 0` (from `hAct`):
  have hEx_a : ∃ va : Fin 3 → ℝ, Tfun va ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    obtain ⟨O, a1, a2, i, j, hij, hne⟩ := hAct
    have hO : O = ((O 0 0 + O 1 1) / 2) • (1 : CMatrix Qubit Qubit) +
        ((O 0 1 + O 1 0) / 2) • pauliVec ![1, 0, 0] +
        (Complex.I * (O 0 1 - O 1 0) / 2) • pauliVec ![0, 1, 0] +
        ((O 0 0 - O 1 1) / 2) • pauliVec ![0, 0, 1] := by
      ext x y; fin_cases x <;> fin_cases y
      · simp [pauliVec, pauliX, pauliY, pauliZ]; ring
      · simp [pauliVec, pauliX, pauliY, pauliZ]; ring_nf; simp [Complex.I_sq]; ring
      · simp [pauliVec, pauliX, pauliY, pauliZ]; ring_nf; simp [Complex.I_sq]; ring
      · simp [pauliVec, pauliX, pauliY, pauliZ]; ring
    have hKronAdd : ∀ A B : CMatrix Qubit Qubit, (A + B) ⊗ₖ (1 : CMatrix M M) = A ⊗ₖ 1 + B ⊗ₖ 1 := fun A B => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hKronSmul : ∀ (s : ℂ) (A : CMatrix Qubit Qubit), (s • A) ⊗ₖ (1 : CMatrix M M) = s • (A ⊗ₖ 1) := fun s A => by
      ext ⟨x1, y1⟩ ⟨x2, y2⟩; simp [Matrix.kroneckerMap_apply]; ring
    have hZ : ∀ v : Fin 3 → ℝ, (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, j) = 0 := fun v => by
      rw [hCmap_off v a1 a2 i j hij, hCmap_eq_T v, hAll0 v]
      simp [pauliVec, pauliX, pauliY, pauliZ]
    have hZ1 : (gᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix M M)) * g) (a1, i) (a2, j) = 0 := by
      rw [Matrix.one_kronecker_one, Matrix.mul_one, hgl]; simp [hij]
    apply hne
    rw [hO, hKronAdd, hKronAdd, hKronAdd, hKronSmul, hKronSmul, hKronSmul, hKronSmul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hZ1, hZ, mul_zero, add_zero]
  obtain ⟨va, hva_ne⟩ := hEx_a
  -- Step 2: `∃ vb, ∀ r : ℝ, Tfun vb ≠ r • Tfun va` (cannot be rank 1!):
  have hEx_b : ∃ vb : Fin 3 → ℝ, ∀ r : ℝ, Tfun vb ≠ r • Tfun va := by
    by_contra hR1; push_neg at hR1
    let wL : Fin 3 → ℝ := ![vec3Dot (Tfun va) (Tfun ![1, 0, 0]),
      vec3Dot (Tfun va) (Tfun ![0, 1, 0]), vec3Dot (Tfun va) (Tfun ![0, 0, 1])]
    have hDot_T : ∀ v, vec3Dot (Tfun va) (Tfun v) = vec3Dot wL v := by
      intro v
      have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hv]
      rw [hT_add, hT_add, hT_smul, hT_smul, hT_smul]
      simp only [vec3Dot, wL, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    have hwL_ne : wL ≠ 0 := fun h0 => by
      have hp := vec3Dot_pos_of_ne_zero (Tfun va) hva_ne
      rw [hDot_T va, h0] at hp; simp [vec3Dot] at hp
    obtain ⟨e₃, e₁, e₂, aL, hONB312, haL, hwL_eq⟩ := exists_orientedONB_first wL hwL_ne
    have hONB_e : IsOrientedONB e₁ e₂ e₃ := isOrientedONB_cycle1 hONB312
    have hT_zero : ∀ e : Fin 3 → ℝ, vec3Dot wL e = 0 → Cmap e = 0 := by
      intro e he
      obtain ⟨r, hr⟩ := hR1 e
      have h1 : vec3Dot (Tfun va) (Tfun e) = r * vec3Dot (Tfun va) (Tfun va) := by
        rw [hr]; simp [vec3Dot]; ring
      rw [hDot_T e, he] at h1
      have hr0 : r = 0 := (mul_eq_zero.mp h1.symm).resolve_right (vec3Dot_pos_of_ne_zero _ hva_ne).ne'
      rw [hCmap_eq_T e, hr, hr0, zero_smul]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ]
    have hC1 : Cmap e₁ = 0 := hT_zero e₁ (by
      rw [hwL_eq]; have h := hONB312.2.2.2.1; simp only [vec3Dot, Pi.smul_apply, smul_eq_mul] at h ⊢; nlinarith)
    have hC2 : Cmap e₂ = 0 := hT_zero e₂ (by
      rw [hwL_eq]; have h := hONB312.2.2.2.2.1; simp only [vec3Dot, Pi.smul_apply, smul_eq_mul] at h ⊢; nlinarith)
    have hDiag12 : ∀ (k : Fin 3 → ℝ), Cmap k = 0 → ∀ a1 a2 m1 m2, m1 ≠ m2 →
        (gᴴ * (pauliVec k ⊗ₖ (1 : CMatrix M M)) * g) (a1, m1) (a2, m2) = 0 := fun k hk a1 a2 m1 m2 hm => by
      rw [hCmap_off k a1 a2 m1 m2 hm, hk, Matrix.zero_apply, zero_mul]
    have hV3_mul : pauliVec e₁ * pauliVec e₂ = Complex.I • pauliVec e₃ := by
      rw [pauliVec_mul, hONB_e.2.2.2.1, hONB_e.2.2.2.2.2.2]; simp
    have hΦ3_eq : gᴴ * (pauliVec e₃ ⊗ₖ (1 : CMatrix M M)) * g =
        (-Complex.I) • ((gᴴ * (pauliVec e₁ ⊗ₖ (1 : CMatrix M M)) * g) *
                        (gᴴ * (pauliVec e₂ ⊗ₖ (1 : CMatrix M M)) * g)) := by
      have hProd : (gᴴ * (pauliVec e₁ ⊗ₖ (1 : CMatrix M M)) * g) *
          (gᴴ * (pauliVec e₂ ⊗ₖ (1 : CMatrix M M)) * g) =
          Complex.I • (gᴴ * (pauliVec e₃ ⊗ₖ (1 : CMatrix M M)) * g) := by
        calc _ = gᴴ * ((pauliVec e₁ * pauliVec e₂) ⊗ₖ (1 : CMatrix M M)) * g := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul,
                  ← Matrix.mul_assoc (pauliVec e₁ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = gᴴ * ((Complex.I • pauliVec e₃) ⊗ₖ (1 : CMatrix M M)) * g := by rw [hV3_mul]
          _ = Complex.I • (gᴴ * (pauliVec e₃ ⊗ₖ (1 : CMatrix M M)) * g) := by
                have hKs : (Complex.I • pauliVec e₃) ⊗ₖ (1 : CMatrix M M) =
                    Complex.I • (pauliVec e₃ ⊗ₖ (1 : CMatrix M M)) := by
                  ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
                rw [hKs, Matrix.mul_smul, Matrix.smul_mul]
      rw [hProd, smul_smul]; simp
    have hC3 : Cmap e₃ = 0 := by
      ext a1 a2; simp only [Cmap, Matrix.zero_apply]
      rw [hΦ3_eq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      have hS : ∑ x : Qubit, ∑ m : M,
          (gᴴ * (pauliVec e₁ ⊗ₖ (1 : CMatrix M M)) * g) (a1, i0) (x, m) *
          (gᴴ * (pauliVec e₂ ⊗ₖ (1 : CMatrix M M)) * g) (x, m) (a2, j0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : i0 = m
        · subst h1; rw [hDiag12 e₂ hC2 x a2 i0 j0 hij0_ne, mul_zero]
        · rw [hDiag12 e₁ hC1 a1 x i0 m h1, zero_mul]
      rw [hS, mul_zero, zero_div]
    have hTe3 : Tfun e₃ = 0 := by ext k; fin_cases k <;> simp [Tfun, hC3]
    have hContra := hDot_T e₃
    rw [hTe3, hwL_eq] at hContra
    have hL : vec3Dot (Tfun va) 0 = 0 := by simp [vec3Dot]
    have hR : vec3Dot (aL • e₃) e₃ = aL := by
      have h1 : vec3Dot (aL • e₃) e₃ = aL * vec3Dot e₃ e₃ := by simp [vec3Dot]; ring
      rw [h1, hONB312.1, mul_one]
    rw [hL, hR] at hContra; linarith
  obtain ⟨vb, hvb_ind⟩ := hEx_b
  -- Step 3: Gram-Schmidt `(Tfun va, Tfun vb)` → `UR ∈ SU(2)` via `su2_of_orientedONB`,
  -- and Gram-Schmidt `(va, vb)` → `(e₁, e₂, e₃)` with `(F_R.b e₁ * star (F_R.b e₂)).im ≠ 0`!
  obtain ⟨w₁, w₂, w₃, r₁, s₁, r₂, hONB_w, hr₁_pos, hr₂_pos, hTa_eq, hTb_eq⟩ :=
    exists_orientedONB_pair (Tfun va) (Tfun vb) hva_ne hvb_ind
  obtain ⟨UR, hURL, hURR, hURX, hURY, _⟩ := su2_of_orientedONB w₁ w₂ w₃ hONB_w
  have hva_v_ne : va ≠ 0 := fun h0 => hva_ne (by
    have h := hT_smul 0 va; simp only [zero_smul] at h; rw [h0]; exact h)
  have hvb_v_ind : ∀ r : ℝ, vb ≠ r • va := fun r hr => hvb_ind r (by rw [hr, hT_smul])
  obtain ⟨e₁, e₂, e₃, c₁, d₁, c₂, hONB_e, hc₁_pos, hc₂_pos, hva_eq, hvb_eq⟩ :=
    exists_orientedONB_pair va vb hva_v_ne hvb_v_ind
  refine ⟨UR, hURL, hURR, ?_⟩
  dsimp only
  let gR := g * (UR ⊗ₖ (1 : CMatrix M M))
  have hgRL : gRᴴ * gR = 1 := by
    simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hURL, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hgRR : gR * gRᴴ = 1 := by
    simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (UR ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, hURR, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul]; exact hgr
  have hPC_R := isPureChoiA_right_mul_qubit H g hPC UR
  let FRpkg := r3BlockFamily_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR hPC_R
  let FR := FRpkg.1
  have hcKR : ∀ v, FR.cK v = 0 := cK_eq_zero_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR hPC_R
  -- Compute `FR.b va = r₁` and `FR.b vb = s₁ - i * r₂`:
  have hFR_b : ∀ v, FR.b v = (URᴴ * Cmap v * UR) 0 1 := by
    intro v
    have hConj : gRᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gR =
        (URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g) * (UR ⊗ₖ (1 : CMatrix M M)) := by
      simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.mul_assoc]
    have hEntry : (gRᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * gR) (0, i0) (1, j0) =
        (URᴴ * Cmap v * UR) 0 1 * H i0 j0 := by
      rw [hConj, Matrix.mul_apply, Fintype.sum_prod_type]
      have hR : ∀ x2 : Qubit,
          ∑ y2 : M, ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (0, i0) (x2, y2) *
            (UR ⊗ₖ (1 : CMatrix M M)) (x2, y2) (1, j0) =
          ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (0, i0) (x2, j0) * UR x2 1 := by
        intro x2; rw [Finset.sum_eq_single j0]
        · simp [Matrix.kroneckerMap_apply]
        · intro y2 _ hy2; simp [Matrix.kroneckerMap_apply, hy2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hR]
      have hL : ∀ x2 : Qubit,
          ((URᴴ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * g)) (0, i0) (x2, j0) =
          ∑ x1 : Qubit, URᴴ 0 x1 * (Cmap v x1 x2 * H i0 j0) := by
        intro x2; rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single i0]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one,
            hCmap_off v x1 x2 i0 j0 hij0_ne]
        · intro y1 _ hy1; simp [Matrix.kroneckerMap_apply, Ne.symm hy1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hL]; simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => by ring
    have hBR := congrFun (congrFun (FR.hB v) i0) j0
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hij0_ne, ite_false, zero_add,
      Matrix.smul_apply, smul_eq_mul] at hBR
    rw [FRpkg.2.2.1 v i0 j0, hEntry] at hBR
    exact (mul_right_cancel₀ hHij0 hBR).symm
  have hba : FR.b va = (r₁ : ℂ) := by
    rw [hFR_b, hCmap_eq_T, hTa_eq]
    have hP : pauliVec (r₁ • w₁) = (r₁ : ℂ) • pauliVec w₁ := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, hURX]; simp [pauliX]
  have hbb : FR.b vb = (s₁ : ℂ) - Complex.I * (r₂ : ℂ) := by
    rw [hFR_b, hCmap_eq_T, hTb_eq]
    have hP : pauliVec (s₁ • w₁ + r₂ • w₂) = (s₁ : ℂ) • pauliVec w₁ + (r₂ : ℂ) • pauliVec w₂ := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliVec, pauliX, pauliY, pauliZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [hP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hURX, hURY]; simp [pauliX, pauliY]; ring
  have hRank2 : (FR.b e₁ * star (FR.b e₂)).im ≠ 0 := by
    have hIm_ab : (FR.b va * star (FR.b vb)).im = r₁ * r₂ := by
      rw [hba, hbb, star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      simp [Complex.mul_im, Complex.mul_re]
    have hIm_lin : (FR.b va * star (FR.b vb)).im = c₁ * c₂ * (FR.b e₁ * star (FR.b e₂)).im := by
      have h1 : FR.b va * star (FR.b vb) =
          ((c₁ * d₁ : ℝ) : ℂ) * (FR.b e₁ * star (FR.b e₁)) +
          ((c₁ * c₂ : ℝ) : ℂ) * (FR.b e₁ * star (FR.b e₂)) := by
        rw [hva_eq, hvb_eq, map_add, map_smul, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
          Complex.real_smul, star_add, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast; ring
      have hSelf : (FR.b e₁ * star (FR.b e₁)).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj]; simp
      simp only [h1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hSelf]; ring
    intro h0; rw [h0, mul_zero] at hIm_lin; nlinarith [mul_pos hr₁_pos hr₂_pos]
  -- Rank 2 + `FR.cK ≡ 0` → `IsR3CompPureChoiFamily FR` directly from `B2R3Classify`!
  obtain ⟨hAff_all, hB1n, hB2n, hB12c⟩ :=
    r3_rank2_B1_B2_affine_and_commuting_normal FR e₁ e₂ e₃ hONB_e (hcKR e₁) (hcKR e₂) hRank2
  have hb1_ne : FR.b e₁ ≠ 0 := fun h => hRank2 (by simp [h])
  refine ⟨e₁, e₂, e₃, hONB_e, hcKR e₁, hcKR e₂, hcKR e₃, Or.inl hb1_ne, ?_⟩
  intro c i₁ j₁ hi₁ hj₁ hHij₁
  obtain ⟨z₁, z₂, α, hAff⟩ := hAff_all c i₁ j₁ hi₁ hj₁ hHij₁
  have hDK0 : ∀ i, compOf H hH i = c → FR.DK e₁ i = 0 ∧ FR.DK e₂ i = 0 := fun i hi => by
    obtain ⟨j, hij, hHij⟩ := exists_neighbor_of_comp_edge hH hDiag hi₁ hj₁ hHij₁ i hi
    exact r3_rank2_kill_Splus FR e₁ e₂ e₃ hONB_e (hcKR e₁) (hcKR e₂) hRank2 i j hij hHij
  obtain ⟨κ₃, z₃, lam₀, lam₁, h3, hNe_l, hQuad, hDich⟩ :=
    r3_commuting_B_comp_dichotomy FR e₁ e₂ e₃ hONB_e (hcKR e₁) (hcKR e₂) hB1n hB2n hB12c (Or.inl hb1_ne)
      c i₁ j₁ hi₁ hj₁ hHij₁ (fun i hi => (hDK0 i hi).1) (fun i hi => (hDK0 i hi).2) z₁ z₂ α hAff
  rcases hDich with ⟨_, hκ3_0, hAE_c⟩ | ⟨hc3_ne, _⟩
  · refine ⟨z₁, z₂, z₃, lam₀, lam₁, α, ?_, hNe_l, hQuad, hAE_c⟩
    intro i hi
    have h3i := h3 i hi
    rw [hκ3_0, hcKR e₃, zero_mul, add_zero] at h3i
    exact ⟨(hDK0 i hi).1, (hDK0 i hi).2, h3i.1, (hAff i hi).1, (hAff i hi).2, h3i.2⟩
  · exact (hc3_ne (hcKR e₃)).elim

/-- **Tilted Active Pure-Choi Unconditionally Kills Every Component `|c| ≥ 3`:**
If `lamA ∈ (-1, 0)` (tilted `r = 3`) and `g` is ANY active local `A`-gate (`localLiftA g ∈ ctx.G`),
then EVERY connected component of `H` has cardinality `≤ 2`! -/
theorem r3_tilted_active_kills_ge3 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (lamA : ℝ) (hlam_ge : -1 ≤ lamA) (hlam_lt : lamA < 0) (hTilted : lamA ≠ -1)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + (lamA : ℂ) * Y 1 1 = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hAct : ∃ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (i j : Qubit × B),
      i ≠ j ∧ (gᴴ * (O ⊗ₖ (1 : CMatrix (Qubit × B) (Qubit × B))) * g) (a1, i) (a2, j) ≠ 0) :
    ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2 := by
  have hPC : IsPureChoiA H g :=
    r3_tilted_isPureChoiA ctx H hH hDiag hNe hKern lamA hlam_ge hlam_lt hTilted hSlice g hg
  have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp hgl
  obtain ⟨UR, hURL, hURR, hCPC_R⟩ := r3_isPureChoiA_to_compPureChoi H hH hDiag hNe g hgl hgr hPC hAct
  let M := Qubit × B
  let gR := g * (UR ⊗ₖ (1 : CMatrix M M))
  have hgRL : gRᴴ * gR = 1 := by
    simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul, ← Matrix.mul_kronecker_mul, hURL, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hgRR : gR * gRᴴ = 1 := by
    simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (UR ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, hURR, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul]; exact hgr
  let FRpkg := r3BlockFamily_of_isPureChoiA H hH hDiag hNe gR hgRL hgRR
    (isPureChoiA_right_mul_qubit H g hPC UR)
  intro c
  have hCardEq : Fintype.card {i : Qubit × B // compOf H hH i = c} = (compSet H hH c).card := by
    simpa [compSet] using Fintype.card_subtype (fun k : Qubit × B => compOf H hH k = c)
  rcases comp_card_trichotomy H hH c with h1 | h2 | h3
  · omega
  · omega
  · have hGt1 : 1 < (compSet H hH c).card := by omega
    obtain ⟨i₀, hi₀, j₁, hj₁, hij₁⟩ := Finset.one_lt_card.mp hGt1
    have hi₀_c : compOf H hH i₀ = c := (Finset.mem_filter.mp hi₀).2
    have hj₁_c : compOf H hH j₁ = c := (Finset.mem_filter.mp hj₁).2
    have hReach : graphReach H i₀ j₁ := (compOf_eq_iff H hH i₀ j₁).mp (hi₀_c.trans hj₁_c.symm)
    have hEdge : ∃ a₀ b₀ : M, compOf H hH a₀ = c ∧ compOf H hH b₀ = c ∧ H a₀ b₀ ≠ 0 := by
      cases hReach with
      | refl => exact (hij₁ rfl).elim
      | @tail m _ hpre hstep =>
        have hm_c : compOf H hH m = c := ((compOf_eq_iff H hH i₀ m).mpr hpre).symm.trans hi₀_c
        exact ⟨m, j₁, hm_c, hj₁_c, hstep.2⟩
    obtain ⟨a₀, b₀, ha₀_c, hb₀_c, hHab₀⟩ := hEdge
    obtain ⟨f, δ, hδ, hG_sq, ApR, AmR, hApRL, hApRR, hAmRL, hAmRR, hNonScR, hHeisR⟩ :=
      r3_compPureChoi_two_projector_data FRpkg.1 gR hgRL hgRR FRpkg.2.1 FRpkg.2.2.1 FRpkg.2.2.2 hCPC_R
        c a₀ b₀ ha₀_c hb₀_c hHab₀
    -- Pull `(ApR, AmR)` back to original `g`: `Ap := ApR * URᴴ`, `Am := AmR * URᴴ`!
    let Ap := ApR * URᴴ
    let Am := AmR * URᴴ
    have hApL : Apᴴ * Ap = 1 := by
      simp only [Ap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ApRᴴ ApR, hApRL, Matrix.one_mul, hURR]
    have hApR : Ap * Apᴴ = 1 := by
      simp only [Ap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc URᴴ UR, hURL, Matrix.one_mul, hApRR]
    have hAmL : Amᴴ * Am = 1 := by
      simp only [Am, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc AmRᴴ AmR, hAmRL, Matrix.one_mul, hURR]
    have hAmR : Am * Amᴴ = 1 := by
      simp only [Am, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc URᴴ UR, hURL, Matrix.one_mul, hAmRR]
    have hNonSc : ∀ μ : ℂ, Apᴴ * Am ≠ μ • 1 := by
      intro μ hSc
      apply hNonScR μ
      calc ApRᴴ * AmR = (URᴴ * UR) * (ApRᴴ * AmR) * (URᴴ * UR) := by
              rw [hURL, Matrix.one_mul, Matrix.mul_one]
        _ = URᴴ * (Apᴴ * Am) * UR := by
              simp only [Ap, Am, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = URᴴ * (μ • 1) * UR := by rw [hSc]
        _ = μ • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hURL]
    have hHeis : ∀ (O : CMatrix Qubit Qubit) (a1 a2 : Qubit) (j1 j2 : {k : M // compOf H hH k = c}),
        let G_J := ((δ : ℂ)⁻¹) • (restrictH H hH c + Matrix.diagonal (fun i => (f i : ℂ)))
        let Pp := (1 / 2 : ℂ) • (1 + G_J)
        let Pm := (1 / 2 : ℂ) • (1 - G_J)
        (gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g) (a1, j1.1) (a2, j2.1) =
          (Apᴴ * O * Ap) a1 a2 * Pp j1 j2 + (Amᴴ * O * Am) a1 a2 * Pm j1 j2 := by
      intro O a1 a2 j1 j2
      dsimp only
      have hPull : gᴴ * (O ⊗ₖ (1 : CMatrix M M)) * g =
          (UR ⊗ₖ (1 : CMatrix M M)) * (gRᴴ * (O ⊗ₖ (1 : CMatrix M M)) * gR) * (URᴴ ⊗ₖ (1 : CMatrix M M)) := by
        have hKU : (UR ⊗ₖ (1 : CMatrix M M)) * (URᴴ ⊗ₖ (1 : CMatrix M M)) = 1 := by
          rw [← Matrix.mul_kronecker_mul, hURR, Matrix.one_mul, Matrix.one_kronecker_one]
        simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (UR ⊗ₖ (1 : CMatrix M M)) (URᴴ ⊗ₖ (1 : CMatrix M M)), hKU, Matrix.one_mul,
          Matrix.mul_one]
      rw [hPull, Matrix.mul_apply, Fintype.sum_prod_type]
      have hR : ∀ x2 : Qubit,
          ∑ y2 : M, ((UR ⊗ₖ (1 : CMatrix M M)) * (gRᴴ * (O ⊗ₖ (1 : CMatrix M M)) * gR)) (a1, j1.1) (x2, y2) *
            (URᴴ ⊗ₖ (1 : CMatrix M M)) (x2, y2) (a2, j2.1) =
          ((UR ⊗ₖ (1 : CMatrix M M)) * (gRᴴ * (O ⊗ₖ (1 : CMatrix M M)) * gR)) (a1, j1.1) (x2, j2.1) * URᴴ x2 a2 := by
        intro x2; rw [Finset.sum_eq_single j2.1]
        · simp [Matrix.kroneckerMap_apply]
        · intro y2 _ hy2; simp [Matrix.kroneckerMap_apply, hy2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hR]
      have hL : ∀ x2 : Qubit,
          ((UR ⊗ₖ (1 : CMatrix M M)) * (gRᴴ * (O ⊗ₖ (1 : CMatrix M M)) * gR)) (a1, j1.1) (x2, j2.1) =
          ∑ x1 : Qubit, UR a1 x1 * (gRᴴ * (O ⊗ₖ (1 : CMatrix M M)) * gR) (x1, j1.1) (x2, j2.1) := by
        intro x2; rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.sum_eq_single j1.1]
        · simp [Matrix.kroneckerMap_apply]
        · intro y1 _ hy1; simp [Matrix.kroneckerMap_apply, Ne.symm hy1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hL, hHeisR O _ _ j1 j2]
      have hAp_conj : (Apᴴ * O * Ap) a1 a2 = ∑ x1 : Qubit, ∑ x2 : Qubit, UR a1 x1 * (ApRᴴ * O * ApR) x1 x2 * URᴴ x2 a2 := by
        have hEq : Apᴴ * O * Ap = UR * (ApRᴴ * O * ApR) * URᴴ := by
          simp only [Ap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hEq, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      have hAm_conj : (Amᴴ * O * Am) a1 a2 = ∑ x1 : Qubit, ∑ x2 : Qubit, UR a1 x1 * (AmRᴴ * O * AmR) x1 x2 * URᴴ x2 a2 := by
        have hEq : Amᴴ * O * Am = UR * (AmRᴴ * O * AmR) * URᴴ := by
          simp only [Am, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hEq, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hAp_conj, hAm_conj]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
    exact r3_pureChoi_core_kill_ge3 ctx hr H hH hDiag hNe hKern g hg c f δ hδ hG_sq
      Ap Am hApL hApR hAmL hAmR hNonSc hHeis

end R3PureChoiKillGe3

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
