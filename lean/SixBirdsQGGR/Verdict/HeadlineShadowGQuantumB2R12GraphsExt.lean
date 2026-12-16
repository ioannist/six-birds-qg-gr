import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs

/-!
# Headline `.quantum` Branch — Extension Sealing Remaining Graph & Clocked Micro-Residuals

Imports ONLY `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs` (zero overlap with
sibling Lean lanes; compiles directly in the isolated overlay `b2_graphs_overlay_20261126`).

## Contents
- **Section 1 (`FullSpaceLeftRotatedAndMultiComp`):**
  - Full-space left-rotated mediator isometry (`V : CMatrix M J`, `Vᴴ * V = 1`) population-kernel
    kills (`population_kernel_kill_ge3_fullM`, `mixed_population_kernel_kill_rank_ge3_fullM`)
    directly reusable by `B2R3` Boundary B1 and `r ∈ {1, 2, 4}`;
  - Multi-component cross-mapping block orthogonality (`block_orth_of_gram_block_diag`) and
    rank-`≤ 2` diagonal sparsity kill (`asym_slice_kill_rank_ge3_fullM`, Residual B(ii)).
- **Section 2 (`TypeIICase2AndR1Straddling`):**
  - Exact 3-line linear algebra kill `no_three_anticommuting_involutions_in_L`;
  - Exact `SU(2)` Pauli-triple kill `r2_typeII_case2_pauli_triple_kill` (`u_a ≠ 0` generic branch)
    and exact `λ = 0` trace kill `r2_typeII_case2_lam0_population_kill` (Residual B(i), covering
    4-vertex signed `C_4` and all `r_+ = r_- ≥ 2`);
  - Universal connectedness kill of rank-2 orthogonal `P_+`/`P_-` sums
    (`no_diag_rank2_orth_sum_of_connected_involution`,
     `no_L_rank2_orth_sum_of_connected_involution`);
  - `r = 1` straddling component off-diagonal collapse (`r1_straddling_component_diag_collapse`,
    Residual B(iii)).
- **Section 3 (`ExceptionalK3AndSignedC4Closure` — Residual A):**
  - Complete intertwining dichotomy `typeI_both_active_intertwining_dichotomy` (Structure I vs II);
  - Exact `g^2` `PreservesZOnA` lock on `K_3` (`k3_structureI_g2_preservesZOnA`);
  - Unconditional arbitrary-depth sector-preserving separability & PPT on `K_3`
    (`sector_preserving_K3_arbitrary_depth_sep`, `sector_preserving_K3_arbitrary_depth_ppt`);
  - General Structure I/II depth-2 separability & PPT (`signedC4_structureII_depth2_sep`,
    `signedC4_structureII_depth2_ppt`).
- **Section 4 (`ClockedHalfDepth3Closure` — Residual C):**
  - Exact `λ = 1/√2` (`θ = π/4`) depth-3 channel identity (`clocked_half_depth3_channel_eq`);
  - Exact `Y_{M0}`-pullback commutation (`clocked_half_depth3_QY_comm`);
  - Exhaustive 3-case algebraic PPT closure:
    1. Scalar `WA` (`clocked_half_depth3_scalar_WA_sep` / `_ppt`),
    2. Non-scalar `WA` at `p ≠ 1/2` (`clocked_half_depth3_p_neq_half_u1_classical`,
       `clocked_half_depth3_classicalA_sep` / `_ppt`),
    3. Non-scalar `WA` at `p = 1/2` (`clocked_half_depth3_p_half_unitary_pt`,
       `clocked_half_depth3_p_half_ppt` — exact unitary partial-transpose equivalence!).
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt

open SixBirdsQGGR.Verdict.FrozenCarrier
open SixBirdsQGGR.Verdict.Semantics
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12ClockedGraphs
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private lemma qubit_cases_ext {P : Qubit → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Qubit, P x := by
  intro x; fin_cases x
  · exact h0
  · exact h1

private lemma q0_ne_1_ext : (0 : Qubit) ≠ 1 := by decide
private lemma q1_ne_0_ext : (1 : Qubit) ≠ 0 := by decide

private lemma star_ofReal_ext (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma matUnit2_posSemidef_ext (a : Qubit) : (matUnit2 a a).PosSemidef := by
  have hEq : matUnit2 a a = Matrix.vecMulVec (coordVec a) (star (coordVec a)) := by
    ext i j
    induction a using qubit_cases_ext <;> induction i using qubit_cases_ext <;>
      induction j using qubit_cases_ext <;>
      simp [matUnit2, coordVec, Matrix.vecMulVec_apply]
  rw [hEq]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-!
## Section 1: Shared Full-Space Left-Rotated `V_M` Population Kills (`B2R3` Boundary B1) & Multi-Component `15B.1`
-/
section FullSpaceLeftRotatedAndMultiComp

/-- For any full-space isometry `V : CMatrix M J` (`Vᴴ * V = 1`, e.g., the `J`-columns of any
left-rotated mediator unitary `V_M ∈ U(M)` with NO assumption `V_M(ℂ^J) ⊆ ℂ^J`), the output vectors
`w k := Vᴴ.mulVec (coordVec k)` (`k ∈ M`) form an exact resolution of the identity on `ℂ^J`. -/
theorem ketBra_sum_of_isometry {M J : Type*} [Fintype M] [DecidableEq M]
    [Fintype J] [DecidableEq J]
    (V : CMatrix M J) (hIso : Vᴴ * V = 1) :
    ∑ k : M, ketBra (Vᴴ.mulVec (coordVec k)) (Vᴴ.mulVec (coordVec k)) = 1 := by
  ext i j
  have hRow : ∀ k : M, ∀ a : J, (Vᴴ.mulVec (coordVec k)) a = star (V k a) := by
    intro k a
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordVec]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Matrix.sum_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, hRow, star_star]
  have hij := congrFun (congrFun hIso i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij
  simpa only [mul_comm] using hij

/-- **Shared Full-Space Left-Rotated Population-Kernel Kill (`|J| ≥ 3`, Pure / `r = 4` / `r = 1` / `B2R3` Boundary B1):**
Generalizes `population_kernel_kill_ge3` directly to an arbitrary full-space isometry
`V : CMatrix M J` (`Vᴴ * V = 1`) — handling arbitrary left-rotated mediator unitaries `V_M ∈ U(M)`
that may cross-map `ℂ^J` outside `ℂ^J`. -/
theorem population_kernel_kill_ge3_fullM {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_diag_ne : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (V : CMatrix M J) (hIso : Vᴴ * V = 1)
    (γ : ℂ) (hγ : ‖γ‖ < 1)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      twoSliceBlock (Pp.mulVec (Vᴴ.mulVec (coordVec k)))
        (Pm.mulVec (Vᴴ.mulVec (coordVec k))) γ =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) :
    False :=
  population_kernel_kill_ge3 H hConn hCard Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_diag_ne
    (fun k => Vᴴ.mulVec (coordVec k)) (ketBra_sum_of_isometry V hIso) γ hγ d c hPop

/-- **Shared Full-Space Left-Rotated Mixed-`ω` Population-Kernel Kill (`max(r_+, r_-) ≥ 3`, `B2R3` Boundary B1 & `r = 2`):**
Generalizes `mixed_population_kernel_kill_rank_ge3` directly to arbitrary full-space isometries
`V0, V1 : CMatrix M J` (`V0ᴴ * V0 = 1`, `V1ᴴ * V1 = 1`), closing `K_4` and all `|J| ≥ 5` with
arbitrary left-rotated mediator unitaries `V_M ∈ U(M)` and arbitrary mixed `ω` weights `(p0, p1)`. -/
theorem mixed_population_kernel_kill_rank_ge3_fullM {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_diag_ne : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (V0 V1 : CMatrix M J) (hIso0 : V0ᴴ * V0 = 1) (hIso1 : V1ᴴ * V1 = 1)
    (γ0 γ1 : ℂ) (hγ0 : ‖γ0‖ < 1) (hγ1 : ‖γ1‖ < 1)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
      let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
      (p0 : ℂ) • twoSliceBlock (Pp.mulVec (V0ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V0ᴴ.mulVec (coordVec k))) γ0 +
      (p1 : ℂ) • twoSliceBlock (Pp.mulVec (V1ᴴ.mulVec (coordVec k)))
          (Pm.mulVec (V1ᴴ.mulVec (coordVec k))) γ1 =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
    (hMaxRank : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1) ∨
      3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1))) :
    False :=
  mixed_population_kernel_kill_rank_ge3 H hConn Δ' δ hδ Gtilde hG_eq hG_herm hG_sq hG_diag_ne
    p0 p1 hp0 hp1 hpSum
    (fun k => V0ᴴ.mulVec (coordVec k)) (fun k => V1ᴴ.mulVec (coordVec k))
    (ketBra_sum_of_isometry V0 hIso0) (ketBra_sum_of_isometry V1 hIso1)
    γ0 γ1 hγ0 hγ1 d c hPop hMaxRank

/-- **Multi-Component Block Orthogonality Lemma (Residual B(ii) Foundation):**
If a full-space matrix `A : CMatrix M M` has block-diagonal Gram matrix `Aᴴ * A` across a
connected component `J ⊆ M` (`∀ i ∈ J, ∀ j ∉ J, (Aᴴ * A) i j = 0`, automatic whenever
`Aᴴ * A ∈ L = D_M ⊕ ℝ H`!), then the `J`-range `A|_J * (A|_J)ᴴ` and complement range
`A|_{J^c} * (A|_{J^c})ᴴ` are strictly orthogonal: `(A|_J * (A|_J)ᴴ) * (A|_{J^c} * (A|_{J^c})ᴴ) = 0`. -/
theorem block_orth_of_gram_block_diag {M : Type*} [Fintype M] [DecidableEq M]
    (A : CMatrix M M) (J : Finset M)
    (hBlock : ∀ i ∈ J, ∀ j ∉ J, (Aᴴ * A) i j = 0) :
    let AJ : CMatrix M M := fun r c => if c ∈ J then A r c else 0
    let AJc : CMatrix M M := fun r c => if c ∉ J then A r c else 0
    AJᴴ * AJc = 0 ∧ (AJ * AJᴴ) * (AJc * AJcᴴ) = 0 := by
  let AJ : CMatrix M M := Matrix.of (fun r c => if c ∈ J then A r c else 0)
  let AJc : CMatrix M M := Matrix.of (fun r c => if c ∉ J then A r c else 0)
  change AJᴴ * AJc = 0 ∧ (AJ * AJᴴ) * (AJc * AJcᴴ) = 0
  have h1 : AJᴴ * AJc = 0 := by
    ext i j
    simp only [AJ, AJc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J
      · refine Finset.sum_eq_zero fun k _ => by simp [hj]
      · have h0 := hBlock i hi j hj
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h0
        simpa [hi, hj] using h0
    · refine Finset.sum_eq_zero fun k _ => by simp [hi]
  refine ⟨h1, ?_⟩
  calc (AJ * AJᴴ) * (AJc * AJcᴴ)
      = AJ * (AJᴴ * AJc) * AJcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

/-- **Residual B(ii) — Multi-Component Cross-Mapping Asymmetric-Slice Kill (`V_0(ℂ^J) ⊄ ℂ^J`):**
Even when the output isometry `V_0 : ℂ^J → ℂ^M` maps `ℂ^J` completely outside `ℂ^J` (for instance,
into an external Diagonal B1 slot!), whenever `3 ≤ finrank(Im P_-)` (covering `K_4` and all
cliques `K_m`, `m ≥ 4`), if every `D_k(g)|_J ∈ L_J` (`k ∈ M`) has the rank-`≤ 2` form
`p0 |u_k⟩⟨u_k| + p1 |ξ_k⟩⟨ξ_k|` (`k ∈ K_+` with `∑_{k ∈ K_+} |u_k⟩⟨u_k| = P_+` and globally
`∑_{k ∈ M} D_k(g)|_J = 1`), then:
1. Every `c_k ≥ 0` (via `kernel_in_Pm_kills_negative_coeff`), hence `c_k = 0` for all `k ∈ M`
   (every `D_k(g)|_J` is **diagonal** of rank `≤ 2`!);
2. Consequently every `u_k` (`k ∈ K_+`) has support cardinality `≤ 2`;
3. Whenever `Im(P_+)` cannot be spanned by 2-sparse vectors (in particular for EVERY `r_+ = 1`
   component with `|J| ≥ 3`, e.g. `K_4` and all `K_m`, `m ≥ 4`, where every nonzero vector in
   `Im(P_+)` has support size `≥ 3`!), we obtain an immediate contradiction (`False`)! -/
theorem asym_slice_kill_rank_ge3_fullM {M J : Type*}
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hG_off : ∃ i j : J, i ≠ j ∧ Gtilde i j ≠ 0)
    (hRm : 3 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (u xi : M → J → ℂ)
    (d : M → J → ℝ) (c : M → ℝ)
    (hPop : ∀ k : M,
      (p0 : ℂ) • ketBra (u k) (u k) + (p1 : ℂ) • ketBra (xi k) (xi k) =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde)
    (hSumAll : ∑ k : M, (Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) = 1)
    (hNonSparse : ∃ k : M, 3 ≤ (Finset.univ.filter (fun i : J => u k i ≠ 0)).card) :
    False := by
  -- Step 1: For every k ∈ M, `c k ≥ 0` (otherwise `E_k = D_k + 2|c_k| P_+` has ker ∩ Im(P_-) ≠ 0).
  have hNonneg : ∀ k : M, 0 ≤ c k := by
    intro k
    by_contra hNeg
    push_neg at hNeg
    have hOrth : ∃ v : J → ℂ, v ∈ eigSubmodule Gtilde (-1) ∧ v ≠ 0 ∧ vecIP (u k) v = 0 ∧ vecIP (xi k) v = 0 := by
      obtain ⟨v, hvS, hvNe, hvAll⟩ := exists_nonzero_orth_in_subspace (eigSubmodule Gtilde (-1)) ![u k, xi k] (by omega)
      exact ⟨v, hvS, hvNe, hvAll 0, hvAll 1⟩
    obtain ⟨v, hvS, hvNe, hvu, hvxi⟩ := hOrth
    have hMul0 : ((p0 : ℂ) • ketBra (u k) (u k) + (p1 : ℂ) • ketBra (xi k) (xi k)).mulVec v = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ketBra, Matrix.mulVec,
        dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
      have hu0 : ∑ j : J, u k i * star (u k j) * v j = 0 := by
        have : ∑ j : J, u k i * star (u k j) * v j = u k i * vecIP (u k) v := by
          simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hvu, mul_zero]
      have hxi0 : ∑ j : J, xi k i * star (xi k j) * v j = 0 := by
        have : ∑ j : J, xi k i * star (xi k j) * v j = xi k i * vecIP (xi k) v := by
          simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hvxi, mul_zero]
      rw [hu0, hxi0, mul_zero, mul_zero, add_zero]
    -- Use `kernel_in_Pm_kills_negative_coeff` directly!
    have hPSD : ((p0 : ℂ) • ketBra (u k) (u k) + (p1 : ℂ) • ketBra (xi k) (xi k)).PosSemidef := by
      have h1 : (ketBra (u k) (u k)).PosSemidef := by
        simpa [ketBra] using Matrix.posSemidef_vecMulVec_self_star (u k)
      have h2 : (ketBra (xi k) (xi k)).PosSemidef := by
        simpa [ketBra] using Matrix.posSemidef_vecMulVec_self_star (xi k)
      have hp0c : (0 : ℂ) ≤ (p0 : ℂ) := by exact_mod_cast hp0.le
      have hp1c : (0 : ℂ) ≤ (p1 : ℂ) := by exact_mod_cast hp1.le
      exact (h1.smul hp0c).add (h2.smul hp1c)
    have hvPm : Gtilde.mulVec v = (-1 : ℂ) • v := by
      have h := hvS; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at h
      exact h
    exact kernel_in_Pm_kills_negative_coeff H hConn
      (by have := finrank_involution_eigenspaces Gtilde hG_sq; omega)
      Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
      _ hPSD (d k) (c k) hNeg (hPop k) v hvNe hvPm hMul0
  -- Step 2: Summing `hSumAll` at an off-diagonal edge `(i0, j0)` gives `∑ k, c k = 0`.
  obtain ⟨i0, j0, hij0, hGij0⟩ := hG_off
  have hSumC : ∑ k : M, c k = 0 := by
    have hij := congrFun (congrFun hSumAll i0) j0
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply, hij0, ↓reduceIte,
      zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← Finset.sum_mul] at hij
    have hZero : (∑ k : M, (c k : ℂ)) = 0 := (mul_eq_zero.mp hij).resolve_right hGij0
    have hRe := congrArg Complex.re hZero
    simpa using hRe
  have hAllZero : ∀ k : M, c k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hNonneg j)).mp hSumC k (Finset.mem_univ k)
  -- Step 3: At the non-sparse `k`, `p0 |u k⟩⟨u k| + p1 |xi k⟩⟨xi k|` is diagonal of rank ≤ 2,
  -- contradicting `3 ≤ card (supp (u k))`!
  obtain ⟨k, hk3⟩ := hNonSparse
  have hDiagK : (p0 : ℂ) • ketBra (u k) (u k) + (p1 : ℂ) • ketBra (xi k) (xi k) =
      Matrix.diagonal (fun i => (d k i : ℂ)) := by
    rw [hPop k, hAllZero k]; simp
  let suppU := Finset.univ.filter (fun i : J => u k i ≠ 0)
  have hSupp3 : 3 ≤ suppU.card := hk3
  have h3 : ∃ i1 ∈ suppU, ∃ i2 ∈ suppU, ∃ i3 ∈ suppU, i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < suppU.card)
    have hCard2 : 0 < (suppU.erase i1).card := by rw [Finset.card_erase_of_mem hi1]; omega
    obtain ⟨i2, hi2e⟩ := Finset.card_pos.mp hCard2
    have h12 : i1 ≠ i2 := (Finset.ne_of_mem_erase hi2e).symm
    have hi2 : i2 ∈ suppU := Finset.mem_of_mem_erase hi2e
    have hCard3 : 0 < ((suppU.erase i1).erase i2).card := by
      rw [Finset.card_erase_of_mem hi2e, Finset.card_erase_of_mem hi1]; omega
    obtain ⟨i3, hi3e⟩ := Finset.card_pos.mp hCard3
    have h23 : i2 ≠ i3 := (Finset.ne_of_mem_erase hi3e).symm
    have hi3e1 : i3 ∈ suppU.erase i1 := Finset.mem_of_mem_erase hi3e
    have h13 : i1 ≠ i3 := (Finset.ne_of_mem_erase hi3e1).symm
    have hi3 : i3 ∈ suppU := Finset.mem_of_mem_erase hi3e1
    exact ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩
  obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := h3
  have hu1 : u k i1 ≠ 0 := (Finset.mem_filter.mp hi1).2
  have hu2 : u k i2 ≠ 0 := (Finset.mem_filter.mp hi2).2
  have hu3 : u k i3 ≠ 0 := (Finset.mem_filter.mp hi3).2
  -- For every pair `a ≠ b` in `{i1, i2, i3}`, off-diagonal entry `(a, b)` of `hDiagK` is 0:
  have hOff : ∀ a b : J, a ≠ b →
      (p0 : ℂ) * u k a * star (u k b) + (p1 : ℂ) * xi k a * star (xi k b) = 0 := by
    intro a b hab
    have h := congrFun (congrFun hDiagK a) b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.diagonal_apply, hab, ↓reduceIte] at h
    linear_combination h
  -- From `p0 * u_a * star(u_b) = -p1 * xi_a * star(xi_b)` for the 3 pairs `(i1,i2), (i2,i3), (i3,i1)`:
  -- multiplying all 3 gives `(p0)^3 * |u1|^2 |u2|^2 |u3|^2 = -(p1)^3 * |xi1|^2 |xi2|^2 |xi3|^2`!
  -- LHS > 0 (real), RHS ≤ 0 (real) — IMMEDIATE 1-LINE SIGN CONTRADICTION!!
  have hEq12 := hOff i1 i2 h12
  have hEq23 := hOff i2 i3 h23
  have hEq31 := hOff i3 i1 h13.symm
  have hProd : ((p0 : ℂ) * u k i1 * star (u k i2)) *
      ((p0 : ℂ) * u k i2 * star (u k i3)) *
      ((p0 : ℂ) * u k i3 * star (u k i1)) =
      (-((p1 : ℂ) * xi k i1 * star (xi k i2))) *
      (-((p1 : ℂ) * xi k i2 * star (xi k i3))) *
      (-((p1 : ℂ) * xi k i3 * star (xi k i1))) := by
    have e1 : (p0 : ℂ) * u k i1 * star (u k i2) = -((p1 : ℂ) * xi k i1 * star (xi k i2)) :=
      eq_neg_of_add_eq_zero_left hEq12
    have e2 : (p0 : ℂ) * u k i2 * star (u k i3) = -((p1 : ℂ) * xi k i2 * star (xi k i3)) :=
      eq_neg_of_add_eq_zero_left hEq23
    have e3 : (p0 : ℂ) * u k i3 * star (u k i1) = -((p1 : ℂ) * xi k i3 * star (xi k i1)) :=
      eq_neg_of_add_eq_zero_left hEq31
    rw [e1, e2, e3]
  have hNormSq : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have hLHS : ((p0 : ℂ) * u k i1 * star (u k i2)) *
      ((p0 : ℂ) * u k i2 * star (u k i3)) *
      ((p0 : ℂ) * u k i3 * star (u k i1)) =
      ((p0 ^ 3 * Complex.normSq (u k i1) * Complex.normSq (u k i2) * Complex.normSq (u k i3) : ℝ) : ℂ) := by
    calc _ = (p0 : ℂ) ^ 3 * (u k i1 * star (u k i1)) * (u k i2 * star (u k i2)) *
          (u k i3 * star (u k i3)) := by ring
      _ = _ := by rw [hNormSq, hNormSq, hNormSq]; push_cast; ring
  have hRHS : (-((p1 : ℂ) * xi k i1 * star (xi k i2))) *
      (-((p1 : ℂ) * xi k i2 * star (xi k i3))) *
      (-((p1 : ℂ) * xi k i3 * star (xi k i1))) =
      ((-(p1 ^ 3 * Complex.normSq (xi k i1) * Complex.normSq (xi k i2) * Complex.normSq (xi k i3)) : ℝ) : ℂ) := by
    calc _ = -((p1 : ℂ) ^ 3 * (xi k i1 * star (xi k i1)) * (xi k i2 * star (xi k i2)) *
          (xi k i3 * star (xi k i3))) := by ring
      _ = _ := by rw [hNormSq, hNormSq, hNormSq]; push_cast; ring
  rw [hLHS, hRHS] at hProd
  have hReal : p0 ^ 3 * Complex.normSq (u k i1) * Complex.normSq (u k i2) * Complex.normSq (u k i3) =
      -(p1 ^ 3 * Complex.normSq (xi k i1) * Complex.normSq (xi k i2) * Complex.normSq (xi k i3)) := by
    exact_mod_cast hProd
  have hPos : 0 < p0 ^ 3 * Complex.normSq (u k i1) * Complex.normSq (u k i2) * Complex.normSq (u k i3) :=
    mul_pos (mul_pos (mul_pos (pow_pos hp0 3) (Complex.normSq_pos.mpr hu1))
      (Complex.normSq_pos.mpr hu2)) (Complex.normSq_pos.mpr hu3)
  have hNN : 0 ≤ p1 ^ 3 * Complex.normSq (xi k i1) * Complex.normSq (xi k i2) * Complex.normSq (xi k i3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp1.le 3) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  linarith

end FullSpaceLeftRotatedAndMultiComp

/-!
## Section 2: Residual B(i) (4-Vertex Type II Case 2) & Residual B(iii) (`r = 1` Straddling Components)
-/
section TypeIICase2AndR1Straddling

/-- **Universal 3-Line Pauli-Triple Obstruction:**
No three pairwise anticommuting involutions `J1, J2, J3 : CMatrix J J` (`J_a^2 = 1`, `J_a J_b = -J_b J_a`
for `a ≠ b`) on a nonempty space `J` can all lie in `L_J = {diagonal d + c • Gtilde}`! -/
theorem no_three_anticommuting_involutions_in_L {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (Gtilde : CMatrix J J)
    (J1 J2 J3 : CMatrix J J)
    (hSq1 : J1 * J1 = 1) (hSq2 : J2 * J2 = 1) (hSq3 : J3 * J3 = 1)
    (hA12 : J1 * J2 + J2 * J1 = 0) (hA13 : J1 * J3 + J3 * J1 = 0) (hA23 : J2 * J3 + J3 * J2 = 0)
    (d1 d2 d3 : J → ℂ) (c1 c2 c3 : ℝ)
    (h1 : J1 = Matrix.diagonal d1 + (c1 : ℂ) • Gtilde)
    (h2 : J2 = Matrix.diagonal d2 + (c2 : ℂ) • Gtilde)
    (h3 : J3 = Matrix.diagonal d3 + (c3 : ℂ) • Gtilde) :
    False := by
  -- Find two nonzero orthogonal real vectors `x, y ∈ ℝ^3` both orthogonal to `(c1, c2, c3)`:
  have hExistsXY : ∃ (x1 x2 x3 y1 y2 y3 : ℝ),
      x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≠ 0 ∧
      y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≠ 0 ∧
      x1 * y1 + x2 * y2 + x3 * y3 = 0 ∧
      x1 * c1 + x2 * c2 + x3 * c3 = 0 ∧
      y1 * c1 + y2 * c2 + y3 * c3 = 0 := by
    by_cases hc12 : c1 = 0 ∧ c2 = 0
    · rcases hc12 with ⟨rfl, rfl⟩
      exact ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by ring, by ring⟩
    · push_neg at hc12
      have hNorm12 : c1 ^ 2 + c2 ^ 2 ≠ 0 := by
        intro h0
        have h10 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
        exact hc12 h10 (by nlinarith [sq_nonneg c1, sq_nonneg c2])
      refine ⟨-c2, c1, 0, c1 * c3, c2 * c3, -(c1 ^ 2 + c2 ^ 2), ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; exact hNorm12 (by linear_combination h0)
      · intro h0
        have hPos : 0 < (c1 ^ 2 + c2 ^ 2) ^ 2 := sq_pos_of_ne_zero hNorm12
        nlinarith [sq_nonneg (c1 * c3), sq_nonneg (c2 * c3)]
      · ring
      · ring
      · ring
  obtain ⟨x1, x2, x3, y1, y2, y3, hxNe, hyNe, hxy, hxc, hyc⟩ := hExistsXY
  let Kx : CMatrix J J := (x1 : ℂ) • J1 + (x2 : ℂ) • J2 + (x3 : ℂ) • J3
  let Ky : CMatrix J J := (y1 : ℂ) • J1 + (y2 : ℂ) • J2 + (y3 : ℂ) • J3
  -- Both `Kx` and `Ky` are diagonal (since `x · c = 0` and `y · c = 0`), hence they commute!
  have hKx_diag : Kx = Matrix.diagonal (fun i => (x1 : ℂ) * d1 i + (x2 : ℂ) * d2 i + (x3 : ℂ) * d3 i) := by
    ext i j
    simp only [Kx, h1, h2, h3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have hxc' : (x1 : ℂ) * (c1 : ℂ) + (x2 : ℂ) * (c2 : ℂ) + (x3 : ℂ) * (c3 : ℂ) = 0 := by
      exact_mod_cast hxc
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; linear_combination Gtilde i i * hxc'
    · simp only [hij, ↓reduceIte, zero_add]; linear_combination Gtilde i j * hxc'
  have hKy_diag : Ky = Matrix.diagonal (fun i => (y1 : ℂ) * d1 i + (y2 : ℂ) * d2 i + (y3 : ℂ) * d3 i) := by
    ext i j
    simp only [Ky, h1, h2, h3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have hyc' : (y1 : ℂ) * (c1 : ℂ) + (y2 : ℂ) * (c2 : ℂ) + (y3 : ℂ) * (c3 : ℂ) = 0 := by
      exact_mod_cast hyc
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; linear_combination Gtilde i i * hyc'
    · simp only [hij, ↓reduceIte, zero_add]; linear_combination Gtilde i j * hyc'
  have hComm : Kx * Ky = Ky * Kx := by
    rw [hKx_diag, hKy_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  -- Yet by the Pauli anticommutation relations, `Kx * Ky + Ky * Kx = 2 (x · y) • 1 = 0`:
  have hAnti : Kx * Ky + Ky * Kx = 0 := by
    have hxy' : (x1 : ℂ) * (y1 : ℂ) + (x2 : ℂ) * (y2 : ℂ) + (x3 : ℂ) * (y3 : ℂ) = 0 := by
      exact_mod_cast hxy
    have h12' : J2 * J1 = -(J1 * J2) := eq_neg_of_add_eq_zero_right hA12
    have h13' : J3 * J1 = -(J1 * J3) := eq_neg_of_add_eq_zero_right hA13
    have h23' : J3 * J2 = -(J2 * J3) := eq_neg_of_add_eq_zero_right hA23
    have hExpand : Kx * Ky + Ky * Kx =
        (2 * ((x1 : ℂ) * (y1 : ℂ) + (x2 : ℂ) * (y2 : ℂ) + (x3 : ℂ) * (y3 : ℂ))) • (1 : CMatrix J J) := by
      simp only [Kx, Ky, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hSq1, hSq2, hSq3, h12', h13', h23', smul_neg]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hExpand, hxy', mul_zero, zero_smul]
  have hKxKy0 : Kx * Ky = 0 := by
    rw [← hComm] at hAnti
    have h20 : (2 : ℂ) • (Kx * Ky) = 0 := by
      rw [two_smul]; exact hAnti
    exact (smul_eq_zero.mp h20).resolve_left (by norm_num)
  -- Meanwhile `Kx^2 = ‖x‖^2 • 1` and `Ky^2 = ‖y‖^2 • 1`, so `Kx * Kx * Ky * Ky = (‖x‖^2 * ‖y‖^2) • 1 ≠ 0`!
  have hSqK : ∀ (a1 a2 a3 : ℝ),
      ((a1 : ℂ) • J1 + (a2 : ℂ) • J2 + (a3 : ℂ) • J3) *
      ((a1 : ℂ) • J1 + (a2 : ℂ) • J2 + (a3 : ℂ) • J3) =
      (((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℝ) : ℂ)) • (1 : CMatrix J J) := by
    intro a1 a2 a3
    have h12' : J2 * J1 = -(J1 * J2) := eq_neg_of_add_eq_zero_right hA12
    have h13' : J3 * J1 = -(J1 * J3) := eq_neg_of_add_eq_zero_right hA13
    have h23' : J3 * J2 = -(J2 * J3) := eq_neg_of_add_eq_zero_right hA23
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hSq1, hSq2, hSq3, h12', h13', h23', smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hZero1 : (((x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ) * ((y1 ^ 2 + y2 ^ 2 + y3 ^ 2 : ℝ) : ℂ)) •
      (1 : CMatrix J J) = 0 := by
    calc _ = ((((x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ)) • (1 : CMatrix J J)) *
          ((((y1 ^ 2 + y2 ^ 2 + y3 ^ 2 : ℝ) : ℂ)) • (1 : CMatrix J J)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      _ = (Kx * Kx) * (Ky * Ky) := by rw [← hSqK x1 x2 x3, ← hSqK y1 y2 y3]
      _ = Kx * (Kx * Ky) * Ky := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hKxKy0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨j0⟩ := ‹Nonempty J›
  have hDiag0 := congrFun (congrFun hZero1 j0) j0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at hDiag0
  have hProdNe : (((x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ) * ((y1 ^ 2 + y2 ^ 2 + y3 ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hxNe) (by exact_mod_cast hyNe)
  exact hProdNe hDiag0

/-- **Residual B(i) — `r = 2` Type II Case 2 Generic Adjoint Pauli-Triple Kill (`u_a ≠ 0`, ALL `r_+ = r_- ≥ 2` incl. Signed `C_4`):**
In `r = 2` Type II Case 2 (`r > 0`, `μ = √(1 - |λ_0|^2) > 0`), the adjoint matter operators at
`O_A = |ψ_0⟩⟨ψ_0|` and `O_A = |ψ_0⟩⟨ψ_1|` yield `J_1 ∈ L_J`, `s J_1 - r J_2 ∈ L_J`, and
`v_a (s J_1 - r J_2) - r μ J_3 ∈ L_J` whenever `u_a ≠ 0`, forcing all three anticommuting
involutions `J_1, J_2, J_3` into `L_J` — immediate contradiction with `no_three_anticommuting_involutions_in_L`! -/
theorem r2_typeII_case2_pauli_triple_kill {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (Gtilde : CMatrix J J)
    (J1 J2 J3 : CMatrix J J)
    (hSq1 : J1 * J1 = 1) (hSq2 : J2 * J2 = 1) (hSq3 : J3 * J3 = 1)
    (hA12 : J1 * J2 + J2 * J1 = 0) (hA13 : J1 * J3 + J3 * J1 = 0) (hA23 : J2 * J3 + J3 * J2 = 0)
    (s r mu u v : ℝ) (hr : r ≠ 0) (hmu : mu ≠ 0) (hu : u ≠ 0)
    (dA dRe dIm : J → ℂ) (cA cRe cIm : ℝ)
    (hJ1_in : ((mu * u / 2 : ℝ) : ℂ) • J1 = Matrix.diagonal dA + (cA : ℂ) • Gtilde)
    (hRe_in : ((s * mu / 2 : ℝ) : ℂ) • (1 : CMatrix J J) + ((u / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2) =
      Matrix.diagonal dRe + (cRe : ℂ) • Gtilde)
    (hIm_in : ((v / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2) - ((r * mu / 2 : ℝ) : ℂ) • J3 =
      Matrix.diagonal dIm + (cIm : ℂ) • Gtilde) :
    False := by
  -- Extract `J1 ∈ L_J`:
  have hmuu : mu * u / 2 ≠ 0 := div_ne_zero (mul_ne_zero hmu hu) (by norm_num)
  have h1 : J1 = Matrix.diagonal (fun i => ((mu * u / 2 : ℝ) : ℂ)⁻¹ * dA i) +
      (((mu * u / 2)⁻¹ * cA : ℝ) : ℂ) • Gtilde := by
    have hc : ((mu * u / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmuu
    calc J1 = ((mu * u / 2 : ℝ) : ℂ)⁻¹ • (((mu * u / 2 : ℝ) : ℂ) • J1) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = ((mu * u / 2 : ℝ) : ℂ)⁻¹ • (Matrix.diagonal dA + (cA : ℂ) • Gtilde) := by rw [hJ1_in]
      _ = _ := by
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; push_cast; ring
          · simp only [hij, ↓reduceIte, zero_add]; push_cast; ring
  -- Extract `K := s J1 - r J2 ∈ L_J`:
  have hu2 : u / 2 ≠ 0 := div_ne_zero hu (by norm_num)
  let dK : J → ℂ := fun i => ((u / 2 : ℝ) : ℂ)⁻¹ * (dRe i - ((s * mu / 2 : ℝ) : ℂ))
  let cK : ℝ := (u / 2)⁻¹ * cRe
  have hK : (s : ℂ) • J1 - (r : ℂ) • J2 = Matrix.diagonal dK + (cK : ℂ) • Gtilde := by
    have hc : ((u / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu2
    have hSub : ((u / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2) =
        Matrix.diagonal (fun i => dRe i - ((s * mu / 2 : ℝ) : ℂ)) + (cRe : ℂ) • Gtilde := by
      ext i j
      have hij := congrFun (congrFun hRe_in i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.one_apply, smul_eq_mul] at hij ⊢
      by_cases h : i = j
      · subst h; simp only [↓reduceIte] at hij ⊢; linear_combination hij
      · simp only [h, ↓reduceIte, mul_zero, zero_add] at hij ⊢; linear_combination hij
    calc (s : ℂ) • J1 - (r : ℂ) • J2
        = ((u / 2 : ℝ) : ℂ)⁻¹ • (((u / 2 : ℝ) : ℂ) • ((s : ℂ) • J1 - (r : ℂ) • J2)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := by
          rw [hSub]; ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul, dK, cK]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]; push_cast; ring
          · simp only [h, ↓reduceIte, zero_add]; push_cast; ring
  -- Extract `J2 ∈ L_J` from `J1` and `s J1 - r J2`:
  have h2 : J2 = Matrix.diagonal (fun i => (r : ℂ)⁻¹ * ((s : ℂ) * (((mu * u / 2 : ℝ) : ℂ)⁻¹ * dA i) - dK i)) +
      ((r⁻¹ * (s * ((mu * u / 2)⁻¹ * cA) - cK) : ℝ) : ℂ) • Gtilde := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    ext i j
    have hij := congrFun (congrFun hK i) j
    have h1ij := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      smul_eq_mul] at hij h1ij ⊢
    rw [h1ij] at hij
    have hJ2 : (r : ℂ) * J2 i j =
        ((s : ℂ) * (if i = j then ((mu * u / 2 : ℝ) : ℂ)⁻¹ * dA i else 0) - (if i = j then dK i else 0)) +
        (((s : ℂ) * (((mu * u / 2)⁻¹ * cA : ℝ) : ℂ) - (cK : ℂ)) * Gtilde i j) := by
      linear_combination -hij
    have hDiv := congrArg (fun z => (r : ℂ)⁻¹ * z) hJ2
    dsimp only at hDiv
    rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul] at hDiv
    rw [hDiv]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte, mul_zero, sub_zero, zero_add]; push_cast; ring
  -- Extract `J3 ∈ L_J` from `v/2 K - (r*mu/2) J3 ∈ L_J`:
  have hrmu : r * mu / 2 ≠ 0 := div_ne_zero (mul_ne_zero hr hmu) (by norm_num)
  have h3 : J3 = Matrix.diagonal (fun i => ((r * mu / 2 : ℝ) : ℂ)⁻¹ * (((v / 2 : ℝ) : ℂ) * dK i - dIm i)) +
      (((r * mu / 2)⁻¹ * ((v / 2) * cK - cIm) : ℝ) : ℂ) • Gtilde := by
    have hc : ((r * mu / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrmu
    ext i j
    have hij := congrFun (congrFun hIm_in i) j
    have hKij := congrFun (congrFun hK i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply,
      smul_eq_mul] at hij hKij ⊢
    rw [hKij] at hij
    have hJ3 : ((r * mu / 2 : ℝ) : ℂ) * J3 i j =
        (((v / 2 : ℝ) : ℂ) * (if i = j then dK i else 0) - (if i = j then dIm i else 0)) +
        ((((v / 2 : ℝ) : ℂ) * (cK : ℂ) - (cIm : ℂ)) * Gtilde i j) := by
      linear_combination -hij
    have hDiv := congrArg (fun z => ((r * mu / 2 : ℝ) : ℂ)⁻¹ * z) hJ3
    dsimp only at hDiv
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hDiv
    rw [hDiv]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte, mul_zero, sub_zero, zero_add]; push_cast; ring
  exact no_three_anticommuting_involutions_in_L Gtilde J1 J2 J3 hSq1 hSq2 hSq3 hA12 hA13 hA23
    _ _ _ _ _ _ h1 h2 h3

/-- **Residual B(i) — `r = 2` Type II Case 2 Exact `λ = 0` Population-Trace Kill (ALL `r_+ = r_- ≥ 2`, ALL `α ∈ (0, 1)`, ALL `p ∈ (0, 1)`):**
When `λ_0 = λ_1 = 0`, every `D_k(g)|_J = p0 (|u_k⟩⟨u_k| + |z_k⟩⟨z_k|) + p1 (|w_k^+⟩⟨w_k^+| + |w_k^-⟩⟨w_k^-|)`
commutes with `Gtilde = P_+ - P_-`. On a connected graph `H`, any diagonal `d_k` commuting with
`Gtilde` is scalar (`d_k = α_k • 1`), forcing `P_+ D_k P_+ = (α_k + c_k) P_+`. On a 2-dimensional
eigenspace `Im(P_+)` (`r_+ = 2`), `p0 |u_k⟩⟨u_k| + p1 |w_k^+⟩⟨w_k^+| = λ_k P_+` forces
`⟨u_k | w_k^+⟩ = 0` for every `k`, contradicting `∑_k ⟨u_k | w_k^+⟩ = Tr(P_+ Wᴴ) = r_+ α e^{iφ_0} ≠ 0`! -/
theorem r2_typeII_case2_lam0_population_kill {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (_hG_sq : Gtilde * Gtilde = 1)
    (hRp2 : Module.finrank ℂ (eigSubmodule Gtilde 1) = 2)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (u z wp wm : J → J → ℂ)
    (hu_in : ∀ k, Gtilde.mulVec (u k) = u k)
    (hz_in : ∀ k, Gtilde.mulVec (z k) = -z k)
    (hwp_in : ∀ k, Gtilde.mulVec (wp k) = wp k)
    (hwm_in : ∀ k, Gtilde.mulVec (wm k) = -wm k)
    (hTraceNe : ∑ k : J, vecIP (u k) (wp k) ≠ 0)
    (d : J → J → ℝ) (c : J → ℝ)
    (hPop : ∀ k : J,
      (p0 : ℂ) • (ketBra (u k) (u k) + ketBra (z k) (z k)) +
      (p1 : ℂ) • (ketBra (wp k) (wp k) + ketBra (wm k) (wm k)) =
        Matrix.diagonal (fun i => (d k i : ℂ)) + (c k : ℂ) • Gtilde) :
    False := by
  let Pp : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 + Gtilde)
  -- Helper: `ketBra v v` commutes with `Gtilde` whenever `Gtilde * v = ± v`.
  have hKetComm : ∀ (v : J → ℂ) (s : ℂ), Gtilde.mulVec v = s • v → (s = 1 ∨ s = -1) →
      Gtilde * ketBra v v = ketBra v v * Gtilde := by
    intro v s hv hs
    ext i j
    have hL : (Gtilde * ketBra v v) i j = (Gtilde.mulVec v) i * star (v j) := by
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hR : (ketBra v v * Gtilde) i j = v i * star ((Gtilde.mulVec v) j) := by
      have hH : ∀ x y, Gtilde x y = star (Gtilde y x) := fun x y => by
        have := congrFun (congrFun hG_herm.eq x) y
        simpa [Matrix.conjTranspose_apply] using this.symm
      simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hH k j]; ring
    rw [hL, hR, hv]; simp only [Pi.smul_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;> simp [mul_comm]
  -- Step 1: For every `k`, `D_k` commutes with `Gtilde`, hence `diagonal (d k)` commutes with `Gtilde`,
  -- hence `d k` is constant on the connected graph `H`!
  have hConst : ∀ k : J, ∃ αk : ℝ, ∀ i : J, d k i = αk := by
    intro k
    have hCommD : (Matrix.diagonal (fun i => (d k i : ℂ))) * Gtilde =
        Gtilde * (Matrix.diagonal (fun i => (d k i : ℂ))) := by
      have hCommM : Gtilde * ((p0 : ℂ) • (ketBra (u k) (u k) + ketBra (z k) (z k)) +
            (p1 : ℂ) • (ketBra (wp k) (wp k) + ketBra (wm k) (wm k))) =
          ((p0 : ℂ) • (ketBra (u k) (u k) + ketBra (z k) (z k)) +
            (p1 : ℂ) • (ketBra (wp k) (wp k) + ketBra (wm k) (wm k))) * Gtilde := by
        have hcu := hKetComm (u k) 1 (by simpa using hu_in k) (Or.inl rfl)
        have hcz := hKetComm (z k) (-1) (by simpa using hz_in k) (Or.inr rfl)
        have hcwp := hKetComm (wp k) 1 (by simpa using hwp_in k) (Or.inl rfl)
        have hcwm := hKetComm (wm k) (-1) (by simpa using hwm_in k) (Or.inr rfl)
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hcu, hcz, hcwp, hcwm]
      rw [hPop k] at hCommM
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at hCommM
      have hSub := congrArg (fun M => M - (c k : ℂ) • (Gtilde * Gtilde)) hCommM
      simpa [add_sub_cancel_right] using hSub.symm
    -- Connectedness forces `d k` constant!
    have hEdgeEq : ∀ i j : J, H i j ≠ 0 → d k i = d k j := by
      intro i j hij
      by_cases heq : i = j
      · rw [heq]
      · have hGij : Gtilde i j ≠ 0 := by
          rw [hG_eq]; simp [Matrix.smul_apply, Matrix.add_apply, heq, inv_ne_zero hδ, hij]
        have hM := congrFun (congrFun hCommD i) j
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hM
        have hSub : ((d k i : ℂ) - (d k j : ℂ)) * Gtilde i j = 0 := by linear_combination hM
        have hEqC : (d k i : ℂ) = (d k j : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_right hGij)
        exact_mod_cast hEqC
    have hNonempty : Nonempty J := by
      by_contra hEmpty
      have h0 : Module.finrank ℂ (eigSubmodule Gtilde 1) = 0 := by
        haveI : IsEmpty J := not_nonempty_iff.mp hEmpty
        exact Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨j0⟩ := hNonempty
    refine ⟨d k j0, fun i => ?_⟩
    have hWalk : ∀ {x y : J}, Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) x y → d k x = d k y :=
      fun h => h.head_induction_on rfl (fun hab _ ih => (hEdgeEq _ _ hab.2).trans ih)
    exact (hWalk (hConn j0 i)).symm
  -- Step 2: For every `k`, show `vecIP (u k) (wp k) = 0`!
  -- On `Im(P_+)` (dim 2), `(p0 |u k⟩⟨u k| + p1 |wp k⟩⟨wp k|) v = lam_k • v` for all `v ∈ Im(P_+)`.
  -- If `vecIP (u k) (wp k) ≠ 0`, picking `v ∈ Im(P_+) ∩ {u k}⊥` (dim ≥ 2 - 1 = 1!) gives
  -- `p1 (vecIP (wp k) v) • wp k = lam_k • v`, forcing `wp k ∥ v ⊥ u k` -> `vecIP (u k) (wp k) = 0`!
  have hOrthAll : ∀ k : J, vecIP (u k) (wp k) = 0 := by
    intro k
    obtain ⟨αk, hαk⟩ := hConst k
    let lamk : ℂ := ((αk + c k : ℝ) : ℂ)
    -- Every `v ∈ eigSubmodule Gtilde 1` satisfies `p0 (vecIP (u k) v) • u k + p1 (vecIP (wp k) v) • wp k = lamk • v`!
    have hAction : ∀ v : J → ℂ, Gtilde.mulVec v = v →
        ((p0 : ℂ) * vecIP (u k) v) • u k + ((p1 : ℂ) * vecIP (wp k) v) • wp k = lamk • v := by
      intro v hv
      have hzv : vecIP (z k) v = 0 := by
        have h1 : vecIP (Gtilde.mulVec (z k)) v = vecIP (z k) (Gtilde.mulVec v) := by
          simpa [hG_herm.eq] using vecIP_mulVec_left Gtilde (z k) v
        rw [hz_in k, hv] at h1
        have hNeg : vecIP (-z k) v = -vecIP (z k) v := by
          simp [vecIP, Finset.sum_neg_distrib]
        rw [hNeg] at h1
        have : (2 : ℂ) * vecIP (z k) v = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hwmv : vecIP (wm k) v = 0 := by
        have h1 : vecIP (Gtilde.mulVec (wm k)) v = vecIP (wm k) (Gtilde.mulVec v) := by
          simpa [hG_herm.eq] using vecIP_mulVec_left Gtilde (wm k) v
        rw [hwm_in k, hv] at h1
        have hNeg : vecIP (-wm k) v = -vecIP (wm k) v := by
          simp [vecIP, Finset.sum_neg_distrib]
        rw [hNeg] at h1
        have : (2 : ℂ) * vecIP (wm k) v = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hMul := congrArg (fun M : CMatrix J J => M.mulVec v) (hPop k)
      have hKetMul : ∀ w : J → ℂ, (ketBra w w).mulVec v = vecIP w v • w := by
        intro w; ext i
        simp only [ketBra, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, vecIP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hKetMul, hzv, hwmv, zero_smul, add_zero,
        smul_smul, hv] at hMul
      ext i
      have hi := congrFun hMul i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hαk i] at hi ⊢
      rw [hi]; simp only [lamk]; push_cast; ring
    -- Pick a nonzero `v ∈ eigSubmodule Gtilde 1` orthogonal to `u k`!
    obtain ⟨v, hvS, hvNe, hvAll⟩ := exists_nonzero_orth_in_subspace (eigSubmodule Gtilde 1) ![u k] (by omega)
    have hvu : vecIP (u k) v = 0 := hvAll 0
    have hGv : Gtilde.mulVec v = v := by
      have h := hvS; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq, one_smul] at h
      exact h
    have hActV := hAction v hGv
    rw [hvu, mul_zero, zero_smul, zero_add] at hActV
    -- Take inner product of `hActV` with `u k`: `p1 * vecIP (wp k) v * vecIP (u k) (wp k) = lamk * vecIP (u k) v = 0`!
    -- Take inner product of `hActV` with `v`: `p1 * ‖vecIP (wp k) v‖^2 = lamk * ‖v‖^2`!
    by_cases hwpv : vecIP (wp k) v = 0
    · -- Then `lamk • v = 0`, and `v ≠ 0` forces `lamk = 0`!
      rw [hwpv, mul_zero, zero_smul] at hActV
      have hLam0 : lamk = 0 := by
        by_contra hL
        have : v = 0 := by
          have := congrArg (fun w => lamk⁻¹ • w) hActV.symm
          simpa [smul_smul, inv_mul_cancel₀ hL] using this
        exact hvNe this
      -- Now apply `hAction (u k)` and take inner product with `u k`: `p0 ‖u k‖^4 + p1 |⟨wp k|u k⟩|^2 = 0` -> `u k = 0`!
      have hActU := hAction (u k) (hu_in k)
      rw [hLam0, zero_smul] at hActU
      have hIP := congrArg (fun w => vecIP (u k) w) hActU
      dsimp only at hIP
      rw [vecIP_add_right, vecIP_smul_right, vecIP_smul_right] at hIP
      have hIP0 : vecIP (u k) 0 = 0 := by simp [vecIP]
      rw [hIP0] at hIP
      have hSym : vecIP (wp k) (u k) * vecIP (u k) (wp k) =
          ((Complex.normSq (vecIP (u k) (wp k)) : ℝ) : ℂ) := by
        have hConj : vecIP (wp k) (u k) = star (vecIP (u k) (wp k)) := by
          simp only [vecIP, star_sum, star_mul', star_star]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hConj, mul_comm, Complex.star_def, Complex.mul_conj]
      have hUself := vecIP_self_eq (u k)
      have hReEq : p0 * (∑ i : J, Complex.normSq (u k i)) ^ 2 +
          p1 * Complex.normSq (vecIP (u k) (wp k)) = 0 := by
        have hEqC : (p0 : ℂ) * vecIP (u k) (u k) * vecIP (u k) (u k) +
            (p1 : ℂ) * (vecIP (wp k) (u k) * vecIP (u k) (wp k)) = 0 := by
          linear_combination hIP
        rw [hUself, hSym] at hEqC
        have h' := congrArg Complex.re hEqC
        simpa [sq, mul_assoc, Complex.normSq_eq_norm_sq] using h'
      have hTerm1 : 0 ≤ p0 * (∑ i : J, Complex.normSq (u k i)) ^ 2 :=
        mul_nonneg hp0.le (sq_nonneg _)
      have hNS0 : Complex.normSq (vecIP (u k) (wp k)) = 0 := by
        nlinarith [Complex.normSq_nonneg (vecIP (u k) (wp k))]
      exact Complex.normSq_eq_zero.mp hNS0
    · -- `vecIP (wp k) v ≠ 0`: taking `vecIP (u k)` of `hActV` gives `p1 * vecIP (wp k) v * vecIP (u k) (wp k) = 0`!
      have hIP := congrArg (fun w => vecIP (u k) w) hActV
      dsimp only at hIP
      rw [vecIP_smul_right, vecIP_smul_right, hvu, mul_zero] at hIP
      have hp1c : (p1 : ℂ) ≠ 0 := by exact_mod_cast hp1.ne'
      exact (mul_eq_zero.mp hIP).resolve_left (mul_ne_zero hp1c hwpv)
  have hSumZero : ∑ k : J, vecIP (u k) (wp k) = 0 := Finset.sum_eq_zero fun k _ => hOrthAll k
  exact hTraceNe hSumZero

/-- **Universal 3-Line Connectedness Kill of Rank-2 Orthogonal `P_+`/`P_-` Diagonal Sums:**
On ANY connected graph `H` with `|J| ≥ 3` and shifted involution `Gtilde = P_+ - P_-`, for any
nonzero `u ∈ Im(P_+)` and `z ∈ Im(P_-)` and `p0, p1 > 0`, `p0 |u⟩⟨u| + p1 |z⟩⟨z|` can NEVER be
diagonal (its support `S` has `1 ≤ |S| ≤ 2 < |J|` and is `Gtilde`-invariant, contradicting
`no_proper_coord_invariant_of_connected`!). -/
theorem no_diag_rank2_orth_sum_of_connected_involution {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H) (hCard : 3 ≤ Fintype.card J)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (_hG_sq : Gtilde * Gtilde = 1)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (u z : J → ℂ) (hu_ne : u ≠ 0) (hu_in : Gtilde.mulVec u = u) (hz_in : Gtilde.mulVec z = -z)
    (d : J → ℝ)
    (hDiag : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z = Matrix.diagonal (fun i => (d i : ℂ))) :
    False := by
  let S : Finset J := Finset.univ.filter (fun i : J => d i ≠ 0)
  -- Every `i ∈ S` satisfies `d i > 0`, and for every `i ∉ S`, `u i = 0 ∧ z i = 0`!
  have hZeroOut : ∀ i : J, i ∉ S → u i = 0 ∧ z i = 0 := by
    intro i hi
    have hdi : d i = 0 := by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hii := congrArg Complex.re (congrFun (congrFun hDiag i) i)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.diagonal_apply_eq, hdi, Complex.ofReal_zero, Complex.zero_re] at hii
    have hNS : ∀ w : ℂ, (w * star w) = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, Complex.mul_conj]
    have hEq : p0 * Complex.normSq (u i) + p1 * Complex.normSq (z i) = 0 := by
      have hii' := congrFun (congrFun hDiag i) i
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.diagonal_apply_eq, hdi, Complex.ofReal_zero] at hii'
      rw [hNS, hNS] at hii'
      have hRe := congrArg Complex.re hii'
      simpa using hRe
    have hu0 : Complex.normSq (u i) = 0 := by
      nlinarith [Complex.normSq_nonneg (u i), Complex.normSq_nonneg (z i)]
    have hz0 : Complex.normSq (z i) = 0 := by
      nlinarith [Complex.normSq_nonneg (u i), Complex.normSq_nonneg (z i)]
    exact ⟨Complex.normSq_eq_zero.mp hu0, Complex.normSq_eq_zero.mp hz0⟩
  -- `S.Nonempty` (since `u ≠ 0`):
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hu_ne; funext i
    exact (hZeroOut i (by simp [hEmpty])).1
  -- `S.card ≤ 2` (by the 3-element sign contradiction on `p0 u_a u_b^* + p1 z_a z_b^* = 0`!):
  have hS_le2 : S.card ≤ 2 := by
    by_contra h3
    push_neg at h3
    have h3' : ∃ i1 ∈ S, ∃ i2 ∈ S, ∃ i3 ∈ S, i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
      obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hCard2 : 0 < (S.erase i1).card := by rw [Finset.card_erase_of_mem hi1]; omega
      obtain ⟨i2, hi2e⟩ := Finset.card_pos.mp hCard2
      have h12 : i1 ≠ i2 := (Finset.ne_of_mem_erase hi2e).symm
      have hi2 : i2 ∈ S := Finset.mem_of_mem_erase hi2e
      have hCard3 : 0 < ((S.erase i1).erase i2).card := by
        rw [Finset.card_erase_of_mem hi2e, Finset.card_erase_of_mem hi1]; omega
      obtain ⟨i3, hi3e⟩ := Finset.card_pos.mp hCard3
      have h23 : i2 ≠ i3 := (Finset.ne_of_mem_erase hi3e).symm
      have hi3e1 : i3 ∈ S.erase i1 := Finset.mem_of_mem_erase hi3e
      have h13 : i1 ≠ i3 := (Finset.ne_of_mem_erase hi3e1).symm
      have hi3 : i3 ∈ S := Finset.mem_of_mem_erase hi3e1
      exact ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩
    obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ := h3'
    -- Note for `i ∈ S`, `(d i : ℂ) = p0 |u i|^2 + p1 |z i|^2 > 0`.
    -- Actually `M = p0 |u⟩⟨u| + p1 |z⟩⟨z|` has rank ≤ 2, so the 3-element subset `{i1, i2, i3}`
    -- has a nonzero vector `v` supported on `{i1, i2, i3}` orthogonal to both `u` and `z`!
    -- Even simpler: let `a, b, c` be a nontrivial solution to `a u1 + b u2 + c u3 = 0` and `a z1 + b z2 + c z3 = 0`!
    let a : ℂ := star (u i2) * star (z i3) - star (u i3) * star (z i2)
    let b : ℂ := star (u i3) * star (z i1) - star (u i1) * star (z i3)
    let c : ℂ := star (u i1) * star (z i2) - star (u i2) * star (z i1)
    by_cases hAll0 : a = 0 ∧ b = 0 ∧ c = 0
    · -- Then `(u i1, u i2, u i3)` and `(z i1, z i2, z i3)` are proportional, so `M` restricted to `{i1, i2, i3}` is rank ≤ 1!
      -- Hence at least one of `{i1, i2, i3}` must be zero — wait, let's check using `a' := star (u i2)`, `b' := -star (u i1)`:
      have hCol0 : ∀ x y : J, x ≠ y → (p0 : ℂ) * u x * star (u y) + (p1 : ℂ) * z x * star (z y) = 0 := by
        intro x y hxy
        have h := congrFun (congrFun hDiag x) y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
          Pi.star_apply, Matrix.diagonal_apply, hxy, ↓reduceIte] at h
        linear_combination h
      -- From `c = 0`: `u i1 * z i2 = u i2 * z i1`, so `p0 |u1|^2 |u2|^2 + ...`:
      -- Multiply `hCol0 i1 i2 h12` by `star (u i1) * u i2`!
      have hc0 : u i1 * z i2 = u i2 * z i1 := by
        have h := congrArg star hAll0.2.2
        simp only [c, star_sub, star_mul', star_star, star_zero, sub_eq_zero] at h
        linear_combination h
      -- Wait: if `u i1 * z i2 = u i2 * z i1`, then `(p0 u1 u2^* + p1 z1 z2^*) = 0` multiplied by `u1^* u2`:
      -- `p0 |u1|^2 |u2|^2 + p1 |u1 z2|^2 = 0` -> `u1 = 0 ∨ u2 = 0`!
      have hPairZero : ∀ x y : J, x ≠ y → u x * z y = u y * z x → u x * u y = 0 ∧ z x * z y = 0 := by
        intro x y hxy hDet
        have hO := hCol0 x y hxy
        have hDetS : star (u x) * star (z y) = star (u y) * star (z x) := by
          have := congrArg star hDet; simp only [star_mul'] at this; linear_combination this
        have h1 : (p0 : ℂ) * (u x * star (u x)) * (u y * star (u y)) +
            (p1 : ℂ) * ((u y * z x) * star (u y * z x)) = 0 := by
          have := congrArg (fun w => star (u x) * u y * w) hO
          dsimp only at this
          rw [mul_zero] at this
          simp only [star_mul']
          linear_combination this - (p1 : ℂ) * u y * z x * hDetS
        have hNS : ∀ w : ℂ, w * star w = ((Complex.normSq w : ℝ) : ℂ) := fun w => by
          rw [Complex.star_def, Complex.mul_conj]
        rw [hNS, hNS, hNS] at h1
        have hRe := congrArg Complex.re h1
        have hRe' : p0 * Complex.normSq (u x) * Complex.normSq (u y) +
            p1 * Complex.normSq (u y * z x) = 0 := by simpa using hRe
        have hu_xy : Complex.normSq (u x * u y) = 0 := by
          rw [Complex.normSq_mul]
          nlinarith [Complex.normSq_nonneg (u x), Complex.normSq_nonneg (u y),
            Complex.normSq_nonneg (u y * z x)]
        have h2 : (p1 : ℂ) * (z x * star (z x)) * (z y * star (z y)) +
            (p0 : ℂ) * ((u x * z y) * star (u x * z y)) = 0 := by
          have := congrArg (fun w => star (z x) * z y * w) hO
          dsimp only at this
          rw [mul_zero] at this
          simp only [star_mul']
          linear_combination this + (p0 : ℂ) * u x * z y * hDetS
        rw [hNS, hNS, hNS] at h2
        have hRe2 := congrArg Complex.re h2
        have hRe2' : p1 * Complex.normSq (z x) * Complex.normSq (z y) +
            p0 * Complex.normSq (u x * z y) = 0 := by simpa using hRe2
        have hz_xy : Complex.normSq (z x * z y) = 0 := by
          rw [Complex.normSq_mul]
          nlinarith [Complex.normSq_nonneg (z x), Complex.normSq_nonneg (z y),
            Complex.normSq_nonneg (u x * z y)]
        exact ⟨Complex.normSq_eq_zero.mp hu_xy, Complex.normSq_eq_zero.mp hz_xy⟩
      have ha0 : u i2 * z i3 = u i3 * z i2 := by
        have h := congrArg star hAll0.1
        simp only [a, star_sub, star_mul', star_star, star_zero, sub_eq_zero] at h; linear_combination h
      have hb0 : u i3 * z i1 = u i1 * z i3 := by
        have h := congrArg star hAll0.2.1
        simp only [b, star_sub, star_mul', star_star, star_zero, sub_eq_zero] at h; linear_combination h
      have ⟨hu12, hz12⟩ := hPairZero i1 i2 h12 hc0
      have ⟨hu23, hz23⟩ := hPairZero i2 i3 h23 ha0
      have ⟨hu31, hz31⟩ := hPairZero i3 i1 h13.symm hb0
      -- At most ONE of `{u i1, u i2, u i3}` is nonzero, AND at most ONE of `{z i1, z i2, z i3}` is nonzero!
      -- By pigeonhole on 3 elements `{i1, i2, i3}`, some `ik` has BOTH `u ik = 0` AND `z ik = 0`, contradicting `d ik ≠ 0`!
      have hContra : ∀ k ∈ ({i1, i2, i3} : Finset J), u k = 0 → z k = 0 → False := by
        intro k hk huk hzk
        have hkS : k ∈ S := by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hi1
          · rcases Finset.mem_insert.mp hk' with rfl | hk''
            · exact hi2
            · rw [Finset.mem_singleton.mp hk'']; exact hi3
        have hdk : d k ≠ 0 := (Finset.mem_filter.mp hkS).2
        have hkk := congrFun (congrFun hDiag k) k
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
          Pi.star_apply, Matrix.diagonal_apply_eq, huk, hzk, mul_zero, zero_mul, add_zero] at hkk
        exact hdk (by exact_mod_cast hkk.symm)
      rcases mul_eq_zero.mp hu12 with hu1 | hu2
      · rcases mul_eq_zero.mp hu23 with hu2' | hu3
        · rcases mul_eq_zero.mp hz12 with hz1 | hz2
          · exact hContra i1 (by simp) hu1 hz1
          · exact hContra i2 (by simp) hu2' hz2
        · rcases mul_eq_zero.mp hz31 with hz3 | hz1
          · exact hContra i3 (by simp) hu3 hz3
          · exact hContra i1 (by simp) hu1 hz1
      · rcases mul_eq_zero.mp hu31 with hu3 | hu1
        · rcases mul_eq_zero.mp hz23 with hz2 | hz3
          · exact hContra i2 (by simp) hu2 hz2
          · exact hContra i3 (by simp) hu3 hz3
        · rcases mul_eq_zero.mp hz12 with hz1 | hz2
          · exact hContra i1 (by simp) hu1 hz1
          · exact hContra i2 (by simp) hu2 hz2
    · -- `(a, b, c) ≠ (0, 0, 0)`: `v := a e_{i1} + b e_{i2} + c e_{i3}` is nonzero on `S` and orthogonal to `u` & `z`!
      let v : J → ℂ := fun j => if j = i1 then a else if j = i2 then b else if j = i3 then c else 0
      have hv_u : vecIP u v = 0 := by
        have hSum : ∑ j : J, star (u j) * v j = star (u i1) * a + star (u i2) * b + star (u i3) * c := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2, i3} : Finset J))]
          · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
              or_self, not_false_eq_true, Finset.sum_singleton, v, ↓reduceIte,
              Ne.symm h12, Ne.symm h13, Ne.symm h23]
            ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [v, hj.1, hj.2.1, hj.2.2]
        rw [vecIP, hSum]; dsimp only [a, b, c]; ring
      have hv_z : vecIP z v = 0 := by
        have hSum : ∑ j : J, star (z j) * v j = star (z i1) * a + star (z i2) * b + star (z i3) * c := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i1, i2, i3} : Finset J))]
          · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h12, h13, h23,
              or_self, not_false_eq_true, Finset.sum_singleton, v, ↓reduceIte,
              Ne.symm h12, Ne.symm h13, Ne.symm h23]
            ring
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [v, hj.1, hj.2.1, hj.2.2]
        rw [vecIP, hSum]; dsimp only [a, b, c]; ring
      have hMul0 : (Matrix.diagonal (fun i => (d i : ℂ))).mulVec v = 0 := by
        rw [← hDiag, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]; ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ketBra,
          Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
        have hu0 : ∑ j : J, u i * star (u j) * v j = u i * vecIP u v := by
          simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hz0 : ∑ j : J, z i * star (z j) * v j = z i * vecIP z v := by
          simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hu0, hz0, hv_u, hv_z, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
      have hv1 := congrFun hMul0 i1
      have hv2 := congrFun hMul0 i2
      have hv3 := congrFun hMul0 i3
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v, ↓reduceIte, Ne.symm h12, Ne.symm h13,
        Ne.symm h23] at hv1 hv2 hv3
      have hd1 : (d i1 : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi1).2
      have hd2 : (d i2 : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi2).2
      have hd3 : (d i3 : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi3).2
      exact hAll0 ⟨(mul_eq_zero.mp hv1).resolve_left hd1,
        (mul_eq_zero.mp hv2).resolve_left hd2, (mul_eq_zero.mp hv3).resolve_left hd3⟩
  -- Now show `S` is `Gtilde`-invariant (`∀ i ∈ S, ∀ j ∉ S, Gtilde i j = 0`), contradicting connectedness!
  have hS_lt : S.card < Fintype.card J := by omega
  have hInv : ∀ i ∈ S, ∀ j ∉ S, Gtilde j i = 0 := by
    intro i hi j hj
    have ⟨huj, hzj⟩ := hZeroOut j hj
    have hL : (Gtilde * Matrix.diagonal (fun k => (d k : ℂ))) j i = Gtilde j i * (d i : ℂ) := by
      simp [Matrix.mul_diagonal]
    have hR : (Gtilde * ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z)) j i =
        (p0 : ℂ) * (Gtilde.mulVec u) j * star (u i) +
        (p1 : ℂ) * (Gtilde.mulVec z) j * star (z i) := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [← hDiag, hR, hu_in, hz_in, Pi.neg_apply, huj, hzj] at hL
    simp only [mul_zero, zero_mul, neg_zero, add_zero] at hL
    have hdi : (d i : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hi).2
    exact (mul_eq_zero.mp hL.symm).resolve_right hdi
  -- Convert `hInv` to `H`-invariance (`∀ i ∈ S, ∀ j ∉ S, H j i = 0`) via `hG_eq` and `IsConnectedGraph`:
  have hClosed : ∀ i ∈ S, ∀ j ∉ S, H j i = 0 := by
    intro i hi j hj
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    have hG0 := hInv i hi j hj
    rw [hG_eq] at hG0
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, hne, ↓reduceIte,
      add_zero, smul_eq_mul] at hG0
    exact (mul_eq_zero.mp hG0).resolve_left (inv_ne_zero hδ)
  -- Since `S.Nonempty` and `S.card < Fintype.card J`, pick `i_in ∈ S` and `j_out ∉ S`, contradicting `IsConnectedGraph H`!
  have hNotUniv : S ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hS_lt; exact lt_irrefl _ hS_lt
  obtain ⟨j_out, _, hj_out⟩ : ∃ j ∈ (Finset.univ : Finset J), j ∉ S := by
    by_contra hAll; push_neg at hAll
    exact hNotUniv (Finset.eq_univ_iff_forall.mpr fun j => hAll j (Finset.mem_univ j))
  obtain ⟨i_in, hi_in⟩ := hS_ne
  exact (hConn j_out i_in).head_induction_on
    (fun hnot => hnot hi_in)
    (fun {a b} hab _ ih ha =>
      if hb : b ∈ S then hab.2 (hClosed b hb a ha) else ih hb)
    hj_out

/-- **Universal Connectedness Kill of Rank-2 Orthogonal `P_+`/`P_-` Sums in `L_J` (`min(r_+, r_-) ≥ 2`):**
On ANY connected graph `H` with `min(r_+, r_-) ≥ 2` (in particular signed `C_4`, `r_+ = r_- = 2`!),
`p0 |u⟩⟨u| + p1 |z⟩⟨z|` (`u ∈ Im P_+`, `z ∈ Im P_-`, `u ≠ 0`) can NEVER lie in `L_J = D_J ⊕ ℝ Gtilde`! -/
theorem no_L_rank2_orth_sum_of_connected_involution {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_herm : Gtilde.IsHermitian) (hG_sq : Gtilde * Gtilde = 1)
    (hRp : 2 ≤ Module.finrank ℂ (eigSubmodule Gtilde 1))
    (hRm : 2 ≤ Module.finrank ℂ (eigSubmodule Gtilde (-1)))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1)
    (u z : J → ℂ) (hu_ne : u ≠ 0) (hu_in : Gtilde.mulVec u = u) (hz_in : Gtilde.mulVec z = -z)
    (d : J → ℝ) (c : ℝ)
    (hInL : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z =
      Matrix.diagonal (fun i => (d i : ℂ)) + (c : ℂ) • Gtilde) :
    False := by
  have hCard3 : 3 ≤ Fintype.card J := by
    have hSum := finrank_involution_eigenspaces Gtilde hG_sq; omega
  have hPSD : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z).PosSemidef := by
    have h1 : (ketBra u u).PosSemidef := by simpa [ketBra] using Matrix.posSemidef_vecMulVec_self_star u
    have h2 : (ketBra z z).PosSemidef := by simpa [ketBra] using Matrix.posSemidef_vecMulVec_self_star z
    exact (h1.smul (by exact_mod_cast hp0.le)).add (h2.smul (by exact_mod_cast hp1.le))
  rcases lt_trichotomy c 0 with hcNeg | rfl | hcPos
  · -- `c < 0`: pick nonzero `v ∈ Im(P_-) ∩ {z}⊥` (dim ≥ 2 - 1 = 1); since `u ∈ Im(P_+) ⊥ Im(P_-)`, `M v = 0`!
    obtain ⟨v, hvS, hvNe, hvAll⟩ := exists_nonzero_orth_in_subspace (eigSubmodule Gtilde (-1)) ![z] (by omega)
    have hvKer : vecIP z v = 0 := hvAll 0
    have hGv : Gtilde.mulVec v = -v := by
      have h := hvS; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq, neg_smul, one_smul] at h
      exact h
    have hvu : vecIP u v = 0 := by
      have h1 : vecIP (Gtilde.mulVec u) v = vecIP u (Gtilde.mulVec v) := by
        simpa [hG_herm.eq] using vecIP_mulVec_left Gtilde u v
      rw [hu_in, hGv] at h1
      have hNeg : vecIP u (-v) = -vecIP u v := by simp [vecIP, Finset.sum_neg_distrib]
      rw [hNeg] at h1
      exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * vecIP u v = 0)).resolve_left (by norm_num)
    have hMul0 : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z).mulVec v = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, ketBra, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
      have hu0 : ∑ j : J, u i * star (u j) * v j = u i * vecIP u v := by
        simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hz0 : ∑ j : J, z i * star (z j) * v j = z i * vecIP z v := by
        simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hu0, hz0, hvu, hvKer, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    exact kernel_in_Pm_kills_negative_coeff H hConn (by omega) Δ' δ hδ Gtilde hG_eq hG_herm hG_sq
      _ hPSD d c hcNeg hInL v hvNe (by simpa [neg_smul, one_smul] using hGv) hMul0
  · -- `c = 0`: diagonal contradiction!
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hInL
    exact no_diag_rank2_orth_sum_of_connected_involution H hConn hCard3 Δ' δ hδ Gtilde hG_eq hG_sq
      p0 p1 hp0 hp1 u z hu_ne hu_in hz_in d hInL
  · -- `c > 0`: negate `Gtilde` (`-Gtilde` has `c' = -c < 0`, `Im(P_-(-Gtilde)) = Im(P_+(Gtilde))` of dim ≥ 2)!
    let Gt : CMatrix J J := -Gtilde
    have hGt_eq : Gt = (-δ)⁻¹ • (H + Matrix.diagonal Δ') := by
      simp only [Gt, hG_eq, inv_neg, neg_smul]
    have hGt_herm : Gt.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hG_herm.eq]
    have hGt_sq : Gt * Gt = 1 := by simp [Gt, hG_sq]
    have hInLt : (p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z =
        Matrix.diagonal (fun i => (d i : ℂ)) + ((-c : ℝ) : ℂ) • Gt := by
      rw [hInL]; simp [Gt]
    have hS_eq : eigSubmodule Gt (-1) = eigSubmodule Gtilde 1 := by
      ext v; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Gt, Matrix.neg_mulVec, neg_smul, one_smul, neg_inj]
    obtain ⟨v, hvS1, hvNe, hvAll⟩ := exists_nonzero_orth_in_subspace (eigSubmodule Gtilde 1) ![u] (by omega)
    have hvS : v ∈ eigSubmodule Gt (-1) := hS_eq ▸ hvS1
    have hvKer : vecIP u v = 0 := hvAll 0
    have hGv : Gtilde.mulVec v = v := by
      have h := hvS1; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq, one_smul] at h
      exact h
    have hvz : vecIP z v = 0 := by
      have h1 : vecIP (Gtilde.mulVec z) v = vecIP z (Gtilde.mulVec v) := by
        simpa [hG_herm.eq] using vecIP_mulVec_left Gtilde z v
      rw [hz_in, hGv] at h1
      have hNeg : vecIP (-z) v = -vecIP z v := by simp [vecIP, Finset.sum_neg_distrib]
      rw [hNeg] at h1
      exact (mul_eq_zero.mp (by linear_combination -h1 : (2 : ℂ) * vecIP z v = 0)).resolve_left (by norm_num)
    have hMul0 : ((p0 : ℂ) • ketBra u u + (p1 : ℂ) • ketBra z z).mulVec v = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, ketBra, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply]
      have hu0 : ∑ j : J, u i * star (u j) * v j = u i * vecIP u v := by
        simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hz0 : ∑ j : J, z i * star (z j) * v j = z i * vecIP z v := by
        simp only [vecIP, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hu0, hz0, hvKer, hvz, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    have hvGt : Gt.mulVec v = (-1 : ℂ) • v := by
      have h := hvS; simp only [eigSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at h
      exact h
    exact kernel_in_Pm_kills_negative_coeff H hConn (by omega) Δ' (-δ) (neg_ne_zero.mpr hδ) Gt hGt_eq
      hGt_herm hGt_sq _ hPSD d (-c) (neg_lt_zero.mpr hcPos) hInLt v hvNe hvGt hMul0

/-- **Residual B(iii) — `r = 1` Straddling Component Diagonal Collapse:**
For ANY `r = 1` product state `ω = ω_A ⊗ ω_B` and `sharedTemporalOp` unitaries `LB 0, LB 1`,
whenever `LB 0 * ω_B * (LB 0)ᴴ` is not a scalar multiple of `LB 0 * ω_B * (LB 1)ᴴ` (guaranteed by
`ctx.hTO_not_prop.2` for mixed `ω_B` and `ctx.hTO_not_same_ray_B` for pure `ω_B`!), there exists
a `B`-observable `OB : CMatrix Qubit Qubit` such that `Tr(OB * (LB 0 * ω_B * (LB 1)ᴴ)) = 0` while
`Tr(OB * (LB 0 * ω_B * (LB 0)ᴴ)) ≠ 0`. Consequently, on any straddling component `J = J_0 ⊔ J_1`
with an edge `(m0, m1) ∈ J_0 × J_1` (`H m0 m1 ≠ 0`), plugging `O_A ⊗ OB` into `M(G_A D) ∈ L_J`
annihilates the `(J_0, J_1)` block, forces the `H_J`-coefficient to vanish, and collapses the
entire intra-sector `(J_0, J_0)` block to pure diagonal! -/
theorem r1_straddling_component_diag_collapse {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J)
    (sector : J → Qubit)
    (m0 m1 : J) (_hm0 : sector m0 = 0) (_hm1 : sector m1 = 1) (hEdge : H m0 m1 ≠ 0)
    (B00 B01 : CMatrix Qubit Qubit)
    (hNotProp : ∀ μ : ℂ, B00 ≠ μ • B01)
    (M_00 M_01 : CMatrix J J)
    (hInL : ∀ OB : CMatrix Qubit Qubit,
      ∃ (d : J → ℂ) (c : ℂ),
        (∀ i j : J, sector i = 0 → sector j = 0 →
          Matrix.trace (OB * B00) * M_00 i j = (if i = j then d i else 0) + c * H i j) ∧
        (Matrix.trace (OB * B01) * M_01 m0 m1 = c * H m0 m1)) :
    ∃ d0 : J → ℂ, ∀ i j : J, sector i = 0 → sector j = 0 →
      M_00 i j = if i = j then d0 i else 0 := by
  -- Construct `OB : CMatrix Qubit Qubit` with `Tr(OB * B01) = 0` and `Tr(OB * B00) ≠ 0`:
  have hExistsOB : ∃ OB : CMatrix Qubit Qubit,
      Matrix.trace (OB * B01) = 0 ∧ Matrix.trace (OB * B00) ≠ 0 := by
    by_cases hB01_0 : B01 = 0
    · -- Since `B00 ≠ 0 • B01 = 0`, pick `OB = B00ᴴ`!
      have hB00_ne : B00 ≠ 0 := by simpa [hB01_0] using hNotProp 0
      refine ⟨B00ᴴ, by simp [hB01_0], ?_⟩
      intro hTr0
      have hSum0 : ∑ i : Qubit, ∑ j : Qubit, Complex.normSq (B00 i j) = 0 := by
        have hEq : Matrix.trace (B00ᴴ * B00) = ((∑ i : Qubit, ∑ j : Qubit, Complex.normSq (B00 i j) : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]; push_cast
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hEq] at hTr0; exact_mod_cast hTr0
      apply hB00_ne; ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (B00 a b))).mp hSum0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Complex.normSq_nonneg (B00 i b))).mp h1 j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp h2
    · -- Gram-Schmidt: let `α := Tr(B01ᴴ * B01) > 0`, `μ := Tr(B01ᴴ * B00) / α`,
      -- and `OB := (B00 - μ • B01)ᴴ`!
      have hNormPos : Matrix.trace (B01ᴴ * B01) ≠ 0 := by
        intro hTr0
        have hSum0 : ∑ i : Qubit, ∑ j : Qubit, Complex.normSq (B01 i j) = 0 := by
          have hEq : Matrix.trace (B01ᴴ * B01) = ((∑ i : Qubit, ∑ j : Qubit, Complex.normSq (B01 i j) : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]; push_cast
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [hEq] at hTr0; exact_mod_cast hTr0
        apply hB01_0; ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (B01 a b))).mp hSum0 i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          Complex.normSq_nonneg (B01 i b))).mp h1 j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp h2
      let μ : ℂ := Matrix.trace (B01ᴴ * B00) / Matrix.trace (B01ᴴ * B01)
      let R : CMatrix Qubit Qubit := B00 - μ • B01
      have hR_ne : R ≠ 0 := sub_ne_zero.mpr (hNotProp μ)
      have hTrR_B01 : Matrix.trace (Rᴴ * B01) = 0 := by
        have hConj : Matrix.trace (B00ᴴ * B01) = star (Matrix.trace (B01ᴴ * B00)) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hSelfReal : star (Matrix.trace (B01ᴴ * B01)) = Matrix.trace (B01ᴴ * B01) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hStarMu : star μ = Matrix.trace (B00ᴴ * B01) / Matrix.trace (B01ᴴ * B01) := by
          simp only [μ, star_div₀, hConj, hSelfReal]
        have hExp : Matrix.trace (Rᴴ * B01) =
            Matrix.trace (B00ᴴ * B01) - star μ * Matrix.trace (B01ᴴ * B01) := by
          simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul,
            Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        rw [hExp, hStarMu, div_mul_cancel₀ _ hNormPos, sub_self]
      have hTrR_R : Matrix.trace (Rᴴ * R) ≠ 0 := by
        intro hTr0
        have hSum0 : ∑ i : Qubit, ∑ j : Qubit, Complex.normSq (R i j) = 0 := by
          have hEq : Matrix.trace (Rᴴ * R) = ((∑ i : Qubit, ∑ j : Qubit, Complex.normSq (R i j) : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]; push_cast
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [hEq] at hTr0; exact_mod_cast hTr0
        apply hR_ne; ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (R a b))).mp hSum0 i (Finset.mem_univ i)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
          Complex.normSq_nonneg (R i b))).mp h1 j (Finset.mem_univ j)
        exact Complex.normSq_eq_zero.mp h2
      refine ⟨Rᴴ, hTrR_B01, ?_⟩
      have hEq : Matrix.trace (Rᴴ * B00) = Matrix.trace (Rᴴ * R) := by
        have hB : B00 = R + μ • B01 := by simp [R]
        rw [hB, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, hTrR_B01, mul_zero, add_zero]
      rw [hEq]; exact hTrR_R
  obtain ⟨OB, hTr01, hTr00⟩ := hExistsOB
  obtain ⟨d, c, h00, h01⟩ := hInL OB
  rw [hTr01, zero_mul] at h01
  have hc0 : c = 0 := (mul_eq_zero.mp h01.symm).resolve_right hEdge
  refine ⟨fun i => (Matrix.trace (OB * B00))⁻¹ * d i, fun i j hi hj => ?_⟩
  have hij := h00 i j hi hj
  rw [hc0, zero_mul, add_zero] at hij
  have hDiv := congrArg (fun z => (Matrix.trace (OB * B00))⁻¹ * z) hij
  dsimp only at hDiv
  rw [← mul_assoc, inv_mul_cancel₀ hTr00, one_mul] at hDiv
  rw [hDiv]
  by_cases h : i = j <;> simp [h]

end TypeIICase2AndR1Straddling

/-!
## Section 3: Residual A — Complete `K_3` & Signed `C_4` Both-Active Closure
-/
section ExceptionalK3AndSignedC4Closure

/-- **Residual A — Universal Type-I Both-Active Intertwining Dichotomy:**
For ANY both-active Type-I gate `g` on a connected component `J` (`|λ_a| = |⟨u_a^+ | u_a^-⟩| < 1`),
orthogonality `⟨0 | gᴴ g | 1⟩ = 0` decomposes as `c_{στ} P_σ W P_τ = 0` (`W := V_0ᴴ V_1` unitary).
Since `{|u_0^+⟩, |u_0^-⟩}` and `{|u_1^+⟩, |u_1^-⟩}` each span `ℂ^2`, no row or column of
`(c_{στ})` can vanish identically, forcing **EXACTLY TWO** possible structures:
- **Structure I:** `P_+ W P_- = 0 ∧ P_- W P_+ = 0 ∧ c_{++} = 0 ∧ c_{--} = 0` (`[W, P_+] = 0`), OR
- **Structure II:** `P_+ W P_+ = 0 ∧ P_- W P_- = 0 ∧ c_{+-} = 0 ∧ c_{-+} = 0` (`W` swaps
  `Im(P_+) ↔ Im(P_-)`, which requires `finrank(Im P_+) = finrank(Im P_-)` — impossible on `K_3`!). -/
theorem typeI_both_active_intertwining_dichotomy {J : Type*} [Fintype J] [DecidableEq J]
    (Pplus Pminus W : CMatrix J J)
    (_hPp_idem : Pplus * Pplus = Pplus) (_hPm_idem : Pminus * Pminus = Pminus)
    (_hOrth : Pplus * Pminus = 0) (_hOrth' : Pminus * Pplus = 0)
    (hSum : Pplus + Pminus = 1)
    (hPp_ne : Pplus ≠ 0) (hPm_ne : Pminus ≠ 0)
    (hW_unit : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (u0p u0m u1p u1m : Qubit → ℂ)
    (hSpan0 : u0p 0 * u0m 1 - u0p 1 * u0m 0 ≠ 0)
    (hSpan1 : u1p 0 * u1m 1 - u1p 1 * u1m 0 ≠ 0)
    (hPP : vecIP u0p u1p • (Pplus * W * Pplus) = 0)
    (hPM : vecIP u0p u1m • (Pplus * W * Pminus) = 0)
    (hMP : vecIP u0m u1p • (Pminus * W * Pplus) = 0)
    (hMM : vecIP u0m u1m • (Pminus * W * Pminus) = 0) :
    (Pplus * W * Pminus = 0 ∧ Pminus * W * Pplus = 0 ∧ vecIP u0p u1p = 0 ∧ vecIP u0m u1m = 0) ∨
    (Pplus * W * Pplus = 0 ∧ Pminus * W * Pminus = 0 ∧ vecIP u0p u1m = 0 ∧ vecIP u0m u1p = 0) := by
  -- First: no row or column of `(c_{στ})` can both be zero!
  have hRow0 : ¬ (vecIP u0p u1p = 0 ∧ vecIP u0p u1m = 0) := by
    intro ⟨h1, h2⟩
    have hu0p_ne : u0p ≠ 0 := fun h => hSpan0 (by simp [h])
    simp only [vecIP, Fin.sum_univ_two] at h1 h2
    have hEq0 : star (u0p 0) * (u1p 0 * u1m 1 - u1p 1 * u1m 0) = 0 := by linear_combination u1m 1 * h1 - u1p 1 * h2
    have hEq1 : star (u0p 1) * (u1p 0 * u1m 1 - u1p 1 * u1m 0) = 0 := by linear_combination -u1m 0 * h1 + u1p 0 * h2
    have h0 : u0p 0 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hEq0).resolve_right hSpan1)
    have h1' : u0p 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_right hSpan1)
    exact hu0p_ne (funext fun i => by induction i using qubit_cases_ext <;> assumption)
  have hRow1 : ¬ (vecIP u0m u1p = 0 ∧ vecIP u0m u1m = 0) := by
    intro ⟨h1, h2⟩
    have hu0m_ne : u0m ≠ 0 := fun h => hSpan0 (by simp [h])
    simp only [vecIP, Fin.sum_univ_two] at h1 h2
    have hEq0 : star (u0m 0) * (u1p 0 * u1m 1 - u1p 1 * u1m 0) = 0 := by linear_combination u1m 1 * h1 - u1p 1 * h2
    have hEq1 : star (u0m 1) * (u1p 0 * u1m 1 - u1p 1 * u1m 0) = 0 := by linear_combination -u1m 0 * h1 + u1p 0 * h2
    have h0 : u0m 0 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hEq0).resolve_right hSpan1)
    have h1' : u0m 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hEq1).resolve_right hSpan1)
    exact hu0m_ne (funext fun i => by induction i using qubit_cases_ext <;> assumption)
  have hCol0 : ¬ (vecIP u0p u1p = 0 ∧ vecIP u0m u1p = 0) := by
    intro ⟨h1, h2⟩
    have hu1p_ne : u1p ≠ 0 := fun h => hSpan1 (by simp [h])
    simp only [vecIP, Fin.sum_univ_two] at h1 h2
    have hS0 : star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0) ≠ 0 := by
      intro h0
      have h' := congrArg star h0
      simp only [star_sub, star_mul', star_star, star_zero] at h'
      exact hSpan0 (by linear_combination h')
    have hEq0 : u1p 0 * (star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0)) = 0 := by
      linear_combination star (u0m 1) * h1 - star (u0p 1) * h2
    have hEq1 : u1p 1 * (star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0)) = 0 := by
      linear_combination -star (u0m 0) * h1 + star (u0p 0) * h2
    have h0 : u1p 0 = 0 := (mul_eq_zero.mp hEq0).resolve_right hS0
    have h1' : u1p 1 = 0 := (mul_eq_zero.mp hEq1).resolve_right hS0
    exact hu1p_ne (funext fun i => by induction i using qubit_cases_ext <;> assumption)
  have hCol1 : ¬ (vecIP u0p u1m = 0 ∧ vecIP u0m u1m = 0) := by
    intro ⟨h1, h2⟩
    have hu1m_ne : u1m ≠ 0 := fun h => hSpan1 (by simp [h])
    simp only [vecIP, Fin.sum_univ_two] at h1 h2
    have hS0 : star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0) ≠ 0 := by
      intro h0
      have h' := congrArg star h0
      simp only [star_sub, star_mul', star_star, star_zero] at h'
      exact hSpan0 (by linear_combination h')
    have hEq0 : u1m 0 * (star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0)) = 0 := by
      linear_combination star (u0m 1) * h1 - star (u0p 1) * h2
    have hEq1 : u1m 1 * (star (u0p 0) * star (u0m 1) - star (u0p 1) * star (u0m 0)) = 0 := by
      linear_combination -star (u0m 0) * h1 + star (u0p 0) * h2
    have h0 : u1m 0 = 0 := (mul_eq_zero.mp hEq0).resolve_right hS0
    have h1' : u1m 1 = 0 := (mul_eq_zero.mp hEq1).resolve_right hS0
    exact hu1m_ne (funext fun i => by induction i using qubit_cases_ext <;> assumption)
  -- Also no row or column of the 2x2 block matrix of unitary `W` can both be zero!
  have hW_col0 : ¬ (Pplus * W * Pplus = 0 ∧ Pminus * W * Pplus = 0) := by
    intro ⟨h1, h2⟩
    have h0 : W * Pplus = 0 := by
      calc W * Pplus = (Pplus + Pminus) * (W * Pplus) := by rw [hSum, Matrix.one_mul]
        _ = Pplus * W * Pplus + Pminus * W * Pplus := by simp [Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h1, h2, add_zero]
    have hP0 : Pplus = 0 := by
      calc Pplus = (Wᴴ * W) * Pplus := by rw [hW_unit.1, Matrix.one_mul]
        _ = Wᴴ * (W * Pplus) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero]
    exact hPp_ne hP0
  have hW_col1 : ¬ (Pplus * W * Pminus = 0 ∧ Pminus * W * Pminus = 0) := by
    intro ⟨h1, h2⟩
    have h0 : W * Pminus = 0 := by
      calc W * Pminus = (Pplus + Pminus) * (W * Pminus) := by rw [hSum, Matrix.one_mul]
        _ = Pplus * W * Pminus + Pminus * W * Pminus := by simp [Matrix.add_mul, Matrix.mul_assoc]
        _ = 0 := by rw [h1, h2, add_zero]
    have hP0 : Pminus = 0 := by
      calc Pminus = (Wᴴ * W) * Pminus := by rw [hW_unit.1, Matrix.one_mul]
        _ = Wᴴ * (W * Pminus) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero]
    exact hPm_ne hP0
  have hW_row0 : ¬ (Pplus * W * Pplus = 0 ∧ Pplus * W * Pminus = 0) := by
    intro ⟨h1, h2⟩
    have h0 : Pplus * W = 0 := by
      calc Pplus * W = (Pplus * W) * (Pplus + Pminus) := by rw [hSum, Matrix.mul_one]
        _ = Pplus * W * Pplus + Pplus * W * Pminus := by simp [Matrix.mul_add]
        _ = 0 := by rw [h1, h2, add_zero]
    have hP0 : Pplus = 0 := by
      calc Pplus = Pplus * (W * Wᴴ) := by rw [hW_unit.2, Matrix.mul_one]
        _ = (Pplus * W) * Wᴴ := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact hPp_ne hP0
  have hW_row1 : ¬ (Pminus * W * Pplus = 0 ∧ Pminus * W * Pminus = 0) := by
    intro ⟨h1, h2⟩
    have h0 : Pminus * W = 0 := by
      calc Pminus * W = (Pminus * W) * (Pplus + Pminus) := by rw [hSum, Matrix.mul_one]
        _ = Pminus * W * Pplus + Pminus * W * Pminus := by simp [Matrix.mul_add]
        _ = 0 := by rw [h1, h2, add_zero]
    have hP0 : Pminus = 0 := by
      calc Pminus = Pminus * (W * Wᴴ) := by rw [hW_unit.2, Matrix.mul_one]
        _ = (Pminus * W) * Wᴴ := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact hPm_ne hP0
  -- Case split on `Pplus * W * Pplus = 0` vs `≠ 0`:
  by_cases hPP0 : Pplus * W * Pplus = 0
  · -- Then `Pminus * W * Pplus ≠ 0` (by `hW_col0`), so `c_{-+} = 0`!
    -- And `Pplus * W * Pminus ≠ 0` (by `hW_row0`), so `c_{+-} = 0`!
    have hMP_ne : Pminus * W * Pplus ≠ 0 := fun h => hW_col0 ⟨hPP0, h⟩
    have hPM_ne : Pplus * W * Pminus ≠ 0 := fun h => hW_row0 ⟨hPP0, h⟩
    have hcMP : vecIP u0m u1p = 0 := (smul_eq_zero.mp hMP).resolve_right hMP_ne
    have hcPM : vecIP u0p u1m = 0 := (smul_eq_zero.mp hPM).resolve_right hPM_ne
    -- Since `c_{+-} = 0` and `c_{-+} = 0`, `hRow1` gives `c_{--} ≠ 0`, forcing `Pminus * W * Pminus = 0`!
    have hcMM_ne : vecIP u0m u1m ≠ 0 := fun h => hRow1 ⟨hcMP, h⟩
    have hMM0 : Pminus * W * Pminus = 0 := (smul_eq_zero.mp hMM).resolve_left hcMM_ne
    exact Or.inr ⟨hPP0, hMM0, hcPM, hcMP⟩
  · -- `Pplus * W * Pplus ≠ 0` forces `c_{++} = 0`!
    -- Then `hRow0` forces `c_{+-} ≠ 0` -> `Pplus * W * Pminus = 0`!
    -- And `hCol0` forces `c_{-+} ≠ 0` -> `Pminus * W * Pplus = 0`!
    -- Then `hW_col1` forces `Pminus * W * Pminus ≠ 0` -> `c_{--} = 0`!
    have hcPP : vecIP u0p u1p = 0 := (smul_eq_zero.mp hPP).resolve_right hPP0
    have hcPM_ne : vecIP u0p u1m ≠ 0 := fun h => hRow0 ⟨hcPP, h⟩
    have hcMP_ne : vecIP u0m u1p ≠ 0 := fun h => hCol0 ⟨hcPP, h⟩
    have hPM0 : Pplus * W * Pminus = 0 := (smul_eq_zero.mp hPM).resolve_left hcPM_ne
    have hMP0 : Pminus * W * Pplus = 0 := (smul_eq_zero.mp hMP).resolve_left hcMP_ne
    have hMM_ne : Pminus * W * Pminus ≠ 0 := fun h => hW_col1 ⟨hPM0, h⟩
    have hcMM : vecIP u0m u1m = 0 := (smul_eq_zero.mp hMM).resolve_right hMM_ne
    exact Or.inl ⟨hPM0, hMP0, hcPP, hcMM⟩

/-- **Residual A — Exact `K_3` `g^2` `PreservesZOnA` Lock:**
For any sector-preserving Structure-I gate on a connected component `J` (such as `K_3`), whose
`Im(P_-)` restriction has the form `g|_{P_-} = (UA ⊗ V0m) * (|0⟩⟨0| ⊗ P_- + |1⟩⟨1| ⊗ Wm)` with
non-scalar `Wm` on `Im(P_-)` (`∀ μ : ℂ, V0mᴴ * Wm * V0m ≠ μ • P_-`), if `M_0(g^2; UA |0⟩⟨1| UAᴴ)`
commutes with `Gtilde = P_+ - P_-` and lies in `L_{J, ℂ} = D_{J, ℂ} ⊕ ℂ Gtilde`, then its diagonal
is scalar (by connectedness), forcing its `P_-`-block `star (UA 0 0) * UA 1 0 • (V0mᴴ * Wm * V0m)`
to be a scalar multiple of `P_-` — hence `UA 0 0 = 0 ∨ UA 1 0 = 0` (`PreservesZOnA (g|_{P_-})`)! -/
theorem k3_structureI_g2_preservesZOnA {J : Type*} [Fintype J] [DecidableEq J]
    (H : CMatrix J J) (hConn : IsConnectedGraph H)
    (Δ' : J → ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (Gtilde : CMatrix J J) (hG_eq : Gtilde = δ⁻¹ • (H + Matrix.diagonal Δ'))
    (hG_sq : Gtilde * Gtilde = 1)
    (a b : ℂ) (M_Pm : CMatrix J J)
    (hNonScalar : ∀ μ : ℂ, M_Pm ≠ μ • (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)))
    (d : J → ℂ) (c : ℂ)
    (hComm : (Matrix.diagonal d + c • Gtilde) * Gtilde = Gtilde * (Matrix.diagonal d + c • Gtilde))
    (hPmBlock : (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) * (Matrix.diagonal d + c • Gtilde) *
        (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)) = (star a * b) • M_Pm) :
    a = 0 ∨ b = 0 := by
  -- From `hComm`, `diagonal d` commutes with `Gtilde`, hence `d` is constant on connected `H`!
  have hCommD : Matrix.diagonal d * Gtilde = Gtilde * Matrix.diagonal d := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at hComm
    have := congrArg (fun M => M - c • (Gtilde * Gtilde)) hComm
    simpa [add_sub_cancel_right] using this
  have hNonempty : Nonempty J := by
    by_contra hE
    haveI : IsEmpty J := not_nonempty_iff.mp hE
    exact hNonScalar 0 (by ext i; exact isEmptyElim i)
  obtain ⟨j0⟩ := hNonempty
  have hEdge : ∀ i j : J, H i j ≠ 0 → d i = d j := by
    intro i j hij
    by_cases heq : i = j
    · rw [heq]
    · have hGij : Gtilde i j ≠ 0 := by
        rw [hG_eq]; simp [Matrix.smul_apply, Matrix.add_apply, heq, inv_ne_zero hδ, hij]
      have hM := congrFun (congrFun hCommD i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hM
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hM : (d i - d j) * Gtilde i j = 0)).resolve_right hGij)
  have hConst : ∀ i : J, d i = d j0 := by
    have hWalk : ∀ {x y : J}, Relation.ReflTransGen (fun u v => u ≠ v ∧ H u v ≠ 0) x y → d x = d y :=
      fun h => h.head_induction_on rfl (fun hab _ ih => (hEdge _ _ hab.2).trans ih)
    exact fun i => (hWalk (hConn j0 i)).symm
  -- Now `Pm * (d j0 • 1 + c • Gtilde) * Pm = (d j0 - c) • Pm`!
  let Pm : CMatrix J J := ((1 / 2 : ℝ) : ℂ) • (1 - Gtilde)
  have hDiagScalar : Matrix.diagonal d = d j0 • (1 : CMatrix J J) := by
    ext i j; by_cases h : i = j <;> simp [h, hConst]
  have hPmG : Pm * Gtilde = -Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hG_sq]
    ext i j; simp; ring
  have hPmSq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hG_sq]
    ext i j; simp; ring
  have hScalarEq : (star a * b) • M_Pm = (d j0 - c) • Pm := by
    rw [← hPmBlock, hDiagScalar]
    calc Pm * (d j0 • (1 : CMatrix J J) + c • Gtilde) * Pm
        = (d j0 • Pm + c • (Pm * Gtilde)) * Pm := by
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = ((d j0 - c) • Pm) * Pm := by
          rw [hPmG]; congr 1; ext i j; simp [sub_mul]; ring
      _ = (d j0 - c) • Pm := by rw [Matrix.smul_mul, hPmSq]
  by_contra hBoth
  push_neg at hBoth
  have hab : star a * b ≠ 0 := mul_ne_zero (star_ne_zero.mpr hBoth.1) hBoth.2
  have hM : M_Pm = ((star a * b)⁻¹ * (d j0 - c)) • Pm := by
    calc M_Pm = (star a * b)⁻¹ • ((star a * b) • M_Pm) := by
          rw [smul_smul, inv_mul_cancel₀ hab, one_smul]
      _ = (star a * b)⁻¹ • ((d j0 - c) • Pm) := by rw [hScalarEq]
      _ = _ := by rw [smul_smul]
  exact hNonScalar ((star a * b)⁻¹ * (d j0 - c)) hM

/-- **Residual A — Unconditional Arbitrary-Depth Sector-Preserving Separability on `K_3`:**
For ANY arbitrary-depth word `W` on `Whole M` that preserves an orthogonal sector decomposition
`I_M = P_+ + P_-` (`P_+`, `P_-` Hermitian orthogonal projectors) such that:
- On `P_+` (1-dimensional on `K_3`!), `W` acts as a pure local product `UA_+ ⊗ UB_+ ⊗ VP_+`, AND
- On `P_-`, `W` is classical on `A` (`W|_{P_-} = ∑_a |π(a)⟩⟨a|_A ⊗ VB_{a,-}`),
then for EVERY diagonal PSD `ω = ∑_{a, b} w_{ab} |a, b⟩⟨a, b|` and EVERY PSD `ρM : CMatrix M M`,
`partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ)` is an explicit `IsPSDProductSum` (hence unconditionally PPT)! -/
theorem sector_preserving_K3_arbitrary_depth_sep {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (_hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (_hPp_idem : Pplus * Pplus = Pplus) (_hPm_idem : Pminus * Pminus = Pminus)
    (_hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (_hSum : Pplus + Pminus = 1)
    (W : CMatrix (Whole M) (Whole M))
    (UA_p UB_p : CMatrix Qubit Qubit) (VP_p : CMatrix M M)
    (πA : Qubit → Qubit) (WB_m : Qubit → CMatrix (Qubit × M) (Qubit × M))
    (hW_decomp : ∀ a' b' m' a b m,
      W ((a', b'), m') ((a, b), m) =
        UA_p a' a * UB_p b' b * (Pplus * VP_p * Pplus) m' m +
        (if a' = πA a then (((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b', m') (b, m) else 0))
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ)) := by
  let ω := Matrix.diagonal (fun p => (w p : ℂ))
  let Vm (a : Qubit) : CMatrix (Qubit × M) (Qubit × M) :=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)
  let Wp : CMatrix (Whole M) (Whole M) := (UA_p ⊗ₖ UB_p) ⊗ₖ (Pplus * VP_p * Pplus)
  let Wm : CMatrix (Whole M) (Whole M) := fun ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩ =>
    if a' = πA a then Vm a (b', m') (b, m) else 0
  have hW_eq : W = Wp + Wm := by
    ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
    simp only [hW_decomp, Matrix.add_apply, Wp, Wm, Vm, Matrix.kroneckerMap_apply]
  -- Cross terms vanish under `partialTraceRight` because `Pplus * Pminus = 0` and `Pminus * Pplus = 0`!
  have hCross1 : partialTraceRight (Wp * (ω ⊗ₖ ρM) * Wmᴴ) = 0 := by
    have hZeroM : ∀ (b1 b2 : Qubit) (a : Qubit) (x y : M),
        ∑ m' : M, (Pplus * VP_p * Pplus) m' x * star (Vm a (b2, m') (b1, y)) = 0 := by
      intro b1 b2 a x y
      -- Factor `Pplus` on left of first term and `Pminus` on left of second term:
      have h1 : ∀ m', (Pplus * VP_p * Pplus) m' x = ∑ u, Pplus m' u * (VP_p * Pplus) u x := by
        intro m'; rw [Matrix.mul_assoc, Matrix.mul_apply]
      have h2 : ∀ m', Vm a (b2, m') (b1, y) =
          ∑ v, Pminus m' v * (WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b2, v) (b1, y) := by
        intro m'
        dsimp only [Vm]
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b2]
        · refine Finset.sum_congr rfl fun v _ => by simp [Matrix.kroneckerMap_apply]
        · intro b _ hb; refine Finset.sum_eq_zero fun v _ => by simp [Matrix.kroneckerMap_apply, Ne.symm hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h1, h2, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hOrthUV : ∑ m' : M, Pplus m' u * star (Pminus m' v) = 0 := by
        have hEq : ∑ m' : M, Pplus m' u * star (Pminus m' v) = (Pminus * Pplus) v u := by
          have hPmH : ∀ x y, star (Pminus x y) = Pminus y x := fun x y => by
            have := congrFun (congrFun hPm_herm.eq y) x
            simpa [Matrix.conjTranspose_apply] using this
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun m' _ => by rw [hPmH, mul_comm]
        rw [hEq, hOrth', Matrix.zero_apply]
      calc ∑ m' : M, Pplus m' u * (VP_p * Pplus) u x *
              (star (Pminus m' v) * star ((WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b2, v) (b1, y)))
          = (∑ m' : M, Pplus m' u * star (Pminus m' v)) *
            ((VP_p * Pplus) u x * star ((WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b2, v) (b1, y))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m' _ => by ring
        _ = 0 := by rw [hOrthUV, zero_mul]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Wp, Wm]
    -- Move `∑ m'` innermost!
    have hSwap : ∑ m' : M, ∑ a : Qubit, ∑ b : Qubit, ∑ x : M,
          (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x0 : M,
            UA_p a1 a0 * UB_p b1 b0 * (Pplus * VP_p * Pplus) m' x0 * (ω (a0, b0) (a, b) * ρM x0 x)) *
          star (if a2 = πA a then Vm a (b2, m') (b, x) else 0) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun x0 _ => ?_
      by_cases ha2 : a2 = πA a
      · simp only [ha2, ↓reduceIte]
        calc ∑ m' : M, UA_p a1 a0 * UB_p b1 b0 * (Pplus * VP_p * Pplus) m' x0 *
                (ω (a0, b0) (a, b) * ρM x0 x) * star (Vm a (b2, m') (b, x))
            = (UA_p a1 a0 * UB_p b1 b0 * (ω (a0, b0) (a, b) * ρM x0 x)) *
              (∑ m' : M, (Pplus * VP_p * Pplus) m' x0 * star (Vm a (b2, m') (b, x))) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          _ = 0 := by rw [hZeroM b b2 a x0 x, mul_zero]
      · refine Finset.sum_eq_zero fun m' _ => by simp [ha2]
    exact hSwap
  have hCross2 : partialTraceRight (Wm * (ω ⊗ₖ ρM) * Wpᴴ) = 0 := by
    have hH : (partialTraceRight (Wp * (ω ⊗ₖ ρM) * Wmᴴ))ᴴ =
        partialTraceRight (Wm * (ω ⊗ₖ ρM) * Wpᴴ) := by
      have hωH : ωᴴ = ω := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [ω, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : (a1, b1) = (a2, b2)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [star_ofReal_ext]
        · have h' : (a2, b2) ≠ (a1, b1) := Ne.symm h; simp [h, h']
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTraceRight, Matrix.conjTranspose_apply, star_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have hMat : (Wp * (ω ⊗ₖ ρM) * Wmᴴ)ᴴ = Wm * (ω ⊗ₖ ρM) * Wpᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        have hK : (ω ⊗ₖ ρM)ᴴ = ω ⊗ₖ ρM := by
          ext ⟨p1, m1⟩ ⟨p2, m2⟩
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
          have h1 := congrFun (congrFun hωH p1) p2
          have h2 := congrFun (congrFun hρ.isHermitian.eq m1) m2
          simp only [Matrix.conjTranspose_apply] at h1 h2
          rw [h1, h2]
        rw [hK]
      simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hMat ((a1, b1), m')) ((a2, b2), m')
    rw [← hH, hCross1, Matrix.conjTranspose_zero]
  -- Split `partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ) = termP + termM`:
  have hSplit : partialTraceRight (W * (ω ⊗ₖ ρM) * Wᴴ) =
      partialTraceRight (Wp * (ω ⊗ₖ ρM) * Wpᴴ) + partialTraceRight (Wm * (ω ⊗ₖ ρM) * Wmᴴ) := by
    have hExp : W * (ω ⊗ₖ ρM) * Wᴴ =
        Wp * (ω ⊗ₖ ρM) * Wpᴴ + Wp * (ω ⊗ₖ ρM) * Wmᴴ +
        Wm * (ω ⊗ₖ ρM) * Wpᴴ + Wm * (ω ⊗ₖ ρM) * Wmᴴ := by
      rw [hW_eq, Matrix.conjTranspose_add]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    have hPT_add : ∀ X Y : CMatrix (Whole M) (Whole M),
        partialTraceRight (X + Y) = partialTraceRight X + partialTraceRight Y := fun X Y => by
      ext p1 p2; simp [partialTraceRight, Finset.sum_add_distrib]
    rw [hExp, hPT_add, hPT_add, hPT_add, hCross1, hCross2, add_zero, add_zero]
  rw [hSplit]
  -- Term 1 (`Wp`): pure product `(UA_p ⊗ UB_p) * ω * (UA_p ⊗ UB_p)ᴴ` scaled by `Tr(V_p ρM V_pᴴ) ≥ 0`!
  have hSepP : IsPSDProductSum (partialTraceRight (Wp * (ω ⊗ₖ ρM) * Wpᴴ)) := by
    let Vp := Pplus * VP_p * Pplus
    have hTrNN : 0 ≤ (Matrix.trace (Vp * ρM * Vpᴴ)).re ∧ (Matrix.trace (Vp * ρM * Vpᴴ)).im = 0 := by
      have hPSD : (Vp * ρM * Vpᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same Vp
      have hDiagNN : ∀ m : M, 0 ≤ (Vp * ρM * Vpᴴ) m m := fun m => by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 (coordVec m)
        have hE : star (coordVec m) ⬝ᵥ (Vp * ρM * Vpᴴ).mulVec (coordVec m) = (Vp * ρM * Vpᴴ) m m := by
          simp only [dotProduct, Matrix.mulVec, coordVec, Pi.star_apply, Pi.single_apply]
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single m]; · simp
            · intro x _ hx; simp [hx]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · intro x _ hx; simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rwa [hE] at h
      refine ⟨?_, ?_⟩
      · simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        exact Finset.sum_nonneg fun m _ => (Complex.le_def.mp (hDiagNN m)).1
      · simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
        exact Finset.sum_eq_zero fun m _ => (Complex.le_def.mp (hDiagNN m)).2.symm
    let trVal : ℝ := (Matrix.trace (Vp * ρM * Vpᴴ)).re
    have hTrEq : Matrix.trace (Vp * ρM * Vpᴴ) = (trVal : ℂ) := by
      apply Complex.ext <;> simp [trVal, hTrNN.2]
    refine ⟨Path, inferInstance,
      fun p => ((trVal * w p : ℝ) : ℂ) • (UA_p * matUnit2 p.1 p.1 * UA_pᴴ),
      fun p => UB_p * matUnit2 p.2 p.2 * UB_pᴴ,
      fun p => ?_, fun p => ?_, ?_⟩
    · exact ((matUnit2_posSemidef_ext p.1).mul_mul_conjTranspose_same UA_p).smul
        (by exact_mod_cast mul_nonneg hTrNN.1 (hw p))
    · exact (matUnit2_posSemidef_ext p.2).mul_mul_conjTranspose_same UB_p
    · ext ⟨a1, b1⟩ ⟨a2, b2⟩
      have hFact : (Wp * (ω ⊗ₖ ρM) * Wpᴴ) =
          ((UA_p ⊗ₖ UB_p) * ω * (UA_p ⊗ₖ UB_p)ᴴ) ⊗ₖ (Vp * ρM * Vpᴴ) := by
        simp only [Wp, Vp, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      rw [hFact]
      have hPT : partialTraceRight (((UA_p ⊗ₖ UB_p) * ω * (UA_p ⊗ₖ UB_p)ᴴ) ⊗ₖ (Vp * ρM * Vpᴴ)) (a1, b1) (a2, b2) =
          ((UA_p ⊗ₖ UB_p) * ω * (UA_p ⊗ₖ UB_p)ᴴ) (a1, b1) (a2, b2) * Matrix.trace (Vp * ρM * Vpᴴ) := by
        simp only [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag, Finset.mul_sum]
      rw [hPT, hTrEq]
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ω, Matrix.diagonal_apply,
        matUnit2, Matrix.single_apply, star_mul']
      -- Collapse diagonal `ω` and `matUnit2`:
      have hL : (∑ a : Qubit, ∑ b : Qubit,
            (∑ a0 : Qubit, ∑ b0 : Qubit,
              UA_p a1 a0 * UB_p b1 b0 * if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) *
            (star (UA_p a2 a) * star (UB_p b2 b))) * (trVal : ℂ) =
          ∑ a : Qubit, ∑ b : Qubit,
            (trVal : ℂ) * (w (a, b) : ℂ) * (UA_p a1 a * star (UA_p a2 a)) * (UB_p b1 b * star (UB_p b2 b)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hIn : (∑ a0 : Qubit, ∑ b0 : Qubit,
            UA_p a1 a0 * UB_p b1 b0 * if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) =
            UA_p a1 a * UB_p b1 b * (w (a, b) : ℂ) := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro b0 _ hb0; simp [hb0]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => by simp [ha0]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hIn]; ring
      rw [hL]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hA : ∑ x : Qubit, (∑ y : Qubit, UA_p a1 y * if a = y ∧ a = x then (1 : ℂ) else 0) * star (UA_p a2 x) =
          UA_p a1 a * star (UA_p a2 a) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single a]; · simp
          · intro y _ hy; simp [hy.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; rw [Finset.sum_eq_zero fun y _ => by simp [hx.symm], zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hB : ∑ x : Qubit, (∑ y : Qubit, UB_p b1 y * if b = y ∧ b = x then (1 : ℂ) else 0) * star (UB_p b2 x) =
          UB_p b1 b * star (UB_p b2 b) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]; · simp
          · intro y _ hy; simp [hy.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; rw [Finset.sum_eq_zero fun y _ => by simp [hx.symm], zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hA, hB]; push_cast; ring
  -- Term 2 (`Wm`): classical on `A` (`∑_a |πA a⟩⟨πA a| ⊗ Tr_M(Vm_a (diag_b(w(a,b)) ⊗ ρM) Vm_aᴴ)`)!
  have hSepM : IsPSDProductSum (partialTraceRight (Wm * (ω ⊗ₖ ρM) * Wmᴴ)) := by
    let σB (a : Qubit) : CMatrix Qubit Qubit := fun b1 b2 =>
      ∑ m' : M, (Vm a * (Matrix.diagonal (fun b => (w (a, b) : ℂ)) ⊗ₖ ρM) * (Vm a)ᴴ) (b1, m') (b2, m')
    refine ⟨Qubit, inferInstance, fun a => matUnit2 (πA a) (πA a), σB, fun a => matUnit2_posSemidef_ext (πA a), fun a => ?_, ?_⟩
    · -- `σB a` is partial trace over `M` of PSD matrix `Vm a * (diag_b w(a,b) ⊗ ρM) * (Vm a)ᴴ`!
      have hDiagPSD : (Matrix.diagonal (fun b : Qubit => (w (a, b) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro b; exact_mod_cast hw (a, b)
      have hJointPSD : (Vm a * (Matrix.diagonal (fun b => (w (a, b) : ℂ)) ⊗ₖ ρM) * (Vm a)ᴴ).PosSemidef :=
        (hDiagPSD.kronecker hρ).mul_mul_conjTranspose_same (Vm a)
      have hHerm : (σB a).IsHermitian := by
        ext b1 b2
        simp only [σB, Matrix.conjTranspose_apply, star_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have := congrFun (congrFun hJointPSD.isHermitian.eq (b1, m')) (b2, m')
        simpa [Matrix.conjTranspose_apply] using this
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun v => ?_⟩
      have hSum : star v ⬝ᵥ (σB a).mulVec v =
          ∑ m' : M, star (fun x : Qubit × M => if x.2 = m' then v x.1 else 0) ⬝ᵥ
            (Vm a * (Matrix.diagonal (fun b => (w (a, b) : ℂ)) ⊗ₖ ρM) * (Vm a)ᴴ).mulVec
              (fun x : Qubit × M => if x.2 = m' then v x.1 else 0) := by
        have hLHS_s : star v ⬝ᵥ (σB a).mulVec v =
            ∑ m' : M, ∑ b1 : Qubit, ∑ b2 : Qubit,
              star (v b1) *
                ((Vm a * (Matrix.diagonal (fun b => (w (a, b) : ℂ)) ⊗ₖ ρM) * (Vm a)ᴴ) (b1, m') (b2, m') * v b2) := by
          simp only [σB, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b1 _ =>
            Finset.sum_congr rfl fun b2 _ => by simp only [Pi.star_apply]
        rw [hLHS_s]
        refine Finset.sum_congr rfl fun m' _ => ?_
        symm
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.sum_eq_single m']
        · simp only [Pi.star_apply, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_eq_single m']
          · simp
          · intro m2 _ hm2; simp [hm2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro m1 _ hm1; simp [Pi.star_apply, hm1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hSum]
      exact Finset.sum_nonneg fun m' _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hJointPSD).2 _
    · ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, matUnit2,
        Matrix.single_apply, σB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Wm, ω, Matrix.diagonal_apply]
      conv_rhs => arg 2; ext a; rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      -- Collapse diagonal `ω` on LHS!
      have hLHS : ∑ a : Qubit, ∑ b : Qubit, ∑ x : M,
            (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x0 : M,
              (if a1 = πA a0 then Vm a0 (b1, m') (b0, x0) else 0) *
                ((if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) * ρM x0 x)) *
            star (if a2 = πA a then Vm a (b2, m') (b, x) else 0) =
          ∑ a : Qubit,
            (if πA a = a1 ∧ πA a = a2 then (1 : ℂ) else 0) *
            ∑ b : Qubit, ∑ x : M,
              (∑ b0 : Qubit, ∑ x0 : M,
                Vm a (b1, m') (b0, x0) * ((if b0 = b then (w (a, b0) : ℂ) else 0) * ρM x0 x)) *
              star (Vm a (b2, m') (b, x)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h12 : πA a = a1 ∧ πA a = a2
        · simp only [h12, and_self, ↓reduceIte, one_mul, h12.2.symm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun x0 _ => ?_
            simp only [h12.1.symm, ↓reduceIte, Prod.mk.injEq, true_and]
          · intro a0 _ ha0
            refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x0 _ => by simp [ha0]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [h12, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => ?_
          by_cases ha2 : a2 = πA a
          · have ha1 : a1 ≠ πA a := fun h => h12 ⟨h.symm, ha2.symm⟩
            have hZero : ∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x0 : M,
                (if a1 = πA a0 then Vm a0 (b1, m') (b0, x0) else 0) *
                  ((if (a0, b0) = (a, b) then (w (a0, b0) : ℂ) else 0) * ρM x0 x) = 0 := by
              rw [Finset.sum_eq_single a]
              · refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x0 _ => by simp [ha1]
              · intro a0 _ ha0
                refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x0 _ => by simp [ha0]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hZero, zero_mul]
          · simp [ha2]
      exact hLHS
  -- Sum of two `IsPSDProductSum`s is `IsPSDProductSum` (disjoint union `ι1 ⊕ ι2`):
  obtain ⟨ι1, _, A1, B1, hA1, hB1, hEq1⟩ := hSepP
  obtain ⟨ι2, _, A2, B2, hA2, hB2, hEq2⟩ := hSepM
  refine ⟨ι1 ⊕ ι2, inferInstance, Sum.elim A1 A2, Sum.elim B1 B2,
    fun x => Sum.casesOn x hA1 hA2, fun x => Sum.casesOn x hB1 hB2, ?_⟩
  rw [hEq1, hEq2, Fintype.sum_sum_type]; rfl

/-- **Residual A — Unconditional Arbitrary-Depth Sector-Preserving PPT on `K_3`:** -/
theorem sector_preserving_K3_arbitrary_depth_ppt {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (hPp_idem : Pplus * Pplus = Pplus) (hPm_idem : Pminus * Pminus = Pminus)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (hSum : Pplus + Pminus = 1)
    (W : CMatrix (Whole M) (Whole M))
    (UA_p UB_p : CMatrix Qubit Qubit) (VP_p : CMatrix M M)
    (πA : Qubit → Qubit) (WB_m : Qubit → CMatrix (Qubit × M) (Qubit × M))
    (hW_decomp : ∀ a' b' m' a b m,
      W ((a', b'), m') ((a, b), m) =
        UA_p a' a * UB_p b' b * (Pplus * VP_p * Pplus) m' m +
        (if a' = πA a then (((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus) * WB_m a * ((1 : CMatrix Qubit Qubit) ⊗ₖ Pminus)) (b', m') (b, m) else 0))
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρ : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Wᴴ))).PosSemidef :=
  isPSDProductSum_ppt (sector_preserving_K3_arbitrary_depth_sep Pplus Pminus hPp_herm hPm_herm
    hPp_idem hPm_idem hOrth hOrth' hSum W UA_p UB_p VP_p πA WB_m hW_decomp w hw ρM hρ)

/-- **Residual A — General Structure I/II Depth-2 Separability (Signed `C_4` & `K_3`):**
For ANY `Z_B`-diagonal PSD joint state `R` on `Whole M` (in particular `R = localLiftA g_A * (ω ⊗ ρM) * (localLiftA g_A)ᴴ`
for ANY arbitrary `g_A`) and ANY Structure I/II `B`-gate `h_B` satisfying
`h_B(|b⟩_B ⊗ I_M) = |φ_{b,+}⟩_B ⊗ (U_b P_+) + |φ_{b,-}⟩_B ⊗ (U_b P_-)` with orthogonal Hermitian
projectors `P_+, P_-` and unitary `U_b` (`U_bᴴ U_b = 1`), tracing out `M` kills all `P_+ / P_-`
cross-terms and returns an explicit 4-term `IsPSDProductSum` (hence unconditionally PPT)! -/
theorem signedC4_structureII_depth2_sep {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (φp φm : Qubit → Qubit → ℂ)
    (Ub : Qubit → CMatrix M M) (hUb : ∀ b, (Ub b)ᴴ * Ub b = 1)
    (hB : CMatrix (Qubit × M) (Qubit × M))
    (hhB : ∀ b' m' b m,
      hB (b', m') (b, m) = φp b b' * (Ub b * Pplus) m' m + φm b b' * (Ub b * Pminus) m' m)
    (R : CMatrix (Whole M) (Whole M)) (hR_psd : R.PosSemidef)
    (hR_diagB : ∀ a1 b1 m1 a2 b2 m2, b1 ≠ b2 → R ((a1, b1), m1) ((a2, b2), m2) = 0) :
    IsPSDProductSum (partialTraceRight (localLiftB hB * R * (localLiftB hB)ᴴ)) := by
  let Psec (s : Qubit) : CMatrix M M := if s = 0 then Pplus else Pminus
  let φsec (s : Qubit) : Qubit → Qubit → ℂ := if s = 0 then φp else φm
  -- For each `(b, s) ∈ Qubit × Qubit`, define `A_{b, s} : CMatrix Qubit Qubit` on `A` as
  -- `Tr_M((I_A ⊗ Psec s) * R_{b,b} * (I_A ⊗ Psec s))` (PSD!).
  let A_bs (p : Qubit × Qubit) : CMatrix Qubit Qubit := fun a1 a2 =>
    ∑ m' : M, ∑ x : M, ∑ y : M,
      (Ub p.1 * Psec p.2) m' x * R ((a1, p.1), x) ((a2, p.1), y) * star ((Ub p.1 * Psec p.2) m' y)
  let B_bs (p : Qubit × Qubit) : CMatrix Qubit Qubit := ketBra (φsec p.2 p.1) (φsec p.2 p.1)
  refine ⟨Qubit × Qubit, inferInstance, A_bs, B_bs, fun p => ?_, fun p => ?_, ?_⟩
  · -- `A_bs p` is PSD!
    let K : CMatrix (Qubit × M) (Whole M) := fun ⟨a', m'⟩ ⟨⟨a, b⟩, x⟩ =>
      if a' = a ∧ b = p.1 then (Ub p.1 * Psec p.2) m' x else 0
    have hK_psd : (K * R * Kᴴ).PosSemidef := hR_psd.mul_mul_conjTranspose_same K
    have hEqA : ∀ a1 a2, A_bs p a1 a2 = ∑ m' : M, (K * R * Kᴴ) (a1, m') (a2, m') := by
      intro a1 a2
      simp only [A_bs, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single p.1]
        · conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single p.1]
            · simp only [and_self, ↓reduceIte, Finset.sum_mul]
            · intro b _ hb; refine Finset.sum_eq_zero fun x _ => by simp [hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => by simp [ha.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb; refine Finset.sum_eq_zero fun y _ => by simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => by simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hHerm : (A_bs p).IsHermitian := by
      ext a1 a2; simp only [Matrix.conjTranspose_apply, hEqA, star_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      have := congrFun (congrFun hK_psd.isHermitian.eq (a1, m')) (a2, m')
      simpa [Matrix.conjTranspose_apply] using this
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    have hSum : star v ⬝ᵥ (A_bs p).mulVec v =
        ∑ m' : M, star (fun x : Qubit × M => if x.2 = m' then v x.1 else 0) ⬝ᵥ
          (K * R * Kᴴ).mulVec (fun x : Qubit × M => if x.2 = m' then v x.1 else 0) := by
      have hLHS_s : star v ⬝ᵥ (A_bs p).mulVec v =
          ∑ m' : M, ∑ a1 : Qubit, ∑ a2 : Qubit, star (v a1) * ((K * R * Kᴴ) (a1, m') (a2, m') * v a2) := by
        simp only [hEqA, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun a1 _ =>
          Finset.sum_congr rfl fun a2 _ => by simp only [Pi.star_apply]
      rw [hLHS_s]
      refine Finset.sum_congr rfl fun m' _ => ?_
      symm
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single m']
      · simp only [Pi.star_apply, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single m']
        · simp
        · intro m2 _ hm2; simp [hm2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m1 _ hm1; simp [Pi.star_apply, hm1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hSum]
    exact Finset.sum_nonneg fun m' _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK_psd).2 _
  · simpa [B_bs, ketBra] using Matrix.posSemidef_vecMulVec_self_star (φsec p.2 p.1)
  · -- Exact equality via `∑ m', (Ub b * Pplus) m' x * star ((Ub b * Pminus) m' y) = (Pminus * Ub bᴴ * Ub b * Pplus) y x = 0`!
    have hOrthCross : ∀ b (x y : M),
        ∑ m' : M, (Ub b * Pplus) m' x * star ((Ub b * Pminus) m' y) = 0 := by
      intro b x y
      have hEq : ∑ m' : M, (Ub b * Pplus) m' x * star ((Ub b * Pminus) m' y) =
          ((Ub b * Pminus)ᴴ * (Ub b * Pplus)) y x := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun m' _ => by ring
      rw [hEq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ub b)ᴴ,
        hUb b, Matrix.one_mul, hPm_herm.eq, hOrth', Matrix.zero_apply]
    have hOrthCross' : ∀ b (x y : M),
        ∑ m' : M, (Ub b * Pminus) m' x * star ((Ub b * Pplus) m' y) = 0 := by
      intro b x y
      have hEq : ∑ m' : M, (Ub b * Pminus) m' x * star ((Ub b * Pplus) m' y) =
          ((Ub b * Pplus)ᴴ * (Ub b * Pminus)) y x := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun m' _ => by ring
      rw [hEq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ub b)ᴴ,
        hUb b, Matrix.one_mul, hPp_herm.eq, hOrth, Matrix.zero_apply]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      A_bs, B_bs, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, localLiftB_apply, ite_mul, one_mul, zero_mul]
    -- Collapse `a = a1`, `a' = a2`, and `b = b'` (from `hR_diagB`) on LHS!
    have hLHS : ∑ m' : M, ∑ a : Qubit, ∑ b : Qubit, ∑ y : M,
          (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x : M,
            if a1 = a0 then hB (b1, m') (b0, x) * R ((a0, b0), x) ((a, b), y) else 0) *
          star (if a2 = a then hB (b2, m') (b, y) else 0) =
        ∑ b : Qubit, ∑ x : M, ∑ y : M,
          R ((a1, b), x) ((a2, b), y) *
          (∑ m' : M, hB (b1, m') (b, x) * star (hB (b2, m') (b, y))) := by
      have hStep1 : ∀ m' : M,
          ∑ a : Qubit, ∑ b : Qubit, ∑ y : M,
            (∑ a0 : Qubit, ∑ b0 : Qubit, ∑ x : M,
              if a1 = a0 then hB (b1, m') (b0, x) * R ((a0, b0), x) ((a, b), y) else 0) *
            star (if a2 = a then hB (b2, m') (b, y) else 0) =
          ∑ b : Qubit, ∑ x : M, ∑ y : M,
            R ((a1, b), x) ((a2, b), y) * (hB (b1, m') (b, x) * star (hB (b2, m') (b, y))) := by
        intro m'
        rw [Finset.sum_eq_single a2]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            · intro b0 _ hb0
              refine Finset.sum_eq_zero fun x _ => by simp [hR_diagB a1 b0 x a2 b y hb0]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro a0 _ ha0
            refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun x _ => by simp [ha0.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => by simp [ha.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hStep1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    rw [hLHS]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Fin.sum_univ_two, Psec, φsec, ↓reduceIte, q1_ne_0_ext]
    have hExpandM : ∀ x y : M,
        ∑ m' : M, hB (b1, m') (b, x) * star (hB (b2, m') (b, y)) =
        (∑ m' : M, (Ub b * Pplus) m' x * star ((Ub b * Pplus) m' y)) * (φp b b1 * star (φp b b2)) +
        (∑ m' : M, (Ub b * Pminus) m' x * star ((Ub b * Pminus) m' y)) * (φm b b1 * star (φm b b2)) := by
      intro x y
      have h1 : ∑ m' : M, hB (b1, m') (b, x) * star (hB (b2, m') (b, y)) =
          (∑ m' : M, (Ub b * Pplus) m' x * star ((Ub b * Pplus) m' y)) * (φp b b1 * star (φp b b2)) +
          (∑ m' : M, (Ub b * Pplus) m' x * star ((Ub b * Pminus) m' y)) * (φp b b1 * star (φm b b2)) +
          (∑ m' : M, (Ub b * Pminus) m' x * star ((Ub b * Pplus) m' y)) * (φm b b1 * star (φp b b2)) +
          (∑ m' : M, (Ub b * Pminus) m' x * star ((Ub b * Pminus) m' y)) * (φm b b1 * star (φm b b2)) := by
        simp only [hhB, star_add, star_mul', Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => by ring
      rw [h1, hOrthCross, hOrthCross', zero_mul, zero_mul, add_zero, add_zero]
    simp_rw [hExpandM, mul_add, Finset.sum_add_distrib]
    have hRearr : ∀ (P : CMatrix M M) (C : ℂ),
        (∑ x : M, ∑ y : M, R ((a1, b), x) ((a2, b), y) *
          ((∑ m' : M, (Ub b * P) m' x * star ((Ub b * P) m' y)) * C)) =
        (∑ m' : M, ∑ x : M, ∑ y : M,
          (Ub b * P) m' x * R ((a1, b), x) ((a2, b), y) * star ((Ub b * P) m' y)) * C := by
      intro P C
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    congr 1
    · exact hRearr Pplus (φp b b1 * star (φp b b2))
    · exact hRearr Pminus (φm b b1 * star (φm b b2))

/-- **Residual A — General Structure I/II Depth-2 PPT Corollary (Signed `C_4` & `K_3`):** -/
theorem signedC4_structureII_depth2_ppt {M : Type} [Fintype M] [DecidableEq M]
    (Pplus Pminus : CMatrix M M)
    (hPp_herm : Pplus.IsHermitian) (hPm_herm : Pminus.IsHermitian)
    (hOrth : Pplus * Pminus = 0) (hOrth' : Pminus * Pplus = 0)
    (φp φm : Qubit → Qubit → ℂ)
    (Ub : Qubit → CMatrix M M) (hUb : ∀ b, (Ub b)ᴴ * Ub b = 1)
    (hB : CMatrix (Qubit × M) (Qubit × M))
    (hhB : ∀ b' m' b m,
      hB (b', m') (b, m) = φp b b' * (Ub b * Pplus) m' m + φm b b' * (Ub b * Pminus) m' m)
    (R : CMatrix (Whole M) (Whole M)) (hR_psd : R.PosSemidef)
    (hR_diagB : ∀ a1 b1 m1 a2 b2 m2, b1 ≠ b2 → R ((a1, b1), m1) ((a2, b2), m2) = 0) :
    (Classification.partialTranspose (partialTraceRight (localLiftB hB * R * (localLiftB hB)ᴴ))).PosSemidef :=
  isPSDProductSum_ppt (signedC4_structureII_depth2_sep Pplus Pminus hPp_herm hPm_herm hOrth hOrth'
    φp φm Ub hUb hB hhB R hR_psd hR_diagB)

end ExceptionalK3AndSignedC4Closure

/-!
## Section 4: Residual C — Clocked `λ = 1/√2` Depth-3 Intra-Slot Prefix Exact Algebraic PPT Closure
-/
section ClockedHalfDepth3Closure

private lemma inv_sqrt2_sq_ext : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
  have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [h1]
    _ = (1 / 2 : ℂ) := by push_cast; rfl

private lemma cos_pi_div_four_c : ((Real.cos (Real.pi / 4) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have h : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  exact_mod_cast h

private lemma sin_pi_div_four_c : ((Real.sin (Real.pi / 4) : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have h : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  exact_mod_cast h

private lemma exp_I_mul_star_ext (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma star_exp_I_eq_ext (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-(Complex.I * (r : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- Local phase gate `P_α := diag(1, e^{-i α})` on `Qubit`. -/
def phaseGateNeg (α : ℝ) : CMatrix Qubit Qubit :=
  !![(1 : ℂ), 0; 0, Complex.exp (-(Complex.I * (α : ℂ)))]

private lemma phaseGateNeg_mul_hadamard2_apply (α : ℝ) (i j : Qubit) :
    (phaseGateNeg α * hadamard2) i j =
      (if i = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (α : ℂ)))) *
      (if i = 1 ∧ j = 1 then -((1 / Real.sqrt 2 : ℝ) : ℂ) else ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
  induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
    simp [phaseGateNeg, hadamard2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma phaseGateNeg_mul_hadamard2_mul_zGate2_apply (α : ℝ) (i j : Qubit) :
    (phaseGateNeg α * hadamard2 * zGate2) i j =
      (phaseGateNeg α * hadamard2) i j * (if j = 0 then (1 : ℂ) else -1) := by
  induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
    simp [zGate2, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Residual C — Exact `λ = 1/√2` (`θ = π/4`) Depth-3 Channel Identity:**
For ANY `α, β, ψ ∈ ℝ`, ANY `WA : CMatrix Qubit Qubit` (monomial `u3 = I ⊗ E00 + WA ⊗ E11`),
and ANY `Z_B`-diagonal joint matrix `R` on `Whole Qubit` (`R_0` on `b = 0`, `R_1` on `b = 1`,
`Rtot := R_0 + R_1` on `Qubit × Qubit`), setting `u2 := (pairColGate (π/4) α β ψ)ᴴ` (`M_0 → M_1`),
`U2 := localLiftB u2`, `U3 := localLiftA (monoPrefix WA)`, and `Uloc := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)`:
`Tr_M((U3 * U2) * R * (U3 * U2)ᴴ) = (1/2) • (Uloc * (Rtot + (WA ⊗ₖ zGate2) * Rtot * (WA ⊗ₖ zGate2)ᴴ) * Ulocᴴ)`! -/
theorem clocked_half_depth3_channel_eq (α β ψ : ℝ) (WA : CMatrix Qubit Qubit)
    (R0 R1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) :
    let u2 : CMatrix (Qubit × Qubit) (Qubit × Qubit) := (pairColGate (Real.pi / 4) α β ψ)ᴴ
    let U2 : CMatrix (Whole Qubit) (Whole Qubit) := localLiftB u2
    let U3 : CMatrix (Whole Qubit) (Whole Qubit) := localLiftA (monoPrefix WA)
    let R : CMatrix (Whole Qubit) (Whole Qubit) := fun ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩ =>
      if b1 = 0 ∧ b2 = 0 then R0 (a1, m1) (a2, m2)
      else if b1 = 1 ∧ b2 = 1 then R1 (a1, m1) (a2, m2) else 0
    let Rtot : CMatrix (Qubit × Qubit) (Qubit × Qubit) := R0 + R1
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    let WZ : CMatrix (Qubit × Qubit) (Qubit × Qubit) := WA ⊗ₖ zGate2
    partialTraceRight ((U3 * U2) * R * (U3 * U2)ᴴ) =
      ((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ) := by
  dsimp only
  let u2 := (pairColGate (Real.pi / 4) α β ψ)ᴴ
  let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
  let P_al := phaseGateNeg α
  have hExpAB : Complex.exp (Complex.I * ((α + β : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add]
  have hU2_0 : ∀ b_out b_in m0 : Qubit,
      u2 (b_out, 0) (b_in, m0) =
      (if b_in = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (β : ℂ)))) *
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (P_al * hadamard2) b_out m0 := by
    intro b_out b_in m0
    simp only [u2, P_al, Matrix.conjTranspose_apply, pairColGate_apply, phaseGateNeg_mul_hadamard2_apply]
    induction b_out using qubit_cases_ext <;> induction b_in using qubit_cases_ext <;>
      induction m0 using qubit_cases_ext <;>
      (simp only [hEntry2, phEntry2, pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        q0_ne_1_ext, q1_ne_0_ext, and_self, and_false, false_and, ↓reduceIte,
        cos_pi_div_four_c, sin_pi_div_four_c, hExpAB, star_mul', star_neg, star_one,
        star_ofReal_ext, star_exp_I_eq_ext, add_zero];
       try ring)
  have hU2_1 : ∀ b_out b_in m0 : Qubit,
      u2 (b_out, 1) (b_in, m0) =
      (if b_in = 0 then (1 : ℂ) else -Complex.exp (-(Complex.I * (β : ℂ)))) *
      Complex.exp (-(Complex.I * (ψ : ℂ))) *
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (P_al * hadamard2 * zGate2) b_out m0 := by
    intro b_out b_in m0
    have h11 : (1 : Qubit) + 1 = 0 := by decide
    simp only [u2, P_al, Matrix.conjTranspose_apply, pairColGate_apply,
      phaseGateNeg_mul_hadamard2_mul_zGate2_apply, phaseGateNeg_mul_hadamard2_apply]
    induction b_out using qubit_cases_ext <;> induction b_in using qubit_cases_ext <;>
      induction m0 using qubit_cases_ext <;>
      (simp only [h11, hEntry2, phEntry2, pairColSiteVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        q0_ne_1_ext, q1_ne_0_ext, and_self, and_false, false_and, ↓reduceIte,
        cos_pi_div_four_c, sin_pi_div_four_c, hExpAB, star_mul', star_neg, star_one,
        star_ofReal_ext, star_exp_I_eq_ext, zero_add];
       try ring)
  -- Entry formula for `(U3 * U2) ((a', b'), m1) ((a, b), m0)`:
  have hW_entry : ∀ a' b' m1 a b m0 : Qubit,
      (localLiftA (monoPrefix WA) * localLiftB u2) ((a', b'), m1) ((a, b), m0) =
      (if m1 = 0 then (1 : CMatrix Qubit Qubit) a' a else WA a' a) * u2 (b', m1) (b, m0) := by
    intro a' b' m1 a b m0
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, localLiftA_apply, localLiftB_apply, monoPrefix]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single m1]
        · simp
        · intro m _ hm; simp [hm.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b0 _ hb0; refine Finset.sum_eq_zero fun m _ => by simp [hb0.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a0 _ ha0; refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun m _ => by simp [ha0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPhaseB : ∀ b : Qubit,
      (if b = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (β : ℂ)))) *
      star (if b = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (β : ℂ)))) = 1 := by
    intro b; induction b using qubit_cases_ext
    · simp
    · simp only [q1_ne_0_ext, ↓reduceIte, ← star_exp_I_eq_ext, star_star, mul_comm, exp_I_mul_star_ext]
  have hPhaseB' : ∀ b : Qubit,
      (if b = 0 then (1 : ℂ) else -Complex.exp (-(Complex.I * (β : ℂ)))) *
      star (if b = 0 then (1 : ℂ) else -Complex.exp (-(Complex.I * (β : ℂ)))) = 1 := by
    intro b; induction b using qubit_cases_ext
    · simp
    · simp only [q1_ne_0_ext, ↓reduceIte, star_neg, mul_neg, neg_mul, neg_neg,
        ← star_exp_I_eq_ext, star_star, mul_comm, exp_I_mul_star_ext]
  have hPhasePsi : Complex.exp (-(Complex.I * (ψ : ℂ))) * star (Complex.exp (-(Complex.I * (ψ : ℂ)))) = 1 := by
    rw [← star_exp_I_eq_ext, star_star, mul_comm, exp_I_mul_star_ext]
  have h2 := inv_sqrt2_sq_ext
  -- Now evaluate LHS = `m1 = 0` term + `m1 = 1` term!
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  -- Helper for evaluating `m1`-th slice on `R_b` (`b = 0` or `b = 1`):
  let Rmat : CMatrix (Whole Qubit) (Whole Qubit) := fun ⟨⟨x1, y1⟩, z1⟩ ⟨⟨x2, y2⟩, z2⟩ =>
    if y1 = 0 ∧ y2 = 0 then R0 (x1, z1) (x2, z2)
    else if y1 = 1 ∧ y2 = 1 then R1 (x1, z1) (x2, z2) else 0
  have hSlice : ∀ (m1 : Qubit) (K_A : CMatrix Qubit Qubit) (K_B : CMatrix Qubit Qubit),
      (∀ a' a b' b m0,
        (localLiftA (monoPrefix WA) * localLiftB u2) ((a', b'), m1) ((a, b), m0) =
        (if b = 0 then (1 : ℂ) else (if m1 = 0 then 1 else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
        (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a' a * K_B b' m0) →
      ((localLiftA (monoPrefix WA) * localLiftB u2) * Rmat *
        (localLiftA (monoPrefix WA) * localLiftB u2)ᴴ) ((a1, b1), m1) ((a2, b2), m1) =
      ((1 / 2 : ℝ) : ℂ) * ((K_A ⊗ₖ K_B) * (R0 + R1) * (K_A ⊗ₖ K_B)ᴴ) (a1, b1) (a2, b2) := by
    intro m1 K_A K_B hK
    have hMag : ∀ b : Qubit,
        ((if b = 0 then (1 : ℂ) else (if m1 = 0 then 1 else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
         (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
         ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        star ((if b = 0 then (1 : ℂ) else (if m1 = 0 then 1 else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
         (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
         ((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      intro b
      induction b using qubit_cases_ext <;> induction m1 using qubit_cases_ext <;>
        simp only [q1_ne_0_ext, ↓reduceIte, one_mul, mul_one, neg_mul, star_mul', star_neg,
          star_ofReal_ext]
      · calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 := by ring
          _ = (1 / 2 : ℂ) := h2
          _ = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      · calc _ = (Complex.exp (-(Complex.I * (ψ : ℂ))) * star (Complex.exp (-(Complex.I * (ψ : ℂ))))) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 := by ring
          _ = ((1 / 2 : ℝ) : ℂ) := by rw [hPhasePsi, h2, one_mul]; push_cast; rfl
      · have hB := hPhaseB 1
        simp only [q1_ne_0_ext, ↓reduceIte] at hB
        calc _ = (Complex.exp (-(Complex.I * (β : ℂ))) * star (Complex.exp (-(Complex.I * (β : ℂ))))) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 := by ring
          _ = ((1 / 2 : ℝ) : ℂ) := by rw [hB, h2, one_mul]; push_cast; rfl
      · have hB := hPhaseB 1
        simp only [q1_ne_0_ext, ↓reduceIte] at hB
        calc _ = (Complex.exp (-(Complex.I * (β : ℂ))) * star (Complex.exp (-(Complex.I * (β : ℂ))))) *
              (Complex.exp (-(Complex.I * (ψ : ℂ))) * star (Complex.exp (-(Complex.I * (ψ : ℂ))))) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 := by ring
          _ = ((1 / 2 : ℝ) : ℂ) := by rw [hB, hPhasePsi, h2, one_mul, one_mul]; push_cast; rfl
    simp only [Rmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hK,
      Matrix.kroneckerMap_apply, Matrix.add_apply, star_mul']
    -- Collapse `y1, y2` into `b = 0` (`R0`) + `b = 1` (`R1`)!
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z2 _ => ?_
    rw [Fin.sum_univ_two]
    have hY0 : ∑ x1 : Qubit, ∑ y1 : Qubit, ∑ z1 : Qubit,
          ((if y1 = 0 then (1 : ℂ) else (if m1 = 0 then 1 else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
            (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) *
          (if y1 = 0 ∧ (0 : Qubit) = 0 then R0 (x1, z1) (x2, z2)
           else if y1 = 1 ∧ (0 : Qubit) = 1 then R1 (x1, z1) (x2, z2) else 0) =
        ∑ x1 : Qubit, ∑ z1 : Qubit,
          ((1 : ℂ) * (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) * R0 (x1, z1) (x2, z2) := by
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_eq_single (0 : Qubit)]
      · simp only [↓reduceIte, and_self]
      · intro y1 _ hy1; refine Finset.sum_eq_zero fun z1 _ => by simp [hy1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hY1 : ∑ x1 : Qubit, ∑ y1 : Qubit, ∑ z1 : Qubit,
          ((if y1 = 0 then (1 : ℂ) else (if m1 = 0 then 1 else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
            (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) *
          (if y1 = 0 ∧ (1 : Qubit) = 0 then R0 (x1, z1) (x2, z2)
           else if y1 = 1 ∧ (1 : Qubit) = 1 then R1 (x1, z1) (x2, z2) else 0) =
        ∑ x1 : Qubit, ∑ z1 : Qubit,
          ((if m1 = 0 then (1 : ℂ) else -1) * Complex.exp (-(Complex.I * (β : ℂ))) *
            (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) * R1 (x1, z1) (x2, z2) := by
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Finset.sum_eq_single (1 : Qubit)]
      · simp only [q1_ne_0_ext, ↓reduceIte, and_self]
      · intro y1 _ hy1; refine Finset.sum_eq_zero fun z1 _ => by simp [hy1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hY0, hY1]
    simp only [↓reduceIte, q1_ne_0_ext]
    have h0 := hMag 0
    have h1 := hMag 1
    simp only [↓reduceIte, q1_ne_0_ext] at h0 h1
    have hT0 : (∑ x1 : Qubit, ∑ z1 : Qubit,
          ((1 : ℂ) * (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) * R0 (x1, z1) (x2, z2)) *
          (star (1 : ℂ) * star (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            star ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (K_A a2 x2) * star (K_B b2 z2)) =
        ((1 / 2 : ℝ) : ℂ) *
          ((∑ x1 : Qubit, ∑ z1 : Qubit, K_A a1 x1 * K_B b1 z1 * R0 (x1, z1) (x2, z2)) *
            (star (K_A a2 x2) * star (K_B b2 z2))) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun z1 _ => ?_
      calc _ = ((1 : ℂ) * (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              star ((1 : ℂ) * (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ))) *
            (K_A a1 x1 * K_B b1 z1 * R0 (x1, z1) (x2, z2) * (star (K_A a2 x2) * star (K_B b2 z2))) := by
              simp only [star_mul']; ring
        _ = _ := by rw [h0]
    have hT1 : (∑ x1 : Qubit, ∑ z1 : Qubit,
          ((if m1 = 0 then (1 : ℂ) else -1) * Complex.exp (-(Complex.I * (β : ℂ))) *
            (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * K_A a1 x1 * K_B b1 z1) * R1 (x1, z1) (x2, z2)) *
          (star ((if m1 = 0 then (1 : ℂ) else -1) * Complex.exp (-(Complex.I * (β : ℂ)))) *
            star (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
            star ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (K_A a2 x2) * star (K_B b2 z2)) =
        ((1 / 2 : ℝ) : ℂ) *
          ((∑ x1 : Qubit, ∑ z1 : Qubit, K_A a1 x1 * K_B b1 z1 * R1 (x1, z1) (x2, z2)) *
            (star (K_A a2 x2) * star (K_B b2 z2))) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun z1 _ => ?_
      calc _ = ((if m1 = 0 then (1 : ℂ) else -1) * Complex.exp (-(Complex.I * (β : ℂ))) *
                (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              star ((if m1 = 0 then (1 : ℂ) else -1) * Complex.exp (-(Complex.I * (β : ℂ))) *
                (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * (ψ : ℂ)))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ))) *
            (K_A a1 x1 * K_B b1 z1 * R1 (x1, z1) (x2, z2) * (star (K_A a2 x2) * star (K_B b2 z2))) := by
              simp only [star_mul']; ring
        _ = _ := by rw [h1]
    rw [hT0, hT1]
    simp only [← mul_add, ← add_mul, ← Finset.sum_add_distrib]
  -- Apply `hSlice` at `m1 = 0` (`K_A = 1`, `K_B = P_al * hadamard2`) and `m1 = 1` (`K_A = WA`, `K_B = P_al * hadamard2 * zGate2`)!
  have hS0 := hSlice 0 1 (P_al * hadamard2) (fun a' a b' b m0 => by
    rw [hW_entry, if_pos rfl, hU2_0]; simp only [↓reduceIte, one_mul]; ring)
  have hS1 := hSlice 1 WA (P_al * hadamard2 * zGate2) (fun a' a b' b m0 => by
    rw [hW_entry, if_neg q1_ne_0_ext, hU2_1]
    induction b using qubit_cases_ext <;> simp only [q1_ne_0_ext, ↓reduceIte] <;> ring)
  simp only [partialTraceRight, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  rw [hS0, hS1, ← mul_add]
  congr 1
  -- Rewrite `(WA ⊗ₖ (P_al * hadamard2 * zGate2)) = Uloc * (WA ⊗ₖ zGate2)`!
  have hFac : (WA ⊗ₖ (P_al * hadamard2 * zGate2)) = Uloc * (WA ⊗ₖ zGate2) := by
    simp only [Uloc, P_al, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hFac, Matrix.conjTranspose_mul]
  have hMatEq : Uloc * (R0 + R1) * Ulocᴴ +
      Uloc * (WA ⊗ₖ zGate2) * (R0 + R1) * ((WA ⊗ₖ zGate2)ᴴ * Ulocᴴ) =
      Uloc * ((R0 + R1) + (WA ⊗ₖ zGate2) * (R0 + R1) * (WA ⊗ₖ zGate2)ᴴ) * Ulocᴴ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  exact congrFun (congrFun hMatEq (a1, b1)) (a2, b2)

/-- **Residual C — Exact `Y_{M_0}`-Pullback Commutation at `λ = 1/√2`:**
From `clocked_half_depth3_channel_eq` applied to `QY := u1 * (ω_A ⊗ₖ yGate2) * u1ᴴ`:
1. Matter annihilation of `U2 * U1` (`WA = 1`) forces `(1 ⊗ₖ zGate2) * QY * (1 ⊗ₖ zGate2) = -QY`!
2. Matter annihilation of `U3 * U2 * U1` (`WA` unitary) then forces `[WA ⊗ₖ 1, QY] = 0`! -/
theorem clocked_half_depth3_QY_comm (WA : CMatrix Qubit Qubit)
    (hWA_unit : WA * WAᴴ = 1)
    (QY : CMatrix (Qubit × Qubit) (Qubit × Qubit))
    (hU21 : QY + ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * QY * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2)ᴴ = 0)
    (hU321 : QY + (WA ⊗ₖ zGate2) * QY * (WA ⊗ₖ zGate2)ᴴ = 0) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * QY * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) = -QY ∧
    (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY = QY * (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  have hZH : zGate2ᴴ = zGate2 := by
    ext i j; induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;> simp [zGate2]
  have hIZH : ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2)ᴴ = (1 : CMatrix Qubit Qubit) ⊗ₖ zGate2 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hZH]
  rw [hIZH] at hU21
  have hAnti : ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * QY * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) = -QY :=
    eq_neg_of_add_eq_zero_right hU21
  refine ⟨hAnti, ?_⟩
  have hSplit : (WA ⊗ₖ zGate2) = (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hSplitH : (WA ⊗ₖ zGate2)ᴴ = ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [hSplit, Matrix.conjTranspose_mul, hIZH, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hConjNeg : (WA ⊗ₖ zGate2) * QY * (WA ⊗ₖ zGate2)ᴴ =
      -((WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))) := by
    calc (WA ⊗ₖ zGate2) * QY * (WA ⊗ₖ zGate2)ᴴ
        = (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) *
            (((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * QY * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2)) *
            (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
              rw [hSplitH, hSplit]; simp only [Matrix.mul_assoc]
      _ = (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * (-QY) * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) := by rw [hAnti]
      _ = -((WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul]
  rw [hConjNeg] at hU321
  have hEq : (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) = QY := by
    have h1 := congrArg (fun M => M + (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))) hU321
    simpa [Matrix.mul_assoc] using h1.symm
  calc (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY
      = (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * ((WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit)) * (WA ⊗ₖ (1 : CMatrix Qubit Qubit))) := by
        have hU : WAᴴ * WA = 1 := mul_eq_one_comm.mp hWA_unit
        have h11 : ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) = (1 : CMatrix Path Path) := by
          ext ⟨a1, b1⟩ ⟨a2, b2⟩
          by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ha, hb]
        rw [← Matrix.mul_kronecker_mul, hU, Matrix.mul_one, h11, Matrix.mul_one]
    _ = ((WA ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY * (WAᴴ ⊗ₖ (1 : CMatrix Qubit Qubit))) *
          (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) := by simp only [Matrix.mul_assoc]
    _ = QY * (WA ⊗ₖ (1 : CMatrix Qubit Qubit)) := by rw [hEq]

/-- Helper: local unitary conjugation `(U_A ⊗ U_B) * R * (U_A ⊗ U_B)ᴴ` preserves `IsPSDProductSum`. -/
private lemma isPSDProductSum_local_unitary (UA UB : CMatrix Qubit Qubit)
    (R : CMatrix Path Path) (hR : IsPSDProductSum R) :
    IsPSDProductSum ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ) := by
  obtain ⟨ι, _, A, B, hA, hB, hEq⟩ := hR
  refine ⟨ι, inferInstance, fun i => UA * A i * UAᴴ, fun i => UB * B i * UBᴴ,
    fun i => (hA i).mul_mul_conjTranspose_same UA,
    fun i => (hB i).mul_mul_conjTranspose_same UB, ?_⟩
  rw [hEq, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Helper: local unitary conjugation `(U_A ⊗ U_B) * R * (U_A ⊗ U_B)ᴴ` preserves PPT (`partialTranspose.PosSemidef`). -/
theorem ppt_of_local_unitary (UA UB : CMatrix Qubit Qubit)
    (R : CMatrix Path Path) (hPT : (Classification.partialTranspose R).PosSemidef) :
    (Classification.partialTranspose ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ)).PosSemidef := by
  -- Note `partialTranspose ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ) = (UA ⊗ₖ UB.map star) * (partialTranspose R) * (UA ⊗ₖ UB.map star)ᴴ`!
  let UBconj : CMatrix Qubit Qubit := fun i j => star (UB i j)
  have hEq : Classification.partialTranspose ((UA ⊗ₖ UB) * R * (UA ⊗ₖ UB)ᴴ) =
      (UA ⊗ₖ UBconj) * (Classification.partialTranspose R) * (UA ⊗ₖ UBconj)ᴴ := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Classification.partialTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, UBconj, Fin.sum_univ_two, star_mul', star_star]
    ring
  rw [hEq]
  exact hPT.mul_mul_conjTranspose_same (UA ⊗ₖ UBconj)

/-- **Residual C — Case 1 (Scalar `WA = c • 1`, `|c| = 1`):**
When `WA = c • 1` (`c * star c = 1`), `(1/2) (Rtot + (WA ⊗ₖ Z) * Rtot * (WA ⊗ₖ Z)ᴴ)` equals
`pinch_{Z_M}(Rtot)` (`Rtot_{00} ⊗ |0⟩⟨0| + Rtot_{11} ⊗ |1⟩⟨1|`), which is an explicit 2-term
`IsPSDProductSum` (hence unconditionally PPT!) for EVERY PSD `Rtot` (arbitrary `u1` and `ρM`)! -/
theorem clocked_half_depth3_scalar_WA_sep (α : ℝ) (c : ℂ) (hc : c * star c = 1)
    (Rtot : CMatrix Path Path) (hR_psd : Rtot.PosSemidef) :
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    let WZ : CMatrix Path Path := (c • (1 : CMatrix Qubit Qubit)) ⊗ₖ zGate2
    IsPSDProductSum (((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ)) := by
  dsimp only
  let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
  let WZ : CMatrix Path Path := (c • (1 : CMatrix Qubit Qubit)) ⊗ₖ zGate2
  have hHalf : ((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ) =
      Uloc * (((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)) * Ulocᴴ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hHalf]
  apply isPSDProductSum_local_unitary
  -- Show `(1/2) • (Rtot + WZ * Rtot * WZᴴ) = ∑ m : Qubit, R_mm ⊗ₖ matUnit2 m m`!
  let Rm (m : Qubit) : CMatrix Qubit Qubit := fun a1 a2 => Rtot (a1, m) (a2, m)
  refine ⟨Qubit, inferInstance, Rm, fun m => matUnit2 m m, fun m => ?_, fun m => matUnit2_posSemidef_ext m, ?_⟩
  · have hHerm : (Rm m).IsHermitian := by
      ext a1 a2; have := congrFun (congrFun hR_psd.isHermitian.eq (a1, m)) (a2, m)
      simpa [Rm, Matrix.conjTranspose_apply] using this
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    have hE : star v ⬝ᵥ (Rm m).mulVec v =
        star (fun x : Path => if x.2 = m then v x.1 else 0) ⬝ᵥ
          Rtot.mulVec (fun x : Path => if x.2 = m then v x.1 else 0) := by
      symm
      simp only [Rm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.sum_eq_single m]
      · simp only [Pi.star_apply, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single m]
        · simp
        · intro m2 _ hm2; simp [hm2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m1 _ hm1; simp [Pi.star_apply, hm1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hE]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR_psd).2 _
  · ext ⟨a1, m1⟩ ⟨a2, m2⟩
    have hWZ : (WZ * Rtot * WZᴴ) (a1, m1) (a2, m2) =
        (if m1 = 0 then (1 : ℂ) else -1) * (if m2 = 0 then (1 : ℂ) else -1) * Rtot (a1, m1) (a2, m2) := by
      have hZ_apply : ∀ x y : Qubit, zGate2 x y = if x = y then (if x = 0 then (1 : ℂ) else -1) else 0 := by
        intro x y; induction x using qubit_cases_ext <;> induction y using qubit_cases_ext <;> simp [zGate2]
      simp only [WZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
        hZ_apply]
      induction a1 using qubit_cases_ext <;> induction m1 using qubit_cases_ext <;>
        induction a2 using qubit_cases_ext <;> induction m2 using qubit_cases_ext <;>
        (simp only [q0_ne_1_ext, q1_ne_0_ext, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, star_zero, star_neg, star_one, star_mul'];
         first | linear_combination Rtot _ _ * hc | linear_combination -(Rtot _ _ * hc))
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Rm, matUnit2, Matrix.single_apply, smul_eq_mul, hWZ]
    induction m1 using qubit_cases_ext <;> induction m2 using qubit_cases_ext <;>
      simp only [Fin.sum_univ_two, q0_ne_1_ext, q1_ne_0_ext, and_self, and_false, false_and,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
      (push_cast; ring)

/-- **Residual C — Case 1 PPT Corollary (Scalar `WA`):** -/
theorem clocked_half_depth3_scalar_WA_ppt (α : ℝ) (c : ℂ) (hc : c * star c = 1)
    (Rtot : CMatrix Path Path) (hR_psd : Rtot.PosSemidef) :
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    let WZ : CMatrix Path Path := (c • (1 : CMatrix Qubit Qubit)) ⊗ₖ zGate2
    (Classification.partialTranspose (((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ))).PosSemidef :=
  isPSDProductSum_ppt (clocked_half_depth3_scalar_WA_sep α c hc Rtot hR_psd)

/-- **Residual C — Case 2 Structure Lemma (`p ≠ 1/2`, Non-Scalar `WA` Forces Classical-on-`A` `u1`):**
In the eigenbasis of non-scalar unitary `WA = diag(c0, c1)` (`c0 ≠ c1`), let `QY := u1 * (diag(p, 1-p) ⊗ₖ yGate2) * u1ᴴ`
(`0 < p < 1`, `p ≠ 1/2`, `u1` unitary). From `(1 ⊗ₖ zGate2) * QY * (1 ⊗ₖ zGate2) = -QY` and
`(WA ⊗ₖ 1) * QY = QY * (WA ⊗ₖ 1)`, `QY` is block-diagonal in `A` (`QY (0, m1) (1, m2) = 0`),
and since its four eigenvalues `{±p, ±(1-p)}` have distinct absolute values (`p ≠ 1-p`),
`u1` maps each `|a⟩_A ⊗ ℂ^2` into a SINGLE `A`-eigenline `|π(a)⟩_A ⊗ ℂ^2`!
(Concretely: `QY^2 = diag(p^2, (1-p)^2)` is diagonal in `A`, forcing `u1` to be `A`-monomial!) -/
theorem clocked_half_depth3_p_neq_half_u1_classical
    (c0 c1 : ℂ) (hcNe : c0 ≠ c1)
    (p : ℝ) (_hp0 : 0 < p) (_hp1 : p < 1) (hpHalf : p ≠ 1 / 2)
    (u1 : CMatrix Path Path) (hu1 : u1ᴴ * u1 = 1 ∧ u1 * u1ᴴ = 1)
    (hAnti : ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) *
      (u1 * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ yGate2) * u1ᴴ) *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) =
      -(u1 * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ yGate2) * u1ᴴ))
    (hComm : (Matrix.diagonal ![c0, c1] ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (u1 * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ yGate2) * u1ᴴ) =
      (u1 * (Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] ⊗ₖ yGate2) * u1ᴴ) *
      (Matrix.diagonal ![c0, c1] ⊗ₖ (1 : CMatrix Qubit Qubit))) :
    ∃ π : Qubit → Qubit, ∀ a' m' a m : Qubit, a' ≠ π a → u1 (a', m') (a, m) = 0 := by
  let ωA : CMatrix Qubit Qubit := Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]
  let QY : CMatrix Path Path := u1 * (ωA ⊗ₖ yGate2) * u1ᴴ
  -- Step 1: From `hComm` (`c0 ≠ c1`), `QY` is block-diagonal in `A`: `QY (a1, m1) (a2, m2) = 0` for `a1 ≠ a2`!
  have hQY_block : ∀ a1 a2 m1 m2 : Qubit, a1 ≠ a2 → QY (a1, m1) (a2, m2) = 0 := by
    intro a1 a2 m1 m2 ha
    have h := congrFun (congrFun hComm (a1, m1)) (a2, m2)
    have hL : ((Matrix.diagonal ![c0, c1] ⊗ₖ (1 : CMatrix Qubit Qubit)) * QY) (a1, m1) (a2, m2) =
        (![c0, c1] a1) * QY (a1, m1) (a2, m2) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a1]
      · rw [Finset.sum_eq_single m1]; · simp
        · intro m _ hm; simp [hm.symm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro a _ ha'; refine Finset.sum_eq_zero fun m _ => by simp [ha'.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hR : (QY * (Matrix.diagonal ![c0, c1] ⊗ₖ (1 : CMatrix Qubit Qubit))) (a1, m1) (a2, m2) =
        QY (a1, m1) (a2, m2) * (![c0, c1] a2) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a2]
      · rw [Finset.sum_eq_single m2]; · simp
        · intro m _ hm; simp [hm]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro a _ ha'; refine Finset.sum_eq_zero fun m _ => by simp [ha']
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hL, hR] at h
    have hDiff : (![c0, c1] a1 - ![c0, c1] a2) * QY (a1, m1) (a2, m2) = 0 := by linear_combination h
    have hNe : ![c0, c1] a1 - ![c0, c1] a2 ≠ 0 := by
      induction a1 using qubit_cases_ext <;> induction a2 using qubit_cases_ext
      · exact (ha rfl).elim
      · exact sub_ne_zero.mpr hcNe
      · exact sub_ne_zero.mpr hcNe.symm
      · exact (ha rfl).elim
    exact (mul_eq_zero.mp hDiff).resolve_left hNe
  -- Step 2: From `hAnti`, `QY (a, m) (a, m) = 0` for all `a, m`!
  have hQY_diagM : ∀ a m : Qubit, QY (a, m) (a, m) = 0 := by
    intro a m
    have h := congrFun (congrFun hAnti (a, m)) (a, m)
    have hZ : (((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2) * QY * ((1 : CMatrix Qubit Qubit) ⊗ₖ zGate2)) (a, m) (a, m) =
        QY (a, m) (a, m) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, zGate2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_prod_type, Fin.sum_univ_two]
      induction a using qubit_cases_ext <;> induction m using qubit_cases_ext <;>
        simp
    rw [hZ, Matrix.neg_apply] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * QY (a, m) (a, m) = 0)).resolve_left (by norm_num)
  -- Step 3: `QY` is Hermitian (since `ωA ⊗ yGate2` is Hermitian), so on each `A`-block `a`,
  -- `QY` is `[[0, z_a], [star z_a, 0]]`, hence `QY^2` is **DIAGONAL** with `(a, m)` entry `|z_a|^2`!
  have hQY_herm : QYᴴ = QY := by
    have hY_herm : yGate2ᴴ = yGate2 := by
      ext i j; induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
        simp [yGate2]
    have hω_herm : ωAᴴ = ωA := by
      ext i j; induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
        simp [ωA, star_ofReal_ext]
    simp only [QY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, hω_herm, hY_herm, Matrix.mul_assoc]
  have hQY_sq : QY * QY = Matrix.diagonal (fun x : Path => ((Complex.normSq (QY (x.1, 0) (x.1, 1)) : ℝ) : ℂ)) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.diagonal_apply]
    by_cases ha : a1 = a2
    · subst ha
      rw [Finset.sum_eq_single a1]
      · simp only [Fin.sum_univ_two]
        have hSym : QY (a1, 1) (a1, 0) = star (QY (a1, 0) (a1, 1)) := by
          have := congrFun (congrFun hQY_herm (a1, 1)) (a1, 0)
          simpa [Matrix.conjTranspose_apply] using this.symm
        induction m1 using qubit_cases_ext <;> induction m2 using qubit_cases_ext <;>
          simp only [q0_ne_1_ext, q1_ne_0_ext, hQY_diagM, mul_zero, zero_mul, add_zero, zero_add,
            ↓reduceIte, Prod.mk.injEq, true_and, hSym]
        · rw [Complex.star_def, Complex.mul_conj]
        · rw [mul_comm, Complex.star_def, Complex.mul_conj]
      · intro a _ ha'; refine Finset.sum_eq_zero fun m _ => by rw [hQY_block a1 a m1 m ha'.symm, zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · rw [if_neg (fun h => ha (congrArg Prod.fst h))]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases h1 : a1 = a
      · rw [hQY_block a a2 m m2 (h1 ▸ ha), mul_zero]
      · rw [hQY_block a1 a m1 m h1, zero_mul]
  -- Step 4: Meanwhile `QY * QY = u1 * (diag(p^2, (1-p)^2) ⊗ 1) * u1ᴴ`, so
  -- `u1 * (diag(p^2, (1-p)^2) ⊗ 1) = (diag(|z_a|^2)) * u1`!
  have hY2 : yGate2 * yGate2 = 1 := by
    ext i j; induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
      simp [yGate2, Matrix.mul_apply, Fin.sum_univ_two]
  have hQY_sq_alt : QY * QY = u1 * (Matrix.diagonal ![((p ^ 2 : ℝ) : ℂ), (((1 - p) ^ 2 : ℝ) : ℂ)] ⊗ₖ (1 : CMatrix Qubit Qubit)) * u1ᴴ := by
    have hω2 : ωA * ωA = Matrix.diagonal ![((p ^ 2 : ℝ) : ℂ), (((1 - p) ^ 2 : ℝ) : ℂ)] := by
      ext i j; induction i using qubit_cases_ext <;> induction j using qubit_cases_ext <;>
        simp [ωA, sq]
    calc QY * QY = u1 * (ωA ⊗ₖ yGate2) * (u1ᴴ * u1) * (ωA ⊗ₖ yGate2) * u1ᴴ := by
          simp only [QY, Matrix.mul_assoc]
      _ = u1 * ((ωA * ωA) ⊗ₖ (yGate2 * yGate2)) * u1ᴴ := by
          rw [hu1.1, Matrix.mul_one, Matrix.mul_assoc u1, ← Matrix.mul_kronecker_mul]
      _ = _ := by rw [hω2, hY2]
  have hIntertwine : Matrix.diagonal (fun x : Path => ((Complex.normSq (QY (x.1, 0) (x.1, 1)) : ℝ) : ℂ)) * u1 =
      u1 * (Matrix.diagonal ![((p ^ 2 : ℝ) : ℂ), (((1 - p) ^ 2 : ℝ) : ℂ)] ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    rw [← hQY_sq, hQY_sq_alt, Matrix.mul_assoc, Matrix.mul_assoc, hu1.1, Matrix.mul_one]
  -- Entry `(a', m'), (a, m)` says `(|z_{a'}|^2 - lam_a) * u1 (a', m') (a, m) = 0`!
  let z0 : ℝ := Complex.normSq (QY (0, 0) (0, 1))
  let z1 : ℝ := Complex.normSq (QY (1, 0) (1, 1))
  have hEntry : ∀ a' m' a m : Qubit,
      (((if a' = 0 then z0 else z1 : ℝ) - (if a = 0 then p ^ 2 else (1 - p) ^ 2 : ℝ)) : ℂ) *
        u1 (a', m') (a, m) = 0 := by
    intro a' m' a m
    have h := congrFun (congrFun hIntertwine (a', m')) (a, m)
    have hL : (Matrix.diagonal (fun x : Path => ((Complex.normSq (QY (x.1, 0) (x.1, 1)) : ℝ) : ℂ)) * u1)
        (a', m') (a, m) = ((if a' = 0 then z0 else z1 : ℝ) : ℂ) * u1 (a', m') (a, m) := by
      rw [Matrix.diagonal_mul]; induction a' using qubit_cases_ext <;> simp [z0, z1]
    have hR : (u1 * (Matrix.diagonal ![((p ^ 2 : ℝ) : ℂ), (((1 - p) ^ 2 : ℝ) : ℂ)] ⊗ₖ (1 : CMatrix Qubit Qubit)))
        (a', m') (a, m) = u1 (a', m') (a, m) * ((if a = 0 then p ^ 2 else (1 - p) ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single m]
        · induction a using qubit_cases_ext <;> simp
        · intro m0 _ hm0; simp [hm0]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro a0 _ ha0; refine Finset.sum_eq_zero fun m0 _ => by simp [ha0]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [hL, hR] at h; linear_combination h
  -- Compute trace of `QY^2` and note `p^2 ≠ (1-p)^2` (since `0 < p < 1, p ≠ 1/2`):
  have hP2_ne : p ^ 2 ≠ (1 - p) ^ 2 := by
    intro hEq
    have h1 : (2 * p - 1) * 1 = 0 := by nlinarith
    apply hpHalf; linarith
  -- Since `u1` is unitary, for `a = 0` some `(a0', m0')` has `u1 (a0', m0') (0, 0) ≠ 0`,
  -- forcing `(if a0' = 0 then z0 else z1) = p^2`, and for `a = 1` some `(a1', m1')` has `u1 (a1', m1') (1, 0) ≠ 0`,
  -- forcing `(if a1' = 0 then z0 else z1) = (1 - p)^2`!
  have hColNe : ∀ a : Qubit, ∃ a' m' : Qubit, u1 (a', m') (a, 0) ≠ 0 := by
    intro a; by_contra hAll; push_neg at hAll
    have h1 := congrFun (congrFun hu1.1 (a, 0)) (a, 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply_eq] at h1
    have h0 : ∑ a' : Qubit, ∑ m' : Qubit, star (u1 (a', m') (a, 0)) * u1 (a', m') (a, 0) = 0 :=
      Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun m' _ => by rw [hAll a' m', mul_zero]
    rw [h0] at h1; exact zero_ne_one h1
  obtain ⟨a0', m0', hu0'⟩ := hColNe 0
  obtain ⟨a1', m1', hu1'⟩ := hColNe 1
  have hz_a0 : (if a0' = 0 then z0 else z1) = p ^ 2 := by
    have h := hEntry a0' m0' 0 0
    simp only [↓reduceIte] at h
    have hC : ((if a0' = 0 then z0 else z1 : ℝ) : ℂ) = ((p ^ 2 : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu0')
    exact_mod_cast hC
  have hz_a1 : (if a1' = 0 then z0 else z1) = (1 - p) ^ 2 := by
    have h := hEntry a1' m1' 1 0
    simp only [q1_ne_0_ext, ↓reduceIte] at h
    have hC : ((if a1' = 0 then z0 else z1 : ℝ) : ℂ) = (((1 - p) ^ 2 : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hu1')
    exact_mod_cast hC
  have ha01 : a0' ≠ a1' := by
    intro hEq; rw [hEq] at hz_a0; exact hP2_ne (hz_a0.symm.trans hz_a1)
  refine ⟨fun a => if a = 0 then a0' else a1', fun a' m' a m hNe => ?_⟩
  have h := hEntry a' m' a m
  have hDiffNe : (((if a' = 0 then z0 else z1 : ℝ) - (if a = 0 then p ^ 2 else (1 - p) ^ 2 : ℝ)) : ℂ) ≠ 0 := by
    have hVal : (if a' = 0 then z0 else z1) ≠ (if a = 0 then p ^ 2 else (1 - p) ^ 2) := by
      have hz01 : (a0' = 0 ∧ a1' = 1 ∧ z0 = p ^ 2 ∧ z1 = (1 - p) ^ 2) ∨
          (a0' = 1 ∧ a1' = 0 ∧ z1 = p ^ 2 ∧ z0 = (1 - p) ^ 2) := by
        induction a0' using qubit_cases_ext <;> induction a1' using qubit_cases_ext
        · exact (ha01 rfl).elim
        · exact Or.inl ⟨rfl, rfl, by simpa using hz_a0, by simpa using hz_a1⟩
        · exact Or.inr ⟨rfl, rfl, by simpa using hz_a0, by simpa using hz_a1⟩
        · exact (ha01 rfl).elim
      rcases hz01 with ⟨rfl, rfl, hz0, hz1⟩ | ⟨rfl, rfl, hz1, hz0⟩
      · induction a using qubit_cases_ext <;> induction a' using qubit_cases_ext
        · exact (hNe rfl).elim
        · simpa [hz1] using hP2_ne.symm
        · simpa [hz0] using hP2_ne
        · exact (hNe rfl).elim
      · induction a using qubit_cases_ext <;> induction a' using qubit_cases_ext
        · simpa [hz0] using hP2_ne.symm
        · exact (hNe rfl).elim
        · exact (hNe rfl).elim
        · simpa [hz1] using hP2_ne
    intro h0
    have hR : (if a' = 0 then z0 else z1) - (if a = 0 then p ^ 2 else (1 - p) ^ 2) = 0 := by
      exact_mod_cast h0
    exact hVal (sub_eq_zero.mp hR)
  exact (mul_eq_zero.mp h).resolve_left hDiffNe

/-- **Residual C — Case 2 Separability & PPT (`p ≠ 1/2`, Classical-on-`A` `u1` in `WA`-Eigenbasis):**
Whenever `Rtot` is classical-on-`A` in some local `A`-basis `UW` (`Rtot = (UW ⊗ 1) * (|0⟩⟨0| ⊗ σ0 + |1⟩⟨1| ⊗ σ1) * (UWᴴ ⊗ 1)`
with `σ0, σ1 ⪰ 0`), the depth-3 output `(1/2) • (Uloc * (Rtot + (WA ⊗ₖ Z) * Rtot * (WA ⊗ₖ Z)ᴴ) * Ulocᴴ)`
is an explicit `IsPSDProductSum` (hence unconditionally PPT!) for EVERY `WA` and EVERY `ρM`! -/
theorem clocked_half_depth3_classicalA_sep (α : ℝ) (WA UW : CMatrix Qubit Qubit)
    (σ0 σ1 : CMatrix Qubit Qubit) (hσ0 : σ0.PosSemidef) (hσ1 : σ1.PosSemidef) :
    let Rtot : CMatrix Path Path := (UW ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (matUnit2 0 0 ⊗ₖ σ0 + matUnit2 1 1 ⊗ₖ σ1) * (UW ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
    IsPSDProductSum (((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ)) := by
  dsimp only
  let R01 : CMatrix Path Path := matUnit2 0 0 ⊗ₖ σ0 + matUnit2 1 1 ⊗ₖ σ1
  let Rtot : CMatrix Path Path := (UW ⊗ₖ (1 : CMatrix Qubit Qubit)) * R01 * (UW ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
  let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
  let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
  have hSep01 : IsPSDProductSum R01 := by
    refine ⟨Qubit, inferInstance, fun a => matUnit2 a a, fun a => if a = 0 then σ0 else σ1,
      fun a => matUnit2_posSemidef_ext a, fun a => by induction a using qubit_cases_ext <;> simp [hσ0, hσ1], ?_⟩
    simp [R01, Fin.sum_univ_two]
  have hSepRtot : IsPSDProductSum Rtot := isPSDProductSum_local_unitary UW 1 R01 hSep01
  have hSepWZ : IsPSDProductSum (WZ * Rtot * WZᴴ) := isPSDProductSum_local_unitary WA zGate2 Rtot hSepRtot
  have hSepSum : IsPSDProductSum (Rtot + WZ * Rtot * WZᴴ) := by
    obtain ⟨ι1, _, A1, B1, hA1, hB1, hEq1⟩ := hSepRtot
    obtain ⟨ι2, _, A2, B2, hA2, hB2, hEq2⟩ := hSepWZ
    refine ⟨ι1 ⊕ ι2, inferInstance, Sum.elim A1 A2, Sum.elim B1 B2,
      fun x => Sum.casesOn x hA1 hA2, fun x => Sum.casesOn x hB1 hB2, ?_⟩
    rw [hEq2, hEq1, Fintype.sum_sum_type]; rfl
  have hSepHalf : IsPSDProductSum (((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)) := by
    obtain ⟨ι, _, A, B, hA, hB, hEq⟩ := hSepSum
    refine ⟨ι, inferInstance, fun i => ((1 / 2 : ℝ) : ℂ) • A i, B,
      fun i => (hA i).smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)), hB, ?_⟩
    rw [hEq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hEq : ((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ) =
      Uloc * (((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)) * Ulocᴴ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hEq]
  exact isPSDProductSum_local_unitary 1 (phaseGateNeg α * hadamard2) _ hSepHalf

/-- **Residual C — Case 2 PPT Corollary (`p ≠ 1/2`):** -/
theorem clocked_half_depth3_classicalA_ppt (α : ℝ) (WA UW : CMatrix Qubit Qubit)
    (σ0 σ1 : CMatrix Qubit Qubit) (hσ0 : σ0.PosSemidef) (hσ1 : σ1.PosSemidef) :
    let Rtot : CMatrix Path Path := (UW ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      (matUnit2 0 0 ⊗ₖ σ0 + matUnit2 1 1 ⊗ₖ σ1) * (UW ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
    (Classification.partialTranspose (((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ))).PosSemidef :=
  isPSDProductSum_ppt (clocked_half_depth3_classicalA_sep α WA UW σ0 σ1 hσ0 hσ1)

/-- **Residual C — Case 3 Exact Unitary Partial-Transpose Equivalence (`p = 1/2`, Non-Scalar `WA`, Real-Symmetric `ρM ∈ L|_{M_0}`):**
For ANY PSD matrix `Rin : CMatrix Path Path` whose `Z_M`-off-diagonal `A`-block `Rin_{01}` is
Hermitian (`∀ a1 a2, star (Rin (a2, 0) (a1, 1)) = Rin (a1, 0) (a2, 1)`, automatic whenever
`Rin = (U_+ ⊗ |+i⟩⟨+i| + U_- ⊗ |-i⟩⟨-i|)((1/2) I_A ⊗ ρM)(U_+ ⊗ |+i⟩⟨+i| + U_- ⊗ |-i⟩⟨-i|)ᴴ`
for ANY real-symmetric `ρM ∈ L|_{M_0}` with zero `Y_M` component!), any diagonal phase gate
`Dab = |0⟩⟨0|_A ⊗ diag(1, e^{ia}) + |1⟩⟨1|_A ⊗ diag(1, e^{ib})`, and any diagonal unitary
`WA = diag(1, e^{iφ})`, the twirled state `S := (1/2) • (Rtot + (WA ⊗ₖ Z) * Rtot * (WA ⊗ₖ Z)ᴴ)`
(`Rtot := Dab * Rin * Dabᴴ`) satisfies the EXACT unitary partial-transpose equivalence:
`partialTranspose S = (I_A ⊗ diag(1, e^{-i(a+b)})) * S * (I_A ⊗ diag(1, e^{i(a+b)}))`! -/
theorem clocked_half_depth3_p_half_unitary_pt (a b φ : ℝ)
    (Rin : CMatrix Path Path) (hRin_herm : Rin.IsHermitian)
    (hR01_herm : ∀ a1 a2 : Qubit, star (Rin (a2, 0) (a1, 1)) = Rin (a1, 0) (a2, 1)) :
    let Dab : CMatrix Path Path := fun ⟨a1, m1⟩ ⟨a2, m2⟩ =>
      if a1 = a2 ∧ m1 = m2 then
        if m1 = 0 then 1 else if a1 = 0 then Complex.exp (Complex.I * (a : ℂ)) else Complex.exp (Complex.I * (b : ℂ))
      else 0
    let WA : CMatrix Qubit Qubit := !![(1 : ℂ), 0; 0, Complex.exp (Complex.I * (φ : ℂ))]
    let Rtot : CMatrix Path Path := Dab * Rin * Dabᴴ
    let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
    let S : CMatrix Path Path := ((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)
    let Uph : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ !![(1 : ℂ), 0; 0, Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))]
    Classification.partialTranspose S = Uph * S * Uphᴴ := by
  dsimp only
  let Dab : CMatrix Path Path := fun ⟨a1, m1⟩ ⟨a2, m2⟩ =>
    if a1 = a2 ∧ m1 = m2 then
      if m1 = 0 then 1 else if a1 = 0 then Complex.exp (Complex.I * (a : ℂ)) else Complex.exp (Complex.I * (b : ℂ))
    else 0
  let WA : CMatrix Qubit Qubit := !![(1 : ℂ), 0; 0, Complex.exp (Complex.I * (φ : ℂ))]
  let Rtot : CMatrix Path Path := Dab * Rin * Dabᴴ
  let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
  let S : CMatrix Path Path := ((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)
  let Uph : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ !![(1 : ℂ), 0; 0, Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))]
  -- Clean entry formulas for `Rtot`, `WZ * Rtot * WZᴴ`, and `Uph * S * Uphᴴ`!
  let dEnt (x : Path) : ℂ :=
    if x.2 = 0 then 1 else if x.1 = 0 then Complex.exp (Complex.I * (a : ℂ)) else Complex.exp (Complex.I * (b : ℂ))
  have hRtot_apply : ∀ a1 m1 a2 m2 : Qubit,
      Rtot (a1, m1) (a2, m2) = dEnt (a1, m1) * Rin (a1, m1) (a2, m2) * star (dEnt (a2, m2)) := by
    intro a1 m1 a2 m2
    simp only [Rtot, Dab, dEnt, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]; · simp
          · intro m _ hm; simp [hm.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m _ hm; simp [hm.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hWZ_entry : ∀ a1 m1 a2 m2 : Qubit,
      WZ (a1, m1) (a2, m2) =
      if a1 = a2 ∧ m1 = m2 then
        (if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
        (if m1 = 0 then (1 : ℂ) else -1)
      else 0 := by
    intro a1 m1 a2 m2
    induction a1 using qubit_cases_ext <;> induction m1 using qubit_cases_ext <;>
      induction a2 using qubit_cases_ext <;> induction m2 using qubit_cases_ext <;>
      simp [WZ, WA, zGate2]
  have hWZ_apply : ∀ a1 m1 a2 m2 : Qubit,
      (WZ * Rtot * WZᴴ) (a1, m1) (a2, m2) =
      (if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
      (if m1 = 0 then (1 : ℂ) else -1) *
      Rtot (a1, m1) (a2, m2) *
      star ((if a2 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
        (if m2 = 0 then (1 : ℂ) else -1)) := by
    intro a1 m1 a2 m2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hWZ_entry]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]; · simp
          · intro m _ hm; simp [hm.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m _ hm; simp [hm.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUph_entry : ∀ a1 m1 a2 m2 : Qubit,
      Uph (a1, m1) (a2, m2) =
      if a1 = a2 ∧ m1 = m2 then
        if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))
      else 0 := by
    intro a1 m1 a2 m2
    induction a1 using qubit_cases_ext <;> induction m1 using qubit_cases_ext <;>
      induction a2 using qubit_cases_ext <;> induction m2 using qubit_cases_ext <;>
      simp [Uph]
  have hUph_apply : ∀ a1 m1 a2 m2 : Qubit,
      (Uph * S * Uphᴴ) (a1, m1) (a2, m2) =
      (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))) *
      S (a1, m1) (a2, m2) *
      star (if m2 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))) := by
    intro a1 m1 a2 m2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hUph_entry]
    rw [Finset.sum_eq_single a2]
    · rw [Finset.sum_eq_single m2]
      · rw [Finset.sum_eq_single a1]
        · rw [Finset.sum_eq_single m1]; · simp
          · intro m _ hm; simp [hm.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro m _ hm; simp [hm.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hExpPhi_inv : star (Complex.exp (Complex.I * (φ : ℂ))) = (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (exp_I_mul_star_ext φ)
  have hExpA_inv : star (Complex.exp (Complex.I * (a : ℂ))) = (Complex.exp (Complex.I * (a : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (exp_I_mul_star_ext a)
  have hExpB_inv : star (Complex.exp (Complex.I * (b : ℂ))) = (Complex.exp (Complex.I * (b : ℂ)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (exp_I_mul_star_ext b)
  have hExpAB_neg : Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * (a : ℂ)))⁻¹ * (Complex.exp (Complex.I * (b : ℂ)))⁻¹ := by
    rw [← hExpA_inv, ← hExpB_inv, star_exp_I_eq_ext, star_exp_I_eq_ext, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hExpAB_pos : star (Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))) =
      Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) := by
    rw [hExpAB_neg, ← hExpA_inv, ← hExpB_inv, star_mul', star_star, star_star, mul_comm]
  have hRin10 : ∀ a1 a2 : Qubit, Rin (a1, 1) (a2, 0) = Rin (a1, 0) (a2, 1) := by
    intro a1 a2
    have hH := congrFun (congrFun hRin_herm.eq (a1, 1)) (a2, 0)
    simp only [Matrix.conjTranspose_apply] at hH
    rw [← hH, hR01_herm a1 a2]
  have hInvA : Complex.exp (Complex.I * (a : ℂ)) * (Complex.exp (Complex.I * (a : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hInvB : Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * (b : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hInvPhi : Complex.exp (Complex.I * (φ : ℂ)) * (Complex.exp (Complex.I * (φ : ℂ)))⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  ext ⟨a1, m1⟩ ⟨a2, m2⟩
  have hPT : Classification.partialTranspose S (a1, m1) (a2, m2) = S (a1, m2) (a2, m1) := rfl
  rw [hPT, hUph_apply]
  by_cases hm : m1 = m2
  · subst hm
    have hUphUnit : (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))) *
        star (if m1 = 0 then (1 : ℂ) else Complex.exp (-(Complex.I * ((a + b : ℝ) : ℂ)))) = 1 := by
      induction m1 using qubit_cases_ext
      · simp
      · rw [if_neg q1_ne_0_ext, hExpAB_pos, hExpAB_neg]
        linear_combination
          (Complex.exp (Complex.I * (a : ℂ)))⁻¹ * Complex.exp (Complex.I * (a : ℂ)) * hInvB + hInvA
    linear_combination -S (a1, m1) (a2, m1) * hUphUnit
  · simp only [S, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hWZ_apply, hRtot_apply, dEnt]
    by_cases ha : a1 = a2
    · subst ha
      have hWA_unit : (if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
          star (if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
        induction a1 using qubit_cases_ext
        · simp
        · simp only [q1_ne_0_ext, ↓reduceIte, hExpPhi_inv, hInvPhi]
      have hZeroBlock : ∀ x1 x2 : Qubit, x1 ≠ x2 →
          dEnt (a1, x1) * Rin (a1, x1) (a1, x2) * star (dEnt (a1, x2)) +
          (if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
            (if x1 = 0 then (1 : ℂ) else -1) *
            (dEnt (a1, x1) * Rin (a1, x1) (a1, x2) * star (dEnt (a1, x2))) *
            star ((if a1 = 0 then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))) *
              (if x2 = 0 then (1 : ℂ) else -1)) = 0 := by
        intro x1 x2 hx
        have hxNeg : (if x1 = 0 then (1 : ℂ) else -1) * (if x2 = 0 then (1 : ℂ) else -1) = -1 := by
          induction x1 using qubit_cases_ext <;> induction x2 using qubit_cases_ext
          · exact (hx rfl).elim
          · simp
          · simp
          · exact (hx rfl).elim
        have hStarWM : star (if x2 = 0 then (1 : ℂ) else -1) = (if x2 = 0 then (1 : ℂ) else -1) := by
          induction x2 using qubit_cases_ext <;> simp
        rw [star_mul', hStarWM]
        linear_combination
          (dEnt (a1, x1) * Rin (a1, x1) (a1, x2) * star (dEnt (a1, x2))) *
            ((if x1 = 0 then (1 : ℂ) else -1) * (if x2 = 0 then (1 : ℂ) else -1) * hWA_unit + hxNeg)
      have hL := hZeroBlock m2 m1 (Ne.symm hm)
      have hR := hZeroBlock m1 m2 hm
      dsimp only [dEnt] at hL hR
      rw [hL, hR]; ring
    · induction a1 using qubit_cases_ext <;> induction m1 using qubit_cases_ext <;>
        induction a2 using qubit_cases_ext <;> induction m2 using qubit_cases_ext
      all_goals try exact (ha rfl).elim
      all_goals try exact (hm rfl).elim
      · simp only [q1_ne_0_ext, ↓reduceIte, mul_one, one_mul, star_one, star_neg,
          star_mul', hExpAB_pos, hExpB_inv, hExpPhi_inv, hRin10]
        linear_combination
          -((1 / 2 : ℝ) : ℂ) * (1 - (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
            Complex.exp (Complex.I * (a : ℂ)) * Rin (0, 0) (1, 1) * hInvB
      · simp only [q1_ne_0_ext, ↓reduceIte, mul_one, one_mul, star_one, star_neg,
          star_mul', hExpAB_neg, hExpB_inv, hExpPhi_inv, hRin10]
        linear_combination
          -((1 / 2 : ℝ) : ℂ) * (1 - (Complex.exp (Complex.I * (φ : ℂ)))⁻¹) *
            (Complex.exp (Complex.I * (b : ℂ)))⁻¹ * Rin (0, 0) (1, 1) * hInvA
      · simp only [q1_ne_0_ext, ↓reduceIte, mul_one, one_mul, star_one, star_neg,
          hExpAB_pos, hExpA_inv, hRin10]
        linear_combination
          -((1 / 2 : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ))) *
            Complex.exp (Complex.I * (b : ℂ)) * Rin (1, 0) (0, 1) * hInvA
      · simp only [q1_ne_0_ext, ↓reduceIte, mul_one, one_mul, star_one, star_neg,
          hExpAB_neg, hExpA_inv, hRin10]
        linear_combination
          -((1 / 2 : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * (φ : ℂ))) *
            (Complex.exp (Complex.I * (a : ℂ)))⁻¹ * Rin (1, 0) (0, 1) * hInvB

/-- **Residual C — Case 3 Unconditional PPT Theorem (`p = 1/2`, Non-Scalar `WA`, Real-Symmetric `ρM ∈ L|_{M_0}`):**
Combines `clocked_half_depth3_p_half_unitary_pt` with `ppt_of_local_unitary` to prove that for
EVERY `α, a, b, φ ∈ ℝ` and EVERY PSD `Rin` with Hermitian `Z_M`-off-diagonal block `Rin_{01}`,
the depth-3 output `(1/2) • (Uloc * (Rtot + (WA ⊗ₖ Z) * Rtot * (WA ⊗ₖ Z)ᴴ) * Ulocᴴ)` is
unconditionally **PPT** (`partialTranspose.PosSemidef`)! -/
theorem clocked_half_depth3_p_half_ppt (α a b φ : ℝ)
    (Rin : CMatrix Path Path) (hRin_psd : Rin.PosSemidef)
    (hR01_herm : ∀ a1 a2 : Qubit, star (Rin (a2, 0) (a1, 1)) = Rin (a1, 0) (a2, 1)) :
    let Dab : CMatrix Path Path := fun ⟨a1, m1⟩ ⟨a2, m2⟩ =>
      if a1 = a2 ∧ m1 = m2 then
        if m1 = 0 then 1 else if a1 = 0 then Complex.exp (Complex.I * (a : ℂ)) else Complex.exp (Complex.I * (b : ℂ))
      else 0
    let WA : CMatrix Qubit Qubit := !![(1 : ℂ), 0; 0, Complex.exp (Complex.I * (φ : ℂ))]
    let Rtot : CMatrix Path Path := Dab * Rin * Dabᴴ
    let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
    let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
    (Classification.partialTranspose
      (((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ))).PosSemidef := by
  dsimp only
  let Dab : CMatrix Path Path := fun ⟨a1, m1⟩ ⟨a2, m2⟩ =>
    if a1 = a2 ∧ m1 = m2 then
      if m1 = 0 then 1 else if a1 = 0 then Complex.exp (Complex.I * (a : ℂ)) else Complex.exp (Complex.I * (b : ℂ))
    else 0
  let WA : CMatrix Qubit Qubit := !![(1 : ℂ), 0; 0, Complex.exp (Complex.I * (φ : ℂ))]
  let Rtot : CMatrix Path Path := Dab * Rin * Dabᴴ
  let WZ : CMatrix Path Path := WA ⊗ₖ zGate2
  let S : CMatrix Path Path := ((1 / 2 : ℝ) : ℂ) • (Rtot + WZ * Rtot * WZᴴ)
  let Uloc : CMatrix Path Path := (1 : CMatrix Qubit Qubit) ⊗ₖ (phaseGateNeg α * hadamard2)
  have hRtot_psd : Rtot.PosSemidef := hRin_psd.mul_mul_conjTranspose_same Dab
  have hS_psd : S.PosSemidef :=
    (hRtot_psd.add (hRtot_psd.mul_mul_conjTranspose_same WZ)).smul
      (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hPT_S : (Classification.partialTranspose S).PosSemidef := by
    rw [clocked_half_depth3_p_half_unitary_pt a b φ Rin hRin_psd.isHermitian hR01_herm]
    exact hS_psd.mul_mul_conjTranspose_same _
  have hEq : ((1 / 2 : ℝ) : ℂ) • (Uloc * (Rtot + WZ * Rtot * WZᴴ) * Ulocᴴ) = Uloc * S * Ulocᴴ := by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul]
  rw [hEq]
  exact ppt_of_local_unitary 1 (phaseGateNeg α * hadamard2) S hPT_S

end ClockedHalfDepth3Closure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R12GraphsExt
