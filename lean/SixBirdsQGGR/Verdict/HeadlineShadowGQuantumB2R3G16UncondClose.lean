import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose

/-!
# Universal `W₃` Outside-Edge Diagonality and Unconditional Zero-Callback `AliceOrbit` / `11/1000` Closure for Phase-Uniform Active-Local Bob Words (`V2.V.ROWS.Q.3.G16`)

This thin child module imports frozen Module #174
(`HeadlineShadowGQuantumB2R3G16W3OrbitClose`) without modifying any frozen
upstream Lean file and establishes:

1. **Section 1 — Universal `W₃` Outside-Edge Diagonality & Callback-Free Disconnected-Split Exclusion:**
   - `r3_g16_w_compressedEffect_diagonal_of_outside_edge`: For ANY `W ∈ ctx.G` transporting
     `Wproj S₁ → Wproj S₂` with an edge `(u, v)` of `H` outside `S₁`, `compressedEffect ctx.ω.matrix W m`
     (`m ∈ S₂`) is supported on `S₁`, has `λ = 0` in `InStrictB2L H`, and is **purely diagonal on `S₁`**
     (ZERO `constB` assumption, ZERO `hZeroDiagZ` assumption!).
   - `r3_g16_w3_compressedEffect_diagonal_uncond`: Upgrades Module #174 Theorem 5 by removing
     BOTH `hConstB` AND `hZeroDiagZ` completely (valid for ALL active-local and active-split Bob gates).
   - `r3_g16_w3_no_disconnected_siteAB_trivial_split_uncond`: Upgrades Module #174 Theorem 6 by
     removing `hZeroDiagZ` completely.

2. **Section 2 — Phase-Uniform Monomial Bob `K = aᴴ (1_A ⊗ P_b) a` `W₃ → AliceOrbit` Bridge:**
   For EVERY admitted Bob gate `b` (`localLiftB b ∈ ctx.G`) that is phase-uniform monomial
   (`∃ π U_B φ, U_Bᴴ * U_B = 1 ∧ (∀ i, φ i * star (φ i) = 1) ∧ ∀ p j q i, b (p, j) (q, i) =
   if j = π i then (φ i • U_B) p q else 0`, with arbitrary graph permutation `π : M ≃ M`,
   arbitrary label-dependent unit phases `φ : M → ℂ`, arbitrary Site-B unitary `U_B : QMat`,
   covering BOTH Tilted-B AND Equatorial-B with arbitrarily many equal-weight 2-vertex components):
   - `r3_g16_phase_uniform_bob_signed_edge_const`: Extracts the global edge-phase sign `ξ ∈ {1, -1}`
     with `star (φ u) * φ v * H (π u) (π v) = ξ * H u v` on every edge of `H` via
     `r3_g16_active_local_bob_matching_edge_alignment` and `Tr(U_B ω_B U_Bᴴ) = 1`.
   - `r3_g16_phase_uniform_bob_K_obs_in_L`: Factors `W₃ = ((1_A ⊗ U_B) ⊗ 1_M) * localLiftA K ∈ ctx.G`
     (`K := aᴴ * (1_A ⊗ P_b) * a`) and transfers `InStrictB2L H` slice readouts from `W₃` to `K`.
   - `r3_g16_phase_uniform_bob_K_Z_and_cK_zero`: Proves `Kᴴ * (pauliZ ⊗ 1_M) * K * Qproj (compSet d) =
     s • (pauliZ ⊗ Qproj (compSet d))` (`s ∈ {1, -1}`) and `cK_K v = 0` for `v ∈ {e₁, e₂, e₃}`.
   - `r3_g16_phase_uniform_bob_matching_coord_proj`: Proves `P₀ = P₁` (`aᴴ * Qproj T * a = 1_A ⊗ P₀`)
     and collapses to `aᴴ * Qproj T * a = Qproj U` (`U.card = 4`, `H`-closed) via Module #169.
   - `r3_g16_phase_uniform_bob_K_b1_zero_and_connected`: Proves `b₁ = 0` via the 6-line support-2
     `H_d² = w I_d` degree contradiction, deduces `K` is monomial on `compSet d` from rank-1 diagonal
     `Q_k = compressedEffect ω W₃ᴴ k`, forces constant `d_k` via `K`-commutation with `aᴴ (σ_{1,2} ⊗ 1) a`,
     and proves `U` is connected (`U = compSet e`).
   - `r3_g16_phase_uniform_bob_aliceOrbit_transport`: Returns `AliceOrbit ctx H hH (S.map π)` for
     every `S` in `AliceOrbit ctx H hH`.

3. **Section 3 — Direct Zero-Callback Consumer `False` & Native `11/1000` Exclusion:**
   - `r3_g16_phase_uniform_bob_arbitrary_word_false`: Feeds directly into
     `r3_g16_terminal_false_of_alice_orbit_transport` (`TiltedUncond.lean:143`) and
     `r3_ge3_g16A_terminal_no_four_label_transport` (`CloseAll.lean:779`) to prove `False`
     for EVERY arbitrary literal word whose Bob letters are phase-uniform monomial (ZERO callbacks!).
   - `quantum_strict_b2_r3_g16_phase_uniform_bob_arbitrary_word_not_gie`: Native `11/1000`
     exclusion `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose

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

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private liftA_mem_swap_iff from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private exists_two_neighbors_in_large_component compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private whole_siteA_transport whole_siteB_transport coordinate_support_injective from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private Matching EdgePair matching_map g16_image_shape from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private bob_projector_transport from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedUncond
open private e1Vec e2Vec e3Vec pauliVec_e1 pauliVec_e2 pauliVec_e3 herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private w3_conjugate_Kc_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Universal `W₃` Outside-Edge Diagonality & Callback-Free Disconnected-Split Exclusion -/

section UniversalW3Diagonality

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hDiag hNe hKern in
/-- **Universal Outside-Edge Diagonality of `compressedEffect`:**
For ANY `W ∈ ctx.G` transporting `Wproj S₁ → Wproj S₂` (`W * Wproj S₁ * Wᴴ = Wproj S₂`),
if there exists ANY edge `(u, v)` of `H` (`H u v ≠ 0`) with `u ∉ S₁ ∨ v ∉ S₁`, then for EVERY
`m ∈ S₂`, `compressedEffect ctx.ω.matrix W m` is supported inside `S₁`, has zero `H`-coefficient
(`λ = 0`), and is **purely diagonal on `M`** (with ZERO `constB` and ZERO `hZeroDiagZ` assumptions!). -/
theorem r3_g16_w_compressedEffect_diagonal_of_outside_edge
    (W : WMat) (hW : W ∈ ctx.G)
    (S₁ S₂ : Finset M)
    (hMove : W * Wproj S₁ * Wᴴ = Wproj S₂)
    (u v : M) (hHuv : H u v ≠ 0) (hOut : u ∉ S₁ ∨ v ∉ S₁)
    (m : M) (hm : m ∈ S₂) :
    (∀ i j, (i ∉ S₁ ∨ j ∉ S₁) → compressedEffect ctx.ω.matrix W m i j = 0) ∧
    (compressedEffect ctx.ω.matrix W m * H).trace = 0 ∧
    compressedEffect ctx.ω.matrix W m =
      Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix W m i i) := by
  have hWL : Wᴴ * W = 1 := (ctx.hG_unit _ hW).1
  have hInter : Wproj S₂ * W = W * Wproj S₁ := by
    rw [← hMove, Matrix.mul_assoc (W * _), hWL, Matrix.mul_one]
  have hZeroEntry (p q : Path) (k : M) (hk : k ∉ S₁) : W (p, m) (q, k) = 0 := by
    have h0 := congrFun (congrFun hInter (p, m)) (q, k)
    have hL : (Wproj S₂ * W) (p, m) (q, k) = W (p, m) (q, k) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single m]
      · simp [mediatorSupportProj, hm]
      · intro x _ hxm; simp [mediatorSupportProj, Ne.symm hxm]
      · simp
      · intro r _ hrp; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hrp)]
      · simp
    have hR : (W * Wproj S₁) (p, m) (q, k) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro x _
      by_cases hx : x = k
      · subst hx; simp [mediatorSupportProj, hk]
      · simp [mediatorSupportProj, hx]
    rw [hL, hR] at h0
    exact h0
  have hSupp : ∀ i j, (i ∉ S₁ ∨ j ∉ S₁) → compressedEffect ctx.ω.matrix W m i j = 0 := by
    intro i j hij
    unfold compressedEffect
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    have hMid : (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W) (q, i) (p, j) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro k _
      have hLeft : (Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ))) (q, i) (r, k) =
          if k = m then Wᴴ (q, i) (r, m) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single r, Finset.sum_eq_single m]
        · by_cases hkm : k = m
          · subst hkm; simp [Matrix.kroneckerMap_apply]
          · simp [Matrix.kroneckerMap_apply, hkm, Ne.symm hkm]
        · intro x _ hxm; simp [Matrix.kroneckerMap_apply, Ne.symm hxm]
        · simp
        · intro s _ hsr; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hsr]
        · simp
      rw [hLeft]
      split_ifs with hkm
      · subst hkm
        rcases hij with hi | hj
        · rw [Matrix.conjTranspose_apply, hZeroEntry r q i hi, star_zero, zero_mul]
        · rw [hZeroEntry r p j hj, mul_zero]
      · exact zero_mul _
    rw [hMid, mul_zero]
  have hInL : InStrictB2L H (compressedEffect ctx.ω.matrix W m) := by
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrX
    exact (ctx.hAnn W hW X ((hKern X).mpr ⟨hXd, hTrX⟩)).2 m
  obtain ⟨μ, lam, hEqL⟩ := hInL
  have huv_ne : u ≠ v := fun h => hHuv (h ▸ hDiag u)
  have hLam0 : lam = 0 := by
    have h0 := congrFun (congrFun hEqL u) v
    rw [hSupp u v hOut] at h0
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ huv_ne, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right hHuv
  have hDiagEq : compressedEffect ctx.ω.matrix W m =
      Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix W m i i) := by
    rw [hEqL, hLam0, zero_smul, add_zero]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hTrH : (compressedEffect ctx.ω.matrix W m * H).trace = 0 := by
    rw [hDiagEq]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hDiag]
  exact ⟨hSupp, hTrH, hDiagEq⟩

include hH hDiag hNe hKern in
/-- **Unconditional `W₃` Diagonality on Large Components (ZERO `constB`, ZERO `hZeroDiagZ`!):**
Upgrades Module #174 Theorem 5 (`r3_g16_w3_compressedEffect_diagonal_on_large_of_constB`):
whenever `g` maps `compSet d` onto a matching `S_m` (`Matching H hH w S_m`) and
`W₃ := (localLiftA g)ᴴ * localLiftB b * localLiftA g` (for ANY admitted Bob gate `b` —
active-local with arbitrary label-dependent `V_i`, OR active-split!) satisfies
`W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`, for EVERY `m ∈ U`,
`compressedEffect ctx.ω.matrix W₃ m` is supported on `compSet d`, satisfies
`(compressedEffect ctx.ω.matrix W₃ m * H).trace = 0`, and is purely diagonal on `M`! -/
theorem r3_g16_w3_compressedEffect_diagonal_uncond
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (U : Finset M)
    (hW3Move :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U)
    (m : M) (hm : m ∈ U) :
    let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
    (∀ i j, (i ∉ compSet H hH d ∨ j ∉ compSet H hH d) →
      compressedEffect ctx.ω.matrix W₃ m i j = 0) ∧
    (compressedEffect ctx.ω.matrix W₃ m * H).trace = 0 ∧
    compressedEffect ctx.ω.matrix W₃ m =
      Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix W₃ m i i) := by
  dsimp only at hW3Move ⊢
  obtain ⟨u₁, v₁, _, _, ⟨hH1, hs1, _⟩, _, _, _⟩ := hMatch
  have hu1_not : u₁ ∉ compSet H hH d := by
    intro hmem
    have hcd : compOf H hH u₁ = d := (Finset.mem_filter.mp hmem).2
    have hEq : compSet H hH d = {u₁, v₁} := by rw [← hcd, hs1]
    have hne : u₁ ≠ v₁ := fun h => hH1 (h ▸ hDiag u₁)
    rw [hEq, Finset.card_pair hne] at hd; omega
  have hW3_mem : (localLiftA g)ᴴ * localLiftB b * localLiftA g ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  exact r3_g16_w_compressedEffect_diagonal_of_outside_edge ctx H hDiag hNe hKern
    ((localLiftA g)ᴴ * localLiftB b * localLiftA g) hW3_mem (compSet H hH d) U hW3Move
    u₁ v₁ hH1 (Or.inl hu1_not) m hm

include hH hDiag hNe hKern hSlice hr in
/-- **Callback-Free `W₃` Disconnected Site-AB-Trivial Split Exclusion (ZERO `constB`, ZERO `hZeroDiagZ`!):**
Upgrades Module #174 Theorem 6 (`r3_g16_w3_no_disconnected_siteAB_trivial_split`) by completely
eliminating `hZeroDiagZ` using `r3_g16_w3_compressedEffect_diagonal_uncond`. -/
theorem r3_g16_w3_no_disconnected_siteAB_trivial_split_uncond
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (U_out U U₁ U₂ : Finset M)
    (hMoveG : g * Qproj (compSet H hH d) * gᴴ = Qproj S_m)
    (hMoveB : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj U_out)
    (hW3Move :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U)
    (hDisj : Disjoint U₁ U₂) (hUnion : U₁ ∪ U₂ = U)
    (hNe1 : U₁.Nonempty) (hNe2 : U₂.Nonempty)
    (P_M : CMatrix M M)
    (hPull :
      let W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g
      W₃ᴴ * Wproj U₁ * W₃ = (1 : PMat) ⊗ₖ P_M)
    (hCommZ : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Qproj U₁ =
      Qproj U₁ * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) : False := by
  dsimp only at hW3Move hPull
  set W₃ : WMat := (localLiftA g)ᴴ * localLiftB b * localLiftA g with hW3_def
  have hW3_mem : W₃ ∈ ctx.G := by
    rw [hW3_def]; exact ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ hb) _ hg
  have hW3L : W₃ᴴ * W₃ = 1 := (ctx.hG_unit _ hW3_mem).1
  have hW3R : W₃ * W₃ᴴ = 1 := (ctx.hG_unit _ hW3_mem).2
  have hDiagM : ∀ m ∈ U, compressedEffect ctx.ω.matrix W₃ m =
      Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix W₃ m i i) := fun m hm => by
    rw [hW3_def]
    exact (r3_g16_w3_compressedEffect_diagonal_uncond ctx H hH hDiag hNe hKern
      d hd g b hg hb S_m w hMatch U (by rw [← hW3_def]; exact hW3Move) m hm).2.2
  have hSuppM : ∀ m ∈ U, ∀ i j, (i ∉ compSet H hH d ∨ j ∉ compSet H hH d) →
      compressedEffect ctx.ω.matrix W₃ m i j = 0 := fun m hm => by
    rw [hW3_def]
    exact (r3_g16_w3_compressedEffect_diagonal_uncond ctx H hH hDiag hNe hKern
      d hd g b hg hb S_m w hMatch U (by rw [← hW3_def]; exact hW3Move) m hm).1
  obtain ⟨cK_fwd, ε_fwd, hcK_ne, hε_fwd, hd4, _, hW3_Kc⟩ :=
    w3_conjugate_Kc_eq ctx H hH hDiag hNe hKern hSlice hr d hd g b hg hb hG S_m U_out U
      hMoveG hMoveB (by rw [← hW3_def]; exact hW3Move)
  dsimp only at hW3_Kc
  rw [← hW3_def] at hW3_Kc
  clear hW3_def
  clear_value W₃
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  have hSub1 : U₁ ⊆ U := by rw [← hUnion]; exact Finset.subset_union_left
  -- `P_M = ∑ m ∈ U₁, compressedEffect ω W₃ m` is purely diagonal!
  have hSumCE : ∑ m ∈ U₁, compressedEffect ctx.ω.matrix W₃ m = P_M := by
    have hProjSum : ∑ m ∈ U₁, ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) = Wproj U₁ := by
      ext ⟨p1, i1⟩ ⟨p2, i2⟩
      rw [Matrix.sum_apply]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mediatorSupportProj, Matrix.single_apply]
      by_cases hi : i1 = i2
      · subst hi
        by_cases hm : i1 ∈ U₁
        · rw [Finset.sum_eq_single i1]
          · simp [hm]
          · intro x _ hxi; simp [hxi]
          · intro h; exact absurd hm h
        · rw [Finset.sum_eq_zero]
          · simp [hm]
          · intro x hx; have hxi : x ≠ i1 := fun h => hm (h ▸ hx); simp [hxi]
      · rw [Finset.sum_eq_zero]
        · simp [hi]
        · intro x _
          by_cases h1 : x = i1
          · subst h1; simp [hi]
          · simp [h1]
    have hConjSum : ∑ m ∈ U₁, (W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃) =
        W₃ᴴ * Wproj U₁ * W₃ := by
      rw [← hProjSum, Matrix.mul_sum, Matrix.sum_mul]
    ext i j
    rw [Matrix.sum_apply]
    have hStep : ∑ m ∈ U₁, compressedEffect ctx.ω.matrix W₃ m i j =
        ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q * (W₃ᴴ * Wproj U₁ * W₃) (q, i) (p, j) := by
      simp only [compressedEffect]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [← Finset.mul_sum, ← Matrix.sum_apply, hConjSum]
    rw [hStep, hPull]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hDiagSum : ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q * ((if q = p then (1 : ℂ) else 0) * P_M i j) =
        (∑ p : Path, ctx.ω.matrix p p) * P_M i j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp]
      · simp
    rw [hDiagSum, show (∑ p : Path, ctx.ω.matrix p p) = ctx.ω.matrix.trace from rfl,
      ctx.ω.trace_one, one_mul]
  have hPM_diag : P_M = Matrix.diagonal (fun i => P_M i i) := by
    rw [← hSumCE]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply]
      apply Finset.sum_eq_zero; intro m hm
      rw [hDiagM m (hSub1 hm), Matrix.diagonal_apply_ne _ hij]
  -- `P_M` commutes with `Kc` (from `hCommZ` and `hW3_Kc`), is idempotent, and `P_M.trace = U₁.card`!
  have hPM_idem : P_M * P_M = P_M := by
    have hW : ((1 : PMat) ⊗ₖ P_M) * ((1 : PMat) ⊗ₖ P_M) = (1 : PMat) ⊗ₖ P_M := by
      rw [← hPull]
      have hU1sq : Wproj U₁ * Wproj U₁ = Wproj U₁ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 1; ext i j
        by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ U₁ <;> simp [mediatorSupportProj, hi]
        · simp [mediatorSupportProj, hij]
      calc
        W₃ᴴ * Wproj U₁ * W₃ * (W₃ᴴ * Wproj U₁ * W₃)
            = W₃ᴴ * Wproj U₁ * (W₃ * W₃ᴴ) * Wproj U₁ * W₃ := by simp only [Matrix.mul_assoc]
        _ = W₃ᴴ * (Wproj U₁ * Wproj U₁) * W₃ := by rw [hW3R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W₃ᴴ * Wproj U₁ * W₃ := by rw [hU1sq]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hW
    ext i j
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun hW ((0, 0), i)) ((0, 0), j)
  have hPM_comm_Kc : P_M * Kc = Kc * P_M := by
    have hWU1_U : Wproj U₁ * Wproj U = Wproj U₁ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ∈ U₁
        · simp [mediatorSupportProj, hi, hSub1 hi]
        · simp [mediatorSupportProj, hi]
      · simp [mediatorSupportProj, hij]
    have hU_WU1 : Wproj U * Wproj U₁ = Wproj U₁ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i ∈ U₁
        · simp [mediatorSupportProj, hi, hSub1 hi]
        · simp [mediatorSupportProj, hi]
      · simp [mediatorSupportProj, hij]
    have hWprojLift (S : Finset M) : Wproj S = localLiftA (Qproj S) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
    have hW3_Kc' : W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ =
        (ε_fwd : ℂ) • (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) := by
      have h1 := congrArg (fun Z : WMat => (ε_fwd : ℂ) • Z) hW3_Kc
      dsimp only at h1
      rw [smul_smul] at h1
      have hSq : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
      rw [hSq, one_smul] at h1
      exact h1
    have hCommW : (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) * Wproj U₁ =
        Wproj U₁ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ) := by
      rw [hW3_Kc']
      have hC1 : localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U₁ =
          Wproj U₁ * localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) := by
        rw [hWprojLift, HeadlineShadowGQFTExclusion.localLiftA_mul,
          HeadlineShadowGQFTExclusion.localLiftA_mul, hCommZ]
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc
        localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U * Wproj U₁
            = localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (Wproj U * Wproj U₁) := by
              rw [Matrix.mul_assoc]
        _ = localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U₁ := by rw [hU_WU1]
        _ = localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (Wproj U₁ * Wproj U) := by
              rw [hWU1_U]
        _ = (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U₁) * Wproj U := by
              rw [← Matrix.mul_assoc]
        _ = (Wproj U₁ * localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g)) * Wproj U := by
              rw [hC1]
        _ = Wproj U₁ * (localLiftA (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Wproj U) := by
              rw [Matrix.mul_assoc]
    have hPullKc : ((1 : PMat) ⊗ₖ P_M) * ((1 : PMat) ⊗ₖ Kc) =
        ((1 : PMat) ⊗ₖ Kc) * ((1 : PMat) ⊗ₖ P_M) := by
      have h1 := congrArg (fun Z : WMat => W₃ᴴ * Z * W₃) hCommW
      dsimp only at h1
      have hL : W₃ᴴ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ * Wproj U₁) * W₃ =
          ((1 : PMat) ⊗ₖ Kc) * ((1 : PMat) ⊗ₖ P_M) := by
        rw [← hPull]
        calc
          W₃ᴴ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ * Wproj U₁) * W₃
              = (W₃ᴴ * W₃) * ((1 : PMat) ⊗ₖ Kc) * (W₃ᴴ * Wproj U₁ * W₃) := by simp only [Matrix.mul_assoc]
          _ = ((1 : PMat) ⊗ₖ Kc) * (W₃ᴴ * Wproj U₁ * W₃) := by rw [hW3L, Matrix.one_mul]
      have hR : W₃ᴴ * (Wproj U₁ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ)) * W₃ =
          ((1 : PMat) ⊗ₖ P_M) * ((1 : PMat) ⊗ₖ Kc) := by
        rw [← hPull]
        calc
          W₃ᴴ * (Wproj U₁ * (W₃ * ((1 : PMat) ⊗ₖ Kc) * W₃ᴴ)) * W₃
              = (W₃ᴴ * Wproj U₁ * W₃) * ((1 : PMat) ⊗ₖ Kc) * (W₃ᴴ * W₃) := by simp only [Matrix.mul_assoc]
          _ = (W₃ᴴ * Wproj U₁ * W₃) * ((1 : PMat) ⊗ₖ Kc) := by rw [hW3L, Matrix.mul_one]
      rw [hL, hR] at h1
      exact h1.symm
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hPullKc
    ext i j
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun hPullKc ((0, 0), i)) ((0, 0), j)
  -- `P_M` is supported inside `compSet d`, diagonal, idempotent, commutes with `Kc` ⇒ constant `0` or `1` on `compSet d`!
  have hSuppPM : ∀ i, i ∉ compSet H hH d → P_M i i = 0 := by
    intro i hi
    rw [← hSumCE, Matrix.sum_apply]
    apply Finset.sum_eq_zero; intro m hm
    exact hSuppM m (hSub1 hm) i i (Or.inl hi)
  have hConstD : ∀ i j, compOf H hH i = d → compOf H hH j = d → P_M i i = P_M j j := by
    intro i j hi hj
    have hPath := (compOf_eq_iff H hH i j).mp (hi.trans hj.symm)
    have hEdge (x y : M) (hx : compOf H hH x = d) (hy : compOf H hH y = d) (hxy : H x y ≠ 0) :
        P_M x x = P_M y y := by
      have h0 := congrFun (congrFun hPM_comm_Kc x) y
      rw [hPM_diag, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0
      have hKc_ne : Kc x y ≠ 0 := by
        simp only [Kc, hx, hy, and_self, if_true]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)) hxy
      exact mul_right_cancel₀ hKc_ne (h0.trans (mul_comm _ _))
    have hRec : ∀ {x y : M}, Relation.ReflTransGen (fun a b => a ≠ b ∧ H a b ≠ 0) x y →
        compOf H hH x = d → P_M x x = P_M y y := by
      intro x y hp
      induction hp with
      | refl => intro _; rfl
      | @tail a b hxa hab ih =>
        intro hx
        have ha : compOf H hH a = d := ((compOf_eq_iff H hH x a).mpr hxa).symm.trans hx
        have hb : compOf H hH b = d := ((compOf_eq_iff H hH a b).mpr (Relation.ReflTransGen.single hab)).symm.trans ha
        exact (ih hx).trans (hEdge a b ha hb hab.2)
    exact hRec hPath hi
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH d
  have hr0d : compOf H hH r0 = d := (Finset.mem_filter.mp hr0).2
  have h01 : P_M r0 r0 = 0 ∨ P_M r0 r0 = 1 := by
    have hsq := congrFun (congrFun hPM_idem r0) r0
    rw [hPM_diag] at hsq
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hsq
    have h1 : P_M r0 r0 * (P_M r0 r0 - 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have hTrCalc : P_M.trace = 4 * P_M r0 r0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    have hSplit : ∑ i : M, P_M i i = ∑ i ∈ compSet H hH d, P_M i i := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi; exact hSuppPM i hi
    have hSumEq : ∑ i ∈ compSet H hH d, P_M i i = ∑ _i ∈ compSet H hH d, P_M r0 r0 :=
      Finset.sum_congr rfl (fun i hi => hConstD i r0 (Finset.mem_filter.mp hi).2 hr0d)
    rw [hSplit, hSumEq, Finset.sum_const, nsmul_eq_mul, hd4]; norm_num
  have hTrU1 : P_M.trace = (U₁.card : ℂ) := by
    have hT := congrArg Matrix.trace hPull
    rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2] at hT
    have hL : (W₃ᴴ * Wproj U₁ * W₃).trace = (Wproj U₁).trace := by
      rw [Matrix.trace_mul_comm (W₃ᴴ * Wproj U₁) W₃, ← Matrix.mul_assoc, hW3R, Matrix.one_mul]
    rw [hL, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_prod,
      show Fintype.card Qubit = 2 from Fintype.card_fin 2] at hT
    have hTrMed : (mediatorSupportProj U₁).trace = (U₁.card : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, mediatorSupportProj]
    rw [hTrMed] at hT
    have h4 : ((2 * 2 : ℕ) : ℂ) = 4 := by norm_num
    rw [h4] at hT
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hT.symm
  have hCardU : U.card = 4 := by
    have hT := congrArg Matrix.trace hW3Move
    have hL : (W₃ * Wproj (compSet H hH d) * W₃ᴴ).trace = (Wproj (compSet H hH d)).trace := by
      rw [Matrix.trace_mul_comm (W₃ * Wproj (compSet H hH d)) W₃ᴴ, ← Matrix.mul_assoc,
        hW3L, Matrix.one_mul]
    rw [hL, Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_one,
      Fintype.card_prod, show Fintype.card Qubit = 2 from Fintype.card_fin 2] at hT
    have hTrS (S : Finset M) : (mediatorSupportProj S).trace = (S.card : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, mediatorSupportProj]
    rw [hTrS, hTrS, hd4] at hT
    have h4 : ((2 * 2 : ℕ) : ℂ) = 4 := by norm_num
    rw [h4] at hT
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hT.symm)
  have hPos1 : 0 < U₁.card := Finset.card_pos.mpr hNe1
  have hLt4 : U₁.card < 4 := by
    have hSum : U₁.card + U₂.card = 4 := by rw [← Finset.card_union_of_disjoint hDisj, hUnion, hCardU]
    have hPos2 : 0 < U₂.card := Finset.card_pos.mpr hNe2
    omega
  rcases h01 with h0 | h1
  · rw [h0, mul_zero] at hTrCalc
    have hN0 : U₁.card = 0 := by exact_mod_cast (hTrU1.symm.trans hTrCalc)
    omega
  · rw [h1, mul_one] at hTrCalc
    have hN4 : U₁.card = 4 := by exact_mod_cast (hTrU1.symm.trans hTrCalc)
    omega

end UniversalW3Diagonality

/-! ## Section 2: Phase-Uniform Monomial Bob `K = aᴴ (1_A ⊗ P_b) a` `W₃ → AliceOrbit` Bridge -/

section PhaseUniformBobKBridge

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

/-- A Bob gate `b` is **phase-uniform monomial** if it has the form
`b |q, i⟩ = (φ i • U_B |q⟩) ⊗ |π i⟩` for an arbitrary mediator permutation `π : M ≃ M`,
arbitrary label-dependent unit phases `φ : M → ℂ`, and an arbitrary Site-B unitary `U_B : QMat`. -/
def IsPhaseUniformMonomialBob (b : Gate) : Prop :=
  ∃ (π : M ≃ M) (U_B : QMat) (φ : M → ℂ),
    U_Bᴴ * U_B = 1 ∧
    (∀ i, φ i * star (φ i) = 1) ∧
    ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0

/-- Monomial phase-permutation matrix `P_b j i = if j = π i then φ i else 0`. -/
private def phasePermMat (π : M ≃ M) (φ : M → ℂ) : CMatrix M M :=
  fun j i => if j = π i then φ i else 0

omit [Nonempty B] in
private lemma phasePermMat_unitary (π : M ≃ M) (φ : M → ℂ) (hφ : ∀ i, φ i * star (φ i) = 1) :
    (phasePermMat π φ)ᴴ * phasePermMat π φ = 1 ∧
    phasePermMat π φ * (phasePermMat π φ)ᴴ = 1 := by
  have hL : (phasePermMat π φ)ᴴ * phasePermMat π φ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.conjTranspose_apply, phasePermMat, if_true]
        rw [mul_comm]; exact hφ i
      · have hne : π i ≠ π j := fun h => hij (π.injective h)
        simp [Matrix.conjTranspose_apply, phasePermMat, hne, hij]
    · intro k _ hki
      simp [Matrix.conjTranspose_apply, phasePermMat, hki]
    · simp
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

omit [Nonempty B] in
private lemma phasePermMat_conj_proj (π : M ≃ M) (φ : M → ℂ) (hφ : ∀ i, φ i * star (φ i) = 1)
    (S : Finset M) :
    phasePermMat π φ * mediatorSupportProj S * (phasePermMat π φ)ᴴ =
      mediatorSupportProj (S.map π.toEmbedding) := by
  ext j₁ j₂
  rw [Matrix.mul_apply]
  have hLeft (k : M) : (phasePermMat π φ * mediatorSupportProj S) j₁ k =
      if j₁ = π k ∧ k ∈ S then φ k else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases h1 : j₁ = π k <;> by_cases h2 : k ∈ S <;>
        simp [phasePermMat, mediatorSupportProj, h1, h2]
    · intro x _ hxk; simp [mediatorSupportProj, hxk]
    · simp
  simp_rw [hLeft, Matrix.conjTranspose_apply, phasePermMat]
  rw [Finset.sum_eq_single (π.symm j₁)]
  · by_cases hj : j₁ = j₂
    · subst hj
      by_cases hm : π.symm j₁ ∈ S
      · simp only [Equiv.apply_symm_apply, hm, and_self, if_true, mediatorSupportProj,
          Matrix.diagonal_apply_eq, Finset.mem_map_equiv]
        exact hφ (π.symm j₁)
      · simp only [Equiv.apply_symm_apply, hm, and_false, if_false, zero_mul, mediatorSupportProj,
          Matrix.diagonal_apply_eq, Finset.mem_map_equiv]
    · simp only [Equiv.apply_symm_apply, Ne.symm hj, if_false, star_zero, mul_zero,
        mediatorSupportProj, Matrix.diagonal_apply_ne _ hj]
  · intro k _ hk
    have hne : j₁ ≠ π k := fun h => hk (by simpa using congrArg π.symm h.symm)
    simp [hne]
  · simp

include hH hDiag hNe hKern hSlice hr in
/-- **Step 1 — Global Signed Edge Alignment for Phase-Uniform Monomial Bob:**
For ANY admitted phase-uniform monomial Bob gate `b` (`b |q, i⟩ = (φ i • U_B |q⟩) ⊗ |π i⟩`),
`π` preserves `‖H‖` on all pairs and there exists a global sign `ξ ∈ {1, -1}` such that
`star (φ u) * φ v * H (π u) (π v) = ξ * H u v` on EVERY edge `(u, v)` of `H`
(valid for BOTH Tilted-B AND Equatorial-B!). -/
theorem r3_g16_phase_uniform_bob_signed_edge_const
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (U_B : QMat) (φ : M → ℂ)
    (hUB : U_Bᴴ * U_B = 1) (hφ : ∀ i, φ i * star (φ i) = 1)
    (hb_eq : ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0) :
    (∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) ∧
    (∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0) ∧
    ∃ ξ : ℂ, (ξ = 1 ∨ ξ = -1) ∧
      ∀ u v : M, star (φ u) * φ v * H (π u) (π v) = ξ * H u v := by
  have hV_unit (i : M) : (φ i • U_B)ᴴ * (φ i • U_B) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUB,
      mul_comm, hφ i, one_smul]
  have hCols : ∀ i, Active H i → LocalColumn b i (π i) (φ i • U_B) := fun i _ p j q => hb_eq p j q i
  have hLocal : ∀ i, Active H i → ∃ (k : M) (U : QMat), Uᴴ * U = 1 ∧ LocalColumn b i k U :=
    fun i hi => ⟨π i, φ i • U_B, hV_unit i, hCols i hi⟩
  obtain ⟨π', V', _, hCols', hNorm'⟩ :=
    r3_g16_active_local_bob_permutation ctx H hH hDiag hNe hKern hSlice hr g hg hG b hb hLocal
  have hUB_ne : U_B ≠ 0 := by
    intro hz; rw [hz, Matrix.mul_zero] at hUB
    exact one_ne_zero (congrFun (congrFun hUB.symm 0) 0)
  have hπ_agree : ∀ i, Active H i → π i = π' i := by
    intro i hi
    by_contra hne
    have hZ : φ i • U_B = 0 := by
      ext p q
      have h1 := hb_eq p (π i) q i
      have h2 := hCols' i hi p (π i) q
      rw [if_pos rfl] at h1
      rw [if_neg hne] at h2
      exact h1.symm.trans h2
    have hφ_ne : φ i ≠ 0 := left_ne_zero_of_mul_eq_one (hφ i)
    exact hUB_ne (by simpa [hφ_ne] using congrArg (fun Z : QMat => (φ i)⁻¹ • Z) hZ)
  have hActiveEquiv : ∀ i, Active H (π i) ↔ Active H i := by
    -- `π'` preserves `Active H`, and `π` agrees with `π'` on `Active H`; by finiteness of `Active H`,
    -- `π` maps `Active H` onto `Active H`!
    let Aset : Finset M := Finset.univ.filter (fun i => Active H i)
    have hImgSub : Aset.map π.toEmbedding ⊆ Aset := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hiA : Active H i := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨j, hij⟩ := hiA
      refine ⟨π' j, ?_⟩
      have hNormNe : ‖H (π' i) (π' j)‖ ≠ 0 := by rw [hNorm' i j]; exact norm_ne_zero_iff.mpr hij
      rw [Equiv.coe_toEmbedding, hπ_agree i ⟨j, hij⟩]
      exact norm_ne_zero_iff.mp hNormNe
    have hImgEq : Aset.map π.toEmbedding = Aset :=
      Finset.eq_of_subset_of_card_le hImgSub (by rw [Finset.card_map])
    intro i
    constructor
    · intro hpi
      have hMem : π i ∈ Aset.map π.toEmbedding := by
        rw [hImgEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
      rcases Finset.mem_map.mp hMem with ⟨j, hj, hje⟩
      have hji : j = i := π.injective hje
      exact hji ▸ (Finset.mem_filter.mp hj).2
    · intro hi
      have hMem : π i ∈ Aset := by
        rw [← hImgEq]; exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      exact (Finset.mem_filter.mp hMem).2
  have hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖ := by
    intro i j
    by_cases hij : H i j = 0
    · by_cases hi : Active H i
      · by_cases hj : Active H j
        · rw [hπ_agree i hi, hπ_agree j hj, hNorm' i j]
        · have hne : ¬ Active H (π j) := fun h => hj ((hActiveEquiv j).mp h)
          have h0 : H (π i) (π j) = 0 := by
            by_contra h; exact hne ⟨π i, herm_entry_ne_zero H hH (π i) (π j) h⟩
          rw [hij, h0]
      · have hne : ¬ Active H (π i) := fun h => hi ((hActiveEquiv i).mp h)
        have h0 : H (π i) (π j) = 0 := by
          by_contra h; exact hne ⟨π j, h⟩
        rw [hij, h0]
    · have hi : Active H i := ⟨j, hij⟩
      have hj : Active H j := ⟨i, herm_entry_ne_zero H hH i j hij⟩
      rw [hπ_agree i hi, hπ_agree j hj, hNorm' i j]
  have hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := by
    intro i j
    rw [← norm_ne_zero_iff (a := H (π i) (π j)), hNorm i j, norm_ne_zero_iff]
  -- Pick one edge `(a₀, b₀)` of `H` from `hNe`
  have hExistsEdge : ∃ a₀ b₀ : M, H a₀ b₀ ≠ 0 := by
    by_contra hAll; push_neg at hAll
    exact hNe (by ext i j; exact hAll i j)
  obtain ⟨a₀, b₀, hE₀⟩ := hExistsEdge
  let ξ : ℂ := star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀)
  have hAlign : ∀ u v : M, H u v ≠ 0 → star (φ u) * φ v * (H (π u) (π v) / H u v) = ξ := by
    intro u v huv
    have hMat := r3_g16_active_local_bob_matching_edge_alignment ctx H hH hDiag hNe hKern hSlice
      g b hg hb hG π (fun i => φ i • U_B) hCols hGraph u v a₀ b₀ huv hE₀
    have hTr := congrArg Matrix.trace hMat
    have hTrForm (x y : M) :
        ((φ y • U_B) * reducedA_r3 ctx.swap.ω.matrix * (φ x • U_B)ᴴ).trace =
          star (φ x) * φ y := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (U_B * reducedA_r3 ctx.swap.ω.matrix),
        ← Matrix.mul_assoc, hUB, Matrix.one_mul, reducedA_r3_trace_one ctx.swap.ω, mul_one]
    simp only [Matrix.trace_smul, smul_eq_mul, hTrForm] at hTr
    have hEq : star (φ u) * φ v * (H (π u) (π v) / H u v) =
        star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀) := by linear_combination hTr
    exact hEq
  have hStarξ : star ξ = ξ := by
    have hE₀' : H b₀ a₀ ≠ 0 := herm_entry_ne_zero H hH a₀ b₀ hE₀
    have hRev := hAlign b₀ a₀ hE₀'
    have hHba : H b₀ a₀ = star (H a₀ b₀) := (congrFun (congrFun hH.eq b₀) a₀).symm
    have hHπba : H (π b₀) (π a₀) = star (H (π a₀) (π b₀)) :=
      (congrFun (congrFun hH.eq (π b₀)) (π a₀)).symm
    calc
      star ξ = star (star (φ a₀) * φ b₀ * (H (π a₀) (π b₀) / H a₀ b₀)) := rfl
      _ = star (φ b₀) * φ a₀ * (star (H (π a₀) (π b₀)) / star (H a₀ b₀)) := by
        simp only [star_mul', star_div₀, star_star]; ring
      _ = star (φ b₀) * φ a₀ * (H (π b₀) (π a₀) / H b₀ a₀) := by rw [← hHπba, ← hHba]
      _ = ξ := hRev
  have hξSq : ξ * ξ = 1 := by
    have hNormφ (i : M) : ‖φ i‖ = 1 := by
      have h1 : Complex.normSq (φ i) = 1 := by
        have h := congrArg Complex.re (hφ i)
        simpa [Complex.star_def, Complex.mul_conj] using h
      rw [← Real.sqrt_one, ← h1, Complex.norm_def]
    have hNormξ : ‖ξ‖ = 1 := by
      simp only [ξ, norm_mul, norm_div, norm_star, hNormφ, hNorm a₀ b₀, one_mul]
      exact div_self (norm_ne_zero_iff.mpr hE₀)
    have hNSq : Complex.normSq ξ = 1 := by
      rw [Complex.normSq_eq_norm_sq, hNormξ]; norm_num
    calc
      ξ * ξ = ξ * star ξ := by rw [hStarξ]
      _ = (Complex.normSq ξ : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      _ = 1 := by rw [hNSq]; norm_num
  have hξSign : ξ = 1 ∨ ξ = -1 := by
    have hF : (ξ - 1) * (ξ + 1) = 0 := by linear_combination hξSq
    rcases mul_eq_zero.mp hF with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  refine ⟨hNorm, hGraph, ξ, hξSign, fun u v => ?_⟩
  by_cases huv : H u v = 0
  · have hπ0 : H (π u) (π v) = 0 := by
      by_contra hne; exact ((hGraph u v).mp hne) huv
    rw [huv, hπ0, mul_zero, mul_zero]
  · have h1 := hAlign u v huv
    calc
      star (φ u) * φ v * H (π u) (π v)
          = (star (φ u) * φ v * (H (π u) (π v) / H u v)) * H u v := by field_simp [huv]
      _ = ξ * H u v := by rw [h1]

include hDiag hNe hKern hSlice in
/-- **Step 2 — Exact `W₃` Factorization & Direct `InStrictB2L H` Transfer to `K = aᴴ (1_A ⊗ P_b) a`:**
For `K := aᴴ * (1_A ⊗ P_b) * a` and `W₃ := (localLiftA a)ᴴ * localLiftB b * localLiftA a`,
`W₃ = ((1_A ⊗ U_B) ⊗ 1_M) * localLiftA K ∈ ctx.G`, `K` is unitary, and EVERY Site-A observable
`O_A : QMat` satisfies `B_K O_A ∈ InStrictB2L H` and `A_K O_A + E_K O_A ∈ InStrictB2L H`, AND
`compressedEffect ctx.ω.matrix W₃ m` and `compressedEffect ctx.ω.matrix W₃ᴴ k` reduce identically
to `K` (with `U_B` cancelling completely!). -/
theorem r3_g16_phase_uniform_bob_K_obs_in_L
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (π : M ≃ M) (U_B : QMat) (φ : M → ℂ)
    (hUB : U_Bᴴ * U_B = 1) (hφ : ∀ i, φ i * star (φ i) = 1)
    (hb_eq : ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0) :
    let P_b := phasePermMat π φ
    let K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a
    let W₃ : WMat := (localLiftA a)ᴴ * localLiftB b * localLiftA a
    W₃ ∈ ctx.G ∧
    Kᴴ * K = 1 ∧ K * Kᴴ = 1 ∧
    W₃ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K ∧
    (∀ O_A : QMat, InStrictB2L H (fun i j => (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (1, j))) ∧
    (∀ O_A : QMat, InStrictB2L H (fun i j =>
      (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (0, j) +
      (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (1, i) (1, j))) ∧
    (∀ m : M, W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ =
      localLiftA (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K)) ∧
    (∀ k : M, W₃ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * W₃ᴴ =
      localLiftA (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ)) := by
  dsimp only
  set P_b : CMatrix M M := phasePermMat π φ with hPb_def
  set K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a with hK_def
  set W₃ : WMat := (localLiftA a)ᴴ * localLiftB b * localLiftA a with hW3_def
  have hW3_mem : W₃ ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ ha) _ hb) _ ha
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ⟨hPbL, hPbR⟩ := phasePermMat_unitary π φ hφ
  have hUBR : U_B * U_Bᴴ = 1 := mul_eq_one_comm.mp hUB
  have hKL : Kᴴ * K = 1 := by
    rw [hK_def]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul,
      ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ P_bᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hPbL, Matrix.one_kronecker_one, Matrix.one_mul, haL]
  have hKR : K * Kᴴ = 1 := mul_eq_one_comm.mp hKL
  have hB_fac : localLiftB b =
      (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    rw [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (a1, b2), Finset.sum_eq_single m1]
    · simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, hb_eq, P_b, phasePermMat, Matrix.smul_apply, smul_eq_mul]
      by_cases ha' : a1 = a2 <;> by_cases hm : m1 = π m2 <;> simp [ha', hm, mul_comm]
    · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
    · simp
    · intro ⟨a', b'⟩ _ hne
      apply Finset.sum_eq_zero; intro x _
      by_cases ha' : a1 = a'
      · subst ha'
        have hb' : b' ≠ b2 := fun h => hne (by subst h; rfl)
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb']
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha']
    · simp
  have hCommB (V : QMat) (X : Gate) :
      localLiftA X * (((1 : QMat) ⊗ₖ V) ⊗ₖ (1 : CMatrix M M)) =
      (((1 : QMat) ⊗ₖ V) ⊗ₖ (1 : CMatrix M M)) * localLiftA X := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hL : (localLiftA X * (((1 : QMat) ⊗ₖ V) ⊗ₖ (1 : CMatrix M M))) ((a1, b1), m1) ((a2, b2), m2) =
        X (a1, m1) (a2, m2) * V b1 b2 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a2, b1), Finset.sum_eq_single m2]
      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply]
      · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
      · simp
      · intro ⟨a', b'⟩ _ hne; apply Finset.sum_eq_zero; intro x _
        by_cases hb' : b1 = b'
        · subst hb'
          have ha' : a' ≠ a2 := fun h => hne (by subst h; rfl)
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha']
        · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb']
      · simp
    have hR : ((((1 : QMat) ⊗ₖ V) ⊗ₖ (1 : CMatrix M M)) * localLiftA X) ((a1, b1), m1) ((a2, b2), m2) =
        V b1 b2 * X (a1, m1) (a2, m2) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (a1, b2), Finset.sum_eq_single m1]
      · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply]
      · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
      · simp
      · intro ⟨a', b'⟩ _ hne; apply Finset.sum_eq_zero; intro x _
        by_cases ha' : a1 = a'
        · subst ha'
          have hb' : b' ≠ b2 := fun h => hne (by subst h; rfl)
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb']
        · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne ha']
      · simp
    rw [hL, hR, mul_comm]
  have hW3_fac : W₃ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K := by
    calc
      W₃ = (localLiftA aᴴ * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))) *
            (localLiftA ((1 : QMat) ⊗ₖ P_b) * localLiftA a) := by
            rw [hW3_def, hB_fac, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA aᴴ) *
            localLiftA (((1 : QMat) ⊗ₖ P_b) * a) := by
            rw [hCommB U_B aᴴ, HeadlineShadowGQFTExclusion.localLiftA_mul]
      _ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K := by
            rw [Matrix.mul_assoc, HeadlineShadowGQFTExclusion.localLiftA_mul, ← Matrix.mul_assoc, hK_def]
  have hW3_conj (O_A O_B : QMat) :
      W₃ᴴ * ((O_A ⊗ₖ (U_B * O_B * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W₃ =
      (localLiftA K)ᴴ * ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K := by
    have hMid :
        (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) *
        ((O_A ⊗ₖ (U_B * O_B * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) *
        (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) =
        (O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      congr 2
      calc
        U_Bᴴ * (U_B * O_B * U_Bᴴ) * U_B
            = (U_Bᴴ * U_B) * O_B * (U_Bᴴ * U_B) := by simp only [Matrix.mul_assoc]
        _ = O_B := by rw [hUB, Matrix.one_mul, Matrix.mul_one]
    calc
      W₃ᴴ * ((O_A ⊗ₖ (U_B * O_B * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) * W₃
          = (localLiftA K)ᴴ *
              ((((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) *
               ((O_A ⊗ₖ (U_B * O_B * U_Bᴴ)) ⊗ₖ (1 : CMatrix M M)) *
               (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))) * localLiftA K := by
            rw [hW3_fac]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
      _ = (localLiftA K)ᴴ * ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K := by rw [hMid]
  have hSliceInL (O_A : QMat) (Y : QMat) (hY : Y ∈ sliceSubspaceA_r3 ctx.ω.matrix) :
      InStrictB2L H (fun m2 m1 =>
        ∑ a1 : Qubit, ∑ a2 : Qubit,
          Y a1 a2 * (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (a2, m2) (a1, m1)) := by
    obtain ⟨O_B, hOB⟩ := hY
    have hRaw := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W₃ hW3_mem
      (O_A ⊗ₖ (U_B * O_B * U_Bᴴ))
    convert hRaw using 1
    ext m2 m1
    rw [hW3_conj O_A O_B]
    have hEntry (a2 b2 a1 b1 : Qubit) :
        ((localLiftA K)ᴴ * ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K)
          ((a2, b2), m2) ((a1, b1), m1) =
        O_B b2 b1 * (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (a2, m2) (a1, m1) := by
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type (f := fun p : Path => ∑ x : M,
        (localLiftA Kᴴ * ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M))) ((a2, b2), m2) (p, x) *
          localLiftA K (p, x) ((a1, b1), m1))]
      have hMid (r1 : Qubit) (r2 : Qubit) (x : M) :
          (localLiftA Kᴴ * ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M))) ((a2, b2), m2) ((r1, r2), x) =
          O_B b2 r2 * (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M))) (a2, m2) (r1, x) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Fintype.sum_prod_type (f := fun p : Path => ∑ m3 : M,
          localLiftA Kᴴ ((a2, b2), m2) (p, m3) *
            (((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) (p, m3) ((r1, r2), x)))]
        have h1 : ∀ p3 : Qubit,
            ∑ q3 : Qubit, ∑ m3 : M,
              localLiftA Kᴴ ((a2, b2), m2) ((p3, q3), m3) *
                (((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) ((p3, q3), m3) ((r1, r2), x)) =
            Kᴴ (a2, m2) (p3, x) * (O_A p3 r1 * O_B b2 r2) := by
          intro p3
          rw [Finset.sum_eq_single b2, Finset.sum_eq_single x]
          · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply]
          · intro m3 _ hm3; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm3]
          · simp
          · intro q3 _ hq3; apply Finset.sum_eq_zero; intro m3 _
            simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hq3]
          · simp
        simp_rw [h1]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p3 _
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]; ring
        · intro m3 _ hm3; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm3]
        · simp
      simp_rw [hMid]
      have h2 : ∀ r1 : Qubit,
          ∑ r2 : Qubit, ∑ x : M,
            O_B b2 r2 * (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M))) (a2, m2) (r1, x) *
              localLiftA K ((r1, r2), x) ((a1, b1), m1) =
          O_B b2 b1 * ∑ x : M,
            (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M))) (a2, m2) (r1, x) * K (r1, x) (a1, m1) := by
        intro r1
        rw [Finset.sum_eq_single b1, Finset.mul_sum]
        · apply Finset.sum_congr rfl; intro x _
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, if_true]; ring
        · intro r2 _ hr2; apply Finset.sum_eq_zero; intro x _
          simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hr2]
        · simp
      simp_rw [h2, ← Finset.mul_sum]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, hEntry]
    have hYeq : sliceA_r3 ctx.ω.matrix O_B = Y := hOB
    rw [← hYeq]
    trans (∑ a1 : Qubit, ∑ a2 : Qubit,
        (∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) * O_B b2 b1) *
          (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (a2, m2) (a1, m1))
    · rfl
    · apply Finset.sum_congr rfl; intro a1 _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b1 _
      apply Finset.sum_congr rfl; intro a2 _
      apply Finset.sum_congr rfl; intro b2 _
      ring
  have hY10 : (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ)) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    rw [hSlice]; simp
  have hY1 : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix := by
    rw [hSlice]; simp
  have hBK (O_A : QMat) :
      InStrictB2L H (fun i j => (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (1, j)) := by
    convert hSliceInL O_A (Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ)) hY10 using 1
    ext i j; simp [Fin.sum_univ_two]
  have hSK (O_A : QMat) :
      InStrictB2L H (fun i j =>
        (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (0, j) +
        (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (1, i) (1, j)) := by
    convert hSliceInL O_A (1 : QMat) hY1 using 1
    ext i j; simp [Fin.sum_univ_two]
  have hSingleLift (m : M) :
      ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) =
        localLiftA ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hb' : b1 = b2 <;> by_cases ha' : a1 = a2 <;> simp [hb', ha']
  have hEB_L : (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) *
      (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hUB,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hEB_R : (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
      (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hUBR,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hCE_fwd (m : M) :
      W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃ =
        localLiftA (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) := by
    let S : Gate := (1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)
    calc
      W₃ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W₃
          = (localLiftA K)ᴴ * ((((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) * localLiftA S) *
              ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA K) := by
            rw [hW3_fac, hSingleLift]
            simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
      _ = (localLiftA K)ᴴ * localLiftA S *
            ((((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) *
             (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))) * localLiftA K := by
            rw [← hCommB U_Bᴴ S]; simp only [Matrix.mul_assoc]
      _ = localLiftA (Kᴴ * S * K) := by
            rw [hEB_L, Matrix.mul_one, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
              HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
  have hCE_rev (k : M) :
      W₃ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * W₃ᴴ =
        localLiftA (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ) := by
    let S : Gate := (1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)
    have hLift3 : localLiftA K * localLiftA S * (localLiftA K)ᴴ = localLiftA (K * S * Kᴴ) := by
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
        HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul]
    calc
      W₃ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * W₃ᴴ
          = ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
              (localLiftA K * localLiftA S * (localLiftA K)ᴴ)) *
              (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) := by
            rw [hW3_fac, hSingleLift]
            simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
              Matrix.conjTranspose_one, Matrix.mul_assoc]
      _ = ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA (K * S * Kᴴ)) *
            (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M)) := by rw [hLift3]
      _ = localLiftA (K * S * Kᴴ) *
            ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
             (((1 : QMat) ⊗ₖ U_Bᴴ) ⊗ₖ (1 : CMatrix M M))) := by
            rw [← hCommB U_B (K * S * Kᴴ), Matrix.mul_assoc]
      _ = localLiftA (K * S * Kᴴ) := by rw [hEB_R, Matrix.mul_one]
  exact ⟨hW3_mem, hKL, hKR, hW3_fac, hBK, hSK, hCE_fwd, hCE_rev⟩

include hH hDiag hNe hKern hSlice hr in
/-- **Step 3 — Exact `Kᴴ (Z_A ⊗ 1) K P_d = ξ (Z_A ⊗ P_d)` & Pure Diagonality of `A_K + E_K` for `X, Y`:**
Using `r3_g16_matching_edge_Z_exact` on `aᴴ` and the 4-line anticommutation trace proof
`Z_a * X_a * Z_a = -X_a`, proves:
1. `Kᴴ * (pauliZ ⊗ 1_M) * K * Qproj (compSet d) = ξ • (pauliZ ⊗ mediatorSupportProj (compSet d))`,
2. For `O_A ∈ {pauliX, pauliY}`, `S_K(O_A) := (Kᴴ (O_A ⊗ 1) K)_{00} + (Kᴴ (O_A ⊗ 1) K)_{11}`
   has zero `H`-coefficient (`lam = 0`) and is **purely diagonal on `M`**! -/
theorem r3_g16_phase_uniform_bob_K_Z_and_cK_zero
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveA : a * Qproj (compSet H hH d) * aᴴ = Qproj S_m)
    (π : M ≃ M) (U_B : QMat) (φ : M → ℂ)
    (hUB : U_Bᴴ * U_B = 1) (hφ : ∀ i, φ i * star (φ i) = 1)
    (hb_eq : ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0) :
    let P_b := phasePermMat π φ
    let K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a
    ∃ ξ : ℂ, (ξ = 1 ∨ ξ = -1) ∧
      Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) =
        ξ • (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) ∧
      (∀ O_A : QMat, pauliZ * O_A * pauliZ = -O_A →
        ∀ i j : M, i ≠ j →
          (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (0, j) +
          (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (1, i) (1, j) = 0) := by
  dsimp only
  set P_b : CMatrix M M := phasePermMat π φ with hPb_def
  set K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a with hK_def
  obtain ⟨hNorm, hGraph, ξ, hξSign, hEdgeSign⟩ :=
    r3_g16_phase_uniform_bob_signed_edge_const ctx H hH hDiag hNe hKern hSlice hr
      a b ha hb hA π U_B φ hUB hφ hb_eq
  obtain ⟨_, _, _, _, _, hSK, _, _⟩ :=
    r3_g16_phase_uniform_bob_K_obs_in_L ctx H hDiag hNe hKern hSlice a b ha hb π U_B φ hUB hφ hb_eq
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ⟨hPbL, hPbR⟩ := phasePermMat_unitary π φ hφ
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  let Fa'Pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha'
  let Fa' := Fa'Pkg.1
  let c : ℂ := ((Fa'.cK e3Vec / 2 : ℝ) : ℂ)
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH d
  have hLwEq : largeWeight H hH d r0 = w := by
    have hG4 := r3_g16_aliceOrbit_imp_good4 ctx H hH hDiag hNe hKern hSlice hr d hd r0 hr0 a ha hA
      ⟨d, hd, a, ha, hMoveA⟩
    rcases hG4 with ⟨e, he, hEq⟩ | hM'
    · exfalso
      obtain ⟨i₁, j₁, _, _, ⟨h1, hs1, _⟩, _, _, hSmEq⟩ := hMatch
      have hi1 : i₁ ∈ compSet H hH e := by rw [← hEq, hSmEq]; simp
      have he_eq : compOf H hH i₁ = e := (Finset.mem_filter.mp hi1).2
      have hne : i₁ ≠ j₁ := fun h => h1 (h ▸ hDiag i₁)
      rw [← he_eq, hs1, Finset.card_pair hne] at he; omega
    · obtain ⟨i₁, j₁, i₂, j₂, ⟨h1, hs1, hw1⟩, _, _, hEq1⟩ := hMatch
      obtain ⟨x₁, y₁, x₂, y₂, ⟨hx1, hxs1, hxw1⟩, ⟨hx2, hxs2, hxw2⟩, _, hEq2⟩ := hM'
      have hi1_in : i₁ ∈ ({x₁, y₁} : Finset M) ∪ {x₂, y₂} := by rw [← hEq2, hEq1]; simp
      have hEdgeWt (u v p q : M) (huv : H u v ≠ 0) (hpq : H p q ≠ 0)
          (hsu : compSet H hH (compOf H hH u) = {u, v})
          (hsp : compSet H hH (compOf H hH p) = {p, q})
          (huIn : u ∈ ({p, q} : Finset M)) :
          H u v * H v u = H p q * H q p := by
        have hce : compOf H hH u = compOf H hH p := by
          rw [← hsp] at huIn; exact (Finset.mem_filter.mp huIn).2
        have hSetEq : ({u, v} : Finset M) = {p, q} := by rw [← hsu, hce, hsp]
        have hne_uv : u ≠ v := fun h => huv (h ▸ hDiag u)
        have hne_pq : p ≠ q := fun h => hpq (h ▸ hDiag p)
        rcases Finset.mem_insert.mp huIn with rfl | hup
        · have hvIn : v ∈ ({u, q} : Finset M) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hvIn with hvu | hvq
          · exact absurd hvu.symm hne_uv
          · rw [Finset.mem_singleton.mp hvq]
        · have huq : u = q := Finset.mem_singleton.mp hup
          subst huq
          have hvIn : v ∈ ({p, u} : Finset M) := by rw [← hSetEq]; simp
          rcases Finset.mem_insert.mp hvIn with rfl | hvu
          · rw [mul_comm]
          · exact absurd (Finset.mem_singleton.mp hvu) hne_uv.symm
      rcases Finset.mem_union.mp hi1_in with h | h
      · exact hxw1.symm.trans (hEdgeWt i₁ j₁ x₁ y₁ h1 hx1 hs1 hxs1 h).symm |>.trans hw1
      · exact hxw2.symm.trans (hEdgeWt i₁ j₁ x₂ y₂ h1 hx2 hs1 hxs2 h).symm |>.trans hw1
  have hcSq : c ^ 2 * w = 1 := by
    rw [← hLwEq]
    exact r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r0 hr0 aᴴ ha' hA'
  -- Helper: for any `Matching H hH w S`, `a * (pauliZ ⊗ 1_M) * aᴴ * Qproj S = 1_A ⊗ (c • H_S)`
  -- and `(c • H_S) * (c • H_S) = mediatorSupportProj S`!
  have hMatchZ (S : Finset M) (hMS : Matching H hH w S) :
      let H_S : CMatrix M M := mediatorSupportProj S * H * mediatorSupportProj S
      a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S = (1 : QMat) ⊗ₖ (c • H_S) ∧
      (c • H_S) * (c • H_S) = mediatorSupportProj S := by
    dsimp only
    obtain ⟨u₁, v₁, u₂, v₂, ⟨h1, hs1, hw1⟩, ⟨h2, hs2, hw2⟩, hne12, hSeq⟩ := hMS
    have hSatEdge (x y : M) (hxy_ne : H x y ≠ 0) (hxy_w : H x y * H y x = w) :
        ‖c * H x y‖ = 1 := by
      have hHerm : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
      have hSq1 : ‖c * H x y‖ ^ 2 = 1 := by
        have hN : ‖c ^ 2 * (H x y * H y x)‖ = 1 := by rw [hxy_w, hcSq, norm_one]
        rw [norm_mul, norm_pow, norm_mul, hHerm, norm_star, ← pow_two] at hN
        rw [norm_mul, mul_pow]
        exact hN
      nlinarith [norm_nonneg (c * H x y)]
    have hClosedS (x : M) (hx : x ∈ S) (y : M) (hxy : H x y ≠ 0) : y ∈ S := by
      have hce : compOf H hH y = compOf H hH x :=
        ((compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single ⟨fun h => hxy (h ▸ hDiag x), hxy⟩)).symm
      rw [hSeq] at hx ⊢
      rcases Finset.mem_union.mp hx with h | h
      · have hcx : compOf H hH x = compOf H hH u₁ := by rw [← hs1] at h; exact (Finset.mem_filter.mp h).2
        exact Finset.mem_union_left _ (by rw [← hs1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce.trans hcx⟩)
      · have hcx : compOf H hH x = compOf H hH u₂ := by rw [← hs2] at h; exact (Finset.mem_filter.mp h).2
        exact Finset.mem_union_right _ (by rw [← hs2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce.trans hcx⟩)
    have hPair (x : M) (hx : x ∈ S) :
        ∃ y ∈ S, x ≠ y ∧ H x y ≠ 0 ∧ H x y * H y x = w ∧ ∀ k : M, k ≠ y → H x k = 0 := by
      have hPair2 (p q : M) (hpq : H p q ≠ 0) (hsp : compSet H hH (compOf H hH p) = {p, q})
          (hwp : H p q * H q p = w) (hSub : ({p, q} : Finset M) ⊆ S) (hxIn : x ∈ ({p, q} : Finset M)) :
          ∃ y ∈ S, x ≠ y ∧ H x y ≠ 0 ∧ H x y * H y x = w ∧ ∀ k : M, k ≠ y → H x k = 0 := by
        have hne : p ≠ q := fun h => hpq (h ▸ hDiag p)
        have hOnly (u v : M) (huv : H u v ≠ 0) (hsu : compSet H hH (compOf H hH u) = {u, v})
            (k : M) (hkv : k ≠ v) : H u k = 0 := by
          by_contra hne'
          have hku : k ≠ u := fun h => hne' (h ▸ hDiag u)
          have hMem : k ∈ ({u, v} : Finset M) := by
            rw [← hsu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((compOf_eq_iff H hH u k).mpr (Relation.ReflTransGen.single ⟨hku.symm, hne'⟩)).symm⟩
          rcases Finset.mem_insert.mp hMem with rfl | h
          · exact hku rfl
          · exact hkv (Finset.mem_singleton.mp h)
        rcases Finset.mem_insert.mp hxIn with rfl | hxq
        · exact ⟨q, hSub (by simp), hne, hpq, hwp, hOnly x q hpq hsp⟩
        · rw [Finset.mem_singleton.mp hxq]
          have hsq : compSet H hH (compOf H hH q) = {q, p} := by
            have hce : compOf H hH q = compOf H hH p :=
              ((compOf_eq_iff H hH p q).mpr (Relation.ReflTransGen.single ⟨hne, hpq⟩)).symm
            rw [hce, hsp, Finset.pair_comm]
          exact ⟨p, hSub (by simp), hne.symm, herm_entry_ne_zero H hH p q hpq,
            by rw [mul_comm]; exact hwp, hOnly q p (herm_entry_ne_zero H hH p q hpq) hsq⟩
      rw [hSeq] at hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hPair2 u₁ v₁ h1 hs1 hw1 (by rw [hSeq]; exact Finset.subset_union_left) h
      · exact hPair2 u₂ v₂ h2 hs2 hw2 (by rw [hSeq]; exact Finset.subset_union_right) h
    have hZ_eq : a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S =
        (1 : QMat) ⊗ₖ (c • (mediatorSupportProj S * H * mediatorSupportProj S)) := by
      have hAa' : a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ =
          aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ := by
        rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
      ext ⟨r, i⟩ ⟨s, j⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hL : (∑ p : Qubit, ∑ k : M,
          (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, i) (p, k) * Qproj S (p, k) (s, j)) =
          if j ∈ S then (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, i) (s, j) else 0 := by
        rw [Finset.sum_eq_single s, Finset.sum_eq_single j]
        · by_cases hj : j ∈ S <;> simp [mediatorSupportProj, hj]
        · intro k _ hkj; simp [mediatorSupportProj, hkj]
        · simp
        · intro p _ hps; apply Finset.sum_eq_zero; intro k _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hps]
        · simp
      rw [hL]
      by_cases hj : j ∈ S
      · rw [if_pos hj]
        obtain ⟨y, hyS, hjy, hHjy, hHjyW, hOnlyJ⟩ := hPair j hj
        have hSat : ‖c * H j y‖ = 1 := hSatEdge j y hHjy hHjyW
        obtain ⟨hA_jy, hE_jy, hOff_j, hB_j⟩ :=
          r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice aᴴ ha' j y hjy hSat
        have hHermZ : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ).IsHermitian := by
          rw [Matrix.IsHermitian]
          have hPZ : (pauliZ : QMat).IsHermitian := by
            rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPZ.eq, Matrix.mul_assoc]
        have hEntry_ji : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, i) (s, j) =
            star ((aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (s, j) (r, i)) := by
          rw [← hAa']; exact (congrFun (congrFun hHermZ.eq (r, i)) (s, j)).symm
        rw [hEntry_ji]
        have hRHS : ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj S * H * mediatorSupportProj S))) (r, i) (s, j) =
            (if r = s then (1 : ℂ) else 0) * (if i ∈ S then c * H i j else 0) := by
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
            mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hj, if_true, mul_one]
          by_cases hi : i ∈ S <;> simp [hi]
        rw [hRHS]
        rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
        · by_cases hiy : i = y
          · subst hiy
            have hA0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, j) (0, i) = c * H j i := by
              rw [← Fa'Pkg.2.1]; exact hA_jy
            rw [hA0, star_mul', show star c = c by simp [c],
              show star (H j i) = H i j from (congrFun (congrFun hH.eq i) j)]
            simp [hyS]
          · have hA0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, j) (0, i) = 0 := by
              rw [← Fa'Pkg.2.1]; exact (hOff_j i hiy).1
            have hHij0 : H i j = 0 := by
              have hSym : H i j = star (H j i) := (congrFun (congrFun hH.eq i) j).symm
              rw [hSym, hOnlyJ i hiy, star_zero]
            rw [hA0, star_zero, hHij0]; simp
        · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, j) (0, i) = 0 := by
            have hSym : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, j) (0, i) =
                star ((aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, i) (1, j)) := by
              rw [← hAa']; exact (congrFun (congrFun hHermZ.eq (1, j)) (0, i)).symm
            rw [hSym, ← Fa'Pkg.2.2.1, (hB_j i).2, star_zero]
          rw [hB0, star_zero]; simp
        · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, j) (1, i) = 0 := by
            rw [← Fa'Pkg.2.2.1]; exact (hB_j i).1
          rw [hB0, star_zero]; simp
        · by_cases hiy : i = y
          · subst hiy
            have hE0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, j) (1, i) = c * H j i := by
              rw [← Fa'Pkg.2.2.2]; exact hE_jy
            rw [hE0, star_mul', show star c = c by simp [c],
              show star (H j i) = H i j from (congrFun (congrFun hH.eq i) j)]
            simp [hyS]
          · have hE0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, j) (1, i) = 0 := by
              rw [← Fa'Pkg.2.2.2]; exact (hOff_j i hiy).2
            have hHij0 : H i j = 0 := by
              have hSym : H i j = star (H j i) := (congrFun (congrFun hH.eq i) j).symm
              rw [hSym, hOnlyJ i hiy, star_zero]
            rw [hE0, star_zero, hHij0]; simp
      · rw [if_neg hj]
        simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
    have hSqS : (c • (mediatorSupportProj S * H * mediatorSupportProj S)) *
        (c • (mediatorSupportProj S * H * mediatorSupportProj S)) = mediatorSupportProj S := by
      ext i j
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply]
      by_cases hi : i ∈ S
      · obtain ⟨y, hyS, _, _, hHiyW, hOnlyI⟩ := hPair i hi
        rw [Finset.sum_eq_single y]
        · by_cases hj : j ∈ S
          · by_cases hij : i = j
            · subst hij
              simp only [mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hyS,
                if_true, one_mul, mul_one, Matrix.diagonal_apply_eq]
              calc c * c * (H i y * H y i) = c ^ 2 * w := by rw [hHiyW]; ring
                _ = 1 := hcSq
            · have hyj : H y j = 0 := by
                obtain ⟨z, _, _, _, _, hOnlyY⟩ := hPair y hyS
                have hzi : z = i := by
                  by_contra hne
                  have := hOnlyY i (Ne.symm hne)
                  have hHyi : H y i ≠ 0 := by
                    intro hz; rw [hz, mul_zero] at hHiyW
                    rw [← hHiyW, mul_zero] at hcSq; exact zero_ne_one hcSq
                  exact hHyi this
                exact hOnlyY j (hzi ▸ Ne.symm hij)
              simp [mediatorSupportProj, hi, hyS, hj, hij, hyj]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [mediatorSupportProj, hj, hij]
        · intro k _ hky
          simp [mediatorSupportProj, hOnlyI k hky]
        · simp
      · rw [Finset.sum_eq_zero]
        · by_cases hij : i = j
          · subst hij; simp [mediatorSupportProj, hi]
          · simp [mediatorSupportProj, hij]
        · intro k _; simp [mediatorSupportProj, hi]
    exact ⟨hZ_eq, hSqS⟩
  -- Apply `hMatchZ` to BOTH `S_m` AND `T := S_m.map π`!
  let T : Finset M := S_m.map π.toEmbedding
  have hMatchT : Matching H hH w T := by
    obtain ⟨u₁, v₁, u₂, v₂, ⟨h1, hs1, hw1⟩, ⟨h2, hs2, hw2⟩, hne12, hSmEq⟩ := hMatch
    have hCompMap (x : M) :
        compSet H hH (compOf H hH (π x)) = (compSet H hH (compOf H hH x)).map π.toEmbedding :=
      (compSet_map_edge_permutation H hH π hGraph x).symm
    have hEdgeW (x y : M) (hxy : H x y * H y x = w) : H (π x) (π y) * H (π y) (π x) = w := by
      have h1' := hEdgeSign x y
      have h2' := hEdgeSign y x
      have hξSq : ξ * ξ = 1 := by rcases hξSign with rfl | rfl <;> norm_num
      have hProd : (star (φ x) * φ y * H (π x) (π y)) * (star (φ y) * φ x * H (π y) (π x)) =
          (ξ * H x y) * (ξ * H y x) := by rw [h1', h2']
      have hLHS : (star (φ x) * φ y * H (π x) (π y)) * (star (φ y) * φ x * H (π y) (π x)) =
          H (π x) (π y) * H (π y) (π x) := by
        calc
          _ = (φ x * star (φ x)) * (φ y * star (φ y)) * (H (π x) (π y) * H (π y) (π x)) := by ring
          _ = 1 * 1 * (H (π x) (π y) * H (π y) (π x)) := by rw [hφ x, hφ y]
          _ = H (π x) (π y) * H (π y) (π x) := by ring
      have hRHS : (ξ * H x y) * (ξ * H y x) = w := by
        calc _ = (ξ * ξ) * (H x y * H y x) := by ring
          _ = 1 * w := by rw [hξSq, hxy]
          _ = w := one_mul w
      rw [hLHS, hRHS] at hProd
      exact hProd
    refine ⟨π u₁, π v₁, π u₂, π v₂,
      ⟨(hGraph u₁ v₁).mpr h1, by rw [hCompMap u₁, hs1]; simp, hEdgeW u₁ v₁ hw1⟩,
      ⟨(hGraph u₂ v₂).mpr h2, by rw [hCompMap u₂, hs2]; simp, hEdgeW u₂ v₂ hw2⟩,
      ?_, ?_⟩
    · intro hEq
      have hMem : π u₁ ∈ ({π u₂, π v₂} : Finset M) := by
        have h2s : compSet H hH (compOf H hH (π u₂)) = {π u₂, π v₂} := by
          rw [hCompMap u₂, hs2]; simp
        rw [← h2s, ← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rcases Finset.mem_insert.mp hMem with h | h
      · exact hne12 (congrArg (compOf H hH) (π.injective h))
      · have hEqv : u₁ = v₂ := π.injective (Finset.mem_singleton.mp h)
        have hcv : compOf H hH v₂ = compOf H hH u₂ := by
          have : v₂ ∈ compSet H hH (compOf H hH u₂) := by rw [hs2]; simp
          exact (Finset.mem_filter.mp this).2
        exact hne12 (hEqv ▸ hcv)
    · simp only [T, hSmEq, Finset.map_union, Finset.map_insert, Finset.map_singleton,
        Equiv.coe_toEmbedding]
  obtain ⟨hZ_Sm, _⟩ := hMatchZ S_m hMatch
  obtain ⟨hZ_T, hSq_T⟩ := hMatchZ T hMatchT
  -- Part 1: `Kᴴ * (pauliZ ⊗ 1_M) * K * Qproj (compSet d) = ξ • (pauliZ ⊗ mediatorSupportProj (compSet d))`!
  have hPb_HT : P_bᴴ * (mediatorSupportProj T * H * mediatorSupportProj T) * P_b =
      ξ • (mediatorSupportProj S_m * H * mediatorSupportProj S_m) := by
    ext u v
    rw [Matrix.mul_apply]
    have hLeft (k : M) : (P_bᴴ * (mediatorSupportProj T * H * mediatorSupportProj T)) u k =
        star (φ u) * (mediatorSupportProj T * H * mediatorSupportProj T) (π u) k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
      · simp [P_b, phasePermMat]
      · intro x _ hx; simp [P_b, phasePermMat, hx]
      · simp
    simp_rw [hLeft]
    rw [Finset.sum_eq_single (π v)]
    · by_cases hu : u ∈ S_m <;> by_cases hv : v ∈ S_m
      · have huT : π u ∈ T := Finset.mem_map.mpr ⟨u, hu, rfl⟩
        have hvT : π v ∈ T := Finset.mem_map.mpr ⟨v, hv, rfl⟩
        simp only [P_b, phasePermMat, if_true, mediatorSupportProj, Matrix.diagonal_mul,
          Matrix.mul_diagonal, hu, hv, huT, hvT, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
        rw [← hEdgeSign u v]; ring
      · have hvT : π v ∉ T := fun h => by
          rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
          exact hv (π.injective hxe ▸ hx)
        simp [P_b, phasePermMat, mediatorSupportProj, hv, hvT]
      · have huT : π u ∉ T := fun h => by
          rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
          exact hu (π.injective hxe ▸ hx)
        simp [P_b, phasePermMat, mediatorSupportProj, hu, huT]
      · have huT : π u ∉ T := fun h => by
          rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
          exact hu (π.injective hxe ▸ hx)
        simp [P_b, phasePermMat, mediatorSupportProj, hu, huT]
    · intro k _ hk; simp [P_b, phasePermMat, hk]
    · simp
  have hPb_proj : ((1 : QMat) ⊗ₖ P_b) * Qproj S_m = Qproj T * ((1 : QMat) ⊗ₖ P_b) := by
    have h1 := phasePermMat_conj_proj π φ hφ S_m
    have h2 : P_b * mediatorSupportProj S_m = mediatorSupportProj T * P_b := by
      rw [← h1, Matrix.mul_assoc (P_b * _), hPbL, Matrix.mul_one]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h2]
  have hMoveA_right : a * Qproj (compSet H hH d) = Qproj S_m * a := by
    rw [← hMoveA, Matrix.mul_assoc (a * _), haL, Matrix.mul_one]
  have hKZ_part : Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) =
      ξ • (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) := by
    have hMid : ((1 : QMat) ⊗ₖ P_bᴴ) * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) *
        ((1 : QMat) ⊗ₖ P_b) * Qproj S_m =
        ξ • (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S_m) := by
      calc
        ((1 : QMat) ⊗ₖ P_bᴴ) * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) *
            ((1 : QMat) ⊗ₖ P_b) * Qproj S_m
            = ((1 : QMat) ⊗ₖ P_bᴴ) * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj T) *
                ((1 : QMat) ⊗ₖ P_b) := by
              rw [Matrix.mul_assoc (((1 : QMat) ⊗ₖ P_bᴴ) * _), hPb_proj]
              simp only [Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ P_bᴴ) *
              ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj T * H * mediatorSupportProj T))) *
              ((1 : QMat) ⊗ₖ P_b) := by rw [hZ_T]
        _ = (1 : QMat) ⊗ₖ (c • (P_bᴴ * (mediatorSupportProj T * H * mediatorSupportProj T) * P_b)) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
                Matrix.mul_smul, Matrix.smul_mul]
        _ = ξ • ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj S_m * H * mediatorSupportProj S_m))) := by
              rw [hPb_HT, smul_comm c ξ, Matrix.kronecker_smul]
        _ = ξ • (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S_m) := by rw [hZ_Sm]
    have hK_conj : Kᴴ = aᴴ * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
      rw [hK_def]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    calc
      Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)
          = aᴴ * (((1 : QMat) ⊗ₖ P_bᴴ) * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) *
              ((1 : QMat) ⊗ₖ P_b) * (a * Qproj (compSet H hH d))) := by
            rw [hK_conj, hK_def]; simp only [Matrix.mul_assoc]
      _ = aᴴ * ((((1 : QMat) ⊗ₖ P_bᴴ) * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) *
              ((1 : QMat) ⊗ₖ P_b) * Qproj S_m) * a) := by
            rw [hMoveA_right]; simp only [Matrix.mul_assoc]
      _ = ξ • (aᴴ * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S_m * a)) := by
            rw [hMid, Matrix.smul_mul, Matrix.mul_smul]
      _ = ξ • ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj S_m * a)) := by
            congr 1
            calc
              aᴴ * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ * Qproj S_m * a)
                  = (aᴴ * a) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj S_m * a) := by
                    simp only [Matrix.mul_assoc]
              _ = (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj S_m * a) := by rw [haL, Matrix.one_mul]
      _ = ξ • (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) := by
            have hBack : aᴴ * Qproj S_m * a = Qproj (compSet H hH d) := by
              rw [← hMoveA]
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
            rw [hBack, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  -- Part 2: 4-line anticommutation trace proof that `S_K(O_A)` is purely diagonal whenever
  -- `pauliZ * O_A * pauliZ = -O_A`!
  obtain ⟨_, _, cK_fwd, _, ε_fwd, _, _, _, _, _, _, hε_fwd, _, _, _, _, _, _, _, hPullZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  let Kc : CMatrix M M := fun i j =>
    if compOf H hH i = d ∧ compOf H hH j = d then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
  have hHcK_ne : (H * Kc).trace ≠ 0 := by
    have hcK_ne : cK_fwd ≠ 0 := by
      intro hz
      obtain ⟨i₀, hi₀, j₀, _, _, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH d hd
      have hSq := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd i₀ hi₀ a ha hA
      have hPull0 := congrFun (congrFun hPullZ (0, i₀)) (0, j₀)
      have hi₀d : compOf H hH i₀ = d := (Finset.mem_filter.mp hi₀).2
      have hD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun i : M => if compOf H hH i = d then (1 : ℂ) else 0)) =
          Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = d then (1 : ℂ) else 0) := by
        ext ⟨p, x⟩ ⟨q, y⟩; by_cases hp : p = q <;> by_cases hx : x = y <;>
          simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hx]
      rw [hD, Matrix.diagonal_mul, if_pos hi₀d, one_mul, hz] at hPull0
      simp only [zero_div, Complex.ofReal_zero, zero_mul, ite_self, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul, mul_zero] at hPull0
      have hA3 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1.A e3Vec i₀ j₀ = 0 := by
        rw [(r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).2.1, pauliVec_e3]
        exact hPull0
      have hPull1 := congrFun (congrFun hPullZ (1, i₀)) (1, j₀)
      rw [hD, Matrix.diagonal_mul, if_pos hi₀d, one_mul, hz] at hPull1
      simp only [zero_div, Complex.ofReal_zero, zero_mul, ite_self, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul, mul_zero] at hPull1
      have hE3 : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1.E e3Vec i₀ j₀ = 0 := by
        rw [(r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).2.2.2, pauliVec_e3]
        exact hPull1
      have hK3 := congrFun (congrFun ((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1.hK e3Vec) i₀) j₀
      have hij₀ : i₀ ≠ j₀ := fun h => hEdge (h ▸ hDiag i₀)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij₀,
        zero_add, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add,
        hA3, hE3, add_zero] at hK3
      have hck0 : ((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1.cK e3Vec : ℂ) = 0 :=
        (mul_eq_zero.mp hK3.symm).resolve_right hEdge
      have hckR : (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1.cK e3Vec = 0 :=
        Complex.ofReal_injective hck0
      dsimp only at hSq
      rw [hckR] at hSq; norm_num at hSq
    have hSumPos : 0 < ∑ i : M, ∑ j : M,
        if compOf H hH i = d ∧ compOf H hH j = d then Complex.normSq (H i j) else 0 := by
      obtain ⟨i₀, hi₀, j₀, _, hij₀, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH d hd
      have hi₀d : compOf H hH i₀ = d := (Finset.mem_filter.mp hi₀).2
      have hj₀d : compOf H hH j₀ = d :=
        ((compOf_eq_iff H hH i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hEdge⟩)).symm.trans hi₀d
      have hTermPos : 0 < (if compOf H hH i₀ = d ∧ compOf H hH j₀ = d then Complex.normSq (H i₀ j₀) else 0) := by
        simp only [hi₀d, hj₀d, and_self, if_true]; exact Complex.normSq_pos.mpr hEdge
      have hTermNN (i j : M) :
          0 ≤ (if compOf H hH i = d ∧ compOf H hH j = d then Complex.normSq (H i j) else 0) := by
        by_cases hc : compOf H hH i = d ∧ compOf H hH j = d
        · rw [if_pos hc]; exact Complex.normSq_nonneg _
        · rw [if_neg hc]
      have hLe1 : (if compOf H hH i₀ = d ∧ compOf H hH j₀ = d then Complex.normSq (H i₀ j₀) else 0) ≤
          ∑ j : M, if compOf H hH i₀ = d ∧ compOf H hH j = d then Complex.normSq (H i₀ j) else 0 :=
        Finset.single_le_sum (f := fun j => if compOf H hH i₀ = d ∧ compOf H hH j = d then Complex.normSq (H i₀ j) else 0)
          (fun j _ => hTermNN i₀ j) (Finset.mem_univ j₀)
      have hLe2 : (∑ j : M, if compOf H hH i₀ = d ∧ compOf H hH j = d then Complex.normSq (H i₀ j) else 0) ≤
          ∑ i : M, ∑ j : M, if compOf H hH i = d ∧ compOf H hH j = d then Complex.normSq (H i j) else 0 :=
        Finset.single_le_sum (f := fun i => ∑ j : M, if compOf H hH i = d ∧ compOf H hH j = d then Complex.normSq (H i j) else 0)
          (fun i _ => Finset.sum_nonneg (fun j _ => hTermNN i j))
          (Finset.mem_univ i₀)
      linarith
    have hTrEq : (H * Kc).trace =
        ((cK_fwd / 2 : ℝ) : ℂ) *
          ((∑ i : M, ∑ j : M, if compOf H hH i = d ∧ compOf H hH j = d then Complex.normSq (H i j) else 0 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      by_cases hcond : compOf H hH i = d ∧ compOf H hH j = d
      · simp only [Kc, hcond.1, hcond.2, and_self, if_true]
        have hSym : H i j = star (H j i) := (congrFun (congrFun hH.eq i) j).symm
        calc
          H i j * (((cK_fwd / 2 : ℝ) : ℂ) * H j i)
              = ((cK_fwd / 2 : ℝ) : ℂ) * (H j i * star (H j i)) := by rw [hSym]; ring
          _ = ((cK_fwd / 2 : ℝ) : ℂ) * (Complex.normSq (H j i) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj]
          _ = ((cK_fwd / 2 : ℝ) : ℂ) * (Complex.normSq (H i j) : ℂ) := by
              rw [hSym, Complex.star_def, Complex.normSq_conj]
      · have hcond' : ¬ (compOf H hH j = d ∧ compOf H hH i = d) := fun ⟨h1, h2⟩ => hcond ⟨h2, h1⟩
        simp [Kc, hcond, hcond']
    rw [hTrEq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hSumPos))
  -- From `hPullZ`, `a * (1_A ⊗ Kc) * aᴴ = ε_fwd • (pauliZ ⊗ mediatorSupportProj S_m)`!
  have hA_Kc : a * ((1 : QMat) ⊗ₖ Kc) * aᴴ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ mediatorSupportProj S_m) := by
    have hProjD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun i : M => if compOf H hH i = d then (1 : ℂ) else 0)) =
        Qproj (compSet H hH d) := by
      congr 1; ext i j; simp [mediatorSupportProj, compSet]
    rw [hProjD] at hPullZ
    have h1 := congrArg (fun Z : Gate => (ε_fwd : ℂ) • (a * Z * aᴴ)) hPullZ
    dsimp only at h1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h1
    have hεSq : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
    rw [hεSq, one_smul] at h1
    have hLHS : a * (Qproj (compSet H hH d) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ =
        pauliZ ⊗ₖ mediatorSupportProj S_m := by
      calc
        a * (Qproj (compSet H hH d) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ
            = (a * Qproj (compSet H hH d) * aᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (a * aᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Qproj S_m * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by rw [hMoveA, haR, Matrix.mul_one]
        _ = pauliZ ⊗ₖ mediatorSupportProj S_m := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hLHS] at h1
    exact h1.symm
  refine ⟨ξ, hξSign, hKZ_part, ?_⟩
  intro O_A hAnti i j hij
  obtain ⟨μ, lam, hEqL⟩ := hSK O_A
  let S_OA : CMatrix M M := fun m1 m2 =>
    (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (0, m1) (0, m2) +
    (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K) (1, m1) (1, m2)
  have hTr0 : (S_OA * Kc).trace = 0 := by
    have hTrLift : (S_OA * Kc).trace =
        (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K * ((1 : QMat) ⊗ₖ Kc)).trace := by
      let Z : Gate := Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K
      have hR : (Z * ((1 : QMat) ⊗ₖ Kc)).trace =
          (∑ m1 : M, ∑ m2 : M, Z (0, m1) (0, m2) * Kc m2 m1) +
          (∑ m1 : M, ∑ m2 : M, Z (1, m1) (1, m2) * Kc m2 m1) := by
        rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro m1 _
        · rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp [Matrix.kroneckerMap_apply]
        · rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp [Matrix.kroneckerMap_apply]
      change (S_OA * Kc).trace = (Z * ((1 : QMat) ⊗ₖ Kc)).trace
      rw [hR]
      unfold Matrix.trace
      simp only [S_OA, Z, Matrix.diag_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
    rw [hTrLift]
    have hConjKc : K * ((1 : QMat) ⊗ₖ Kc) * Kᴴ =
        (ε_fwd : ℂ) • (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a) := by
      have hK_conj : Kᴴ = aᴴ * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
        rw [hK_def]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
      calc
        K * ((1 : QMat) ⊗ₖ Kc) * Kᴴ
            = aᴴ * ((1 : QMat) ⊗ₖ P_b) * (a * ((1 : QMat) ⊗ₖ Kc) * aᴴ) * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
              rw [hK_def, hK_conj]; simp only [Matrix.mul_assoc]
        _ = (ε_fwd : ℂ) • (aᴴ * (((1 : QMat) ⊗ₖ P_b) * (pauliZ ⊗ₖ mediatorSupportProj S_m) *
              ((1 : QMat) ⊗ₖ P_bᴴ)) * a) := by
              rw [hA_Kc]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (ε_fwd : ℂ) • (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                phasePermMat_conj_proj π φ hφ S_m]
    have hStep1 : (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K * ((1 : QMat) ⊗ₖ Kc)).trace =
        (ε_fwd : ℂ) * ((a * (O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ) * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by
      calc
        (Kᴴ * (O_A ⊗ₖ (1 : CMatrix M M)) * K * ((1 : QMat) ⊗ₖ Kc)).trace
            = (Kᴴ * ((O_A ⊗ₖ (1 : CMatrix M M)) * K * ((1 : QMat) ⊗ₖ Kc))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((O_A ⊗ₖ (1 : CMatrix M M)) * (K * ((1 : QMat) ⊗ₖ Kc) * Kᴴ)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (ε_fwd : ℂ) * ((O_A ⊗ₖ (1 : CMatrix M M)) * (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a)).trace := by
              rw [hConjKc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (ε_fwd : ℂ) * ((a * (O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ) * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by
              congr 1
              calc
                ((O_A ⊗ₖ (1 : CMatrix M M)) * (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a)).trace
                    = (((O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T)) * a).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (a * ((O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T))).trace := by
                      rw [Matrix.trace_mul_comm]
                _ = ((a * (O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ) * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by
                      simp only [Matrix.mul_assoc]
    rw [hStep1]
    -- 4-line anticommutation trace proof: `Z_a * (pauliZ ⊗ P_T) * Z_a = pauliZ ⊗ P_T` and `Z_a * X_a * Z_a = -X_a`!
    set Z_a : Gate := a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ
    set X_a : Gate := a * (O_A ⊗ₖ (1 : CMatrix M M)) * aᴴ
    have hZa_herm : Z_a.IsHermitian := by
      rw [Matrix.IsHermitian]
      have hPZ : (pauliZ : QMat).IsHermitian := by
        rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]
      simp only [Z_a, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPZ.eq, Matrix.mul_assoc]
    have hPT_Za : Qproj T * Z_a = (1 : QMat) ⊗ₖ (c • (mediatorSupportProj T * H * mediatorSupportProj T)) := by
      have hHermR : ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj T * H * mediatorSupportProj T))).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, show star c = c by simp [c]]
        congr 1; congr 1
        have hPTh : (mediatorSupportProj T).IsHermitian := by
          rw [Matrix.IsHermitian]; ext x y; by_cases h : x = y <;> simp [mediatorSupportProj, h, eq_comm]
        simp only [Matrix.conjTranspose_mul, hPTh.eq, hH.eq, Matrix.mul_assoc]
      have hPTh : (Qproj T).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; ext x y; by_cases h : x = y <;> simp [mediatorSupportProj, h, eq_comm]
      have hAdj := congrArg Matrix.conjTranspose hZ_T
      rw [Matrix.conjTranspose_mul, hPTh.eq, hZa_herm.eq, hHermR.eq] at hAdj
      exact hAdj
    have hZa_PT_Za : Z_a * (pauliZ ⊗ₖ mediatorSupportProj T) * Z_a = pauliZ ⊗ₖ mediatorSupportProj T := by
      have hSplit : pauliZ ⊗ₖ mediatorSupportProj T =
          Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_one]
        congr 1; ext x y; by_cases h : x = y
        · subst h; by_cases hx : x ∈ T <;> simp [mediatorSupportProj, hx]
        · simp [mediatorSupportProj, h]
      calc
        Z_a * (pauliZ ⊗ₖ mediatorSupportProj T) * Z_a
            = (Z_a * Qproj T) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (Qproj T * Z_a) := by
              conv_lhs => rw [hSplit]
              simp only [Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj T * H * mediatorSupportProj T))) *
              (pauliZ ⊗ₖ (1 : CMatrix M M)) *
              ((1 : QMat) ⊗ₖ (c • (mediatorSupportProj T * H * mediatorSupportProj T))) := by
              rw [hZ_T, hPT_Za]
        _ = pauliZ ⊗ₖ ((c • (mediatorSupportProj T * H * mediatorSupportProj T)) *
              (c • (mediatorSupportProj T * H * mediatorSupportProj T))) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                Matrix.mul_one, Matrix.mul_one]
        _ = pauliZ ⊗ₖ mediatorSupportProj T := by rw [hSq_T]
    have hZa_Xa_Za : Z_a * X_a * Z_a = -X_a := by
      calc
        Z_a * X_a * Z_a
            = a * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * a) * (O_A ⊗ₖ (1 : CMatrix M M)) *
                (aᴴ * a) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * aᴴ := by
              simp only [Z_a, X_a, Matrix.mul_assoc]
        _ = a * ((pauliZ * O_A * pauliZ) ⊗ₖ (1 : CMatrix M M)) * aᴴ := by
              rw [haL, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
        _ = -X_a := by
              rw [hAnti, show (-O_A) ⊗ₖ (1 : CMatrix M M) = -(O_A ⊗ₖ (1 : CMatrix M M)) by
                ext ⟨r, x⟩ ⟨s, y⟩; simp [Matrix.kroneckerMap_apply]]
              simp [X_a]
    have hTrNeg : (X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace =
        -(X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by
      calc
        (X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace
            = (X_a * (Z_a * (pauliZ ⊗ₖ mediatorSupportProj T) * Z_a)).trace := by rw [hZa_PT_Za]
        _ = ((X_a * Z_a * (pauliZ ⊗ₖ mediatorSupportProj T)) * Z_a).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Z_a * (X_a * Z_a * (pauliZ ⊗ₖ mediatorSupportProj T))).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((Z_a * X_a * Z_a) * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((-X_a) * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by rw [hZa_Xa_Za]
        _ = -(X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
    have hTrInner : (X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace = 0 := by
      have h2 : (2 : ℂ) * (X_a * (pauliZ ⊗ₖ mediatorSupportProj T)).trace = 0 := by
        linear_combination hTrNeg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hTrInner, mul_zero]
  have hEqL' : S_OA = Matrix.diagonal μ + lam • H := by
    rw [← hPb_def, ← hK_def] at hEqL; exact hEqL
  rw [hEqL', Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hTr0
  have hTrDiag : (Matrix.diagonal μ * Kc).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    apply Finset.sum_eq_zero; intro x _
    by_cases hx : compOf H hH x = d <;> simp [Kc, hx, hDiag]
  rw [hTrDiag, zero_add] at hTr0
  have hLam0 : lam = 0 := (mul_eq_zero.mp hTr0).resolve_right hHcK_ne
  have hAt := congrFun (congrFun hEqL' i) j
  rw [hLam0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij] at hAt
  exact hAt

include hH hDiag hNe hKern hSlice hr in
/-- **Step 4 — `P₀ = P₁` Collapse & Coordinate-Projector Target `aᴴ * Qproj T * a = Qproj U`:**
From Step 3 (`Kᴴ (Z_A ⊗ 1) K P_d = ξ (Z_A ⊗ P_d)` and pure diagonality of `S_K(pauliX), S_K(pauliY)`),
proves `P_1 * P_0 = P_0` and `((P_1 - P_0) * (P_1 - P_0)ᴴ).trace = 4 - 4 = 0`, hence `P_0 = P_1`,
`aᴴ * Qproj T * a = (1 : QMat) ⊗ₖ P_0`, and via Module #169
`r3_g16_matching_commute_siteA_coord_proj_of_matching` returns the unique 4-vertex `H`-closed
coordinate support `U` with `aᴴ * Qproj T * a = Qproj U`, `K * Qproj (compSet d) * Kᴴ = Qproj U`,
and `W₃ * Wproj (compSet d) * W₃ᴴ = Wproj U`! -/
theorem r3_g16_phase_uniform_bob_matching_coord_proj
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveA : a * Qproj (compSet H hH d) * aᴴ = Qproj S_m)
    (π : M ≃ M) (U_B : QMat) (φ : M → ℂ)
    (hUB : U_Bᴴ * U_B = 1) (hφ : ∀ i, φ i * star (φ i) = 1)
    (hb_eq : ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0) :
    let P_b := phasePermMat π φ
    let K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a
    let W₃ : WMat := (localLiftA a)ᴴ * localLiftB b * localLiftA a
    let T : Finset M := S_m.map π.toEmbedding
    ∃ (ξ : ℂ) (U : Finset M), (ξ = 1 ∨ ξ = -1) ∧
      U.card = 4 ∧ (∀ i ∈ U, ∀ j ∉ U, H i j = 0) ∧
      Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) =
        ξ • (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) ∧
      aᴴ * Qproj T * a = Qproj U ∧
      K * Qproj (compSet H hH d) * Kᴴ = Qproj U ∧
      W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U := by
  dsimp only
  set P_b : CMatrix M M := phasePermMat π φ with hPb_def
  set K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a with hK_def
  set W₃ : WMat := (localLiftA a)ᴴ * localLiftB b * localLiftA a with hW3_def
  set T : Finset M := S_m.map π.toEmbedding with hT_def
  obtain ⟨_, hKL, hKR, hW3_fac, hBK, _, _, _⟩ :=
    r3_g16_phase_uniform_bob_K_obs_in_L ctx H hDiag hNe hKern hSlice a b ha hb π U_B φ hUB hφ hb_eq
  rw [← hPb_def, ← hK_def] at hKL hKR hW3_fac hBK
  obtain ⟨ξ, hξSign, hKZ, hSK_diag⟩ :=
    r3_g16_phase_uniform_bob_K_Z_and_cK_zero ctx H hH hDiag hNe hKern hSlice hr
      d hd a b ha hb hA S_m w hMatch hMoveA π U_B φ hUB hφ hb_eq
  rw [← hPb_def, ← hK_def] at hKZ hSK_diag
  obtain ⟨_, hGraph, _, _, _⟩ :=
    r3_g16_phase_uniform_bob_signed_edge_const ctx H hH hDiag hNe hKern hSlice hr
      a b ha hb hA π U_B φ hUB hφ hb_eq
  -- Set `(q₀, q₁)` depending on `ξ ∈ {1, -1}`
  have hneg1 : (-1 : ℂ) ≠ 1 := by norm_num
  let q₀ : Qubit := if ξ = 1 then 0 else 1
  let q₁ : Qubit := if ξ = 1 then 1 else 0
  have hq0_Z : pauliZ q₀ q₀ = ξ := by
    rcases hξSign with rfl | rfl <;> simp [q₀, hneg1, pauliZ]
  have hq1_Z : pauliZ q₁ q₁ = -ξ := by
    rcases hξSign with rfl | rfl <;> simp [q₁, hneg1, pauliZ]
  have hq_ne : q₀ ≠ q₁ := by
    rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1]
  have hq_cases (r : Qubit) : r = q₀ ∨ r = q₁ := by
    rcases hξSign with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;> simp [q₀, q₁, hneg1]
  -- Left-multiply `hKZ` by `K` to get `(pauliZ ⊗ 1) * K * P_d = ξ • K * (pauliZ ⊗ P_d)`!
  have hK_inter : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) =
      ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d))) := by
    have h1 := congrArg (fun Z : Gate => K * Z) hKZ
    dsimp only at h1
    rw [Matrix.mul_smul] at h1
    have hL : K * (Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) := by
      calc _ = (K * Kᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hKR, Matrix.one_mul]
    rw [hL] at h1; exact h1
  have hK_zero1 (i : M) (hi : i ∈ compSet H hH d) (m : M) : K (q₁, m) (0, i) = 0 := by
    have h := congrFun (congrFun hK_inter (q₁, m)) (0, i)
    have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) (q₁, m) (0, i) =
        (-ξ) * K (q₁, m) (0, i) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
        Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, hi, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, if_true, mul_one]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁, Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, hq1_Z]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases hq_cases r with rfl | rfl
          · have hPZ : pauliZ q₁ q₀ = 0 := by rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1, pauliZ]
            simp [Matrix.kroneckerMap_apply, hPZ]
          · exact absurd rfl hr'
        · simp
      · intro k _ hk; simp [mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
      · simp
    have hR : (ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)))) (q₁, m) (0, i) =
        ξ * K (q₁, m) (0, i) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single i]
      · simp [Matrix.kroneckerMap_apply, pauliZ, mediatorSupportProj, hi]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        rcases qubit_cases r with rfl | rfl
        · exact absurd rfl hr'
        · simp [Matrix.kroneckerMap_apply, pauliZ]
      · simp
    rw [hL, hR] at h
    have h2 : (2 * ξ) * K (q₁, m) (0, i) = 0 := by linear_combination -h
    have h2ξ : (2 * ξ : ℂ) ≠ 0 := by rcases hξSign with rfl | rfl <;> norm_num
    exact (mul_eq_zero.mp h2).resolve_left h2ξ
  have hK_zero0 (i : M) (hi : i ∈ compSet H hH d) (m : M) : K (q₀, m) (1, i) = 0 := by
    have h := congrFun (congrFun hK_inter (q₀, m)) (1, i)
    have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) (q₀, m) (1, i) =
        ξ * K (q₀, m) (1, i) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit),
        Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, hi, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, if_true, mul_one]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀, Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, hq0_Z]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases hq_cases r with rfl | rfl
          · exact absurd rfl hr'
          · have hPZ : pauliZ q₀ q₁ = 0 := by rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1, pauliZ]
            simp [Matrix.kroneckerMap_apply, hPZ]
        · simp
      · intro k _ hk; simp [mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
      · simp
    have hR : (ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)))) (q₀, m) (1, i) =
        (-ξ) * K (q₀, m) (1, i) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply, Matrix.cons_val_one,
          mediatorSupportProj, Matrix.diagonal_apply_eq, hi, if_true]
        simp
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        rcases qubit_cases r with rfl | rfl
        · simp [Matrix.kroneckerMap_apply, pauliZ]
        · exact absurd rfl hr'
      · simp
    rw [hL, hR] at h
    have h2 : (2 * ξ) * K (q₀, m) (1, i) = 0 := by linear_combination h
    have h2ξ : (2 * ξ : ℂ) ≠ 0 := by rcases hξSign with rfl | rfl <;> norm_num
    exact (mul_eq_zero.mp h2).resolve_left h2ξ
  -- Use `E_01 := Matrix.single q₀ q₁ 1`: check `pauliZ * E_01 * pauliZ = -E_01`!
  let E01 : QMat := Matrix.single q₀ q₁ (1 : ℂ)
  have hE01_anti : pauliZ * E01 * pauliZ = -E01 := by
    ext r s
    rcases hξSign with rfl | rfl <;>
      (fin_cases r <;> fin_cases s <;>
        simp [E01, q₀, q₁, hneg1, pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply])
  have hOrth_off (i : M) (hi : i ∈ compSet H hH d) (k : M) (hk : k ∉ compSet H hH d) (a' : Qubit) :
      ∑ m : M, star (K (q₀, m) (0, i)) * K (q₁, m) (a', k) = 0 := by
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have hHik0 : H i k = 0 := by
      by_contra hne
      have hcd : compOf H hH k = d :=
        ((compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hik, hne⟩)).symm.trans
          (Finset.mem_filter.mp hi).2
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcd⟩)
    have hEntry (r1 r2 : Qubit) :
        (Kᴴ * (E01 ⊗ₖ (1 : CMatrix M M)) * K) (r1, i) (r2, k) =
        ∑ m : M, star (K (q₀, m) (r1, i)) * K (q₁, m) (r2, k) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q₁]
      · apply Finset.sum_congr rfl; intro m _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀, Finset.sum_eq_single m]
        · simp [E01, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          simp [E01, Matrix.kroneckerMap_apply, Ne.symm hp]
        · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro m _
        have hZero : (Kᴴ * (E01 ⊗ₖ (1 : CMatrix M M))) (r1, i) (p, m) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro x _
          simp [E01, Matrix.kroneckerMap_apply, Ne.symm hp]
        rw [hZero, zero_mul]
      · simp
    rcases qubit_cases a' with rfl | rfl
    · have h0 := hSK_diag E01 hE01_anti i k hik
      rw [hEntry 0 0, hEntry 1 1] at h0
      have h10 : ∑ m : M, star (K (q₀, m) (1, i)) * K (q₁, m) (1, k) = 0 :=
        Finset.sum_eq_zero (fun m _ => by rw [hK_zero0 i hi m, star_zero, zero_mul])
      rw [h10, add_zero] at h0
      exact h0
    · obtain ⟨μ, lam, hL⟩ := hBK E01
      have h0 := congrFun (congrFun hL i) k
      simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hik, zero_add, Matrix.smul_apply,
        smul_eq_mul, hHik0, mul_zero] at h0
      rw [hEntry 0 1] at h0
      exact h0
  -- Define `P_0, P_1 : CMatrix M M` (the `q₀, q₁` blocks of `K * Qproj (compSet d) * Kᴴ`) and prove `P_1 = P_0`!
  let P_0 : CMatrix M M := fun m₁ m₂ => ∑ i ∈ compSet H hH d, K (q₀, m₁) (0, i) * star (K (q₀, m₂) (0, i))
  let P_1 : CMatrix M M := fun m₁ m₂ => ∑ i ∈ compSet H hH d, K (q₁, m₁) (1, i) * star (K (q₁, m₂) (1, i))
  have hP1_mul_psi (i : M) (hi : i ∈ compSet H hH d) (m : M) :
      ∑ m' : M, P_1 m m' * K (q₀, m') (0, i) = K (q₀, m) (0, i) := by
    have hExpand : K (q₀, m) (0, i) =
        ∑ a' : Qubit, ∑ k : M, K (q₁, m) (a', k) *
          (∑ m' : M, star (K (q₁, m') (a', k)) * K (q₀, m') (0, i)) := by
      have h1 : ∀ m' : M, (if m = m' then (1 : ℂ) else 0) =
          ∑ a' : Qubit, ∑ k : M, K (q₁, m) (a', k) * star (K (q₁, m') (a', k)) := by
        intro m'
        have h := congrFun (congrFun hKR (q₁, m)) (q₁, m')
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
        simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using h.symm
      calc
        K (q₀, m) (0, i)
            = ∑ m' : M, (if m = m' then (1 : ℂ) else 0) * K (q₀, m') (0, i) := by
              rw [Finset.sum_eq_single m]
              · simp
              · intro m' _ hm'; simp [Ne.symm hm']
              · simp
        _ = ∑ m' : M, (∑ a' : Qubit, ∑ k : M, K (q₁, m) (a', k) * star (K (q₁, m') (a', k))) *
              K (q₀, m') (0, i) := by simp_rw [h1]
        _ = ∑ a' : Qubit, ∑ k : M, K (q₁, m) (a', k) *
              (∑ m' : M, star (K (q₁, m') (a', k)) * K (q₀, m') (0, i)) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a' _
              rw [Finset.sum_comm]
    rw [hExpand, Fin.sum_univ_two]
    have hZero0 : ∑ k : M, K (q₁, m) (0, k) *
        (∑ m' : M, star (K (q₁, m') (0, k)) * K (q₀, m') (0, i)) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k ∈ compSet H hH d
      · rw [hK_zero1 k hk m, zero_mul]
      · have hOrth : ∑ m' : M, star (K (q₁, m') (0, k)) * K (q₀, m') (0, i) = 0 := by
          have hS := congrArg star (hOrth_off i hi k hk 0)
          simp only [star_sum, star_mul', star_star, star_zero] at hS
          simpa only [mul_comm] using hS
        rw [hOrth, mul_zero]
    rw [hZero0, zero_add]
    have hSub1 : ∑ k : M, K (q₁, m) (1, k) *
        (∑ m' : M, star (K (q₁, m') (1, k)) * K (q₀, m') (0, i)) =
        ∑ k ∈ compSet H hH d, K (q₁, m) (1, k) *
          (∑ m' : M, star (K (q₁, m') (1, k)) * K (q₀, m') (0, i)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk
      have hOrth : ∑ m' : M, star (K (q₁, m') (1, k)) * K (q₀, m') (0, i) = 0 := by
        have hS := congrArg star (hOrth_off i hi k hk 1)
        simp only [star_sum, star_mul', star_star, star_zero] at hS
        simpa only [mul_comm] using hS
      rw [hOrth, mul_zero]
    rw [hSub1]
    simp only [P_1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hP1P0 : P_1 * P_0 = P_0 := by
    ext m₁ m₂
    simp only [Matrix.mul_apply, P_0, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have h := hP1_mul_psi i hi m₁
    calc
      ∑ m' : M, P_1 m₁ m' * (K (q₀, m') (0, i) * star (K (q₀, m₂) (0, i)))
          = (∑ m' : M, P_1 m₁ m' * K (q₀, m') (0, i)) * star (K (q₀, m₂) (0, i)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m' _; ring
      _ = K (q₀, m₁) (0, i) * star (K (q₀, m₂) (0, i)) := by rw [h]
  have hP0_herm : P_0.IsHermitian := by
    rw [Matrix.IsHermitian]; ext m₁ m₂
    simp only [Matrix.conjTranspose_apply, P_0, star_sum, star_mul', star_star, mul_comm]
  have hP1_herm : P_1.IsHermitian := by
    rw [Matrix.IsHermitian]; ext m₁ m₂
    simp only [Matrix.conjTranspose_apply, P_1, star_sum, star_mul', star_star, mul_comm]
  have hP0P1 : P_0 * P_1 = P_0 := by
    have h := congrArg Matrix.conjTranspose hP1P0
    rw [Matrix.conjTranspose_mul, hP0_herm.eq, hP1_herm.eq] at h; exact h
  have hOrth_psi (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      ∑ m : M, star (K (q₀, m) (0, i)) * K (q₀, m) (0, j) = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hKL (0, i)) (0, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single q₀] at h
    · simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using h
    · intro r _ hr'
      rcases hq_cases r with rfl | rfl
      · exact absurd rfl hr'
      · apply Finset.sum_eq_zero; intro m _
        rw [Matrix.conjTranspose_apply, hK_zero1 i hi m, star_zero, zero_mul]
    · simp
  have hOrth_phi (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      ∑ m : M, star (K (q₁, m) (1, i)) * K (q₁, m) (1, j) = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hKL (1, i)) (1, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single q₁] at h
    · simpa [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] using h
    · intro r _ hr'
      rcases hq_cases r with rfl | rfl
      · apply Finset.sum_eq_zero; intro m _
        rw [Matrix.conjTranspose_apply, hK_zero0 i hi m, star_zero, zero_mul]
      · exact absurd rfl hr'
    · simp
  have hP0_sq : P_0 * P_0 = P_0 := by
    ext m₁ m₂
    calc
      (P_0 * P_0) m₁ m₂
          = ∑ m' : M, ∑ i ∈ compSet H hH d, ∑ j ∈ compSet H hH d,
              K (q₀, m₁) (0, i) * star (K (q₀, m') (0, i)) * (K (q₀, m') (0, j) * star (K (q₀, m₂) (0, j))) := by
            rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro m' _
            simp only [P_0]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i ∈ compSet H hH d, ∑ j ∈ compSet H hH d,
            K (q₀, m₁) (0, i) * (∑ m' : M, star (K (q₀, m') (0, i)) * K (q₀, m') (0, j)) *
              star (K (q₀, m₂) (0, j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m' _; ring
      _ = P_0 m₁ m₂ := by
            apply Finset.sum_congr rfl; intro i hi
            rw [Finset.sum_eq_single i]
            · rw [hOrth_psi i i hi hi, if_pos rfl, mul_one]
            · intro j hj hji; rw [hOrth_psi i j hi hj, if_neg (Ne.symm hji), mul_zero, zero_mul]
            · intro h; exact absurd hi h
  have hP1_sq : P_1 * P_1 = P_1 := by
    ext m₁ m₂
    calc
      (P_1 * P_1) m₁ m₂
          = ∑ m' : M, ∑ i ∈ compSet H hH d, ∑ j ∈ compSet H hH d,
              K (q₁, m₁) (1, i) * star (K (q₁, m') (1, i)) * (K (q₁, m') (1, j) * star (K (q₁, m₂) (1, j))) := by
            rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro m' _
            simp only [P_1]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      _ = ∑ i ∈ compSet H hH d, ∑ j ∈ compSet H hH d,
            K (q₁, m₁) (1, i) * (∑ m' : M, star (K (q₁, m') (1, i)) * K (q₁, m') (1, j)) *
              star (K (q₁, m₂) (1, j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m' _; ring
      _ = P_1 m₁ m₂ := by
            apply Finset.sum_congr rfl; intro i hi
            rw [Finset.sum_eq_single i]
            · rw [hOrth_phi i i hi hi, if_pos rfl, mul_one]
            · intro j hj hji; rw [hOrth_phi i j hi hj, if_neg (Ne.symm hji), mul_zero, zero_mul]
            · intro h; exact absurd hi h
  have hTrP0 : P_0.trace = ((compSet H hH d).card : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, P_0]
    rw [Finset.sum_comm]
    have hEach : ∀ i ∈ compSet H hH d,
        ∑ m : M, K (q₀, m) (0, i) * star (K (q₀, m) (0, i)) = 1 := fun i hi => by
      simpa only [mul_comm] using hOrth_psi i i hi hi
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hTrP1 : P_1.trace = ((compSet H hH d).card : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, P_1]
    rw [Finset.sum_comm]
    have hEach : ∀ i ∈ compSet H hH d,
        ∑ m : M, K (q₁, m) (1, i) * star (K (q₁, m) (1, i)) = 1 := fun i hi => by
      simpa only [mul_comm] using hOrth_phi i i hi hi
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hP1_eq_P0 : P_1 = P_0 := by
    let D : CMatrix M M := P_1 - P_0
    have hDh : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hP1_herm.eq, hP0_herm.eq]
    have hTrD : (D * Dᴴ).trace = 0 := by
      rw [hDh.eq, show D * D = P_1 - P_0 by
        simp only [D, Matrix.sub_mul, Matrix.mul_sub, hP1_sq, hP1P0, hP0P1, hP0_sq]; abel,
        Matrix.trace_sub, hTrP1, hTrP0, sub_self]
    have hRe0 : ∑ m₁ : M, ∑ m₂ : M, Complex.normSq (D m₁ m₂) = 0 := by
      have h := congrArg Complex.re hTrD
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.zero_re] at h
      rw [← h]
      apply Finset.sum_congr rfl; intro m₁ _
      apply Finset.sum_congr rfl; intro m₂ _
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    ext m₁ m₂
    have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg (D x y))) |>.mp hRe0 m₁ (Finset.mem_univ m₁)
    have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (D m₁ y))
      |>.mp h1 m₂ (Finset.mem_univ m₂)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)
  -- Assemble `K * Qproj (compSet d) * Kᴴ = (1 : QMat) ⊗ₖ P_0` and `aᴴ * Qproj T * a = (1 : QMat) ⊗ₖ P_0`!
  have hK_proj : K * Qproj (compSet H hH d) * Kᴴ = (1 : QMat) ⊗ₖ P_0 := by
    ext ⟨r, m₁⟩ ⟨s, m₂⟩
    have hL : (K * Qproj (compSet H hH d) * Kᴴ) (r, m₁) (s, m₂) =
        ∑ a' : Qubit, ∑ i ∈ compSet H hH d, K (r, m₁) (a', i) * star (K (s, m₂) (a', i)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a' _
      have hMul (i : M) : (K * Qproj (compSet H hH d)) (r, m₁) (a', i) =
          if i ∈ compSet H hH d then K (r, m₁) (a', i) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a', Finset.sum_eq_single i]
        · by_cases hi : i ∈ compSet H hH d <;> simp [mediatorSupportProj, hi]
        · intro x _ hx; simp [mediatorSupportProj, hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
      simp_rw [hMul, Matrix.conjTranspose_apply, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hL, Fin.sum_univ_two]
    rcases hq_cases r with rfl | rfl <;> rcases hq_cases s with rfl | rfl
    · have h1 : ∑ i ∈ compSet H hH d, K (q₀, m₁) (1, i) * star (K (q₀, m₂) (1, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero0 i hi m₁, zero_mul])
      rw [h1, add_zero]; simp [P_0]
    · have h0 : ∑ i ∈ compSet H hH d, K (q₀, m₁) (0, i) * star (K (q₁, m₂) (0, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero1 i hi m₂, star_zero, mul_zero])
      have h1 : ∑ i ∈ compSet H hH d, K (q₀, m₁) (1, i) * star (K (q₁, m₂) (1, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero0 i hi m₁, zero_mul])
      rw [h0, h1, add_zero]; simp [hq_ne]
    · have h0 : ∑ i ∈ compSet H hH d, K (q₁, m₁) (0, i) * star (K (q₀, m₂) (0, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero1 i hi m₁, zero_mul])
      have h1 : ∑ i ∈ compSet H hH d, K (q₁, m₁) (1, i) * star (K (q₀, m₂) (1, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero0 i hi m₂, star_zero, mul_zero])
      rw [h0, h1, add_zero]; simp [hq_ne.symm]
    · have h0 : ∑ i ∈ compSet H hH d, K (q₁, m₁) (0, i) * star (K (q₁, m₂) (0, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero1 i hi m₁, zero_mul])
      rw [h0, zero_add]; simp [← hP1_eq_P0, P_1]
  have hK_eq_aTa : K * Qproj (compSet H hH d) * Kᴴ = aᴴ * Qproj T * a := by
    have hK_conj : Kᴴ = aᴴ * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
      rw [hK_def]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    calc
      K * Qproj (compSet H hH d) * Kᴴ
          = aᴴ * ((1 : QMat) ⊗ₖ P_b) * (a * Qproj (compSet H hH d) * aᴴ) * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
            rw [hK_def, hK_conj]; simp only [Matrix.mul_assoc]
      _ = aᴴ * (((1 : QMat) ⊗ₖ P_b) * Qproj S_m * ((1 : QMat) ⊗ₖ P_bᴴ)) * a := by
            rw [hMoveA]; simp only [Matrix.mul_assoc]
      _ = aᴴ * Qproj T * a := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
              phasePermMat_conj_proj π φ hφ S_m]
  -- Apply Module #169 `r3_g16_matching_commute_siteA_coord_proj_of_matching` to `aᴴ` and `T`!
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  have hMatchT : Matching H hH w T := by
    obtain ⟨u₁, v₁, u₂, v₂, ⟨h1, hs1, hw1⟩, ⟨h2, hs2, hw2⟩, hne12, hSmEq⟩ := hMatch
    obtain ⟨_, _, ξ', hξ'Sign, hEdge'⟩ :=
      r3_g16_phase_uniform_bob_signed_edge_const ctx H hH hDiag hNe hKern hSlice hr
        a b ha hb hA π U_B φ hUB hφ hb_eq
    have hCompMap (x : M) :
        compSet H hH (compOf H hH (π x)) = (compSet H hH (compOf H hH x)).map π.toEmbedding :=
      (compSet_map_edge_permutation H hH π hGraph x).symm
    have hEdgeW (x y : M) (hxy : H x y * H y x = w) : H (π x) (π y) * H (π y) (π x) = w := by
      have h1' := hEdge' x y; have h2' := hEdge' y x
      have hSq : ξ' * ξ' = 1 := by rcases hξ'Sign with rfl | rfl <;> norm_num
      have hP : (star (φ x) * φ y * H (π x) (π y)) * (star (φ y) * φ x * H (π y) (π x)) =
          (ξ' * H x y) * (ξ' * H y x) := by rw [h1', h2']
      have hL : (star (φ x) * φ y * H (π x) (π y)) * (star (φ y) * φ x * H (π y) (π x)) =
          H (π x) (π y) * H (π y) (π x) := by
        calc _ = (φ x * star (φ x)) * (φ y * star (φ y)) * (H (π x) (π y) * H (π y) (π x)) := by ring
          _ = H (π x) (π y) * H (π y) (π x) := by rw [hφ x, hφ y]; ring
      have hR : (ξ' * H x y) * (ξ' * H y x) = w := by
        calc _ = (ξ' * ξ') * (H x y * H y x) := by ring
          _ = w := by rw [hSq, hxy, one_mul]
      rw [hL, hR] at hP; exact hP
    refine ⟨π u₁, π v₁, π u₂, π v₂,
      ⟨(hGraph u₁ v₁).mpr h1, by rw [hCompMap u₁, hs1]; simp, hEdgeW u₁ v₁ hw1⟩,
      ⟨(hGraph u₂ v₂).mpr h2, by rw [hCompMap u₂, hs2]; simp, hEdgeW u₂ v₂ hw2⟩,
      ?_, ?_⟩
    · intro hEq
      have hMem : π u₁ ∈ ({π u₂, π v₂} : Finset M) := by
        have h2s : compSet H hH (compOf H hH (π u₂)) = {π u₂, π v₂} := by rw [hCompMap u₂, hs2]; simp
        rw [← h2s, ← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rcases Finset.mem_insert.mp hMem with h | h
      · exact hne12 (congrArg (compOf H hH) (π.injective h))
      · have hEqv : u₁ = v₂ := π.injective (Finset.mem_singleton.mp h)
        have hcv : compOf H hH v₂ = compOf H hH u₂ := by
          have : v₂ ∈ compSet H hH (compOf H hH u₂) := by rw [hs2]; simp
          exact (Finset.mem_filter.mp this).2
        exact hne12 (hEqv ▸ hcv)
    · simp only [T, hSmEq, Finset.map_union, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
  have haTa_comm : aᴴ * Qproj T * aᴴᴴ = (1 : QMat) ⊗ₖ P_0 := by
    rw [Matrix.conjTranspose_conjTranspose, ← hK_eq_aTa, hK_proj]
  obtain ⟨U, hUcard, hUclosed, hP0_U, haTa_U⟩ :=
    r3_g16_matching_commute_siteA_coord_proj_of_matching ctx H hH hDiag hNe hKern hSlice hr
      d hd aᴴ ha' hA' w T hMatchT P_0 haTa_comm
  rw [Matrix.conjTranspose_conjTranspose] at haTa_U
  have hK_U : K * Qproj (compSet H hH d) * Kᴴ = Qproj U := hK_eq_aTa.trans haTa_U
  have hW3_U : W₃ * Wproj (compSet H hH d) * W₃ᴴ = Wproj U := by
    have hV_unit (i : M) : (φ i • U_B)ᴴ * (φ i • U_B) = 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUB, mul_comm, hφ i, one_smul]
    have hB_Sm : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj T :=
      bob_projector_transport ctx b hb π (fun i => φ i • U_B) hb_eq S_m
    have hA_W : localLiftA a * Wproj (compSet H hH d) * (localLiftA a)ᴴ = Wproj S_m :=
      whole_siteA_transport a _ _ hMoveA
    have hA'_W : (localLiftA a)ᴴ * Wproj T * localLiftA a = Wproj U := by
      have h0 : localLiftA aᴴ * Wproj T * (localLiftA aᴴ)ᴴ = Wproj U :=
        whole_siteA_transport aᴴ _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact haTa_U)
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose a] at h0
      simpa only [Matrix.conjTranspose_conjTranspose] using h0
    calc
      W₃ * Wproj (compSet H hH d) * W₃ᴴ
          = (localLiftA a)ᴴ * (localLiftB b * (localLiftA a * Wproj (compSet H hH d) * (localLiftA a)ᴴ) *
              (localLiftB b)ᴴ) * localLiftA a := by
            simp only [W₃, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (localLiftA a)ᴴ * Wproj T * localLiftA a := by rw [hA_W, hB_Sm]
      _ = Wproj U := hA'_W
  exact ⟨ξ, U, hξSign, hUcard, hUclosed, hKZ, haTa_U, hK_U, hW3_U⟩

private lemma compressedEffect_of_localLiftA (Y : Gate) (W : WMat) (m : M)
    (hRed : reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat))
    (hEq : Wᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * W = localLiftA Y) :
    ∀ i j : M, compressedEffect ctx.ω.matrix W m i j =
      (1 / 2 : ℂ) * (Y (0, i) (0, j) + Y (1, i) (1, j)) := by
  intro i j
  unfold compressedEffect
  rw [hEq]
  have hSum : ∑ p : Path, ∑ q : Path,
      ctx.ω.matrix p q * localLiftA Y (q, i) (p, j) =
      ∑ a1 : Qubit, ∑ a2 : Qubit, reducedA_r3 ctx.ω.matrix a1 a2 * Y (a2, i) (a1, j) := by
    simp only [Fintype.sum_prod_type, reducedA_r3]
    apply Finset.sum_congr rfl; intro a1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b1 _
    rw [Finset.sum_eq_single b1]
    · simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
    · intro b2 _ hb2; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb2]
    · simp
  rw [hSum, hRed]
  simp [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply]
  ring

private lemma two_dim_orth_card_le_two {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u v : ι → ℂ)
    (hOrth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i * star (u j) + v i * star (v j) = 0)
    (hNz : ∀ i ∈ S, u i ≠ 0 ∨ v i ≠ 0) :
    S.card ≤ 2 := by
  by_contra hGt
  push_neg at hGt
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hGt
  have hPos (i : ι) (hi : i ∈ S) : 0 < Complex.normSq (u i) + Complex.normSq (v i) := by
    rcases hNz i hi with hu | hv
    · linarith [Complex.normSq_pos.mpr hu, Complex.normSq_nonneg (v i)]
    · linarith [Complex.normSq_nonneg (u i), Complex.normSq_pos.mpr hv]
  let Δ : ℂ := u i₁ * v i₂ - v i₁ * u i₂
  have hLag : Complex.normSq Δ + Complex.normSq (u i₁ * star (u i₂) + v i₁ * star (v i₂)) =
      (Complex.normSq (u i₁) + Complex.normSq (v i₁)) *
      (Complex.normSq (u i₂) + Complex.normSq (v i₂)) := by
    simp only [Δ, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hOrth i₁ hi₁ i₂ hi₂ h12, Complex.normSq_zero, add_zero] at hLag
  have hΔ_ne : Δ ≠ 0 := by
    intro h0; rw [h0, Complex.normSq_zero] at hLag
    have hProd : 0 < (Complex.normSq (u i₁) + Complex.normSq (v i₁)) *
        (Complex.normSq (u i₂) + Complex.normSq (v i₂)) := mul_pos (hPos i₁ hi₁) (hPos i₂ hi₂)
    linarith
  have ho31 : u i₁ * star (u i₃) + v i₁ * star (v i₃) = 0 := hOrth i₁ hi₁ i₃ hi₃ h13
  have ho32 : u i₂ * star (u i₃) + v i₂ * star (v i₃) = 0 := hOrth i₂ hi₂ i₃ hi₃ h23
  have hu3 : Δ * star (u i₃) = 0 := by
    calc Δ * star (u i₃) = v i₂ * (u i₁ * star (u i₃) + v i₁ * star (v i₃)) -
          v i₁ * (u i₂ * star (u i₃) + v i₂ * star (v i₃)) := by simp only [Δ]; ring
      _ = 0 := by rw [ho31, ho32]; ring
  have hv3 : Δ * star (v i₃) = 0 := by
    calc Δ * star (v i₃) = u i₁ * (u i₂ * star (u i₃) + v i₂ * star (v i₃)) -
          u i₂ * (u i₁ * star (u i₃) + v i₁ * star (v i₃)) := by simp only [Δ]; ring
      _ = 0 := by rw [ho31, ho32]; ring
  have hu3' : u i₃ = 0 := star_eq_zero.mp ((mul_eq_zero.mp hu3).resolve_left hΔ_ne)
  have hv3' : v i₃ = 0 := star_eq_zero.mp ((mul_eq_zero.mp hv3).resolve_left hΔ_ne)
  rcases hNz i₃ hi₃ with hu | hv
  · exact hu hu3'
  · exact hv hv3'

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma graphAdj_elim {u v : M} (h : graphAdj H u v) : u ≠ v ∧ H u v ≠ 0 := h

include hH hDiag hNe hKern hSlice hr in
/-- **Step 5 — `b₁ = 0`, Monomial `K` on `compSet d`, Constant `d_k`, Connected `U = compSet e`, & `AliceOrbit` Return:**
Completes the `W₃ → AliceOrbit` bridge for every matching image `S_m = a(compSet d)` and every
admitted phase-uniform monomial Bob gate `b`: proves `b₁ = 0` via the 2D-orthogonality
`supp_m.card ≤ 2` and `H_d² = w I_d` degree contradiction, deduces `K` is monomial on `compSet d`
from `W₃ᴴ` outside-edge diagonality, forces constant relative phase `μ i = μ j` via
`K * (aᴴ (pauliVec v ⊗ 1_M) a) * Kᴴ = aᴴ (pauliVec v ⊗ 1_M) a`, proves `U` is connected, and
returns `AliceOrbit ctx H hH (S_m.map π.toEmbedding)` via Module #174
`r3_g16_aliceOrbit_of_connected_coord_target`! -/
theorem r3_g16_phase_uniform_bob_K_b1_zero_and_connected
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (S_m : Finset M) (w : ℂ) (hMatch : Matching H hH w S_m)
    (hMoveA : a * Qproj (compSet H hH d) * aᴴ = Qproj S_m)
    (π : M ≃ M) (U_B : QMat) (φ : M → ℂ)
    (hUB : U_Bᴴ * U_B = 1) (hφ : ∀ i, φ i * star (φ i) = 1)
    (hb_eq : ∀ p j q i, b (p, j) (q, i) = if j = π i then (φ i • U_B) p q else 0) :
    AliceOrbit ctx H hH (S_m.map π.toEmbedding) := by
  set P_b : CMatrix M M := phasePermMat π φ with hPb_def
  set K : Gate := aᴴ * ((1 : QMat) ⊗ₖ P_b) * a with hK_def
  set W₃ : WMat := (localLiftA a)ᴴ * localLiftB b * localLiftA a with hW3_def
  set T : Finset M := S_m.map π.toEmbedding with hT_def
  obtain ⟨ξ, U, hξSign, hUcard, hUclosed, hKZ, haTa_U, hK_U, hW3_U⟩ :=
    r3_g16_phase_uniform_bob_matching_coord_proj ctx H hH hDiag hNe hKern hSlice hr
      d hd a b ha hb hA S_m w hMatch hMoveA π U_B φ hUB hφ hb_eq
  rw [← hPb_def, ← hK_def] at hKZ hK_U
  rw [← hW3_def] at hW3_U
  rw [← hT_def] at haTa_U
  -- Case 1: `U = compSet d` immediately yields `AliceOrbit ctx H hH T` via `a`!
  by_cases hUeqD : U = compSet H hH d
  · have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
    refine ⟨d, hd, a, ha, ?_⟩
    rw [hUeqD] at haTa_U
    have h1 := congrArg (fun Z : Gate => a * Z * aᴴ) haTa_U
    dsimp only at h1
    rw [show a * (aᴴ * Qproj T * a) * aᴴ = Qproj T by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]] at h1
    exact h1.symm
  -- Case 2: `U ≠ compSet d` ⇒ `Disjoint U (compSet d)`!
  obtain ⟨hW3_mem, hKL, hKR, _, hBK, _, hCE_fwd, hCE_rev⟩ :=
    r3_g16_phase_uniform_bob_K_obs_in_L ctx H hDiag hNe hKern hSlice a b ha hb π U_B φ hUB hφ hb_eq
  rw [← hPb_def, ← hK_def] at hKL hKR hBK hCE_fwd hCE_rev
  rw [← hW3_def] at hW3_mem hCE_fwd hCE_rev
  have hB_Sm : localLiftB b * Wproj S_m * (localLiftB b)ᴴ = Wproj T :=
    bob_projector_transport ctx b hb π (fun i => φ i • U_B) hb_eq S_m
  obtain ⟨cK_fwd, ε_fwd, hcK_ne, hε_fwd, hd4, hRed, _⟩ :=
    w3_conjugate_Kc_eq ctx H hH hDiag hNe hKern hSlice hr d hd a b ha hb hA S_m T U
      hMoveA hB_Sm (by rw [← hW3_def]; exact hW3_U)
  have hDisjUD : Disjoint U (compSet H hH d) := by
    rw [Finset.disjoint_left]
    intro x hxU hxD
    have hSub : compSet H hH d ⊆ U := by
      intro y hyD
      have hPath := (compOf_eq_iff H hH x y).mp ((Finset.mem_filter.mp hxD).2.trans (Finset.mem_filter.mp hyD).2.symm)
      clear hyD
      induction hPath with
      | refl => exact hxU
      | @tail p q _ hpq ih =>
        have hHpq : H p q ≠ 0 := (graphAdj_elim H hpq).2
        by_contra hqNot
        exact hHpq (hUclosed p ih q hqNot)
    exact hUeqD (Finset.eq_of_subset_of_card_le hSub (by rw [hd4, hUcard])).symm
  -- Extract `q₀, q₁` and `K (q₁, m) (0, i) = 0`, `K (q₀, m) (1, i) = 0` on `compSet d`
  have hneg1 : (-1 : ℂ) ≠ 1 := by norm_num
  let q₀ : Qubit := if ξ = 1 then 0 else 1
  let q₁ : Qubit := if ξ = 1 then 1 else 0
  have hq0_Z : pauliZ q₀ q₀ = ξ := by rcases hξSign with rfl | rfl <;> simp [q₀, hneg1, pauliZ]
  have hq1_Z : pauliZ q₁ q₁ = -ξ := by rcases hξSign with rfl | rfl <;> simp [q₁, hneg1, pauliZ]
  have hq_ne : q₀ ≠ q₁ := by rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1]
  have hq_cases (r : Qubit) : r = q₀ ∨ r = q₁ := by
    rcases hξSign with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;> simp [q₀, q₁, hneg1]
  have hK_inter : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) =
      ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d))) := by
    have h1 := congrArg (fun Z : Gate => K * Z) hKZ
    dsimp only at h1; rw [Matrix.mul_smul] at h1
    have hL : K * (Kᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) := by
      calc _ = (K * Kᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hKR, Matrix.one_mul]
    rw [hL] at h1; exact h1
  have hK_zero1 (i : M) (hi : i ∈ compSet H hH d) (m : M) : K (q₁, m) (0, i) = 0 := by
    have h := congrFun (congrFun hK_inter (q₁, m)) (0, i)
    have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) (q₁, m) (0, i) =
        (-ξ) * K (q₁, m) (0, i) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, hi, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, if_true, mul_one]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁, Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, hq1_Z]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases hq_cases r with rfl | rfl
          · have hPZ : pauliZ q₁ q₀ = 0 := by rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1, pauliZ]
            simp [Matrix.kroneckerMap_apply, hPZ]
          · exact absurd rfl hr'
        · simp
      · intro k _ hk; simp [mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
      · simp
    have hR : (ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)))) (q₁, m) (0, i) =
        ξ * K (q₁, m) (0, i) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single i]
      · simp [Matrix.kroneckerMap_apply, pauliZ, mediatorSupportProj, hi]
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        rcases qubit_cases r with rfl | rfl
        · exact absurd rfl hr'
        · simp [Matrix.kroneckerMap_apply, pauliZ]
      · simp
    rw [hL, hR] at h
    have h2 : (2 * ξ) * K (q₁, m) (0, i) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by rcases hξSign with rfl | rfl <;> norm_num)
  have hK_zero0 (i : M) (hi : i ∈ compSet H hH d) (m : M) : K (q₀, m) (1, i) = 0 := by
    have h := congrFun (congrFun hK_inter (q₀, m)) (1, i)
    have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K * Qproj (compSet H hH d)) (q₀, m) (1, i) =
        ξ * K (q₀, m) (1, i) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, hi, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, if_true, mul_one]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀, Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, hq0_Z]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases hq_cases r with rfl | rfl
          · exact absurd rfl hr'
          · have hPZ : pauliZ q₀ q₁ = 0 := by rcases hξSign with rfl | rfl <;> simp [q₀, q₁, hneg1, pauliZ]
            simp [Matrix.kroneckerMap_apply, hPZ]
        · simp
      · intro k _ hk; simp [mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr']
      · simp
    have hR : (ξ • (K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)))) (q₀, m) (1, i) =
        (-ξ) * K (q₀, m) (1, i) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply, Matrix.cons_val_one,
          mediatorSupportProj, Matrix.diagonal_apply_eq, hi, if_true]
        simp
      · intro k _ hk; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
        rcases qubit_cases r with rfl | rfl
        · simp [Matrix.kroneckerMap_apply, pauliZ]
        · exact absurd rfl hr'
      · simp
    rw [hL, hR] at h
    have h2 : (2 * ξ) * K (q₀, m) (1, i) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by rcases hξSign with rfl | rfl <;> norm_num)
  -- `K * Qproj (compSet d) * Kᴴ = Qproj U` gives `∑ i ∈ compSet d, ψ i m₁ * star (ψ i m₂) = δ_{m₁, m₂} 1_{m₁ ∈ U}`!
  have hSumPsiU (m₁ m₂ : M) :
      ∑ i ∈ compSet H hH d, K (q₀, m₁) (0, i) * star (K (q₀, m₂) (0, i)) =
      if m₁ = m₂ ∧ m₁ ∈ U then 1 else 0 := by
    have h := congrFun (congrFun hK_U (q₀, m₁)) (q₀, m₂)
    have hL : (K * Qproj (compSet H hH d) * Kᴴ) (q₀, m₁) (q₀, m₂) =
        ∑ i ∈ compSet H hH d, K (q₀, m₁) (0, i) * star (K (q₀, m₂) (0, i)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hMul (r : Qubit) (i : M) : (K * Qproj (compSet H hH d)) (q₀, m₁) (r, i) =
          if i ∈ compSet H hH d then K (q₀, m₁) (r, i) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, Finset.sum_eq_single i]
        · by_cases hi : i ∈ compSet H hH d <;> simp [mediatorSupportProj, hi]
        · intro x _ hx; simp [mediatorSupportProj, hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
      simp_rw [hMul, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have h1 : ∑ i ∈ compSet H hH d, K (q₀, m₁) (1, i) * star (K (q₀, m₂) (1, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero0 i hi m₁, zero_mul])
      rw [h1, add_zero]
    rw [hL] at h
    rw [h]
    by_cases hm : m₁ = m₂
    · subst hm; by_cases hu : m₁ ∈ U <;> simp [mediatorSupportProj, hu]
    · simp [mediatorSupportProj, hm]
  have hSumPhiU (m₁ m₂ : M) :
      ∑ i ∈ compSet H hH d, K (q₁, m₁) (1, i) * star (K (q₁, m₂) (1, i)) =
      if m₁ = m₂ ∧ m₁ ∈ U then 1 else 0 := by
    have h := congrFun (congrFun hK_U (q₁, m₁)) (q₁, m₂)
    have hL : (K * Qproj (compSet H hH d) * Kᴴ) (q₁, m₁) (q₁, m₂) =
        ∑ i ∈ compSet H hH d, K (q₁, m₁) (1, i) * star (K (q₁, m₂) (1, i)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hMul (r : Qubit) (i : M) : (K * Qproj (compSet H hH d)) (q₁, m₁) (r, i) =
          if i ∈ compSet H hH d then K (q₁, m₁) (r, i) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, Finset.sum_eq_single i]
        · by_cases hi : i ∈ compSet H hH d <;> simp [mediatorSupportProj, hi]
        · intro x _ hx; simp [mediatorSupportProj, hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
      simp_rw [hMul, Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have h0 : ∑ i ∈ compSet H hH d, K (q₁, m₁) (0, i) * star (K (q₁, m₂) (0, i)) = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hK_zero1 i hi m₁, zero_mul])
      rw [h0, zero_add]
    rw [hL] at h
    rw [h]
    by_cases hm : m₁ = m₂
    · subst hm; by_cases hu : m₁ ∈ U <;> simp [mediatorSupportProj, hu]
    · simp [mediatorSupportProj, hm]
  have hPsi_out (i : M) (hi : i ∈ compSet H hH d) (m : M) (hm : m ∉ U) : K (q₀, m) (0, i) = 0 := by
    have h := congrArg Complex.re (hSumPsiU m m)
    simp only [hm, and_false, if_false, Complex.zero_re, Complex.re_sum] at h
    have hRe : ∑ j ∈ compSet H hH d, Complex.normSq (K (q₀, m) (0, j)) = 0 := by
      rw [← h]; apply Finset.sum_congr rfl; intro j _
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _) |>.mp hRe i hi
    exact Complex.normSq_eq_zero.mp h0
  -- Extract `M_ov i j = (if i = j then μ i else 0) + b₁ * H i j` from `hBK (Matrix.single q₀ q₁ 1)`!
  obtain ⟨μ, b₁, hMov_L⟩ := hBK (Matrix.single q₀ q₁ (1 : ℂ))
  have hMov_eq (i j : M) :
      ∑ m : M, star (K (q₀, m) (0, i)) * K (q₁, m) (1, j) =
      (if i = j then μ i else 0) + b₁ * H i j := by
    have h0 := congrFun (congrFun hMov_L i) j
    have hLHS : (Kᴴ * (Matrix.single q₀ q₁ (1 : ℂ) ⊗ₖ (1 : CMatrix M M)) * K) (0, i) (1, j) =
        ∑ m : M, star (K (q₀, m) (0, i)) * K (q₁, m) (1, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁]
      · apply Finset.sum_congr rfl; intro m _
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀, Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Ne.symm hp]
        · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro m _
        have hZ : (Kᴴ * (Matrix.single q₀ q₁ (1 : ℂ) ⊗ₖ (1 : CMatrix M M))) (0, i) (p, m) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Ne.symm hp]
        rw [hZ, zero_mul]
      · simp
    rw [hLHS] at h0
    simpa [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] using h0
  -- Prove `b₁ = 0` via 2D-orthogonality `supp_m.card ≤ 2` & `H_d² = w I_d`!
  have hb1_zero : b₁ = 0 := by
    by_contra hb1_ne
    obtain ⟨m0, hm0U⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let u_m : M → ℂ := fun i => star (K (q₀, m0) (0, i))
    let v_m : M → ℂ := fun i => star (K (q₁, m0) (1, i))
    -- 1. `compressedEffect ω W₃ m0 i j = (1/2) * (u_m i * star (u_m j) + v_m i * star (v_m j))` on `compSet d`
    have hCE_uv (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
        compressedEffect ctx.ω.matrix W₃ m0 i j =
        (1 / 2 : ℂ) * (u_m i * star (u_m j) + v_m i * star (v_m j)) := by
      rw [compressedEffect_of_localLiftA ctx (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m0 m0 (1 : ℂ)) * K)
        W₃ m0 hRed (hCE_fwd m0) i j]
      have hEntry (a' : Qubit) :
          (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m0 m0 (1 : ℂ)) * K) (a', i) (a', j) =
          ∑ r : Qubit, star (K (r, m0) (a', i)) * K (r, m0) (a', j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single m0]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, Finset.sum_eq_single m0]
          · simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
          · simp
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
          · simp
        · intro x _ hx
          have hZ : (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m0 m0 (1 : ℂ))) (a', i) (r, x) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro y _
            simp [Matrix.kroneckerMap_apply, Ne.symm hx]
          rw [hZ, zero_mul]
        · simp
      rw [hEntry 0, hEntry 1]
      have h0 : ∑ r : Qubit, star (K (r, m0) (0, i)) * K (r, m0) (0, j) = u_m i * star (u_m j) := by
        rw [Finset.sum_eq_single q₀]
        · simp [u_m]
        · intro r _ hr'; rcases hq_cases r with rfl | rfl
          · exact absurd rfl hr'
          · rw [hK_zero1 i hi m0, star_zero, zero_mul]
        · simp
      have h1 : ∑ r : Qubit, star (K (r, m0) (1, i)) * K (r, m0) (1, j) = v_m i * star (v_m j) := by
        rw [Finset.sum_eq_single q₁]
        · simp [v_m]
        · intro r _ hr'; rcases hq_cases r with rfl | rfl
          · rw [hK_zero0 i hi m0, star_zero, zero_mul]
          · exact absurd rfl hr'
        · simp
      rw [h0, h1]
    -- 2. By Section 1 `r3_g16_w3_compressedEffect_diagonal_uncond`, `(u_m i, v_m i)` are pairwise orthogonal on `compSet d`!
    have hDiagM0 := (r3_g16_w3_compressedEffect_diagonal_uncond ctx H hH hDiag hNe hKern
      d hd a b ha hb S_m w hMatch U (by rw [← hW3_def]; exact hW3_U) m0 hm0U).2.2
    rw [← hW3_def] at hDiagM0
    have hOrthUV (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (hij : i ≠ j) :
        u_m i * star (u_m j) + v_m i * star (v_m j) = 0 := by
      have h0 := congrFun (congrFun hDiagM0 i) j
      rw [Matrix.diagonal_apply_ne _ hij, hCE_uv i j hi hj] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    -- 3. `supp_m := {i ∈ compSet d | u_m i ≠ 0 ∨ v_m i ≠ 0}` has `card ≤ 2`!
    let supp_m : Finset M := (compSet H hH d).filter (fun i => u_m i ≠ 0 ∨ v_m i ≠ 0)
    have hSuppCard : supp_m.card ≤ 2 :=
      two_dim_orth_card_le_two supp_m u_m v_m
        (fun i hi j hj hij => hOrthUV i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij)
        (fun i hi => (Finset.mem_filter.mp hi).2)
    -- Pick two distinct elements `p, q ∈ compSet d` covering `supp_m`!
    have hCover : ∃ p q : M, p ∈ compSet H hH d ∧ q ∈ compSet H hH d ∧ p ≠ q ∧
        ∀ r ∈ compSet H hH d, r ≠ p → r ≠ q → u_m r = 0 ∧ v_m r = 0 := by
      have hExt : ∃ S2 : Finset M, supp_m ⊆ S2 ∧ S2 ⊆ compSet H hH d ∧ S2.card = 2 := by
        have hSub : supp_m ⊆ compSet H hH d := Finset.filter_subset _ _
        have hLe : 2 ≤ (compSet H hH d).card := by omega
        obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (n := 2 - supp_m.card)
          (s := compSet H hH d \ supp_m) (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]; omega)
        refine ⟨supp_m ∪ S2, Finset.subset_union_left,
          Finset.union_subset hSub (hS2sub.trans Finset.sdiff_subset), ?_⟩
        rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hS2sub), hS2card]; omega
      obtain ⟨S2, hSubS2, hS2D, hS2card⟩ := hExt
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hS2card
      refine ⟨p, q, hS2D (by simp), hS2D (by simp), hpq, fun r hr hrp hrq => ?_⟩
      have hrNot : r ∉ supp_m := fun h => by
        have := hSubS2 h; rcases Finset.mem_insert.mp this with rfl | h'
        · exact hrp rfl
        · exact hrq (Finset.mem_singleton.mp h')
      simp only [supp_m, Finset.mem_filter, hr, true_and, not_or, not_not] at hrNot
      exact hrNot
    obtain ⟨p, q, hpD, hqD, hpq, hOutPQ⟩ := hCover
    -- 4. Compute `v_m r = ∑ i ∈ compSet d, star (M_ov i r) * u_m i` for `r ∈ compSet d`!
    have hVm_eq (r : M) (hrD : r ∈ compSet H hH d) :
        v_m r = star (μ r) * u_m r + star b₁ * (H r p * u_m p + H r q * u_m q) := by
      have h1 : ∑ i ∈ compSet H hH d, star (∑ m : M, star (K (q₀, m) (0, i)) * K (q₁, m) (1, r)) * u_m i =
          v_m r := by
        have hSwap : ∑ i ∈ compSet H hH d, star (∑ m : M, star (K (q₀, m) (0, i)) * K (q₁, m) (1, r)) * u_m i =
            ∑ m : M, (∑ i ∈ compSet H hH d, K (q₀, m) (0, i) * star (K (q₀, m0) (0, i))) *
              star (K (q₁, m) (1, r)) := by
          simp_rw [star_sum, star_mul', star_star, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro i _; simp only [u_m]; ring
        rw [hSwap]
        simp_rw [hSumPsiU]
        rw [Finset.sum_eq_single m0]
        · simp [hm0U, v_m]
        · intro m _ hm; simp [hm]
        · simp
      rw [← h1]
      have hPQsub : ({p, q} : Finset M) ⊆ compSet H hH d := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hpD
        · rw [Finset.mem_singleton.mp hx']; exact hqD
      have hSumPQ : ∑ i ∈ compSet H hH d, star ((if i = r then μ i else 0) + b₁ * H i r) * u_m i =
          star (μ r) * u_m r + star b₁ * (H r p * u_m p + H r q * u_m q) := by
        simp_rw [star_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single r]
          · simp
          · intro i _ hir; simp [hir]
          · intro h; exact absurd hrD h
        · have hSplit : ∑ i ∈ compSet H hH d, star (b₁ * H i r) * u_m i =
              ∑ i ∈ ({p, q} : Finset M), star (b₁ * H i r) * u_m i := by
            symm; apply Finset.sum_subset hPQsub
            intro i hiD hiNot
            have hip : i ≠ p := fun h => hiNot (by simp [h])
            have hiq : i ≠ q := fun h => hiNot (by simp [h])
            rw [(hOutPQ i hiD hip hiq).1, mul_zero]
          rw [hSplit, Finset.sum_pair hpq]
          have hHp : star (H p r) = H r p := (congrFun (congrFun hH.eq r) p)
          have hHq : star (H q r) = H r q := (congrFun (congrFun hH.eq r) q)
          simp only [star_mul', hHp, hHq]; ring
      conv_lhs => arg 2; ext i; rw [hMov_eq i r]
      exact hSumPQ
    have hPQsub : ({p, q} : Finset M) ⊆ compSet H hH d := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hpD
      · rw [Finset.mem_singleton.mp hx']; exact hqD
    -- 5. Hence `(H_d u_m) r = 0` for all `r ∈ compSet d \ {p, q}` ⇒ `|H p q|² = w_d = ∑_r |H p r|²`!
    have hNormUm : Complex.normSq (u_m p) + Complex.normSq (u_m q) = 1 := by
      have h := congrArg Complex.re (hSumPsiU m0 m0)
      simp only [hm0U, and_self, if_true, Complex.one_re, Complex.re_sum] at h
      have hSplit : ∑ i ∈ compSet H hH d, Complex.normSq (u_m i) =
          Complex.normSq (u_m p) + Complex.normSq (u_m q) := by
        have hSub : ∑ i ∈ compSet H hH d, Complex.normSq (u_m i) =
            ∑ i ∈ ({p, q} : Finset M), Complex.normSq (u_m i) := by
          symm; apply Finset.sum_subset hPQsub
          intro i hiD hiNot
          have hip : i ≠ p := fun h => hiNot (by simp [h])
          have hiq : i ≠ q := fun h => hiNot (by simp [h])
          rw [(hOutPQ i hiD hip hiq).1, Complex.normSq_zero]
        rw [hSub, Finset.sum_pair hpq]
      rw [← hSplit, ← h]
      apply Finset.sum_congr rfl; intro i _
      simp only [u_m, Complex.star_def, Complex.normSq_conj, Complex.mul_conj, Complex.ofReal_re]
    have hHd_out (r : M) (hrD : r ∈ compSet H hH d) (hrp : r ≠ p) (hrq : r ≠ q) :
        H r p * u_m p + H r q * u_m q = 0 := by
      have h0 := hVm_eq r hrD
      rw [(hOutPQ r hrD hrp hrq).1, (hOutPQ r hrD hrp hrq).2, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (star_ne_zero.mpr hb1_ne)
    -- Compute `∑ r ∈ compSet d, |H r p * u_m p + H r q * u_m q|²` in two ways!
    have hWay1 : ∑ r ∈ compSet H hH d, Complex.normSq (H r p * u_m p + H r q * u_m q) =
        Complex.normSq (H p q) := by
      have hSub : ∑ r ∈ compSet H hH d, Complex.normSq (H r p * u_m p + H r q * u_m q) =
          ∑ r ∈ ({p, q} : Finset M), Complex.normSq (H r p * u_m p + H r q * u_m q) := by
        symm; apply Finset.sum_subset hPQsub
        intro r hrD hrNot
        have hrp : r ≠ p := fun h => hrNot (by simp [h])
        have hrq : r ≠ q := fun h => hrNot (by simp [h])
        rw [hHd_out r hrD hrp hrq, Complex.normSq_zero]
      rw [hSub, Finset.sum_pair hpq, hDiag p, hDiag q, zero_mul, zero_mul, zero_add, add_zero,
        map_mul, map_mul, show Complex.normSq (H q p) = Complex.normSq (H p q) by
          rw [show H q p = star (H p q) from (congrFun (congrFun hH.eq q) p).symm,
            Complex.star_def, Complex.normSq_conj]]
      calc Complex.normSq (H p q) * Complex.normSq (u_m q) + Complex.normSq (H p q) * Complex.normSq (u_m p)
          = Complex.normSq (H p q) * (Complex.normSq (u_m p) + Complex.normSq (u_m q)) := by ring
        _ = Complex.normSq (H p q) := by rw [hNormUm, mul_one]
    -- Way 2: From `r3_g16_comp_structure`, `H_d² = w_d • I_d` on `compSet d`!
    obtain ⟨_, _, cK_s, _, _, _, _, _, _, _, _, _, _, _, _, _, hSqD, _, _, _, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
    have hHd_sq (x y : M) (hx : x ∈ compSet H hH d) (hy : y ∈ compSet H hH d) :
        ∑ r ∈ compSet H hH d, H x r * H r y =
        if x = y then ((largeWeight H hH d p).re : ℂ) else 0 := by
      have hcSq_ne : (((cK_s / 2 : ℝ) : ℂ) ^ 2) ≠ 0 := by
        have hAt := congrFun (congrFun hSqD p) p
        have hpd : compOf H hH p = d := (Finset.mem_filter.mp hpD).2
        simp only [Matrix.mul_apply, Matrix.diagonal_apply_eq, hpd, true_and, and_true, if_true] at hAt
        intro hz
        have h0 : ∑ k : M, (if compOf H hH k = d then ((cK_s / 2 : ℝ) : ℂ) * H p k else 0) *
            (if compOf H hH k = d then ((cK_s / 2 : ℝ) : ℂ) * H k p else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : compOf H hH k = d
          · simp only [hk, if_true]
            calc ((cK_s / 2 : ℝ) : ℂ) * H p k * (((cK_s / 2 : ℝ) : ℂ) * H k p)
                = (((cK_s / 2 : ℝ) : ℂ) ^ 2) * (H p k * H k p) := by ring
              _ = 0 := by rw [hz, zero_mul]
          · simp [hk]
        rw [h0] at hAt; exact zero_ne_one hAt
      have hMulAt (u v : M) (hu : u ∈ compSet H hH d) (hv : v ∈ compSet H hH d) :
          (((cK_s / 2 : ℝ) : ℂ) ^ 2) * ∑ r ∈ compSet H hH d, H u r * H r v =
          if u = v then 1 else 0 := by
        have hAt := congrFun (congrFun hSqD u) v
        have hud : compOf H hH u = d := (Finset.mem_filter.mp hu).2
        have hvd : compOf H hH v = d := (Finset.mem_filter.mp hv).2
        rw [Matrix.mul_apply] at hAt
        have hLHS : ∑ k : M,
            (if compOf H hH u = d ∧ compOf H hH k = d then ((cK_s / 2 : ℝ) : ℂ) * H u k else 0) *
            (if compOf H hH k = d ∧ compOf H hH v = d then ((cK_s / 2 : ℝ) : ℂ) * H k v else 0) =
            (((cK_s / 2 : ℝ) : ℂ) ^ 2) * ∑ r ∈ compSet H hH d, H u r * H r v := by
          rw [Finset.mul_sum]
          have hSub : ∑ k : M,
              (if compOf H hH u = d ∧ compOf H hH k = d then ((cK_s / 2 : ℝ) : ℂ) * H u k else 0) *
              (if compOf H hH k = d ∧ compOf H hH v = d then ((cK_s / 2 : ℝ) : ℂ) * H k v else 0) =
              ∑ r ∈ compSet H hH d,
                (if compOf H hH u = d ∧ compOf H hH r = d then ((cK_s / 2 : ℝ) : ℂ) * H u r else 0) *
                (if compOf H hH r = d ∧ compOf H hH v = d then ((cK_s / 2 : ℝ) : ℂ) * H r v else 0) := by
            symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk
            have hkd : compOf H hH k ≠ d := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hkd]
          rw [hSub]; apply Finset.sum_congr rfl; intro r hr
          have hrd : compOf H hH r = d := (Finset.mem_filter.mp hr).2
          simp only [hud, hvd, hrd, and_self, if_true]; ring
        rw [hLHS] at hAt
        by_cases huv : u = v
        · subst huv
          simp only [Matrix.diagonal_apply_eq, hud, if_true] at hAt
          rw [if_pos rfl]; exact hAt
        · simp only [Matrix.diagonal_apply_ne _ huv] at hAt
          rw [if_neg huv]; exact hAt
      have hLwRe : ∑ r ∈ compSet H hH d, H p r * H r p = ((largeWeight H hH d p).re : ℂ) := by
        have h1 : largeWeight H hH d p = ∑ r ∈ compSet H hH d, H p r * H r p := by
          rw [largeWeight, pow_two, Matrix.mul_apply]
          trans (∑ r ∈ compSet H hH d,
            (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) p r *
            (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) r p)
          · symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro r _ hr; simp [mediatorSupportProj, hr]
          · apply Finset.sum_congr rfl; intro r hr
            simp [mediatorSupportProj, hpD, hr]
        have hIm : (largeWeight H hH d p).im = 0 := by
          rw [h1, Complex.im_sum]; apply Finset.sum_eq_zero; intro r _
          rw [show H r p = star (H p r) from (congrFun (congrFun hH.eq r) p).symm,
            Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
        rw [← h1]; exact Complex.ext rfl (by simpa using hIm)
      by_cases hxy : x = y
      · subst hxy
        have h1 := hMulAt x x hx hx; rw [if_pos rfl] at h1
        have h2 := hMulAt p p hpD hpD; rw [if_pos rfl] at h2
        rw [if_pos rfl, ← hLwRe]
        exact mul_left_cancel₀ hcSq_ne (h1.trans h2.symm)
      · have h1 := hMulAt x y hx hy; rw [if_neg hxy] at h1
        rw [if_neg hxy]
        exact (mul_eq_zero.mp h1).resolve_left hcSq_ne
    have hWay2 : ∑ r ∈ compSet H hH d, Complex.normSq (H r p * u_m p + H r q * u_m q) =
        (largeWeight H hH d p).re := by
      have hC : ((∑ r ∈ compSet H hH d, Complex.normSq (H r p * u_m p + H r q * u_m q) : ℝ) : ℂ) =
          ((largeWeight H hH d p).re : ℂ) := by
        have hExpand : ((∑ r ∈ compSet H hH d, Complex.normSq (H r p * u_m p + H r q * u_m q) : ℝ) : ℂ) =
            (∑ r ∈ compSet H hH d, H p r * H r p) * (Complex.normSq (u_m p) : ℂ) +
            (∑ r ∈ compSet H hH d, H q r * H r q) * (Complex.normSq (u_m q) : ℂ) +
            (∑ r ∈ compSet H hH d, H p r * H r q) * (star (u_m p) * u_m q) +
            (∑ r ∈ compSet H hH d, H q r * H r p) * (star (u_m q) * u_m p) := by
          rw [Complex.ofReal_sum]
          simp_rw [← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro r _
          have hpr : star (H r p) = H p r := congrFun (congrFun hH.eq p) r
          have hqr : star (H r q) = H q r := congrFun (congrFun hH.eq q) r
          simp only [star_add, star_mul', hpr, hqr]; ring
        rw [hExpand, hHd_sq p p hpD hpD, hHd_sq q q hqD hqD, hHd_sq p q hpD hqD, hHd_sq q p hqD hpD,
          if_pos rfl, if_pos rfl, if_neg hpq, if_neg hpq.symm, zero_mul, zero_mul, add_zero, add_zero,
          ← mul_add, ← Complex.ofReal_add, hNormUm, Complex.ofReal_one, mul_one]
      exact Complex.ofReal_injective hC
    -- Now `|H p q|² = (largeWeight d p).re = ∑ r ∈ compSet d, |H p r|²` ⇒ `H p r = 0` for all `r ≠ q`!
    have hSumEq : ∑ r ∈ compSet H hH d, Complex.normSq (H p r) = Complex.normSq (H p q) := by
      have hL : ((∑ r ∈ compSet H hH d, Complex.normSq (H p r) : ℝ) : ℂ) =
          ((largeWeight H hH d p).re : ℂ) := by
        have h1 := hHd_sq p p hpD hpD
        rw [if_pos rfl] at h1
        rw [← h1, Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [show H r p = star (H p r) from (congrFun (congrFun hH.eq r) p).symm,
          Complex.star_def, Complex.mul_conj]
      exact (Complex.ofReal_injective hL).trans (hWay2.symm.trans hWay1)
    have hOnlyQ (r : M) (hrD : r ∈ compSet H hH d) (hrq : r ≠ q) : H p r = 0 := by
      have hRest : ∑ x ∈ (compSet H hH d).erase q, Complex.normSq (H p x) = 0 := by
        have h1 := Finset.add_sum_erase (compSet H hH d) (fun x => Complex.normSq (H p x)) hqD
        linarith
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _) |>.mp hRest
        r (Finset.mem_erase.mpr ⟨hrq, hrD⟩)
      exact Complex.normSq_eq_zero.mp h0
    have hOnlyP (r : M) (hrD : r ∈ compSet H hH d) (hrp : r ≠ p) : H q r = 0 := by
      have hSumEqQ : ∑ r ∈ compSet H hH d, Complex.normSq (H q r) = Complex.normSq (H q p) := by
        have hL : ((∑ r ∈ compSet H hH d, Complex.normSq (H q r) : ℝ) : ℂ) =
            ((largeWeight H hH d p).re : ℂ) := by
          have h1 := hHd_sq q q hqD hqD
          rw [if_pos rfl] at h1
          rw [← h1, Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [show H r q = star (H q r) from (congrFun (congrFun hH.eq r) q).symm,
            Complex.star_def, Complex.mul_conj]
        have hSym : Complex.normSq (H q p) = Complex.normSq (H p q) := by
          rw [show H q p = star (H p q) from (congrFun (congrFun hH.eq q) p).symm,
            Complex.star_def, Complex.normSq_conj]
        exact (Complex.ofReal_injective hL).trans (hWay2.symm.trans (hWay1.trans hSym.symm))
      have hRest : ∑ x ∈ (compSet H hH d).erase p, Complex.normSq (H q x) = 0 := by
        have h1 := Finset.add_sum_erase (compSet H hH d) (fun x => Complex.normSq (H q x)) hpD
        linarith
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _) |>.mp hRest
        r (Finset.mem_erase.mpr ⟨hrp, hrD⟩)
      exact Complex.normSq_eq_zero.mp h0
    -- `{p, q}` is `H`-closed inside `compSet d` ⇒ `compSet d ⊆ {p, q}`, contradicting `card = 4`!
    have hSubPQ : compSet H hH d ⊆ ({p, q} : Finset M) := by
      intro x hxD
      have hPath := (compOf_eq_iff H hH p x).mp ((Finset.mem_filter.mp hpD).2.trans (Finset.mem_filter.mp hxD).2.symm)
      clear hxD
      induction hPath with
      | refl => simp
      | @tail y z hy hstep ih =>
        have hzD : z ∈ compSet H hH d :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((compOf_eq_iff H hH p z).mpr (hy.tail hstep)).symm.trans (Finset.mem_filter.mp hpD).2⟩
        have hHyz : H y z ≠ 0 := (graphAdj_elim H hstep).2
        rcases Finset.mem_insert.mp ih with rfl | hyq
        · by_contra hzNot
          have hzq : z ≠ q := fun h => hzNot (by simp [h])
          exact hHyz (hOnlyQ z hzD hzq)
        · rw [Finset.mem_singleton.mp hyq] at hHyz
          by_contra hzNot
          have hzp : z ≠ p := fun h => hzNot (by simp [h])
          exact hHyz (hOnlyP z hzD hzp)
    have hLe2 := Finset.card_le_card hSubPQ
    rw [Finset.card_pair hpq, hd4] at hLe2; omega
  -- With `b₁ = 0`, `K (q₁, m) (1, j) = μ j * K (q₀, m) (0, j)` with `μ j * star (μ j) = 1`!
  have hPhiEq (j : M) (hj : j ∈ compSet H hH d) (m : M) :
      K (q₁, m) (1, j) = μ j * K (q₀, m) (0, j) := by
    have h1 : ∑ i ∈ compSet H hH d, (∑ m' : M, star (K (q₀, m') (0, i)) * K (q₁, m') (1, j)) *
        K (q₀, m) (0, i) = K (q₁, m) (1, j) := by
      have hSwap : ∑ i ∈ compSet H hH d, (∑ m' : M, star (K (q₀, m') (0, i)) * K (q₁, m') (1, j)) *
          K (q₀, m) (0, i) =
          ∑ m' : M, (∑ i ∈ compSet H hH d, K (q₀, m) (0, i) * star (K (q₀, m') (0, i))) *
            K (q₁, m') (1, j) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m' _
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hSwap]
      simp_rw [hSumPsiU]
      by_cases hmU : m ∈ U
      · rw [Finset.sum_eq_single m]
        · simp [hmU]
        · intro m' _ hm'; simp [Ne.symm hm']
        · simp
      · have hPhi0 : K (q₁, m) (1, j) = 0 := by
          have h := congrArg Complex.re (hSumPhiU m m)
          simp only [hmU, and_false, if_false, Complex.zero_re, Complex.re_sum] at h
          have hRe : ∑ i ∈ compSet H hH d, Complex.normSq (K (q₁, m) (1, i)) = 0 := by
            rw [← h]; apply Finset.sum_congr rfl; intro i _
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_eq_zero.mp
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _) |>.mp hRe j hj)
        rw [hPhi0, Finset.sum_eq_zero]; intro m' _; simp [hmU]
    rw [← h1]
    conv_lhs => arg 2; ext i; rw [hMov_eq i j, hb1_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd hj h
  have hMuUnit (j : M) (hj : j ∈ compSet H hH d) : μ j * star (μ j) = 1 := by
    have hNormPhi : ∑ m : M, star (K (q₁, m) (1, j)) * K (q₁, m) (1, j) = 1 := by
      have h := congrFun (congrFun hKL (1, j)) (1, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₁] at h
      · simpa [Matrix.conjTranspose_apply] using h
      · intro r _ hr'; rcases hq_cases r with rfl | rfl
        · apply Finset.sum_eq_zero; intro m _; rw [Matrix.conjTranspose_apply, hK_zero0 j hj m, star_zero, zero_mul]
        · exact absurd rfl hr'
      · simp
    have hNormPsi : ∑ m : M, star (K (q₀, m) (0, j)) * K (q₀, m) (0, j) = 1 := by
      have h := congrFun (congrFun hKL (0, j)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀] at h
      · simpa [Matrix.conjTranspose_apply] using h
      · intro r _ hr'; rcases hq_cases r with rfl | rfl
        · exact absurd rfl hr'
        · apply Finset.sum_eq_zero; intro m _; rw [Matrix.conjTranspose_apply, hK_zero1 j hj m, star_zero, zero_mul]
      · simp
    calc
      μ j * star (μ j) = (star (μ j) * μ j) * ∑ m : M, star (K (q₀, m) (0, j)) * K (q₀, m) (0, j) := by
            rw [hNormPsi]; ring
      _ = ∑ m : M, star (μ j * K (q₀, m) (0, j)) * (μ j * K (q₀, m) (0, j)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; simp only [star_mul']; ring
      _ = ∑ m : M, star (K (q₁, m) (1, j)) * K (q₁, m) (1, j) := by
            apply Finset.sum_congr rfl; intro m _; rw [hPhiEq j hj m]
      _ = 1 := hNormPhi
  -- Apply Section 1 `r3_g16_w_compressedEffect_diagonal_of_outside_edge` to `W₃ᴴ` using an edge of `compSet d` outside `U`!
  obtain ⟨u₀, hu₀D, v₀, _, _, _, _, hHu₀v₀, _⟩ := exists_two_neighbors_in_large_component H hH d hd
  have hu₀NotU : u₀ ∉ U := Finset.disjoint_right.mp hDisjUD hu₀D
  have hW3H_mem : W₃ᴴ ∈ ctx.G := ctx.hG_adj _ hW3_mem
  have hW3L : W₃ᴴ * W₃ = 1 := (ctx.hG_unit _ hW3_mem).1
  have hW3H_move : W₃ᴴ * Wproj U * W₃ᴴᴴ = Wproj (compSet H hH d) := by
    rw [Matrix.conjTranspose_conjTranspose, ← hW3_U]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W₃ᴴ W₃, hW3L, Matrix.one_mul, Matrix.mul_one]
  -- For every `k ∈ compSet d`, `compressedEffect ω W₃ᴴ k m₁ m₂ = K (q₀, m₁) (0, k) * star (K (q₀, m₂) (0, k))` is purely diagonal!
  have hPsiMono (k : M) (hk : k ∈ compSet H hH d) :
      ∃ m ∈ U, (∀ m' : M, m' ≠ m → K (q₀, m') (0, k) = 0) ∧
        K (q₀, m) (0, k) * star (K (q₀, m) (0, k)) = 1 := by
    have hDiagK := (r3_g16_w_compressedEffect_diagonal_of_outside_edge ctx H hDiag hNe hKern
      W₃ᴴ hW3H_mem U (compSet H hH d) hW3H_move u₀ v₀ hHu₀v₀ (Or.inl hu₀NotU) k hk).2.2
    have hCE_k (m₁ m₂ : M) :
        compressedEffect ctx.ω.matrix W₃ᴴ k m₁ m₂ =
        K (q₀, m₁) (0, k) * star (K (q₀, m₂) (0, k)) := by
      have hEqH : W₃ᴴᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * W₃ᴴ =
          localLiftA (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ) := by
        rw [Matrix.conjTranspose_conjTranspose]; exact hCE_rev k
      rw [compressedEffect_of_localLiftA ctx (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ)
        W₃ᴴ k hRed hEqH m₁ m₂]
      have hEntry (r : Qubit) :
          (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ) (r, m₁) (r, m₂) =
          K (q₀, m₁) (0, k) * star (K (q₀, m₂) (0, k)) := by
        have hCalc : (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * Kᴴ) (r, m₁) (r, m₂) =
            K (r, m₁) (0, k) * star (K (r, m₂) (0, k)) + K (r, m₁) (1, k) * star (K (r, m₂) (1, k)) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hT (a' : Qubit) :
              ∑ x : M, (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (r, m₁) (a', x) * Kᴴ (a', x) (r, m₂) =
              K (r, m₁) (a', k) * star (K (r, m₂) (a', k)) := by
            rw [Finset.sum_eq_single k]
            · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a', Finset.sum_eq_single k]
              · simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
              · intro x _ hx; simp [Matrix.kroneckerMap_apply, Ne.symm hx]
              · simp
              · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
              · simp
            · intro x _ hx
              have hZ : (K * ((1 : QMat) ⊗ₖ Matrix.single k k (1 : ℂ))) (r, m₁) (a', x) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro y _
                simp [Matrix.kroneckerMap_apply, Ne.symm hx]
              rw [hZ, zero_mul]
            · simp
          rw [hT 0, hT 1]
        rw [hCalc]
        rcases hq_cases r with rfl | rfl
        · rw [hK_zero0 k hk m₁, zero_mul, add_zero]
        · rw [hK_zero1 k hk m₁, zero_mul, zero_add, hPhiEq k hk m₁, hPhiEq k hk m₂, star_mul']
          calc μ k * K (q₀, m₁) (0, k) * (star (μ k) * star (K (q₀, m₂) (0, k)))
              = (μ k * star (μ k)) * (K (q₀, m₁) (0, k) * star (K (q₀, m₂) (0, k))) := by ring
            _ = K (q₀, m₁) (0, k) * star (K (q₀, m₂) (0, k)) := by rw [hMuUnit k hk, one_mul]
      rw [hEntry 0, hEntry 1]; ring
    have hNormPsi : ∑ m : M, K (q₀, m) (0, k) * star (K (q₀, m) (0, k)) = 1 := by
      have h := congrFun (congrFun hKL (0, k)) (0, k)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀] at h
      · simpa [Matrix.conjTranspose_apply, mul_comm] using h
      · intro r _ hr'; rcases hq_cases r with rfl | rfl
        · exact absurd rfl hr'
        · apply Finset.sum_eq_zero; intro m _; rw [Matrix.conjTranspose_apply, hK_zero1 k hk m, star_zero, zero_mul]
      · simp
    have hExists : ∃ m : M, K (q₀, m) (0, k) ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have h0 : ∑ m : M, K (q₀, m) (0, k) * star (K (q₀, m) (0, k)) = 0 :=
        Finset.sum_eq_zero (fun m _ => by rw [hAll m, zero_mul])
      rw [h0] at hNormPsi; exact zero_ne_one hNormPsi
    obtain ⟨m, hm_ne⟩ := hExists
    have hmU : m ∈ U := by
      by_contra hmNot; exact hm_ne (hPsi_out k hk m hmNot)
    have hZeroOther (m' : M) (hm' : m' ≠ m) : K (q₀, m') (0, k) = 0 := by
      have h0 := congrFun (congrFun hDiagK m') m
      rw [Matrix.diagonal_apply_ne _ hm', hCE_k m' m] at h0
      exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hm_ne)
    refine ⟨m, hmU, hZeroOther, ?_⟩
    rw [Finset.sum_eq_single m] at hNormPsi
    · exact hNormPsi
    · intro m' _ hm'; rw [hZeroOther m' hm', zero_mul]
    · simp
  -- Choose `f : M → M` and `α : M → ℂ` on `compSet d` (`f i ∈ U`, `|α i|² = 1`, `K (q₀, m) (0, i) = δ_{m, f i} α i`)!
  let f : M → M := fun i => if hi : i ∈ compSet H hH d then (hPsiMono i hi).choose else i
  let α : M → ℂ := fun i => K (q₀, f i) (0, i)
  have hfU (i : M) (hi : i ∈ compSet H hH d) : f i ∈ U := by
    simp only [f, dif_pos hi]; exact (hPsiMono i hi).choose_spec.1
  have hPsi_zero (i : M) (hi : i ∈ compSet H hH d) (m : M) (hm : m ≠ f i) : K (q₀, m) (0, i) = 0 := by
    simp only [f, dif_pos hi] at hm ⊢; exact (hPsiMono i hi).choose_spec.2.1 m hm
  have hαUnit (i : M) (hi : i ∈ compSet H hH d) : α i * star (α i) = 1 := by
    simp only [α, f, dif_pos hi]; exact (hPsiMono i hi).choose_spec.2.2
  have hfInj (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (heq : f i = f j) : i = j := by
    by_contra hij
    have h0 := congrFun (congrFun hKL (0, i)) (0, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q₀, Finset.sum_eq_single (f i)] at h0
    · simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, hij, and_false, if_false] at h0
      rw [heq] at h0
      have hαi : α i ≠ 0 := left_ne_zero_of_mul_eq_one (hαUnit i hi)
      have hαj : α j ≠ 0 := left_ne_zero_of_mul_eq_one (hαUnit j hj)
      rw [← heq] at h0
      have hProd : star (α i) * α j = 0 := by simpa [α, heq] using h0
      exact mul_ne_zero (star_ne_zero.mpr hαi) hαj hProd
    · intro m _ hm; rw [Matrix.conjTranspose_apply, hPsi_zero i hi m hm, star_zero, zero_mul]
    · simp
    · intro r _ hr'; rcases hq_cases r with rfl | rfl
      · exact absurd rfl hr'
      · apply Finset.sum_eq_zero; intro m _; rw [Matrix.conjTranspose_apply, hK_zero1 i hi m, star_zero, zero_mul]
    · simp
  -- Exact row isolation of `K` at `(q₀, f i)` and `(q₁, f i)` (for `i ∈ compSet d`): ONLY `(0, i)` resp. `(1, i)` is nonzero!
  have hRow0 (i : M) (hi : i ∈ compSet H hH d) (r : Qubit) (k : M) (h : r ≠ 0 ∨ k ≠ i) :
      K (q₀, f i) (r, k) = 0 := by
    have hNormRow := congrArg Complex.re (congrFun (congrFun hKR (q₀, f i)) (q₀, f i))
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hNormRow
    have hTerm (p : Qubit × M) : (K (q₀, f i) p * Kᴴ p (q₀, f i)).re = Complex.normSq (K (q₀, f i) p) := by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hNormRow
    have hAt0 : Complex.normSq (K (q₀, f i) (0, i)) = 1 := by
      have h1 := congrArg Complex.re (hαUnit i hi)
      simpa [α, Complex.star_def, Complex.mul_conj] using h1
    have hRest : ∑ p ∈ Finset.univ.erase ((0 : Qubit), i), Complex.normSq (K (q₀, f i) p) = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun p => Complex.normSq (K (q₀, f i) p)) (Finset.mem_univ (0, i))
      linarith
    have hne : (r, k) ≠ ((0 : Qubit), i) := by
      intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases h with h1 | h2
      · exact h1 rfl
      · exact h2 rfl
    exact Complex.normSq_eq_zero.mp
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Complex.normSq_nonneg _) |>.mp hRest
        (r, k) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
  have hRow1 (i : M) (hi : i ∈ compSet H hH d) (r : Qubit) (k : M) (h : r ≠ 1 ∨ k ≠ i) :
      K (q₁, f i) (r, k) = 0 := by
    have hNormRow := congrArg Complex.re (congrFun (congrFun hKR (q₁, f i)) (q₁, f i))
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hNormRow
    have hTerm (p : Qubit × M) : (K (q₁, f i) p * Kᴴ p (q₁, f i)).re = Complex.normSq (K (q₁, f i) p) := by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hTerm] at hNormRow
    have hAt1 : Complex.normSq (K (q₁, f i) (1, i)) = 1 := by
      rw [hPhiEq i hi (f i), map_mul]
      have h1 := congrArg Complex.re (hMuUnit i hi)
      have h2 := congrArg Complex.re (hαUnit i hi)
      simp only [α, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h1 h2
      rw [h1, h2, mul_one]
    have hRest : ∑ p ∈ Finset.univ.erase ((1 : Qubit), i), Complex.normSq (K (q₁, f i) p) = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun p => Complex.normSq (K (q₁, f i) p)) (Finset.mem_univ (1, i))
      linarith
    have hne : (r, k) ≠ ((1 : Qubit), i) := by
      intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases h with h1 | h2
      · exact h1 rfl
      · exact h2 rfl
    exact Complex.normSq_eq_zero.mp
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Complex.normSq_nonneg _) |>.mp hRest
        (r, k) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
  -- Exact commutation `K * G_v * Kᴴ = G_v` (`G_v := aᴴ * (pauliVec v ⊗ 1_M) * a`)!
  let FaPkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha
  let Fa := FaPkg.1
  have hK_comm_G (v : Fin 3 → ℝ) :
      K * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) * Kᴴ =
      aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a := by
    have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
    have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
    have ⟨_, hPbR⟩ := phasePermMat_unitary π φ hφ
    have hK_conj : Kᴴ = aᴴ * ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
      rw [hK_def]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
    calc
      K * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) * Kᴴ
          = aᴴ * ((1 : QMat) ⊗ₖ P_b) * (a * aᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * (a * aᴴ) *
              ((1 : QMat) ⊗ₖ P_bᴴ) * a := by
            rw [hK_def, hK_conj]; simp only [Matrix.mul_assoc]
      _ = aᴴ * (((1 : QMat) ⊗ₖ P_b) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * ((1 : QMat) ⊗ₖ P_bᴴ)) * a := by
            rw [haR, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_one, hPbR]
  have hG_at0 (v : Fin 3 → ℝ) (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (q₀, f i) (q₀, f j) =
      α i * star (α j) * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (0, i) (0, j) := by
    have h0 := congrFun (congrFun (hK_comm_G v) (q₀, f i)) (q₀, f j)
    rw [← h0, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
      Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit),
        Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, α]; ring
      · intro k _ hk; rw [hRow0 i hi 0 k (Or.inr hk), zero_mul]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _; rw [hRow0 i hi r k (Or.inl hr'), zero_mul]
      · simp
    · intro k _ hk; rw [Matrix.conjTranspose_apply, hRow0 j hj 0 k (Or.inr hk), star_zero, mul_zero]
    · simp
    · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
      rw [Matrix.conjTranspose_apply, hRow0 j hj r k (Or.inl hr'), star_zero, mul_zero]
    · simp
  have hG_at1 (v : Fin 3 → ℝ) (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) :
      (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (q₁, f i) (q₁, f j) =
      μ i * star (μ j) * α i * star (α j) * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (1, i) (1, j) := by
    have h0 := congrFun (congrFun (hK_comm_G v) (q₁, f i)) (q₁, f j)
    rw [← h0, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit),
      Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit),
        Finset.sum_eq_single i]
      · rw [Matrix.conjTranspose_apply, hPhiEq i hi (f i), hPhiEq j hj (f j), star_mul']
        simp only [α]; ring
      · intro k _ hk; rw [hRow1 i hi 1 k (Or.inr hk), zero_mul]
      · simp
      · intro r _ hr'; apply Finset.sum_eq_zero; intro k _; rw [hRow1 i hi r k (Or.inl hr'), zero_mul]
      · simp
    · intro k _ hk; rw [Matrix.conjTranspose_apply, hRow1 j hj 1 k (Or.inr hk), star_zero, mul_zero]
    · simp
    · intro r _ hr'; apply Finset.sum_eq_zero; intro k _
      rw [Matrix.conjTranspose_apply, hRow1 j hj r k (Or.inl hr'), star_zero, mul_zero]
    · simp
  -- Prove `μ i = μ j` on ALL of `compSet d` via `Fa.cK e1Vec = Fa.cK e2Vec = 0` and `G_{e₁} * G_{e₂} = I • G_{e₃}`!
  obtain ⟨hFa_cK1, hFa_cK2, hFa_bAll, _⟩ :=
    r3_g16_e1_e2_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr d hd a ha hA
  have hMuNeZero (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (hmu : μ i ≠ μ j) :
      Fa.A e1Vec i j = 0 ∧ Fa.A e2Vec i j = 0 := by
    have hij : i ≠ j := fun h => hmu (h ▸ rfl)
    have hfij : f i ≠ f j := fun h => hij (hfInj i j hi hj h)
    have hStep (v : Fin 3 → ℝ) (hck : Fa.cK v = 0) : Fa.A v i j = 0 := by
      have hSumF : (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (q₀, f i) (q₀, f j) +
          (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (q₁, f i) (q₁, f j) = 0 := by
        have hK := congrFun (congrFun (Fa.hK v) (f i)) (f j)
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hfij, zero_add, smul_eq_mul, hck, Complex.ofReal_zero,
          zero_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
        rw [FaPkg.2.1, FaPkg.2.2.2] at hK
        rcases hξSign with rfl | rfl
        · simp only [q₀, q₁, if_true]; linear_combination hK
        · simp only [q₀, q₁, hneg1, if_false]; linear_combination hK
      have hEij : Fa.E v i j = -Fa.A v i j := by
        have hK := congrFun (congrFun (Fa.hK v) i) j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hij, zero_add, smul_eq_mul, hck, Complex.ofReal_zero,
          zero_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
        exact eq_neg_of_add_eq_zero_left hK
      rw [hG_at0 v i j hi hj, hG_at1 v i j hi hj, ← FaPkg.2.1, ← FaPkg.2.2.2, hEij] at hSumF
      have hFac : (1 - μ i * star (μ j)) * (α i * star (α j)) * Fa.A v i j = 0 := by
        linear_combination hSumF
      have h1m : 1 - μ i * star (μ j) ≠ 0 := by
        intro h0
        have hEq1 : μ i * star (μ j) = 1 := (sub_eq_zero.mp h0).symm
        have hEq2 : μ i = μ j := by
          calc μ i = μ i * (star (μ j) * μ j) := by rw [mul_comm (star _), hMuUnit j hj, mul_one]
            _ = (μ i * star (μ j)) * μ j := by ring
            _ = μ j := by rw [hEq1, one_mul]
        exact hmu hEq2
      have hαp : α i * star (α j) ≠ 0 :=
        mul_ne_zero (left_ne_zero_of_mul_eq_one (hαUnit i hi))
          (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hαUnit j hj)))
      exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero h1m hαp)
    exact ⟨hStep e1Vec hFa_cK1, hStep e2Vec hFa_cK2⟩
  -- Pull `Fa.A e3Vec i j = ε_fwd * (cK_fwd / 2) * H i j`, `Fa.B e3Vec = 0`, `Fa.B e1Vec = 0`, `Fa.B e2Vec = 0` on `compSet d`!
  obtain ⟨_, _, cK_s, _, ε_s, _, _, _, _, _, _, hε_s, _, _, _, _, _, _, _, hPullZ, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  have hG3_entry (i : M) (hi : i ∈ compSet H hH d) (r s : Qubit) (k : M) :
      (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (r, i) (s, k) =
      if r = s ∧ compOf H hH k = d then ((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i k else 0 := by
    have h0 := congrFun (congrFun hPullZ (r, i)) (s, k)
    have hid : compOf H hH i = d := (Finset.mem_filter.mp hi).2
    have hD : ((1 : QMat) ⊗ₖ Matrix.diagonal (fun x : M => if compOf H hH x = d then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = d then (1 : ℂ) else 0) := by
      ext ⟨p, x⟩ ⟨q, y⟩; by_cases hp : p = q <;> by_cases hx : x = y <;>
        simp [Matrix.kroneckerMap_apply, Prod.mk.injEq, hp, hx]
    rw [hD, Matrix.diagonal_mul, if_pos hid, one_mul] at h0
    rw [h0]
    by_cases hrs : r = s <;> by_cases hkd : compOf H hH k = d <;>
      simp [Matrix.smul_apply, Matrix.kroneckerMap_apply, hrs, hid, hkd, Complex.ofReal_mul, mul_assoc]
  have hScaleNe : ((ε_s * (cK_s / 2) : ℝ) : ℂ) ≠ 0 := by
    have hFa3_eq : Fa.cK e3Vec = ε_s * cK_s := by
      obtain ⟨i₀, hi₀, j₀, _, hij₀, _, _, hEdge, _⟩ := exists_two_neighbors_in_large_component H hH d hd
      have hj₀d : compOf H hH j₀ = d :=
        ((compOf_eq_iff H hH i₀ j₀).mpr (Relation.ReflTransGen.single ⟨hij₀, hEdge⟩)).symm.trans
          (Finset.mem_filter.mp hi₀).2
      have hA3 : Fa.A e3Vec i₀ j₀ = ((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i₀ j₀ := by
        rw [FaPkg.2.1, pauliVec_e3, hG3_entry i₀ hi₀ 0 0 j₀, if_pos ⟨rfl, hj₀d⟩]
      have hE3 : Fa.E e3Vec i₀ j₀ = ((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i₀ j₀ := by
        rw [FaPkg.2.2.2, pauliVec_e3, hG3_entry i₀ hi₀ 1 1 j₀, if_pos ⟨rfl, hj₀d⟩]
      have hK3 := congrFun (congrFun (Fa.hK e3Vec) i₀) j₀
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij₀,
        zero_add, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add,
        hA3, hE3] at hK3
      have hC : ((ε_s * cK_s : ℝ) : ℂ) * H i₀ j₀ = (Fa.cK e3Vec : ℂ) * H i₀ j₀ := by
        push_cast at hK3 ⊢; linear_combination hK3
      exact Complex.ofReal_injective (mul_right_cancel₀ hEdge hC.symm)
    have hckNe : Fa.cK e3Vec ≠ 0 := (r3_g16_xy_cK_DK_zero ctx H hH hDiag hNe hKern hSlice hr d hd a ha hA).2.2.1
    rw [hFa3_eq] at hckNe
    exact Complex.ofReal_ne_zero.mpr (by
      have h1 : ε_s * (cK_s / 2) = (ε_s * cK_s) / 2 := by ring
      rw [h1]; exact div_ne_zero hckNe two_ne_zero)
  -- `G_{e₁}` and `G_{e₂}` are block-diagonal on `compSet d`, and `Fa.B e1Vec j k = 0` on `compSet d`!
  have hGv_block (v : Fin 3 → ℝ) (i : M) (hi : i ∈ compSet H hH d) (r s : Qubit) (k : M) (hk : k ∉ compSet H hH d) :
      (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (r, i) (s, k) = 0 := by
    have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
    have hMoveA_r : a * Qproj (compSet H hH d) = Qproj S_m * a := by
      rw [← hMoveA, Matrix.mul_assoc (a * _), haL, Matrix.mul_one]
    have hMoveA_l : Qproj (compSet H hH d) * aᴴ = aᴴ * Qproj S_m := by
      rw [← hMoveA]; simp only [← Matrix.mul_assoc, haL, Matrix.one_mul]
    have hComm : Qproj (compSet H hH d) * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) =
        (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) * Qproj (compSet H hH d) := by
      calc
        Qproj (compSet H hH d) * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a)
            = (Qproj (compSet H hH d) * aᴴ) * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a := by simp only [Matrix.mul_assoc]
        _ = aᴴ * (Qproj S_m * (pauliVec v ⊗ₖ (1 : CMatrix M M))) * a := by rw [hMoveA_l]; simp only [Matrix.mul_assoc]
        _ = aᴴ * ((pauliVec v ⊗ₖ (1 : CMatrix M M)) * Qproj S_m) * a := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.mul_one, Matrix.one_mul]
        _ = (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) * Qproj (compSet H hH d) := by
              simp only [Matrix.mul_assoc, ← hMoveA_r]
    have h0 := congrFun (congrFun hComm (r, i)) (s, k)
    have hL : (Qproj (compSet H hH d) * (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a)) (r, i) (s, k) =
        (aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) (r, i) (s, k) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r, Finset.sum_eq_single i]
      · simp [mediatorSupportProj, hi]
      · intro x _ hx; simp [mediatorSupportProj, Ne.symm hx]
      · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
      · simp
    have hR : ((aᴴ * (pauliVec v ⊗ₖ (1 : CMatrix M M)) * a) * Qproj (compSet H hH d)) (r, i) (s, k) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
      by_cases hxk : x = k
      · subst hxk; simp [mediatorSupportProj, hk]
      · simp [mediatorSupportProj, hxk]
    rw [hL, hR] at h0; exact h0
  have hFaB1_zero (i : M) (hi : i ∈ compSet H hH d) (k : M) : Fa.B e1Vec i k = 0 := by
    have hBdiag (v : Fin 3 → ℝ) : Fa.B v = Matrix.diagonal (Fa.DB v) := by
      have := Fa.hB v; rw [hFa_bAll v, zero_smul, add_zero] at this; exact this
    by_cases hik : i = k
    · subst hik
      -- `i` has a neighbor `j ∈ compSet d` with `H j i ≠ 0`; use `(G_{e₃} * G_{e₁}) (0, j) (1, i) = I * G_{e₂} (0, j) (1, i)`!
      have hHasNbr : ∃ j ∈ compSet H hH d, j ≠ i ∧ H j i ≠ 0 := by
        obtain ⟨u, huD, v, _, huv, _, _, hHuv, _⟩ := exists_two_neighbors_in_large_component H hH d hd
        by_cases hiu : i = u
        · subst hiu
          have hvD : v ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((compOf_eq_iff H hH i v).mpr (Relation.ReflTransGen.single ⟨huv, hHuv⟩)).symm.trans
              (Finset.mem_filter.mp hi).2⟩
          exact ⟨v, hvD, huv.symm, herm_entry_ne_zero H hH i v hHuv⟩
        · have hPath := (compOf_eq_iff H hH u i).mp ((Finset.mem_filter.mp huD).2.trans (Finset.mem_filter.mp hi).2.symm)
          cases hPath with
          | refl => exact absurd rfl hiu
          | @tail y _ h_uy hstep =>
            have hyD : y ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((compOf_eq_iff H hH u y).mpr h_uy).symm.trans (Finset.mem_filter.mp huD).2⟩
            exact ⟨y, hyD, (graphAdj_elim H hstep).1, (graphAdj_elim H hstep).2⟩
      obtain ⟨j, hjD, hji, hHji⟩ := hHasNbr
      have hONB : IsOrientedONB e3Vec e1Vec e2Vec := by
        refine ⟨by simp [vec3Dot, e3Vec], by simp [vec3Dot, e1Vec], by simp [vec3Dot, e2Vec],
          by simp [vec3Dot, e3Vec, e1Vec], by simp [vec3Dot, e3Vec, e2Vec],
          by simp [vec3Dot, e1Vec, e2Vec], ?_⟩
        ext t; fin_cases t <;> simp [vec3Cross, e1Vec, e2Vec, e3Vec]
      have hP := congrFun (congrFun (Fa.hProd01 e3Vec e1Vec e2Vec hONB) j) i
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
      have hT2 : ∑ m : M, Fa.B e3Vec j m * Fa.E e1Vec m i = 0 := by
        apply Finset.sum_eq_zero; intro m _
        have hB3 : Fa.B e3Vec j m = 0 := by
          rw [FaPkg.2.2.1, pauliVec_e3, hG3_entry j hjD 0 1 m]; simp
        rw [hB3, zero_mul]
      have hT1 : ∑ m : M, Fa.A e3Vec j m * Fa.B e1Vec m i = Fa.A e3Vec j i * Fa.DB e1Vec i := by
        rw [Finset.sum_eq_single i]
        · rw [hBdiag e1Vec, Matrix.diagonal_apply_eq]
        · intro m _ hmi; rw [hBdiag e1Vec, Matrix.diagonal_apply_ne _ hmi, mul_zero]
        · simp
      have hR : Fa.B e2Vec j i = 0 := by rw [hBdiag e2Vec, Matrix.diagonal_apply_ne _ hji]
      rw [hT1, hT2, add_zero, hR, mul_zero] at hP
      have hA3_ne : Fa.A e3Vec j i ≠ 0 := by
        rw [FaPkg.2.1, pauliVec_e3, hG3_entry j hjD 0 0 i, if_pos ⟨rfl, (Finset.mem_filter.mp hi).2⟩]
        exact mul_ne_zero hScaleNe hHji
      have hDB0 : Fa.DB e1Vec i = 0 := (mul_eq_zero.mp hP).resolve_left hA3_ne
      rw [hBdiag e1Vec, Matrix.diagonal_apply_eq, hDB0]
    · rw [hBdiag e1Vec, Matrix.diagonal_apply_ne _ hik]
  -- Now prove `μ` is constant on `compSet d`!
  have hMuConst (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) : μ i = μ j := by
    have hEdge (x y : M) (hx : x ∈ compSet H hH d) (hy : y ∈ compSet H hH d) (hxy : H x y ≠ 0) :
        μ x = μ y := by
      by_contra hne
      have hONB : IsOrientedONB e1Vec e2Vec e3Vec := by
        refine ⟨by simp [vec3Dot, e1Vec], by simp [vec3Dot, e2Vec], by simp [vec3Dot, e3Vec],
          by simp [vec3Dot, e1Vec, e2Vec], by simp [vec3Dot, e1Vec, e3Vec],
          by simp [vec3Dot, e2Vec, e3Vec], ?_⟩
        ext t; fin_cases t <;> simp [vec3Cross, e1Vec, e2Vec, e3Vec]
      have hP := congrFun (congrFun (Fa.hProd00 e1Vec e2Vec e3Vec hONB) x) y
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hP
      have hT2 : ∑ m : M, Fa.B e1Vec x m * (Fa.B e2Vec)ᴴ m y = 0 :=
        Finset.sum_eq_zero (fun m _ => by rw [hFaB1_zero x hx m, zero_mul])
      have hT1 : ∑ m : M, Fa.A e1Vec x m * Fa.A e2Vec m y = 0 := by
        apply Finset.sum_eq_zero; intro m _
        by_cases hmD : m ∈ compSet H hH d
        · by_cases hmx : μ x = μ m
          · have hmy : μ m ≠ μ y := fun h => hne (hmx.trans h)
            rw [(hMuNeZero m y hmD hy hmy).2, mul_zero]
          · rw [(hMuNeZero x m hx hmD hmx).1, zero_mul]
        · have h0 : Fa.A e1Vec x m = 0 := by
            rw [FaPkg.2.1]; exact hGv_block e1Vec x hx 0 0 m hmD
          rw [h0, zero_mul]
      rw [hT1, hT2, add_zero] at hP
      have hA3_ne : Fa.A e3Vec x y ≠ 0 := by
        rw [FaPkg.2.1, pauliVec_e3, hG3_entry x hx 0 0 y, if_pos ⟨rfl, (Finset.mem_filter.mp hy).2⟩]
        exact mul_ne_zero hScaleNe hxy
      exact mul_ne_zero Complex.I_ne_zero hA3_ne hP.symm
    have hPath := (compOf_eq_iff H hH i j).mp ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    clear hj
    induction hPath with
    | refl => rfl
    | @tail x y hix hstep ih =>
      have hxD : x ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((compOf_eq_iff H hH i x).mpr hix).symm.trans (Finset.mem_filter.mp hi).2⟩
      have hyD : y ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((compOf_eq_iff H hH i y).mpr (hix.tail hstep)).symm.trans (Finset.mem_filter.mp hi).2⟩
      exact ih.trans (hEdge x y hxD hyD (graphAdj_elim H hstep).2)
  -- Now `v = e3Vec` proves `f` preserves EVERY edge of `compSet d`, hence `U` is connected!
  have hfEdge (i j : M) (hi : i ∈ compSet H hH d) (hj : j ∈ compSet H hH d) (hHij : H i j ≠ 0) :
      H (f i) (f j) ≠ 0 := by
    have hij : i ≠ j := fun h => hHij (h ▸ hDiag i)
    have hfij : f i ≠ f j := fun h => hij (hfInj i j hi hj h)
    have hK := congrFun (congrFun (Fa.hK e3Vec) (f i)) (f j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hfij,
      zero_add, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] at hK
    rw [FaPkg.2.1, FaPkg.2.2.2] at hK
    have hSum : (aᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * a) (q₀, f i) (q₀, f j) +
        (aᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * a) (q₁, f i) (q₁, f j) =
        (Fa.cK e3Vec : ℂ) * H (f i) (f j) := by
      rcases hξSign with rfl | rfl
      · simp only [q₀, q₁, if_true]; linear_combination hK
      · simp only [q₀, q₁, hneg1, if_false]; linear_combination hK
    rw [hG_at0 e3Vec i j hi hj, hG_at1 e3Vec i j hi hj, pauliVec_e3,
      hG3_entry i hi 0 0 j, hG3_entry i hi 1 1 j,
      if_pos ⟨rfl, (Finset.mem_filter.mp hj).2⟩, if_pos ⟨rfl, (Finset.mem_filter.mp hj).2⟩,
      hMuConst i j hi hj] at hSum
    have hLHS : α i * star (α j) * (((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i j) +
        μ j * star (μ j) * α i * star (α j) * (((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i j) =
        2 * (α i * star (α j)) * (((ε_s * (cK_s / 2) : ℝ) : ℂ) * H i j) := by
      rw [hMuUnit j hj]; ring
    rw [hLHS] at hSum
    intro h0; rw [h0, mul_zero] at hSum
    have hαp : α i * star (α j) ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul_eq_one (hαUnit i hi))
        (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hαUnit j hj)))
    exact mul_ne_zero (mul_ne_zero (by norm_num) hαp) (mul_ne_zero hScaleNe hHij) hSum
  -- `f` maps `compSet d` bijectively onto `U`, so `U` is connected!
  have hfSurj : ∀ x ∈ U, ∃ i ∈ compSet H hH d, f i = x := by
    have hImgSub : (compSet H hH d).image f ⊆ U := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact hfU i hi
    have hImgCard : ((compSet H hH d).image f).card = 4 := by
      rw [Finset.card_image_of_injOn (fun i hi j hj heq => hfInj i j hi hj heq), hd4]
    have hImgEq : (compSet H hH d).image f = U :=
      Finset.eq_of_subset_of_card_le hImgSub (by rw [hImgCard, hUcard])
    intro x hx; rw [← hImgEq] at hx; exact Finset.mem_image.mp hx
  have hUconn : ∀ x ∈ U, ∀ y ∈ U, compOf H hH x = compOf H hH y := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := hfSurj x hx
    obtain ⟨j, hj, rfl⟩ := hfSurj y hy
    have hPath := (compOf_eq_iff H hH i j).mp ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    clear hj hy
    induction hPath with
    | refl => rfl
    | @tail p q hip hstep ih =>
      have hpD : p ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((compOf_eq_iff H hH i p).mpr hip).symm.trans (Finset.mem_filter.mp hi).2⟩
      have hqD : q ∈ compSet H hH d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((compOf_eq_iff H hH i q).mpr (hip.tail hstep)).symm.trans (Finset.mem_filter.mp hi).2⟩
      have hfpq : f p ≠ f q := fun h => (graphAdj_elim H hstep).1 (hfInj p q hpD hqD h)
      have hHfpq : H (f p) (f q) ≠ 0 := hfEdge p q hpD hqD (graphAdj_elim H hstep).2
      exact ih.trans ((compOf_eq_iff H hH (f p) (f q)).mpr (Relation.ReflTransGen.single ⟨hfpq, hHfpq⟩))
  -- Return `AliceOrbit ctx H hH T` via Module #174 `r3_g16_aliceOrbit_of_connected_coord_target`!
  obtain ⟨_, _, _, hOrb⟩ := r3_g16_aliceOrbit_of_connected_coord_target ctx H hH a ha T U haTa_U hUcard
    (fun x hx y hxy => by by_contra hy; exact hxy (hUclosed x hx y hy)) hUconn
  exact hOrb

include hH hDiag hNe hKern hSlice hr in
/-- **Step 6 — Unconditional `AliceOrbit` Transport for EVERY Admitted Phase-Uniform Monomial Bob Gate:**
For EVERY admitted phase-uniform monomial Bob gate `b` (`IsPhaseUniformMonomialBob b`) and EVERY
support `S` in `AliceOrbit ctx H hH`, `b` transports `Wproj S → Wproj U` for `U ∈ AliceOrbit ctx H hH`!
Works unconditionally for BOTH Tilted-B AND Equatorial-B with arbitrarily many equal-weight 2-vertex
components! -/
theorem r3_g16_phase_uniform_bob_aliceOrbit_transport
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hB : IsPhaseUniformMonomialBob b)
    (S : Finset M) (hS : AliceOrbit ctx H hH S) :
    ∃ U : Finset M, AliceOrbit ctx H hH U ∧ localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj U := by
  obtain ⟨π, U_B, φ, hUB, hφ, hb_eq⟩ := hB
  obtain ⟨_, hGraph, _, _, _⟩ :=
    r3_g16_phase_uniform_bob_signed_edge_const ctx H hH hDiag hNe hKern hSlice hr
      g b hg hb hG π U_B φ hUB hφ hb_eq
  have hMoveB : localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj (S.map π.toEmbedding) :=
    bob_projector_transport ctx b hb π (fun i => φ i • U_B) hb_eq S
  refine ⟨S.map π.toEmbedding, ?_, hMoveB⟩
  obtain ⟨d, hd, a, ha, hMoveA⟩ := hS
  obtain ⟨r, hrd⟩ := compSet_nonempty H hH d
  have hLargeCase (e : GraphComp H hH) (he : 3 ≤ (compSet H hH e).card) (hSeq : S = compSet H hH e) :
      AliceOrbit ctx H hH (S.map π.toEmbedding) := by
    obtain ⟨x, hx⟩ := compSet_nonempty H hH e
    have hxe : compOf H hH x = e := (Finset.mem_filter.mp hx).2
    have hMap := compSet_map_edge_permutation H hH π hGraph x
    rw [hxe] at hMap
    refine ⟨compOf H hH (π x), ?_, 1, by simpa only [localLiftA_one] using ctx.hG_one, ?_⟩
    · rw [← hMap, Finset.card_map]; exact he
    · rw [hSeq, hMap]; simp
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice d hd a ha with hDa | hGa
  · have hU := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice d hd a ha
      (fun v => (hDa v).1) (fun v => (hDa v).2)).1
    obtain ⟨e, he, hE⟩ := r3_g16_classD_maps_large_to_large ctx H hH hDiag hNe hKern hSlice hr
      d hd g a hg ha hG _ hU
    exact hLargeCase e he (coordinate_support_injective (hMoveA.symm.trans hE))
  · obtain ⟨S', hS', hShape⟩ :=
      g16_image_shape ctx H hH hDiag hNe hKern hSlice hr d hd r hrd a ha hGa
    have hSeq : S = S' := coordinate_support_injective (hMoveA.symm.trans hS')
    rcases hShape with ⟨e, he, hE⟩ | hM
    · exact hLargeCase e he (hSeq.trans hE)
    · exact r3_g16_phase_uniform_bob_K_b1_zero_and_connected ctx H hH hDiag hNe hKern hSlice hr
        d hd a b ha hb hGa S (largeWeight H hH d r) (hSeq ▸ hM) hMoveA π U_B φ hUB hφ hb_eq

end PhaseUniformBobKBridge

/-! ## Section 3: Direct Zero-Callback Consumer `False` & Native `11/1000` Exclusion -/

section PhaseUniformBobConsumerClose

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ (H * X).trace = 0)
variable (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))

include hH hDiag hNe hKern hSlice hr in
/-- **Direct Consumer `False` Closure for Arbitrary Literal Words with Phase-Uniform Monomial Bob Letters:**
Feeds directly into frozen consumer `r3_g16_terminal_false_of_alice_orbit_transport` (`TiltedUncond.lean:143`)
and `r3_ge3_g16A_terminal_no_four_label_transport` (`CloseAll.lean:779`), proving `False` with ZERO
callbacks (`hOrbit`, `hBob`, `hConstB`, `hZeroDiagZ`, `hLargeImg`, `hNoThree`, `hDistinct`) for EVERY
arbitrary literal word `word : List (LocalLetter B)` (`localCircuit word = ctx.T`) whose Bob letters
are phase-uniform monomial (arbitrary permutation `π`, arbitrary label-dependent unit phases `φ`,
arbitrary Site-B unitary `U_B`, arbitrarily many equal-weight 2-vertex components, covering BOTH
Tilted-B AND Equatorial-B)! -/
theorem r3_g16_phase_uniform_bob_arbitrary_word_false
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → IsPhaseUniformMonomialBob b) :
    False := by
  refine r3_g16_terminal_false_of_alice_orbit_transport ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG word hWord hT ?_
  intro b hb S hS
  exact r3_g16_phase_uniform_bob_aliceOrbit_transport ctx H hH hDiag hNe hKern hSlice hr
    g b hg (hWord _ hb) hG (hBob b hb) S hS

include hH hDiag hNe hKern hSlice hr in
/-- **Native `11/1000` Exclusion for Strict Rank-3 G16 Arbitrary Literal Words with Phase-Uniform Monomial Bob Letters:**
Directly rules out GIE threshold compatibility `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
for BOTH Tilted-B AND Equatorial-B with arbitrarily many equal-weight 2-vertex components and zero callbacks! -/
theorem quantum_strict_b2_r3_g16_phase_uniform_bob_arbitrary_word_not_gie (m : Model)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T)
    (hBob : ∀ b, LocalLetter.siteB b ∈ word → IsPhaseUniformMonomialBob b) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  (r3_g16_phase_uniform_bob_arbitrary_word_false ctx H hH hDiag hNe hKern hSlice hr
    c hc g hg hG word hWord hT hBob).elim

end PhaseUniformBobConsumerClose

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose
