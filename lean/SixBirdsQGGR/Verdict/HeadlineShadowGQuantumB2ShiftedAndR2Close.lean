import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2FourVertexClose

/-! # Literal Shifted Non-Bipartite Closure (Codex Finding 2) & R2 Two-Site / Passive Closures

Imports `HeadlineShadowGQuantumB2FourVertexClose` (keeping all 8 prior verified lane modules
byte-identical!) and seals the remaining connected-`|J| ≥ 3` Strict-B2 residuals directly from
a literal `ctx : QuantumContext B` (zero errors/warnings, strictly standard-3 axioms
`[propext, Quot.sound, Classical.choice]`):

1. **Section 1 — Universal Two-Site `Φ_B` / `Φ_A` Functional Extraction, `IsSectorMonomialABPerm`
   Group Closure, and Arbitrary-Depth `IsMediatorSectorMonomial` Separability/PPT:**
   - `twoSite_phiB_extract` & `twoSite_phiA_extract`: exact basis-free linear functional
     extracting `g_{s,0}ᴴ X0 g_{r,0} + g_{s,1}ᴴ X1 g_{r,1} ∈ InStrictB2L H` directly from literal
     two-site `ctx.hAnn (localLiftB h * localLiftA g)` for ANY finite mediator `M`, ANY `H`, and
     ANY `ActiveSliceFormGen Gt h` (zero `H^2 = 1`, zero `card M = 4`!).
   - `isSectorMonomialABPerm_mul`, `isSectorMonomialABPerm_conjTranspose`: proves
     `IsSectorMonomialABPerm P` is a group closed under composition and adjoint.
   - `IsMediatorSectorMonomial`, `isMediatorSectorMonomial_list_prod`,
     `isMediatorSectorMonomial_sep`, `_ppt`, `_not_gie`: arbitrary-depth separability & PPT for
     general mediator-sector-monomial unitaries `∑_s (U_{A,s} ⊗ U_{B,s}) ⊗ (V_s P_s)`.

2. **Section 2 — Priority 1: 100% Literal Closure of Codex `00:17Z` Finding 2 (Diagonally Shifted
   Non-Bipartite `G0 = diag(d0) + γ0 • H` on Arbitrary Finite `M`, ZERO `H^2 = 1`, ZERO `card M = 4`!):**
   - `nonbipartite_shifted_active_slice_normal_form`: derives `ActiveSliceFormGen G0 g` (with
     `‖vecIP F.u0p F.u0m‖ < 1` and `InStrictB2L H (F.Wᴴ * G0 * F.W)`) directly from raw literal
     `MAT(g) ∈ L_H` + `¬ IsPassiveColSlice g 0`, with ZERO `H^2 = 1` assumption!
   - `nonbipartite_shifted_spectator_active_extract`: extends literal `MAT(g)` extraction to
     arbitrary spectator complements `M \ J` (ZERO `H^2 = 1`).
   - `nonbipartite_shifted_unitary_in_L_classification`: every unitary `U ∈ L_H` on connected
     non-bipartite `G0` is either diagonal or `a • invSectorP G0 0 + b • invSectorP G0 1`.
   - `nonbipartite_shifted_alpha_V0_in_L_and_sector_factor`: derives `V0 * G0 * V0ᴴ = ± G0` (or
     diagonal `±1`), `Wᴴ` commutation with `invSectorP G0` (Law 4), and exact sector factorization
     (`u0p 0 * u0p 1 = 0 ∨ W scalar on P_+`, `u0m 0 * u0m 1 = 0 ∨ W scalar on P_-`) from literal
     `MAT(gᴴ) ∈ L_H`!
   - `nonbipartite_shifted_twoSite_beta_V0_in_L`: eliminates the `V0 G0 V0ᴴ ∉ L_H` `(β)` escape on
     connected non-bipartite `G0` for ALL `c ∈ (0, 1)` (including `c = 1/2`!) via two-site
     `twoSite_phiB_extract` on `localLiftB h * localLiftA gᴴ` + unitary classification!
   - `nonbipartite_shifted_diag_V0_pop_rank1` & `no_rank1_in_L_of_cross_ratio` +
     `codex_cross_ratio_kills_rank1`: proves `V0 G0 V0ᴴ = diag(s)` gives rank-1 `S0(k)`, and
     kills rank-1 matrices on any non-rank-1 `H` (including Codex's `G0`).
   - `ctx_nonbipartite_shifted_involution_literal_ppt` & `_not_gie`.

3. **Section 3 — Priority 2B: Two-Site `(β)` Elimination on Weighted Signed-$C_4$:**
   - `weightedSignedC4_pauli_triple_sq`, `weightedSignedC4_beta_twoSite_kill_witness` (killing
     our exact `g_beta` countermodel against ANY active site-`B` gate for ANY rank-2 Type-I `ω`!),
     `weightedSignedC4_beta_V0_sym_forces_W_scal` (killing `(β)` with `V0 Gt V0ᴴ = ± Gt` via
     `A01 ∈ Comm(Gt) ∩ L_Hc` + `weightedSignedC4_alpha_tilted_no_scal_W`!).

4. **Section 4 — Priority 2A: Passive-Gate Elimination (`universal_passive_col0_structure`,
   `productLocal_mul_active_is_active`, `active_siteA_kills_nonZ_productLocal`,
   `siteA_passive_mul_active_isSectorMonomial`, and upgraded master closures).**
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close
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
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-!
================================================================================
SECTION 1: UNIVERSAL TWO-SITE `Φ_B` / `Φ_A` EXTRACTION, `IsSectorMonomialABPerm`
GROUP CLOSURE, AND `IsMediatorSectorMonomial` ARBITRARY-DEPTH SEPARABILITY / PPT
================================================================================
-/

section UniversalTwoSitePhiAndSectorMonomial

/-- Pure-algebraic qubit inner-product identity for the `Φ` linear functional on `ActiveSliceFormGen`:
for unit qubit vectors `u0p, u0m` with `‖vecIP u0p u0m‖ < 1`,
- `∑ b1 b2, (u0p b2 * star (u0p b1) - u0m b2 * star (u0m b1)) * (star (u0p b2) * u0p b1) = 1 - ‖vecIP u0p u0m‖^2`
- `∑ b1 b2, (u0p b2 * star (u0p b1) - u0m b2 * star (u0m b1)) * (star (u0m b2) * u0m b1) = -(1 - ‖vecIP u0p u0m‖^2)`
- `∑ b1 b2, (u0p b2 * star (u0p b1) - u0m b2 * star (u0m b1)) * (star (orthQubitVec u0p b2) * orthQubitVec u0p b1) = -(1 - ‖vecIP u0p u0m‖^2)`
- `∑ b1 b2, (u0p b2 * star (u0p b1) - u0m b2 * star (u0m b1)) * (star (orthQubitVec u0m b2) * orthQubitVec u0m b1) = 1 - ‖vecIP u0p u0m‖^2`. -/
theorem qubit_phi_weights_identities (u0p u0m : Qubit → ℂ)
    (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1) :
    let w : Qubit → Qubit → ℂ := fun b1 b2 => u0p b2 * star (u0p b1) - u0m b2 * star (u0m b1)
    let c : ℂ := ((1 - ‖vecIP u0p u0m‖ ^ 2 : ℝ) : ℂ)
    (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (u0p b2) * u0p b1)) = c ∧
    (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (u0m b2) * u0m b1)) = -c ∧
    (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (orthQubitVec u0p b2) * orthQubitVec u0p b1)) = -c ∧
    (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (orthQubitVec u0m b2) * orthQubitVec u0m b1)) = c := by
  intro w c
  have hNormSq : (vecIP u0p u0m) * star (vecIP u0p u0m) = ((‖vecIP u0p u0m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hNormSq' : (vecIP u0m u0p) * (vecIP u0p u0m) = ((‖vecIP u0p u0m‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : vecIP u0m u0p = star (vecIP u0p u0m) := by
      simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [hconj, mul_comm]; exact hNormSq
  have h1 : ∀ x y : Qubit → ℂ,
      (∑ b1 : Qubit, ∑ b2 : Qubit, (x b2 * star (x b1)) * (star (y b2) * y b1)) =
      vecIP y x * vecIP x y := by
    intro x y
    simp only [vecIP, Fin.sum_univ_two]; ring
  have hSplit : ∀ y : Qubit → ℂ,
      (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (y b2) * y b1)) =
      vecIP y u0p * vecIP u0p y - vecIP y u0m * vecIP u0m y := by
    intro y
    have hS : (∑ b1 : Qubit, ∑ b2 : Qubit, w b1 b2 * (star (y b2) * y b1)) =
        (∑ b1 : Qubit, ∑ b2 : Qubit, (u0p b2 * star (u0p b1)) * (star (y b2) * y b1)) -
        (∑ b1 : Qubit, ∑ b2 : Qubit, (u0m b2 * star (u0m b1)) * (star (y b2) * y b1)) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib]
    rw [hS, h1 u0p y, h1 u0m y]
  have hOrth_self : ∀ x : Qubit → ℂ, vecIP (orthQubitVec x) x = 0 := by
    intro x; simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]; ring
  have hOrth_cross : vecIP (orthQubitVec u0p) u0m * vecIP u0m (orthQubitVec u0p) =
      1 - vecIP u0m u0p * vecIP u0p u0m := by
    have hDet : (star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1) *
        (star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1) = 1 := by
      simpa only [vecIP, Fin.sum_univ_two, mul_one] using congrArg₂ (· * ·) hu0p hu0m
    simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    linear_combination hDet
  have hOrth_cross2 : vecIP (orthQubitVec u0m) u0p * vecIP u0p (orthQubitVec u0m) =
      1 - vecIP u0m u0p * vecIP u0p u0m := by
    have hDet : (star (u0p 0) * u0p 0 + star (u0p 1) * u0p 1) *
        (star (u0m 0) * u0m 0 + star (u0m 1) * u0m 1) = 1 := by
      simpa only [vecIP, Fin.sum_univ_two, mul_one] using congrArg₂ (· * ·) hu0p hu0m
    simp only [vecIP, orthQubitVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    linear_combination hDet
  have hc_eq : c = 1 - vecIP u0m u0p * vecIP u0p u0m := by
    dsimp [c]; rw [Complex.ofReal_sub, Complex.ofReal_one, hNormSq']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSplit u0p, hu0p, one_mul, hc_eq]; ring
  · rw [hSplit u0m, hu0m, one_mul, hc_eq]; ring
  · rw [hSplit (orthQubitVec u0p), hOrth_self u0p, zero_mul, zero_sub, hOrth_cross, hc_eq]
  · rw [hSplit (orthQubitVec u0m), hOrth_self u0m, zero_mul, sub_zero, hOrth_cross2, hc_eq]

/-- Exact column-0 and column-1 Gram formulas for `ActiveSliceFormGen G0 h`! -/
theorem activeSliceFormGen_col_grams {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hHerm : G0.IsHermitian) (hSq : G0 * G0 = 1)
    (h : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G0 h)
    (b1 b2 : Qubit) :
    (gBlk h b2 0)ᴴ * gBlk h b1 0 =
      (star (F.u0p b2) * F.u0p b1) • invSectorP G0 0 +
      (star (F.u0m b2) * F.u0m b1) • invSectorP G0 1 ∧
    (gBlk h b2 1)ᴴ * gBlk h b1 1 =
      (star (orthQubitVec F.u0p b2) * orthQubitVec F.u0p b1) • (F.Wᴴ * invSectorP G0 0 * F.W) +
      (star (orthQubitVec F.u0m b2) * orthQubitVec F.u0m b1) • (F.Wᴴ * invSectorP G0 1 * F.W) := by
  have hP_h := invSectorP_herm G0 hHerm
  have hP_2 := invSectorP_idem G0 hSq
  have hP_o := invSectorP_orth G0 hSq
  have hP01 : invSectorP G0 0 * invSectorP G0 1 = 0 := hP_o 0 1 (by decide)
  have hP10 : invSectorP G0 1 * invSectorP G0 0 = 0 := hP_o 1 0 (by decide)
  constructor
  · rw [F.hBlk0 b2, F.hBlk0 b1]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hP_h 0, hP_h 1]
    have hA : invSectorP G0 0 * F.V0ᴴ * (F.V0 * invSectorP G0 0) = invSectorP G0 0 := by
      calc invSectorP G0 0 * F.V0ᴴ * (F.V0 * invSectorP G0 0)
          = invSectorP G0 0 * (F.V0ᴴ * F.V0) * invSectorP G0 0 := by simp only [Matrix.mul_assoc]
        _ = invSectorP G0 0 := by rw [F.hV0_l, Matrix.mul_one, hP_2 0]
    have hB : invSectorP G0 0 * F.V0ᴴ * (F.V0 * invSectorP G0 1) = 0 := by
      calc invSectorP G0 0 * F.V0ᴴ * (F.V0 * invSectorP G0 1)
          = invSectorP G0 0 * (F.V0ᴴ * F.V0) * invSectorP G0 1 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [F.hV0_l, Matrix.mul_one, hP01]
    have hC : invSectorP G0 1 * F.V0ᴴ * (F.V0 * invSectorP G0 0) = 0 := by
      calc invSectorP G0 1 * F.V0ᴴ * (F.V0 * invSectorP G0 0)
          = invSectorP G0 1 * (F.V0ᴴ * F.V0) * invSectorP G0 0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [F.hV0_l, Matrix.mul_one, hP10]
    have hD : invSectorP G0 1 * F.V0ᴴ * (F.V0 * invSectorP G0 1) = invSectorP G0 1 := by
      calc invSectorP G0 1 * F.V0ᴴ * (F.V0 * invSectorP G0 1)
          = invSectorP G0 1 * (F.V0ᴴ * F.V0) * invSectorP G0 1 := by simp only [Matrix.mul_assoc]
        _ = invSectorP G0 1 := by rw [F.hV0_l, Matrix.mul_one, hP_2 1]
    rw [hA, hB, hC, hD]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
  · rw [F.hBlk1 b2, F.hBlk1 b1]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [hP_h 0, hP_h 1]
    have hA : F.Wᴴ * (invSectorP G0 0 * F.V0ᴴ) * (F.V0 * invSectorP G0 0 * F.W) =
        F.Wᴴ * invSectorP G0 0 * F.W := by
      calc F.Wᴴ * (invSectorP G0 0 * F.V0ᴴ) * (F.V0 * invSectorP G0 0 * F.W)
          = F.Wᴴ * (invSectorP G0 0 * (F.V0ᴴ * F.V0) * invSectorP G0 0) * F.W := by
            simp only [Matrix.mul_assoc]
        _ = F.Wᴴ * invSectorP G0 0 * F.W := by rw [F.hV0_l, Matrix.mul_one, hP_2 0, Matrix.mul_assoc]
    have hB : F.Wᴴ * (invSectorP G0 0 * F.V0ᴴ) * (F.V0 * invSectorP G0 1 * F.W) = 0 := by
      calc F.Wᴴ * (invSectorP G0 0 * F.V0ᴴ) * (F.V0 * invSectorP G0 1 * F.W)
          = F.Wᴴ * (invSectorP G0 0 * (F.V0ᴴ * F.V0) * invSectorP G0 1) * F.W := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [F.hV0_l, Matrix.mul_one, hP01, Matrix.mul_zero, Matrix.zero_mul]
    have hC : F.Wᴴ * (invSectorP G0 1 * F.V0ᴴ) * (F.V0 * invSectorP G0 0 * F.W) = 0 := by
      calc F.Wᴴ * (invSectorP G0 1 * F.V0ᴴ) * (F.V0 * invSectorP G0 0 * F.W)
          = F.Wᴴ * (invSectorP G0 1 * (F.V0ᴴ * F.V0) * invSectorP G0 0) * F.W := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [F.hV0_l, Matrix.mul_one, hP10, Matrix.mul_zero, Matrix.zero_mul]
    have hD : F.Wᴴ * (invSectorP G0 1 * F.V0ᴴ) * (F.V0 * invSectorP G0 1 * F.W) =
        F.Wᴴ * invSectorP G0 1 * F.W := by
      calc F.Wᴴ * (invSectorP G0 1 * F.V0ᴴ) * (F.V0 * invSectorP G0 1 * F.W)
          = F.Wᴴ * (invSectorP G0 1 * (F.V0ᴴ * F.V0) * invSectorP G0 1) * F.W := by
            simp only [Matrix.mul_assoc]
        _ = F.Wᴴ * invSectorP G0 1 * F.W := by rw [F.hV0_l, Matrix.mul_one, hP_2 1, Matrix.mul_assoc]
    rw [hA, hB, hC, hD]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring

/-- Helper: `invSectorP G0 0 - invSectorP G0 1 = G0`. -/
theorem invSectorP_sub_eq {M : Type*} [DecidableEq M] (G0 : CMatrix M M) :
    invSectorP G0 0 - invSectorP G0 1 = G0 := by
  ext i j
  simp only [invSectorP, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast; ring

/-- **Universal Two-Site `Φ_B` Extraction (`twoSite_phiB_extract`):**
Directly from literal `ctx.hAnn (localLiftB h * localLiftA g)` for ANY finite mediator `Qubit × B`,
ANY zero-diagonal `H ≠ 0`, ANY diagonal `ω = diag(w)`, ANY `g` with `localLiftA g ∈ ctx.G`, and
ANY active `h` with `localLiftB h ∈ ctx.G` and `Fh : ActiveSliceFormGen GtB h` (`‖vecIP Fh.u0p Fh.u0m‖ < 1`),
proves that for EVERY `r, s : Qubit`:
`InStrictB2L H ((gBlk g s 0)ᴴ * X0 * gBlk g r 0 + (gBlk g s 1)ᴴ * X1 * gBlk g r 1)`
where `X0 = w(0,0) • GtB - w(0,1) • (Fh.Wᴴ * GtB * Fh.W)` and
`X1 = w(1,0) • GtB - w(1,1) • (Fh.Wᴴ * GtB * Fh.W)`! -/
theorem twoSite_phiB_extract
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (GtB : CMatrix (Qubit × B) (Qubit × B))
    (hGtB_herm : GtB.IsHermitian) (hGtB_sq : GtB * GtB = 1)
    (Fh : ActiveSliceFormGen GtB h)
    (hip_lt : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (r s : Qubit) :
    let Q1B := Fh.Wᴴ * GtB * Fh.W
    let X0 := (w (0, 0) : ℂ) • GtB - (w (0, 1) : ℂ) • Q1B
    let X1 := (w (1, 0) : ℂ) • GtB - (w (1, 1) : ℂ) • Q1B
    InStrictB2L H ((gBlk g s 0)ᴴ * X0 * gBlk g r 0 + (gBlk g s 1)ᴴ * X1 * gBlk g r 1) := by
  intro Q1B X0 X1
  have hPairL : ∀ b1 b2 : Qubit,
      InStrictB2L H
        (∑ a : Qubit,
          (gBlk g s a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2 b)ᴴ * gBlk h b1 b)) *
          gBlk g r a) := by
    intro b1 b2
    apply mem_L_complex_of_ann_kern H hDiag hNe
    intro X hXd hTrH
    have hProdMem : localLiftB h * localLiftA g ∈ ctx.G := ctx.hG_mul _ hh _ hg
    have hAnn := (ctx.hAnn _ hProdMem X ((hKern X).mpr ⟨hXd, hTrH⟩)).1
    have hEntry := congrFun (congrFun hAnn (r, b1)) (s, b2)
    rw [hω_diag, partialTraceRight_localLiftB_mul_localLiftA_diag_entry w h g X r b1 s b2] at hEntry
    simpa only [Matrix.zero_apply] using hEntry
  let wt : Qubit → Qubit → ℂ := fun b1 b2 => Fh.u0p b2 * star (Fh.u0p b1) - Fh.u0m b2 * star (Fh.u0m b1)
  let cR : ℝ := 1 - ‖vecIP Fh.u0p Fh.u0m‖ ^ 2
  have hcR_pos : 0 < cR := by
    dsimp [cR]
    have h0 : 0 ≤ ‖vecIP Fh.u0p Fh.u0m‖ := norm_nonneg _
    nlinarith only [h0, hip_lt]
  have hcC_ne : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcR_pos.ne'
  -- Linear combination over `(b1, b2)` stays in `InStrictB2L H`:
  have hCombL : InStrictB2L H
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        wt b1 b2 • (∑ a : Qubit,
          (gBlk g s a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2 b)ᴴ * gBlk h b1 b)) *
          gBlk g r a)) := by
    have hRow : ∀ b1 : Qubit, InStrictB2L H
        (∑ b2 : Qubit, wt b1 b2 • (∑ a : Qubit,
          (gBlk g s a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2 b)ᴴ * gBlk h b1 b)) *
          gBlk g r a)) := fun b1 => by
      rw [Fin.sum_univ_two]
      exact inStrictB2L_add (inStrictB2L_smul _ (hPairL b1 0)) (inStrictB2L_smul _ (hPairL b1 1))
    rw [Fin.sum_univ_two]
    exact inStrictB2L_add (hRow 0) (hRow 1)
  obtain ⟨hw_p0, hw_m0, hw_p1, hw_m1⟩ := qubit_phi_weights_identities Fh.u0p Fh.u0m Fh.hu0p Fh.hu0m
  have hPhi0 : (∑ b1 : Qubit, ∑ b2 : Qubit, wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) =
      (cR : ℂ) • GtB := by
    have hSub : ∀ b1 b2 : Qubit,
        wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0) =
        (wt b1 b2 * (star (Fh.u0p b2) * Fh.u0p b1)) • invSectorP GtB 0 +
        (wt b1 b2 * (star (Fh.u0m b2) * Fh.u0m b1)) • invSectorP GtB 1 := by
      intro b1 b2
      rw [(activeSliceFormGen_col_grams GtB hGtB_herm hGtB_sq h Fh b1 b2).1, smul_add, smul_smul,
        smul_smul]
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hw_p0, hw_m0, neg_smul, ← sub_eq_add_neg, ← smul_sub, invSectorP_sub_eq]
  have hPhi1 : (∑ b1 : Qubit, ∑ b2 : Qubit, wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1)) =
      (-(cR : ℂ)) • Q1B := by
    have hSub : ∀ b1 b2 : Qubit,
        wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1) =
        (wt b1 b2 * (star (orthQubitVec Fh.u0p b2) * orthQubitVec Fh.u0p b1)) •
          (Fh.Wᴴ * invSectorP GtB 0 * Fh.W) +
        (wt b1 b2 * (star (orthQubitVec Fh.u0m b2) * orthQubitVec Fh.u0m b1)) •
          (Fh.Wᴴ * invSectorP GtB 1 * Fh.W) := by
      intro b1 b2
      rw [(activeSliceFormGen_col_grams GtB hGtB_herm hGtB_sq h Fh b1 b2).2, smul_add, smul_smul,
        smul_smul]
    simp_rw [hSub, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [hw_p1, hw_m1]
    have hDiff : Fh.Wᴴ * invSectorP GtB 0 * Fh.W - Fh.Wᴴ * invSectorP GtB 1 * Fh.W = Q1B := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, invSectorP_sub_eq]
    rw [← hDiff]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEq :
      (∑ b1 : Qubit, ∑ b2 : Qubit,
        wt b1 b2 • (∑ a : Qubit,
          (gBlk g s a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2 b)ᴴ * gBlk h b1 b)) *
          gBlk g r a)) =
      (cR : ℂ) • ((gBlk g s 0)ᴴ * X0 * gBlk g r 0 + (gBlk g s 1)ᴴ * X1 * gBlk g r 1) := by
    have hExpand : ∀ b1 b2 : Qubit,
        wt b1 b2 • (∑ a : Qubit,
          (gBlk g s a)ᴴ *
          (∑ b : Qubit, (w (a, b) : ℂ) • ((gBlk h b2 b)ᴴ * gBlk h b1 b)) *
          gBlk g r a) =
        ((gBlk g s 0)ᴴ * ((w (0, 0) : ℂ) • (wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) +
          (w (0, 1) : ℂ) • (wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1))) * gBlk g r 0) +
        ((gBlk g s 1)ᴴ * ((w (1, 0) : ℂ) • (wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) +
          (w (1, 1) : ℂ) • (wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1))) * gBlk g r 1) := by
      intro b1 b2
      simp only [Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_add, smul_smul, mul_comm (wt b1 b2)]
    simp_rw [hExpand, Finset.sum_add_distrib]
    have hFactor : ∀ (A C : CMatrix (Qubit × B) (Qubit × B)) (c0 c1 : ℂ),
        (∑ b1 : Qubit, ∑ b2 : Qubit,
          A * (c0 • (wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) +
               c1 • (wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1))) * C) =
        (cR : ℂ) • (A * (c0 • GtB - c1 • Q1B) * C) := by
      intro A C c0 c1
      have hPush : ∀ b1 b2 : Qubit,
          A * (c0 • (wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) +
               c1 • (wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1))) * C =
          c0 • (A * (wt b1 b2 • ((gBlk h b2 0)ᴴ * gBlk h b1 0)) * C) +
          c1 • (A * (wt b1 b2 • ((gBlk h b2 1)ᴴ * gBlk h b1 1)) * C) := by
        intro b1 b2
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp_rw [hPush, Finset.sum_add_distrib, ← Finset.smul_sum]
      simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hPhi0, hPhi1]
      simp only [Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, smul_sub, smul_neg, smul_smul, neg_smul, mul_neg]
      rw [sub_eq_add_neg, mul_comm c0 (cR : ℂ), mul_comm c1 (cR : ℂ)]
    rw [hFactor (gBlk g s 0)ᴴ (gBlk g r 0) (w (0, 0) : ℂ) (w (0, 1) : ℂ),
        hFactor (gBlk g s 1)ᴴ (gBlk g r 1) (w (1, 0) : ℂ) (w (1, 1) : ℂ), smul_add]
  rw [hEq] at hCombL
  have hFinal := inStrictB2L_smul (cR : ℂ)⁻¹ hCombL
  rwa [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul] at hFinal

/-- Helper: exact entry formula for `localLiftA g * localLiftB h`. -/
theorem localLiftA_mul_localLiftB_apply {M : Type*} [Fintype M] [DecidableEq M]
    (g h : CMatrix (Qubit × M) (Qubit × M)) (a' b' a b : Qubit) (m' m : M) :
    (localLiftA g * localLiftB h) ((a', b'), m') ((a, b), m) =
      (gBlk g a' a * gBlk h b' b) m' m := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, localLiftA_apply, localLiftB_apply, gBlk]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b']
    · simp only [↓reduceIte, one_mul]
    · intro b0 _ hb0; apply Finset.sum_eq_zero; intro m0 _; simp [Ne.symm hb0]
    · intro hb'; exact absurd (Finset.mem_univ b') hb'
  · intro a0 _ ha0; apply Finset.sum_eq_zero; intro b0 _; apply Finset.sum_eq_zero; intro m0 _
    simp [ha0]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Exact diagonal-`ω` entry formula for `partialTraceRight ((localLiftA g * localLiftB h) * (ω ⊗ₖ X) * ...)`. -/
theorem partialTraceRight_localLiftA_mul_localLiftB_diag_entry {M : Type*} [Fintype M] [DecidableEq M]
    (w : Path → ℝ) (g h : CMatrix (Qubit × M) (Qubit × M)) (X : CMatrix M M)
    (a1' b1' a2' b2' : Qubit) :
    partialTraceRight ((localLiftA g * localLiftB h) *
        (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ X) *
        (localLiftA g * localLiftB h)ᴴ) (a1', b1') (a2', b2') =
      Matrix.trace
        ((∑ b : Qubit,
          (gBlk h b2' b)ᴴ *
          (∑ a : Qubit, (w (a, b) : ℂ) • ((gBlk g a2' a)ᴴ * gBlk g a1' a)) *
          gBlk h b1' b) * X) := by
  have hU_entry_raw := localLiftA_mul_localLiftB_apply g h
  generalize hU_def : localLiftA g * localLiftB h = U
  have hU_entry : ∀ a' b' a b m' m,
      U ((a', b'), m') ((a, b), m) = (gBlk g a' a * gBlk h b' b) m' m := by
    rw [← hU_def]; exact hU_entry_raw
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fintype.sum_prod_type]
  have hLHS :
      (∑ m' : M, ∑ a2 : Qubit, ∑ b2 : Qubit, ∑ m2 : M,
        (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ m1 : M,
          U ((a1', b1'), m') ((a1, b1), m1) *
            ((if (a1, b1) = (a2, b2) then (w (a1, b1) : ℂ) else 0) * X m1 m2)) *
        star (U ((a2', b2'), m') ((a2, b2), m2))) =
      ∑ b : Qubit, ∑ a : Qubit, ∑ m2 : M, ∑ m1 : M, ∑ m' : M,
        (w (a, b) : ℂ) * star ((gBlk g a2' a * gBlk h b2' b) m' m2) *
          (gBlk g a1' a * gBlk h b1' b) m' m1 * X m1 m2 := by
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
        · intro hb2; exact absurd (Finset.mem_univ b2) hb2
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b1 _; apply Finset.sum_eq_zero; intro m1 _
        have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha1 (congrArg Prod.fst h0)
        simp [hne]
      · intro ha2; exact absurd (Finset.mem_univ a2) ha2
    simp_rw [hStep, hU_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Finset.sum_comm)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    refine Finset.sum_congr rfl fun m' _ => by ring
  rw [hLHS]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  have hRHS : ∀ m2 m1 : M,
      (∑ b : Qubit, ∑ m3 : M,
        (∑ m4 : M, star (gBlk h b2' b m4 m2) *
          (∑ a : Qubit, (w (a, b) : ℂ) *
            ∑ m' : M, star (gBlk g a2' a m' m4) * gBlk g a1' a m' m3)) *
        gBlk h b1' b m3 m1) =
      ∑ b : Qubit, ∑ a : Qubit, ∑ m' : M,
        (w (a, b) : ℂ) * star ((gBlk g a2' a * gBlk h b2' b) m' m2) *
          (gBlk g a1' a * gBlk h b1' b) m' m1 := by
    intro m2 m1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hIn : ∀ m3 : M,
        (∑ m4 : M, star (gBlk h b2' b m4 m2) *
          (∑ a : Qubit, (w (a, b) : ℂ) *
            ∑ m' : M, star (gBlk g a2' a m' m4) * gBlk g a1' a m' m3)) *
          gBlk h b1' b m3 m1 =
        ∑ a : Qubit, ∑ m' : M,
          (w (a, b) : ℂ) * (∑ m4 : M, star (gBlk g a2' a m' m4) * star (gBlk h b2' b m4 m2)) *
            (gBlk g a1' a m' m3 * gBlk h b1' b m3 m1) := by
      intro m3
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => ?_
      refine Finset.sum_congr rfl fun m4 _ => by ring
    simp_rw [hIn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have hFactorSum : (∑ m3 : M, (w (a, b) : ℂ) *
          (∑ m4 : M, star (gBlk g a2' a m' m4) * star (gBlk h b2' b m4 m2)) *
          (gBlk g a1' a m' m3 * gBlk h b1' b m3 m1)) =
        (w (a, b) : ℂ) * star ((gBlk g a2' a * gBlk h b2' b) m' m2) *
          (gBlk g a1' a * gBlk h b1' b) m' m1 := by
      rw [← Finset.mul_sum]
      congr 1
      · congr 1
        rw [Matrix.mul_apply, star_sum]
        refine Finset.sum_congr rfl fun m4 _ => by rw [star_mul']
    exact hFactorSum
  simp_rw [hRHS, Finset.sum_mul]
  -- LHS: `∑ b, ∑ a, ∑ m2, ∑ m1, ∑ m', F b a m2 m1 m'`
  -- RHS: `∑ m2, ∑ m1, ∑ b, ∑ a, ∑ m', F b a m2 m1 m'`
  let F : Qubit → Qubit → M → M → M → ℂ := fun b a m2 m1 m' =>
    (w (a, b) : ℂ) * star ((gBlk g a2' a * gBlk h b2' b) m' m2) *
      (gBlk g a1' a * gBlk h b1' b) m' m1 * X m1 m2
  change (∑ b : Qubit, ∑ a : Qubit, ∑ m2 : M, ∑ m1 : M, ∑ m' : M, F b a m2 m1 m') =
    ∑ m2 : M, ∑ m1 : M, ∑ b : Qubit, ∑ a : Qubit, ∑ m' : M, F b a m2 m1 m'
  trans (∑ m2 : M, ∑ b : Qubit, ∑ a : Qubit, ∑ m1 : M, ∑ m' : M, F b a m2 m1 m')
  · rw [Finset.sum_comm]
    trans (∑ b : Qubit, ∑ m2 : M, ∑ a : Qubit, ∑ m1 : M, ∑ m' : M, F b a m2 m1 m')
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun m2 _ => ?_
    trans (∑ b : Qubit, ∑ m1 : M, ∑ a : Qubit, ∑ m' : M, F b a m2 m1 m')
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]

/-- **Symmetric Two-Site `Φ_A` Extraction (`twoSite_phiA_extract`):**
Directly from literal `ctx.hAnn (localLiftA g * localLiftB h)`, extracts for EVERY `r, s : Qubit`:
`InStrictB2L H ((gBlk h s 0)ᴴ * Y0 * gBlk h r 0 + (gBlk h s 1)ᴴ * Y1 * gBlk h r 1)`
where `Y0 = w(0,0) • GtA - w(1,0) • (Fg.Wᴴ * GtA * Fg.W)` and
`Y1 = w(0,1) • GtA - w(1,1) • (Fg.Wᴴ * GtA * Fg.W)`! -/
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
    dsimp [cR]; have h0 : 0 ≤ ‖vecIP Fg.u0p Fg.u0m‖ := norm_nonneg _; nlinarith only [h0, hip_lt]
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
  have hEq :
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
  rw [hEq] at hCombL
  have hFinal := inStrictB2L_smul (cR : ℂ)⁻¹ hCombL
  rwa [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul] at hFinal

/-- **Group Closure of `IsSectorMonomialABPerm P` under Adjoint (Inverse)!** -/
theorem isSectorMonomialABPerm_conjTranspose {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M) (hPherm : ∀ s, (P s)ᴴ = P s)
    (U : CMatrix (Whole M) (Whole M))
    (hU : IsSectorMonomialABPerm P U) :
    IsSectorMonomialABPerm P Uᴴ := by
  obtain ⟨πA, πB, σ, V, hE⟩ := hU
  let πA' : Qubit → Equiv.Perm Qubit := fun s => (πA (σ.symm s)).symm
  let πB' : Qubit → Equiv.Perm Qubit := fun s => (πB (σ.symm s)).symm
  let σ' : Equiv.Perm Qubit := σ.symm
  let V' : Qubit → Qubit → Qubit → CMatrix M M := fun a b s =>
    (V (πA' s a) (πB' s b) (σ.symm s))ᴴ
  refine ⟨πA', πB', σ', V', ?_⟩
  intro a' b' m' a b m
  rw [Matrix.conjTranspose_apply, hE a b m a' b' m', star_sum]
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [πA', πB', σ', V', Equiv.apply_symm_apply]
  by_cases ha : a = πA (σ.symm s) a'
  · by_cases hb : b = πB (σ.symm s) b'
    · have ha' : a' = (πA (σ.symm s)).symm a := by rw [ha, Equiv.symm_apply_apply]
      have hb' : b' = (πB (σ.symm s)).symm b := by rw [hb, Equiv.symm_apply_apply]
      rw [if_pos ⟨ha, hb⟩, if_pos ⟨ha', hb'⟩]
      have hMat : ((P s * V a' b' (σ.symm s) * P (σ.symm s))ᴴ) m' m =
          (P (σ.symm s) * (V a' b' (σ.symm s))ᴴ * P s) m' m := by
        simp only [Matrix.conjTranspose_mul, hPherm, Matrix.mul_assoc]
      rw [← ha', ← hb', ← hMat, Matrix.conjTranspose_apply]
    · have hb' : ¬ (b' = (πB (σ.symm s)).symm b) := fun h0 => hb (by rw [h0, Equiv.apply_symm_apply])
      simp [ha, hb, hb']
  · have ha' : ¬ (a' = (πA (σ.symm s)).symm a) := fun h0 => ha (by rw [h0, Equiv.apply_symm_apply])
    simp [ha, ha']

/-- **Group Closure of `IsSectorMonomialABPerm P` under Multiplication!** -/
theorem isSectorMonomialABPerm_mul {M : Type} [Fintype M] [DecidableEq M]
    (P : Qubit → CMatrix M M)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (U1 U2 : CMatrix (Whole M) (Whole M))
    (h1 : IsSectorMonomialABPerm P U1) (h2 : IsSectorMonomialABPerm P U2) :
    IsSectorMonomialABPerm P (U1 * U2) := by
  obtain ⟨πA1, πB1, σ1, V1, hE1⟩ := h1
  obtain ⟨πA2, πB2, σ2, V2, hE2⟩ := h2
  refine ⟨fun s => (πA2 s).trans (πA1 (σ2 s)), fun s => (πB2 s).trans (πB1 (σ2 s)),
    σ2.trans σ1, fun a b s => V1 (πA2 s a) (πB2 s b) (σ2 s) * P (σ2 s) * V2 a b s, ?_⟩
  intro a' b' m' a b m
  rw [Matrix.mul_apply]
  have hSplit : ∀ f : Whole M → ℂ,
      (∑ x : Whole M, f x) = ∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M, f ((ax, bx), mx) := fun f =>
    (Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)
  rw [hSplit]
  simp_rw [hE1, hE2]
  have hTerm : ∀ ax bx : Qubit, ∀ mx : M,
      (∑ s1 : Qubit, if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx else 0) *
      (∑ s2 : Qubit, if ax = πA2 s2 a ∧ bx = πB2 s2 b then (P (σ2 s2) * V2 a b s2 * P s2) mx m else 0) =
      ∑ s2 : Qubit, ∑ s1 : Qubit,
        (if ax = πA2 s2 a ∧ bx = πB2 s2 b then
          if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then
            (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx * (P (σ2 s2) * V2 a b s2 * P s2) mx m
          else 0
        else 0) := by
    intro ax bx mx
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    by_cases h2c : ax = πA2 s2 a ∧ bx = πB2 s2 b <;> by_cases h1c : a' = πA1 s1 ax ∧ b' = πB1 s1 bx <;>
      simp [h1c, h2c]
  simp_rw [hTerm]
  trans (∑ s2 : Qubit, ∑ s1 : Qubit, ∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M,
      if ax = πA2 s2 a ∧ bx = πB2 s2 b then
        if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then
          (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx * (P (σ2 s2) * V2 a b s2 * P s2) mx m
        else 0
      else 0)
  · rw [Finset.sum_comm]
    trans (∑ ax : Qubit, ∑ s2 : Qubit, ∑ s1 : Qubit, ∑ bx : Qubit, ∑ mx : M,
        if ax = πA2 s2 a ∧ bx = πB2 s2 b then
          if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then
            (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx * (P (σ2 s2) * V2 a b s2 * P s2) mx m
          else 0
        else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [Finset.sum_comm]
      trans (∑ bx : Qubit, ∑ s2 : Qubit, ∑ s1 : Qubit, ∑ mx : M,
          if ax = πA2 s2 a ∧ bx = πB2 s2 b then
            if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then
              (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx * (P (σ2 s2) * V2 a b s2 * P s2) mx m
            else 0
          else 0)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bx _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun s2 _ => ?_
    have hInner : ∀ s1 : Qubit,
        (∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M,
          if ax = πA2 s2 a ∧ bx = πB2 s2 b then
            if a' = πA1 s1 ax ∧ b' = πB1 s1 bx then
              (P (σ1 s1) * V1 ax bx s1 * P s1) m' mx * (P (σ2 s2) * V2 a b s2 * P s2) mx m
            else 0
          else 0) =
        if a' = πA1 s1 (πA2 s2 a) ∧ b' = πB1 s1 (πB2 s2 b) then
          ((P (σ1 s1) * V1 (πA2 s2 a) (πB2 s2 b) s1 * P s1) * (P (σ2 s2) * V2 a b s2 * P s2)) m' m
        else 0 := by
      intro s1
      rw [Finset.sum_eq_single (πA2 s2 a)]
      · rw [Finset.sum_eq_single (πB2 s2 b)]
        · by_cases h1c : a' = πA1 s1 (πA2 s2 a) ∧ b' = πB1 s1 (πB2 s2 b)
          · simp only [true_and, ↓reduceIte, h1c, Matrix.mul_apply]
          · simp [h1c]
        · intro bx _ hbx; apply Finset.sum_eq_zero; intro mx _; simp [hbx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ax _ hax; apply Finset.sum_eq_zero; intro bx _; apply Finset.sum_eq_zero; intro mx _
        simp [hax]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hInner]
    rw [Finset.sum_eq_single (σ2 s2)]
    · simp only [Equiv.trans_apply]
      by_cases h1c : a' = πA1 (σ2 s2) (πA2 s2 a) ∧ b' = πB1 (σ2 s2) (πB2 s2 b)
      · rw [if_pos h1c, if_pos h1c]
        simp only [Matrix.mul_assoc]
        have hP2 : P (σ2 s2) * (P (σ2 s2) * (V2 a b s2 * P s2)) = P (σ2 s2) * (V2 a b s2 * P s2) := by
          rw [← Matrix.mul_assoc, hPidem]
        rw [hP2]
      · simp [h1c]
    · intro s1 _ hs1
      have hZero : (P (σ1 s1) * V1 (πA2 s2 a) (πB2 s2 b) s1 * P s1) * (P (σ2 s2) * V2 a b s2 * P s2) = 0 := by
        calc (P (σ1 s1) * V1 (πA2 s2 a) (πB2 s2 b) s1 * P s1) * (P (σ2 s2) * V2 a b s2 * P s2)
            = P (σ1 s1) * V1 (πA2 s2 a) (πB2 s2 b) s1 * (P s1 * P (σ2 s2)) * V2 a b s2 * P s2 := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPorth s1 (σ2 s2) hs1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [hZero, Matrix.zero_apply, ite_self]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Generalized Mediator-Sector-Monomial Gate (`IsMediatorSectorMonomial`):**
For ANY finite index set `S` of orthogonal mediator projectors `P : S → CMatrix M M`,
a unitary `U` on `Whole M` is `IsMediatorSectorMonomial P U` if there is a sector permutation
`σ : Equiv.Perm S`, arbitrary local qubit matrices `UA, UB : S → CMatrix Qubit Qubit`, and
mediator intertwiners `V : S → CMatrix M M` such that
`U = ∑ s : S, (UA s ⊗ₖ UB s) ⊗ₖ (P (σ s) * V s * P s)`!
Unlike `IsSectorMonomialABPerm`, `UA s` and `UB s` are ARBITRARY `2 × 2` matrices (including
`Hadamard`), while `σ` does not depend on `(a, b)`! -/
def IsMediatorSectorMonomial {M S : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M) (U : CMatrix (Whole M) (Whole M)) : Prop :=
  ∃ (σ : Equiv.Perm S) (UA UB : S → CMatrix Qubit Qubit) (V : S → CMatrix M M),
    ∀ (a' b' : Qubit) (m' : M) (a b : Qubit) (m : M),
      U ((a', b'), m') ((a, b), m) =
        ∑ s : S, UA s a' a * UB s b' b * (P (σ s) * V s * P s) m' m

/-- Helper: identity is `IsMediatorSectorMonomial P` when `∑ s, P s = 1` and `P` are orthogonal idempotents. -/
theorem isMediatorSectorMonomial_one {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M) (hPidem : ∀ s, P s * P s = P s) (hPsum : ∑ s : S, P s = 1) :
    IsMediatorSectorMonomial P 1 := by
  refine ⟨Equiv.refl S, fun _ => 1, fun _ => 1, fun _ => 1, ?_⟩
  intro a' b' m' a b m
  have h1 : ∀ s : S, P s * (1 : CMatrix M M) * P s = P s := fun s => by
    rw [Matrix.mul_one, hPidem s]
  simp_rw [Equiv.refl_apply, h1]
  by_cases ha : a' = a
  · by_cases hb : b' = b
    · subst ha; subst hb
      simp only [Matrix.one_apply_eq, one_mul]
      have hSumE : (∑ s : S, P s m' m) = (1 : CMatrix M M) m' m := by
        rw [← Matrix.sum_apply, hPsum]
      rw [hSumE]
      by_cases hm : m' = m <;> simp [hm, Matrix.one_apply]
    · have hne : ((a', b'), m') ≠ ((a, b), m) := fun h0 => hb (congrArg (fun x => x.1.2) h0)
      simp [hne, Matrix.one_apply, hb]
  · have hne : ((a', b'), m') ≠ ((a, b), m) := fun h0 => ha (congrArg (fun x => x.1.1) h0)
    simp [hne, Matrix.one_apply, ha]

/-- **Composition Closure of `IsMediatorSectorMonomial P`!** -/
theorem isMediatorSectorMonomial_mul {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (U1 U2 : CMatrix (Whole M) (Whole M))
    (h1 : IsMediatorSectorMonomial P U1) (h2 : IsMediatorSectorMonomial P U2) :
    IsMediatorSectorMonomial P (U1 * U2) := by
  obtain ⟨σ1, UA1, UB1, V1, hE1⟩ := h1
  obtain ⟨σ2, UA2, UB2, V2, hE2⟩ := h2
  refine ⟨σ2.trans σ1, fun s => UA1 (σ2 s) * UA2 s, fun s => UB1 (σ2 s) * UB2 s,
    fun s => V1 (σ2 s) * P (σ2 s) * V2 s, ?_⟩
  intro a' b' m' a b m
  rw [Matrix.mul_apply]
  have hSplit : ∀ f : Whole M → ℂ,
      (∑ x : Whole M, f x) = ∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M, f ((ax, bx), mx) := by
    intro f
    calc ∑ x : Whole M, f x = ∑ p : Path, ∑ mx : M, f (p, mx) := Fintype.sum_prod_type _
      _ = ∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M, f ((ax, bx), mx) := Fintype.sum_prod_type _
  rw [hSplit]
  simp_rw [hE1, hE2]
  have hProd : ∀ ax bx : Qubit, ∀ mx : M,
      (∑ s1 : S, UA1 s1 a' ax * UB1 s1 b' bx * (P (σ1 s1) * V1 s1 * P s1) m' mx) *
      (∑ s2 : S, UA2 s2 ax a * UB2 s2 bx b * (P (σ2 s2) * V2 s2 * P s2) mx m) =
      ∑ s2 : S, ∑ s1 : S,
        (UA1 s1 a' ax * UA2 s2 ax a) * (UB1 s1 b' bx * UB2 s2 bx b) *
        ((P (σ1 s1) * V1 s1 * P s1) m' mx * (P (σ2 s2) * V2 s2 * P s2) mx m) := by
    intro ax bx mx
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s1 _ => by ring
  simp_rw [hProd]
  -- Pull `∑ s2` and `∑ s1` outside `∑ ax, ∑ bx, ∑ mx`:
  trans (∑ s2 : S, ∑ s1 : S,
    (∑ ax : Qubit, UA1 s1 a' ax * UA2 s2 ax a) *
    (∑ bx : Qubit, UB1 s1 b' bx * UB2 s2 bx b) *
    (∑ mx : M, (P (σ1 s1) * V1 s1 * P s1) m' mx * (P (σ2 s2) * V2 s2 * P s2) mx m))
  · let T : Qubit → Qubit → M → S → S → ℂ := fun ax bx mx s2 s1 =>
      (UA1 s1 a' ax * UA2 s2 ax a) * (UB1 s1 b' bx * UB2 s2 bx b) *
      ((P (σ1 s1) * V1 s1 * P s1) m' mx * (P (σ2 s2) * V2 s2 * P s2) mx m)
    change (∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M, ∑ s2 : S, ∑ s1 : S, T ax bx mx s2 s1) = _
    trans (∑ s2 : S, ∑ s1 : S, ∑ ax : Qubit, ∑ bx : Qubit, ∑ mx : M, T ax bx mx s2 s1)
    · trans (∑ ax : Qubit, ∑ s2 : S, ∑ s1 : S, ∑ bx : Qubit, ∑ mx : M, T ax bx mx s2 s1)
      · refine Finset.sum_congr rfl fun ax _ => ?_
        trans (∑ bx : Qubit, ∑ s2 : S, ∑ s1 : S, ∑ mx : M, T ax bx mx s2 s1)
        · refine Finset.sum_congr rfl fun bx _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s2 _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s2 _ => ?_
          rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun s2 _ => ?_
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun mx _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.sum_eq_single (σ2 s2)]
    · have hMat : (P (σ1 (σ2 s2)) * V1 (σ2 s2) * P (σ2 s2)) * (P (σ2 s2) * V2 s2 * P s2) =
          P ((σ2.trans σ1) s2) * (V1 (σ2 s2) * P (σ2 s2) * V2 s2) * P s2 := by
        simp only [Equiv.trans_apply, Matrix.mul_assoc]
        have hP2 : P (σ2 s2) * (P (σ2 s2) * (V2 s2 * P s2)) = P (σ2 s2) * (V2 s2 * P s2) := by
          rw [← Matrix.mul_assoc, hPidem]
        rw [hP2]
      have hM : (∑ mx : M, (P (σ1 (σ2 s2)) * V1 (σ2 s2) * P (σ2 s2)) m' mx *
          (P (σ2 s2) * V2 s2 * P s2) mx m) =
          (P ((σ2.trans σ1) s2) * (V1 (σ2 s2) * P (σ2 s2) * V2 s2) * P s2) m' m := by
        rw [← Matrix.mul_apply, hMat]
      rw [hM, ← Matrix.mul_apply, ← Matrix.mul_apply]
    · intro s1 _ hs1
      have hZero : (P (σ1 s1) * V1 s1 * P s1) * (P (σ2 s2) * V2 s2 * P s2) = 0 := by
        calc (P (σ1 s1) * V1 s1 * P s1) * (P (σ2 s2) * V2 s2 * P s2)
            = P (σ1 s1) * V1 s1 * (P s1 * P (σ2 s2)) * V2 s2 * P s2 := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPorth s1 (σ2 s2) hs1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
      have hM : (∑ mx : M, (P (σ1 s1) * V1 s1 * P s1) m' mx * (P (σ2 s2) * V2 s2 * P s2) mx m) = 0 := by
        rw [← Matrix.mul_apply, hZero, Matrix.zero_apply]
      rw [hM, mul_zero]
    · intro hMem; exact absurd (Finset.mem_univ (σ2 s2)) hMem

theorem isMediatorSectorMonomial_list_prod {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (hPsum : ∑ s : S, P s = 1)
    (L : List (CMatrix (Whole M) (Whole M)))
    (hL : ∀ U ∈ L, IsMediatorSectorMonomial P U) :
    IsMediatorSectorMonomial P L.prod := by
  induction L with
  | nil => simpa only [List.prod_nil] using isMediatorSectorMonomial_one P hPidem hPsum
  | cons U Us ih =>
    rw [List.prod_cons]
    exact isMediatorSectorMonomial_mul P hPidem hPorth U Us.prod
      (hL U List.mem_cons_self) (ih fun W hW => hL W (List.mem_cons_of_mem U hW))

/-- **Arbitrary-Depth Separability & PPT for `IsMediatorSectorMonomial P`:**
For ANY orthogonal projector family `P : S → CMatrix M M`, ANY `IsMediatorSectorMonomial P U`,
ANY nonnegative diagonal `ω = diag(w)`, and ANY PSD `ρM : CMatrix M M`,
`partialTraceRight (U * (ω ⊗ₖ ρM) * Uᴴ)` is a PSD product sum (hence separable & PPT)! -/
theorem isMediatorSectorMonomial_sep {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M)
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (U : CMatrix (Whole M) (Whole M))
    (hU : IsMediatorSectorMonomial P U)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρM : ρM.PosSemidef) :
    IsPSDProductSum (partialTraceRight (U * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Uᴴ)) := by
  obtain ⟨σ, UA, UB, V, hE⟩ := hU
  let K : S → CMatrix M M := fun s => P (σ s) * V s * P s
  let cM : S → ℝ := fun s => Complex.re (Matrix.trace (K s * ρM * (K s)ᴴ))
  have hcM_nn : ∀ s : S, 0 ≤ cM s := fun s => by
    have hPsd : (K s * ρM * (K s)ᴴ).PosSemidef := hρM.mul_mul_conjTranspose_same (K s)
    dsimp [cM]
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_nonneg; intro m _
    rw [Matrix.diag_apply]
    have hQuad := hPsd.2 (Finsupp.single m (1 : ℂ))
    simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at hQuad
    exact (Complex.le_def.mp hQuad).1
  have hcM_eq : ∀ s : S, Matrix.trace (K s * ρM * (K s)ᴴ) = (cM s : ℂ) := fun s => by
    have hPsd : (K s * ρM * (K s)ᴴ).PosSemidef := hρM.mul_mul_conjTranspose_same (K s)
    apply Complex.ext
    · simp [cM]
    · simp only [Complex.ofReal_im]
      rw [Matrix.trace, Complex.im_sum]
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
          = (P t * (V t)ᴴ * P (σ t)) * (P (σ s) * V s * P s) := by
            simp only [K, Matrix.conjTranspose_mul, hPherm, Matrix.mul_assoc]
        _ = P t * (V t)ᴴ * (P (σ t) * P (σ s)) * V s * P s := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPorth (σ t) (σ s) hNe, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hKtKs, Matrix.zero_mul, Matrix.trace_zero]
  have hEq : partialTraceRight (U * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Uᴴ) =
      ∑ s : S, ∑ p : Path,
        (((cM s * w p : ℝ) : ℂ) •
          ((Matrix.of fun a1 a2 => UA s a1 p.1 * star (UA s a2 p.1)) ⊗ₖ
           (Matrix.of fun b1 b2 => UB s b1 p.2 * star (UB s b2 p.2)))) := by
    ext ⟨a1', b1'⟩ ⟨a2', b2'⟩
    have hSplit : ∀ f : Whole M → ℂ,
        (∑ x : Whole M, f x) = ∑ p : Path, ∑ mx : M, f (p, mx) := fun f => Fintype.sum_prod_type _
    simp only [partialTraceRight, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    simp_rw [hSplit]
    have hStep : ∀ m' : M, ∀ p2 : Path, ∀ m2 : M,
        (∑ p1 : Path, ∑ m1 : M,
          U ((a1', b1'), m') (p1, m1) * ((if p1 = p2 then (w p1 : ℂ) else 0) * ρM m1 m2)) =
        ∑ m1 : M, (w p2 : ℂ) * U ((a1', b1'), m') (p2, m1) * ρM m1 m2 := by
      intro m' p2 m2
      rw [Finset.sum_eq_single p2]
      · refine Finset.sum_congr rfl fun m1 _ => by simp; ring
      · intro p1 _ hp1; apply Finset.sum_eq_zero; intro m1 _; simp [hp1]
      · intro hp2; exact absurd (Finset.mem_univ p2) hp2
    simp_rw [hStep]
    -- Expand `U` via `hE`:
    have hExpand : ∀ m' : M, ∀ p : Path, ∀ m2 : M,
        (∑ m1 : M, (w p : ℂ) * U ((a1', b1'), m') (p, m1) * ρM m1 m2) *
          star (U ((a2', b2'), m') (p, m2)) =
        ∑ s1 : S, ∑ s2 : S,
          (w p : ℂ) * (UA s1 a1' p.1 * star (UA s2 a2' p.1)) *
            (UB s1 b1' p.2 * star (UB s2 b2' p.2)) *
            ((∑ m1 : M, K s1 m' m1 * ρM m1 m2) * star (K s2 m' m2)) := by
      intro m' p m2
      rcases p with ⟨pa, pb⟩
      simp_rw [hE, star_sum, star_mul']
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
    -- Pull `∑ p`, `∑ s1`, `∑ s2` outside `∑ m', ∑ m2`:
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
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s1 _ => ?_
              rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s1 _ => ?_
              rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s1 _ => ?_
            rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun s1 _ => ?_
          refine Finset.sum_congr rfl fun s2 _ => ?_
          refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_eq_single s1]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [hcM_eq s1]; push_cast; ring
      · intro s2 _ hs2
        apply Finset.sum_eq_zero; intro p _
        rw [hOrthTr s1 s2 (Ne.symm hs2), mul_zero]
      · intro hs1; exact absurd (Finset.mem_univ s1) hs1
  rw [hEq]
  apply isPSDProductSum_finset_sum
  intro s _
  apply isPSDProductSum_finset_sum
  intro p _
  have hnn : 0 ≤ cM s * w p := mul_nonneg (hcM_nn s) (hw p)
  have hKetPsd : ∀ v : Qubit → ℂ, (Matrix.of fun i j => v i * star (v j)).PosSemidef := fun v => by
    have hEqV : (Matrix.of fun i j => v i * star (v j)) =
        (Matrix.of fun (k : Qubit) i => if k = 0 then star (v i) else 0)ᴴ *
        (Matrix.of fun (k : Qubit) i => if k = 0 then star (v i) else 0) := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEqV]; exact Matrix.posSemidef_conjTranspose_mul_self _
  exact isPSDProductSum_smul hnn (isPSDProductSum_single
    (hKetPsd (fun a => UA s a p.1)) (hKetPsd (fun b => UB s b p.2)))

theorem isMediatorSectorMonomial_ppt {M S : Type*} [Fintype S] [DecidableEq S]
    [Fintype M] [DecidableEq M]
    (P : S → CMatrix M M)
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (U : CMatrix (Whole M) (Whole M))
    (hU : IsMediatorSectorMonomial P U)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ρM : CMatrix M M) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (U * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ ρM) * Uᴴ))).PosSemidef :=
  isPSDProductSum_ppt
    (isMediatorSectorMonomial_sep P hPherm hPorth U hU w hw ρM hρM)

theorem isMediatorSectorMonomial_not_gie {B S : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype S] [DecidableEq S]
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (P : S → CMatrix (Qubit × B) (Qubit × B))
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (hT : IsMediatorSectorMonomial P ctx.T)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef)
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρM) * ctx.Tᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, hω_diag]
  exact isMediatorSectorMonomial_ppt P hPherm hPorth ctx.T hT w hw ρM hρM

end UniversalTwoSitePhiAndSectorMonomial

/-!
================================================================================
SECTION 2: PRIORITY 1 — 100% LITERAL CLOSURE OF CODEX `00:17Z` FINDING 2
(DIAGONALLY SHIFTED NON-BIPARTITE `G0 = diag(d0) + γ0 • H` ON ARBITRARY FINITE
`M`, ZERO `H^2 = 1`, ZERO `Fintype.card M = 4`, ARBITRARY SPECTATORS `M \ J`!)
================================================================================
-/

section ShiftedNonBipartiteLiteralExtractor

/-- **Helper:** If `G0 = diag(d0) + γ0 • H` is Hermitian with `H` zero-diagonal Hermitian and
`γ0 ≠ 0` (`H ≠ 0`), then `d0` is real-valued (`star (d0 i) = d0 i`) and `γ0` is real (`star γ0 = γ0`). -/
theorem shifted_involution_params_real {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian) :
    (∀ i, star (d0 i) = d0 i) ∧ star γ0 = γ0 := by
  have hEq : (Matrix.diagonal d0 + γ0 • H)ᴴ = Matrix.diagonal d0 + γ0 • H := hG0_herm.eq
  constructor
  · intro i
    have hi := congrFun (congrFun hEq i) i
    simpa [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      hDiag i] using hi
  · have hEdge : ∃ i j : M, i ≠ j ∧ H i j ≠ 0 := by
      by_contra hAll; push_neg at hAll
      apply hNe; ext i j
      by_cases h : i = j
      · subst h; exact hDiag i
      · exact hAll i j h
    obtain ⟨i, j, hij, hHij⟩ := hEdge
    have hij_eq := congrFun (congrFun hEq j) i
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply, hij, Ne.symm hij,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul, zero_add, star_mul'] at hij_eq
    have hHji : star (H i j) = H j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
    have hHji_ne : H j i ≠ 0 := by
      rw [← hHji]; exact star_ne_zero.mpr hHij
    rw [hHji] at hij_eq
    exact mul_right_cancel₀ hHji_ne hij_eq

/-- **Literal `MAT(g)` Active-Slice Extraction on Arbitrary Connected Shifted Non-Bipartite `G0`
(`nonbipartite_shifted_active_slice_normal_form`):**
Derives `ActiveSliceFormGen G0 g` (WITH `‖vecIP F.u0p F.u0m‖ < 1` AND `InStrictB2L H (F.Wᴴ * G0 * F.W)`)
DIRECTLY from raw literal column-slice Grams `hGram0, hGram1` + `¬ IsPassiveColSlice g 0` on
ANY finite mediator `M`, ANY connected zero-diagonal Hermitian `H` with a triangle `a - b - c - a`,
and ANY diagonally shifted Hermitian involution `G0 = diag(d0) + γ0 • H` (**ZERO `H^2 = 1` assumption**,
**ZERO `Fintype.card M = 4` assumption**)! -/
theorem nonbipartite_shifted_active_slice_normal_form {M : Type*} [Fintype M] [DecidableEq M]
    [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (_hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1) (_hgr : g * gᴴ = 1)
    (hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0))
    (hGram1 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 1)ᴴ * gBlk g s 1))
    (hAct0 : ¬ IsPassiveColSlice g 0) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ∃ F : ActiveSliceFormGen G0 g,
      ‖vecIP F.u0p F.u0m‖ < 1 ∧ InStrictB2L H (F.Wᴴ * G0 * F.W) := by
  intro G0
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hSum0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  have hSum1 : (gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 1 1
  have hOrth01 : (gBlk g 0 0)ᴴ * gBlk g 0 1 + (gBlk g 1 0)ᴴ * gBlk g 1 1 = 0 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 1
  obtain ⟨u, Δ, γ, dC, hul, hur, hSum', hAA', hAC', _, hγ0_imp⟩ :=
    localA_pure_canonical_rotation H hH hDiag hNe (fun r => gBlk g r 0) hSum0 hGram0
  have hγ_ne : γ ≠ 0 := fun h0 => hAct0 (hγ0_imp h0)
  let A' : CMatrix M M := u 0 0 • gBlk g 0 0 + u 1 0 • gBlk g 1 0
  let C' : CMatrix M M := u 0 1 • gBlk g 0 0 + u 1 1 • gBlk g 1 0
  have hNorm : (A'ᴴ * C') * (A'ᴴ * C')ᴴ = (A'ᴴ * C')ᴴ * (A'ᴴ * C') := by
    have hDiagCT : (Matrix.diagonal dC)ᴴ = Matrix.diagonal (fun i => star (dC i)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hAC', hDiagCT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, mul_comm]
  obtain ⟨hCommCG, hCC_eq⟩ := unitary_schur_square_commute_of_normal A' C' hSum' hNorm
  rw [hAA', hAC'] at hCommCG
  obtain ⟨c0, hc0⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn
    (fun i => (Δ i : ℂ)) (γ : ℂ) (Complex.ofReal_ne_zero.mpr hγ_ne) dC hCommCG
  have hAC_scalar : A'ᴴ * C' = c0 • (1 : CMatrix M M) := by
    rw [hAC']; ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hc0 i, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have hG1mG : (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H) *
      (1 - (Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H)) =
      ((‖c0‖ ^ 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
    rw [← hAA', ← hCC_eq, hAC_scalar]
    ext i j
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- ZERO `H^2 = 1` needed! Directly form `M0 = (diag(Δ) + γ H) - (1/2) 1 = diag(Δ - 1/2) + γ H`:
  let s0 : M → ℝ := fun i => Δ i - 1 / 2
  let M0 : CMatrix M M := Matrix.diagonal (fun i => (s0 i : ℂ)) + (γ : ℂ) • H
  have hM0_herm : M0.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hD_h : (Matrix.diagonal (fun i => (s0 i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s0 i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [M0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hD_h, hH.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hM0_sq : M0 * M0 = (((1 / 4 - ‖c0‖ ^ 2 : ℝ)) : ℂ) • (1 : CMatrix M M) := by
    let G := Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H
    have hM0_eq : M0 = G - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
      ext i j
      simp only [M0, G, s0, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : i = j
      · simp only [h, ↓reduceIte, mul_one]; push_cast; ring
      · simp [h]
    have hRel : M0 * M0 = ((1 / 4 : ℝ) : ℂ) • (1 : CMatrix M M) - G * (1 - G) := by
      rw [hM0_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hRel, hG1mG]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  -- Show `1/4 - ‖c0‖^2 > 0` from `(M0 * M0) a a ≥ γ^2 * ‖H a b‖^2 > 0` (ZERO `H^2 = 1`!):
  have hRhoSqPos : 0 < 1 / 4 - ‖c0‖ ^ 2 := by
    have haa := congrArg Complex.re (congrFun (congrFun hM0_sq a) a)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at haa
    rw [← haa, Matrix.mul_apply, Complex.re_sum]
    have hTerm : ∀ j : M, Complex.re (M0 a j * M0 j a) = ‖M0 a j‖ ^ 2 := by
      intro j
      have hja : M0 j a = star (M0 a j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM0_herm.eq j) a).symm
      rw [hja, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hTerm]
    have hNonneg : ∀ j ∈ (Finset.univ : Finset M), 0 ≤ ‖M0 a j‖ ^ 2 := fun j _ => sq_nonneg _
    have hGe : ‖M0 a b‖ ^ 2 ≤ ∑ j : M, ‖M0 a j‖ ^ 2 :=
      Finset.single_le_sum hNonneg (Finset.mem_univ b)
    have hab_ne : a ≠ b := fun h0 => hab (by rw [h0]; exact hDiag b)
    have hM0ab : M0 a b = (γ : ℂ) * H a b := by
      simp [M0, hab_ne]
    have hPos : 0 < ‖M0 a b‖ ^ 2 := by
      rw [hM0ab]
      exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ_ne) hab))
    linarith
  let ρ0 : ℝ := Real.sqrt (1 / 4 - ‖c0‖ ^ 2)
  have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr hRhoSqPos
  have hρ0_sq : ρ0 ^ 2 = 1 / 4 - ‖c0‖ ^ 2 := Real.sq_sqrt hRhoSqPos.le
  have hCircle : ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4 := by linarith
  let d1 : M → ℂ := fun i => ((ρ0⁻¹ * s0 i : ℝ) : ℂ)
  let γ1 : ℂ := ((ρ0⁻¹ * γ : ℝ) : ℂ)
  have hγ1_ne : γ1 ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero hρ0_pos.ne') hγ_ne)
  let Gtilde : CMatrix M M := Matrix.diagonal d1 + γ1 • H
  have hGtilde_eq : Gtilde = ((ρ0⁻¹ : ℝ) : ℂ) • M0 := by
    ext i j
    simp only [Gtilde, M0, d1, γ1, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte, zero_add]; push_cast; ring
  have hGtilde_herm : Gtilde.IsHermitian := by
    rw [hGtilde_eq, Matrix.IsHermitian, Matrix.conjTranspose_smul, hM0_herm.eq]
    simp
  have hGtilde_sq : Gtilde * Gtilde = 1 := by
    rw [hGtilde_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM0_sq, smul_smul]
    have h1 : ((ρ0⁻¹ : ℝ) : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) * ((1 / 4 - ‖c0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hρ0_sq]; push_cast; field_simp [hρ0_pos.ne']
    rw [h1, one_smul]
  -- Apply Law 3 (`nonbipartite_comp_involution_unique_on_J`) to prove `Gtilde = G0 ∨ Gtilde = -G0`!
  have hGtilde_pm : Gtilde = G0 ∨ Gtilde = -G0 := by
    rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
        (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 d1 γ0 γ1 hγ0 hγ1_ne
        hG0_sq hGtilde_sq with ⟨hγEq, hdEq⟩ | ⟨hγEq, hdEq⟩
    · left; ext i j
      by_cases h : i = j
      · subst h; simp [Gtilde, G0, hdEq i trivial, hDiag i]
      · simp [Gtilde, G0, h, hγEq]
    · right; ext i j
      by_cases h : i = j
      · subst h; simp [Gtilde, G0, hdEq i trivial, hDiag i]
      · simp [Gtilde, G0, h, hγEq]
  have hAA_G : A'ᴴ * A' = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) + (ρ0 : ℂ) • Gtilde := by
    rw [hAA', hGtilde_eq, smul_smul]
    have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
    rw [hρC, one_smul]
    ext i j
    simp only [M0, s0, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte, mul_zero, zero_add]
  have hCC_G : C'ᴴ * C' = ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) - (ρ0 : ℂ) • Gtilde := by
    have h1 : C'ᴴ * C' = 1 - A'ᴴ * A' := eq_sub_of_add_eq' hSum'
    rw [h1, hAA_G]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte, mul_zero, zero_add, zero_sub]
  obtain ⟨V0, eφ, hV0_l, hV0_r, heφ, hA'_eq, hC'_eq⟩ :=
    exact_polar_two_projector A' C' Gtilde ρ0 hρ0_pos c0 hCircle hGtilde_herm hGtilde_sq
      hAA_G hCC_G hAC_scalar
  let α : ℝ := Real.sqrt (1 / 2 + ρ0)
  let β : ℝ := Real.sqrt (1 / 2 - ρ0)
  have hmp_nn : 0 ≤ 1 / 2 + ρ0 := by linarith only [hρ0_pos]
  have hmm_nn : 0 ≤ 1 / 2 - ρ0 := by nlinarith only [hCircle, hρ0_pos, sq_nonneg ‖c0‖]
  have hα_sq : α * α = 1 / 2 + ρ0 := Real.mul_self_sqrt hmp_nn
  have hβ_sq : β * β = 1 / 2 - ρ0 := Real.mul_self_sqrt hmm_nn
  have hαβ : α * β = ‖c0‖ := by
    dsimp [α, β]; rw [← Real.sqrt_mul hmp_nn]
    have h1 : (1 / 2 + ρ0) * (1 / 2 - ρ0) = ‖c0‖ ^ 2 := by nlinarith only [hCircle]
    rw [h1, Real.sqrt_sq (norm_nonneg c0)]
  let u0p : Qubit → ℂ := fun r => star (u r 0) * (α : ℂ) + star (u r 1) * (eφ * (β : ℂ))
  let u0m : Qubit → ℂ := fun r => star (u r 0) * (β : ℂ) + star (u r 1) * (eφ * (α : ℂ))
  have hu_c00 : star (u 0 0) * u 0 0 + star (u 1 0) * u 1 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 0) 0
  have hu_c11 : star (u 0 1) * u 0 1 + star (u 1 1) * u 1 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 1) 1
  have hu_c01 : star (u 0 0) * u 0 1 + star (u 1 0) * u 1 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 0) 1
  have hu_c10 : star (u 0 1) * u 0 0 + star (u 1 1) * u 1 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hul 1) 0
  have hu0p : vecIP u0p u0p = 1 := by
    have hα2 : (α : ℂ) * (α : ℂ) = ((1 / 2 + ρ0 : ℝ) : ℂ) := by exact_mod_cast hα_sq
    have hβ2 : (β : ℂ) * (β : ℂ) = ((1 / 2 - ρ0 : ℝ) : ℂ) := by exact_mod_cast hβ_sq
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0p, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast at hα2 hβ2
    linear_combination (α : ℂ) * (α : ℂ) * hu_c00 + (β : ℂ) * (β : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (β : ℂ) * eφ * hu_c10 + (α : ℂ) * (β : ℂ) * star eφ * hu_c01
      + hα2 + (star eφ * eφ) * hβ2 + (1 / 2 - (ρ0 : ℂ)) * hφ
  have hu0m : vecIP u0m u0m = 1 := by
    have hα2 : (α : ℂ) * (α : ℂ) = ((1 / 2 + ρ0 : ℝ) : ℂ) := by exact_mod_cast hα_sq
    have hβ2 : (β : ℂ) * (β : ℂ) = ((1 / 2 - ρ0 : ℝ) : ℂ) := by exact_mod_cast hβ_sq
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0m, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast at hα2 hβ2
    linear_combination (β : ℂ) * (β : ℂ) * hu_c00 + (α : ℂ) * (α : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (β : ℂ) * eφ * hu_c10 + (α : ℂ) * (β : ℂ) * star eφ * hu_c01
      + hβ2 + (star eφ * eφ) * hα2 + (1 / 2 + (ρ0 : ℂ)) * hφ
  have hip_eq : vecIP u0p u0m = ((2 * ‖c0‖ : ℝ) : ℂ) := by
    have hαβC : (α : ℂ) * (β : ℂ) = (‖c0‖ : ℂ) := by exact_mod_cast hαβ
    have hα_star : star (α : ℂ) = (α : ℂ) := by simp
    have hβ_star : star (β : ℂ) = (β : ℂ) := by simp
    simp only [vecIP, u0p, u0m, Fin.sum_univ_two, star_add, star_mul', star_star, hα_star, hβ_star]
    have hφ : star eφ * eφ = 1 := by rw [mul_comm]; exact heφ
    push_cast
    linear_combination (α : ℂ) * (β : ℂ) * hu_c00 + (α : ℂ) * (β : ℂ) * (star eφ * eφ) * hu_c11
      + (α : ℂ) * (α : ℂ) * eφ * hu_c10 + (β : ℂ) * (β : ℂ) * star eφ * hu_c01
      + (1 + star eφ * eφ) * hαβC + (‖c0‖ : ℂ) * hφ
  have hip_lt : ‖vecIP u0p u0m‖ < 1 := by
    rw [hip_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hρ2 : 0 < ρ0 ^ 2 := sq_pos_of_pos hρ0_pos
    have hnn : 0 ≤ ‖c0‖ := norm_nonneg c0
    nlinarith only [hCircle, hρ2, hnn]
  have hBlk0_Gt : ∀ r : Qubit,
      gBlk g r 0 = u0p r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 + Gtilde))) +
                   u0m r • (V0 * (((1 / 2 : ℝ) : ℂ) • (1 - Gtilde))) := by
    intro r
    have hRec : gBlk g r 0 = star (u r 0) • A' + star (u r 1) • C' := by
      have hr0 : u r 0 * star (u 0 0) + u r 1 * star (u 0 1) = if r = 0 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
          congrFun (congrFun hur r) 0
      have hr1 : u r 0 * star (u 1 0) + u r 1 * star (u 1 1) = if r = 1 then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
          congrFun (congrFun hur r) 1
      have h0' : star (u r 0) * u 0 0 + star (u r 1) * u 0 1 = if r = 0 then 1 else 0 := by
        have h := congrArg star hr0
        simp only [star_add, star_mul', star_star, apply_ite star, star_one, star_zero] at h
        linear_combination h
      have h1' : star (u r 0) * u 1 0 + star (u r 1) * u 1 1 = if r = 1 then 1 else 0 := by
        have h := congrArg star hr1
        simp only [star_add, star_mul', star_star, apply_ite star, star_one, star_zero] at h
        linear_combination h
      ext i j; simp only [A', C', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, zero_ne_one] at h0' h1'
        linear_combination -gBlk g 0 0 i j * h0' - gBlk g 1 0 i j * h1'
      · have hr1 : r = 1 := by fin_cases r <;> first | contradiction | rfl
        subst hr1; simp only [↓reduceIte, one_ne_zero] at h0' h1'
        linear_combination -gBlk g 0 0 i j * h0' - gBlk g 1 0 i j * h1'
    rw [hRec, hA'_eq, hC'_eq]
    ext i j
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      u0p, u0m]
    ring
  obtain ⟨W, hW_l, hW_r, hBlk1_Gt, hQ1_in_L⟩ :=
    active_slice_col1_extension H Gtilde V0 hGtilde_herm hGtilde_sq hV0_l hV0_r
      u0p u0m hu0p hu0m hip_lt g hSum1 hOrth01 hGram1 hBlk0_Gt
  -- Match `Gtilde = +G0` or `Gtilde = -G0` into `ActiveSliceFormGen G0 g`:
  rcases hGtilde_pm with hEq | hNeg
  · refine ⟨{
      V0 := V0, hV0_l := hV0_l, hV0_r := hV0_r,
      W := W, hW_l := hW_l, hW_r := hW_r,
      u0p := u0p, u0m := u0m, hu0p := hu0p, hu0m := hu0m,
      hBlk0 := fun r => by simpa only [hEq, invSectorP, ↓reduceIte, Fin.one_eq_zero_iff] using hBlk0_Gt r,
      hBlk1 := fun r => by simpa only [hEq, invSectorP, ↓reduceIte, Fin.one_eq_zero_iff] using hBlk1_Gt r
    }, hip_lt, by simpa only [← hEq] using hQ1_in_L⟩
  · -- When `Gtilde = -G0`, swap `(u0p, u0m)` since `1 + (-G0) = 1 - G0` and `1 - (-G0) = 1 + G0`!
    have hSwapIP : ‖vecIP u0m u0p‖ < 1 := by
      have hconj : vecIP u0m u0p = star (vecIP u0p u0m) := by
        simp only [vecIP, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [hconj, norm_star]; exact hip_lt
    have hQ1_G0 : InStrictB2L H (Wᴴ * G0 * W) := by
      have hNegQ : Wᴴ * G0 * W = (-1 : ℂ) • (Wᴴ * Gtilde * W) := by
        rw [hNeg]; simp
      rw [hNegQ]; exact inStrictB2L_smul (-1) hQ1_in_L
    refine ⟨{
      V0 := V0, hV0_l := hV0_l, hV0_r := hV0_r,
      W := W, hW_l := hW_l, hW_r := hW_r,
      u0p := u0m, u0m := u0p, hu0p := hu0m, hu0m := hu0p,
      hBlk0 := fun r => by
        have h1 := hBlk0_Gt r; rw [hNeg] at h1
        have hA : (1 : CMatrix M M) + -G0 = 1 - G0 := by abel
        have hB : (1 : CMatrix M M) - -G0 = 1 + G0 := by abel
        rw [hA, hB, add_comm] at h1
        simpa only [invSectorP, ↓reduceIte, Fin.one_eq_zero_iff] using h1,
      hBlk1 := fun r => by
        have h1 := hBlk1_Gt r; rw [hNeg] at h1
        have hA : (1 : CMatrix M M) + -G0 = 1 - G0 := by abel
        have hB : (1 : CMatrix M M) - -G0 = 1 + G0 := by abel
        rw [hA, hB, add_comm] at h1
        simpa only [invSectorP, ↓reduceIte, Fin.one_eq_zero_iff] using h1
    }, hSwapIP, hQ1_G0⟩

/-- **Arbitrary-Spectator Literal `MAT(g)` Extraction on Non-Bipartite Component `J ⊆ M`
(`nonbipartite_shifted_spectator_active_extract`):**
Directly generalizes `nonbipartite_shifted_active_slice_normal_form` to ANY finite mediator `M`
with arbitrary spectator vertices `M \ J` (`inJ : M → Prop`, `hConnJ`, `hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j`)
and ZERO `H^2 = 1` assumption! Proves that for ANY active `g` (`¬ IsPassiveColSlice g 0`, `hGram0`),
the canonical rotation `(u, Δ, γ, dC)` satisfies:
1. `dC` is constant `c0` on ALL of `J`,
2. `ρ0 = √(1/4 - ‖c0‖^2) > 0`, AND
3. On ALL of `J`, `(Δ i - 1/2) = ± ρ0 * d0 i` and `γ = ± ρ0 * γ0` (matching `G0` on `J` up to global sign `±1`)! -/
theorem nonbipartite_shifted_spectator_active_extract {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (inJ : M → Prop) (hConnJ : ∀ i j, inJ i → inJ j → graphReach H i j)
    (hSupp : ∀ i j, H i j ≠ 0 → inJ i ∧ inJ j)
    (a b c : M) (haJ : inJ a) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (hGram0 : ∀ r s : Qubit, InStrictB2L H ((gBlk g r 0)ᴴ * gBlk g s 0))
    (hAct0 : ¬ IsPassiveColSlice g 0) :
    ∃ (u : CMatrix Qubit Qubit) (Δ : M → ℝ) (γ : ℝ) (dC : M → ℂ) (c0 : ℂ) (ρ0 : ℝ),
      uᴴ * u = 1 ∧ u * uᴴ = 1 ∧ γ ≠ 0 ∧ 0 < ρ0 ∧ ρ0 ^ 2 + ‖c0‖ ^ 2 = 1 / 4 ∧
      (∀ i, inJ i → dC i = c0) ∧
      ((∀ i, inJ i → ((Δ i - 1 / 2 : ℝ) : ℂ) = (ρ0 : ℂ) * d0 i) ∧ (γ : ℂ) = (ρ0 : ℂ) * γ0 ∨
       (∀ i, inJ i → ((Δ i - 1 / 2 : ℝ) : ℂ) = -((ρ0 : ℂ) * d0 i)) ∧ (γ : ℂ) = -((ρ0 : ℂ) * γ0)) := by
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hSum0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
    simpa [Fin.sum_univ_two] using gBlk_col_gram_sum g hgl 0 0
  obtain ⟨u, Δ, γ, dC, hul, hur, hSum', hAA', hAC', _, hγ0_imp⟩ :=
    localA_pure_canonical_rotation H hH hDiag hNe (fun r => gBlk g r 0) hSum0 hGram0
  have hγ_ne : γ ≠ 0 := fun h0 => hAct0 (hγ0_imp h0)
  let A' : CMatrix M M := u 0 0 • gBlk g 0 0 + u 1 0 • gBlk g 1 0
  let C' : CMatrix M M := u 0 1 • gBlk g 0 0 + u 1 1 • gBlk g 1 0
  have hNorm : (A'ᴴ * C') * (A'ᴴ * C')ᴴ = (A'ᴴ * C')ᴴ * (A'ᴴ * C') := by
    have hDiagCT : (Matrix.diagonal dC)ᴴ = Matrix.diagonal (fun i => star (dC i)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hAC', hDiagCT, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h, mul_comm]
  obtain ⟨hCommCG, hCC_eq⟩ := unitary_schur_square_commute_of_normal A' C' hSum' hNorm
  rw [hAA', hAC'] at hCommCG
  -- `dC` is constant on `J` via `hConnJ`:
  have hEdgeDC : ∀ x y : M, x ≠ y ∧ H x y ≠ 0 → dC x = dC y := by
    intro x y ⟨hxy, hHxy⟩
    have h1 := congrFun (congrFun hCommCG x) y
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, hxy, ↓reduceIte, zero_add, smul_eq_mul] at h1
    have h2 : (dC x - dC y) * ((γ : ℂ) * H x y) = 0 := by linear_combination h1
    have h3 : (γ : ℂ) * H x y ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ_ne) hHxy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h3)
  have hdC_const : ∀ i : M, inJ i → dC i = dC a := by
    intro i hi
    have hAux : ∀ x y : M, graphReach H x y → dC x = dC y := by
      intro x y hR
      induction hR with
      | refl => rfl
      | @tail u v _ huv ih => exact ih.trans (hEdgeDC u v huv)
    exact hAux i a (hConnJ i a hi haJ)
  let c0 : ℂ := dC a
  let s0 : M → ℝ := fun i => Δ i - 1 / 2
  let M0 : CMatrix M M := Matrix.diagonal (fun i => (s0 i : ℂ)) + (γ : ℂ) • H
  have hM0_herm : M0.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hD_h : (Matrix.diagonal (fun i => (s0 i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s0 i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [M0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hD_h, hH.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hM0_sq : M0 * M0 = Matrix.diagonal (fun i => ((1 / 4 - ‖dC i‖ ^ 2 : ℝ) : ℂ)) := by
    let G := Matrix.diagonal (fun k => (Δ k : ℂ)) + (γ : ℂ) • H
    have hM0_eq : M0 = G - ((1 / 2 : ℝ) : ℂ) • (1 : CMatrix M M) := by
      ext i j
      simp only [M0, G, s0, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : i = j
      · simp only [h, ↓reduceIte, mul_one]; push_cast; ring
      · simp [h]
    have hG1mG : G * (1 - G) = Matrix.diagonal (fun i => ((‖dC i‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : G * (1 - G) = (A'ᴴ * C')ᴴ * (A'ᴴ * C') := by
        have hGA : A'ᴴ * A' = G := hAA'
        rw [← hGA]; exact hCC_eq.symm
      rw [h1, hAC']
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_mul']
          push_cast; rfl
        · intro k _ hk; simp [hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    have hRel : M0 * M0 = ((1 / 4 : ℝ) : ℂ) • (1 : CMatrix M M) - G * (1 - G) := by
      rw [hM0_eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hRel, hG1mG]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    by_cases h : i = j
    · simp only [h, ↓reduceIte, mul_one]; push_cast; ring
    · simp [h]
  have hRhoSqPos : 0 < 1 / 4 - ‖c0‖ ^ 2 := by
    have haa := congrArg Complex.re (congrFun (congrFun hM0_sq a) a)
    simp only [Matrix.diagonal_apply, ↓reduceIte, Complex.ofReal_re] at haa
    rw [← haa, Matrix.mul_apply, Complex.re_sum]
    have hTerm : ∀ j : M, Complex.re (M0 a j * M0 j a) = ‖M0 a j‖ ^ 2 := by
      intro j
      have hja : M0 j a = star (M0 a j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM0_herm.eq j) a).symm
      rw [hja, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hTerm]
    have hGe : ‖M0 a b‖ ^ 2 ≤ ∑ j : M, ‖M0 a j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖M0 a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ b)
    have hab_ne : a ≠ b := fun h0 => hab (by rw [h0]; exact hDiag b)
    have hM0ab : M0 a b = (γ : ℂ) * H a b := by simp [M0, hab_ne]
    have hPos : 0 < ‖M0 a b‖ ^ 2 := by
      rw [hM0ab]; exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ_ne) hab))
    linarith
  let ρ0 : ℝ := Real.sqrt (1 / 4 - ‖c0‖ ^ 2)
  have hρ0_pos : 0 < ρ0 := Real.sqrt_pos.mpr hRhoSqPos
  have hρ0_sq : ρ0 ^ 2 = 1 / 4 - ‖c0‖ ^ 2 := Real.sq_sqrt hRhoSqPos.le
  -- Construct global involution `G1 = diag(d1) + γ1 • H` on ALL of `M` agreeing with `ρ0⁻¹ M0` on `J`
  -- and with `d0` on spectators `M \ J`!
  let d1 : M → ℂ := fun i => if inJ i then ((ρ0⁻¹ * s0 i : ℝ) : ℂ) else d0 i
  let γ1 : ℂ := ((ρ0⁻¹ * γ : ℝ) : ℂ)
  have hγ1_ne : γ1 ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero hρ0_pos.ne') hγ_ne)
  have hG1_sq : (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : inJ i
    · by_cases hj : inJ j
      · have hMatch : ∀ k : M, (Matrix.diagonal d1 + γ1 • H) i k * (Matrix.diagonal d1 + γ1 • H) k j =
            (((ρ0⁻¹ * ρ0⁻¹ : ℝ)) : ℂ) * (M0 i k * M0 k j) := by
          intro k
          by_cases hk : inJ k
          · simp only [M0, d1, γ1, hi, hk, ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply,
              Matrix.smul_apply, smul_eq_mul]
            by_cases hik : i = k <;> by_cases hkj : k = j
            · subst hik; subst hkj; simp only [↓reduceIte]; push_cast; ring
            · subst hik; simp only [hkj, ↓reduceIte, zero_add]; push_cast; ring
            · subst hkj; simp only [hik, ↓reduceIte, zero_add]; push_cast; ring
            · simp only [hik, hkj, ↓reduceIte, zero_add]; push_cast; ring
          · have hHik : H i k = 0 := by
              by_contra hnz; exact hk (hSupp i k hnz).2
            have hHkj : H k j = 0 := by
              by_contra hnz; exact hk (hSupp k j hnz).1
            have hik : i ≠ k := fun h => hk (h ▸ hi)
            have hkj : k ≠ j := fun h => hk (h.symm ▸ hj)
            simp [M0, hik, hkj, hHik, hHkj]
        simp_rw [hMatch, ← Finset.mul_sum, ← Matrix.mul_apply, hM0_sq, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Matrix.one_apply_eq]
          rw [hdC_const i hi, ← hρ0_sq]; push_cast; field_simp [hρ0_pos.ne']
        · simp [hij]
      · -- `i ∈ J, j ∉ J`: both sides 0!
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [Matrix.one_apply, hij, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        by_cases hkj : k = j
        · subst hkj
          have hHij : H i k = 0 := by by_contra hnz; exact hj (hSupp i k hnz).2
          simp [hij, hHij]
        · have hHkj : H k j = 0 := by by_contra hnz; exact hj (hSupp k j hnz).2
          simp [hkj, hHkj]
    · -- `i ∉ J`: matches `G0 * G0 = 1`!
      have hG0_ij := congrFun (congrFun hG0_sq i) j
      rw [Matrix.mul_apply] at hG0_ij
      rw [← hG0_ij]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hHik : H i k = 0 := by by_contra hnz; exact hi (hSupp i k hnz).1
      by_cases hik : i = k
      · subst hik
        have hHkj : H i j = 0 := by by_contra hnz; exact hi (hSupp i j hnz).1
        by_cases hij : i = j
        · subst hij; simp [d1, hi, hDiag i]
        · simp [hij, hHkj]
      · simp [hik, hHik]
  rcases nonbipartite_comp_involution_unique_on_J H hDiag inJ hConnJ a b c haJ hab hbc hca
      d0 d1 γ0 γ1 hγ0 hγ1_ne hG0_sq hG1_sq with ⟨hγEq, hdEq⟩ | ⟨hγEq, hdEq⟩
  · refine ⟨u, Δ, γ, dC, c0, ρ0, hul, hur, hγ_ne, hρ0_pos, by linarith, hdC_const, Or.inl ⟨?_, ?_⟩⟩
    · intro i hi
      have h1 := hdEq i hi
      simp only [d1, hi, ↓reduceIte] at h1
      have h2 := congrArg (fun z => (ρ0 : ℂ) * z) h1
      have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
      calc ((Δ i - 1 / 2 : ℝ) : ℂ) = ((ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ)) * (s0 i : ℂ) := by
            rw [hρC, one_mul]
        _ = (ρ0 : ℂ) * ((ρ0⁻¹ * s0 i : ℝ) : ℂ) := by push_cast; ring
        _ = (ρ0 : ℂ) * d0 i := h2
    · have h2 := congrArg (fun z => (ρ0 : ℂ) * z) hγEq
      have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
      calc (γ : ℂ) = ((ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ)) * (γ : ℂ) := by rw [hρC, one_mul]
        _ = (ρ0 : ℂ) * γ1 := by dsimp [γ1]; push_cast; ring
        _ = (ρ0 : ℂ) * γ0 := h2
  · refine ⟨u, Δ, γ, dC, c0, ρ0, hul, hur, hγ_ne, hρ0_pos, by linarith, hdC_const, Or.inr ⟨?_, ?_⟩⟩
    · intro i hi
      have h1 := hdEq i hi
      simp only [d1, hi, ↓reduceIte] at h1
      have h2 : (ρ0 : ℂ) * ((ρ0⁻¹ * s0 i : ℝ) : ℂ) = (ρ0 : ℂ) * (-d0 i) :=
        congrArg (fun z => (ρ0 : ℂ) * z) h1
      have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
      calc ((Δ i - 1 / 2 : ℝ) : ℂ) = ((ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ)) * (s0 i : ℂ) := by
            rw [hρC, one_mul]
        _ = (ρ0 : ℂ) * ((ρ0⁻¹ * s0 i : ℝ) : ℂ) := by push_cast; ring
        _ = -((ρ0 : ℂ) * d0 i) := by rw [h2]; ring
    · have h2 : (ρ0 : ℂ) * γ1 = (ρ0 : ℂ) * (-γ0) := congrArg (fun z => (ρ0 : ℂ) * z) hγEq
      have hρC : (ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hρ0_pos.ne']
      calc (γ : ℂ) = ((ρ0 : ℂ) * ((ρ0⁻¹ : ℝ) : ℂ)) * (γ : ℂ) := by rw [hρC, one_mul]
        _ = (ρ0 : ℂ) * γ1 := by dsimp [γ1]; push_cast; ring
        _ = -((ρ0 : ℂ) * γ0) := by rw [h2]; ring

/-- **Complete Unitary Classification in `InStrictB2L H` on Connected Non-Bipartite `G0`
(`nonbipartite_shifted_unitary_in_L_classification`):**
On ANY finite connected non-bipartite `H` with ANY diagonally shifted Hermitian involution
`G0 = diag(d0) + γ0 • H` (**ZERO `H^2 = 1`**), EVERY unitary `U ∈ InStrictB2L H` is EITHER:
1. Diagonal (`∃ d, U = Matrix.diagonal d`), OR
2. In `span{1, G0}` (`∃ c1 c2 : ℂ, U = c1 • invSectorP G0 0 + c2 • invSectorP G0 1 ∧ star c1 * c1 = 1 ∧ star c2 * c2 = 1`)! -/
theorem nonbipartite_shifted_unitary_in_L_classification {M : Type*} [Fintype M] [DecidableEq M]
    [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (_hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (U : CMatrix M M) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hUL : InStrictB2L H U) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    (∃ d : M → ℂ, U = Matrix.diagonal d) ∨
    (∃ c1 c2 : ℂ, U = c1 • invSectorP G0 0 + c2 • invSectorP G0 1 ∧
      star c1 * c1 = 1 ∧ star c2 * c2 = 1) := by
  intro G0
  rcases hUL with ⟨d, α, rfl⟩
  by_cases hα : α = 0
  · left; exact ⟨d, by simp [hα]⟩
  · right
    -- Rotate `U` by unit phase `ζ := star α / ‖α‖` so the `H`-coefficient is positive real `r = ‖α‖ > 0`!
    let r : ℝ := ‖α‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hα
    let ζ : ℂ := star α / (r : ℂ)
    have hζ_norm : star ζ * ζ = 1 := by
      have hDiv : star (star α / (r : ℂ)) = α / (r : ℂ) := by
        rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      change star (star α / (r : ℂ)) * (star α / (r : ℂ)) = 1
      rw [hDiv, div_mul_div_comm]
      have h1 : α * star α = ((r ^ 2 : ℝ) : ℂ) := by
        dsimp [r]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hrC]
    have hζα : ζ * α = (r : ℂ) := by
      change (star α / (r : ℂ)) * α = (r : ℂ)
      have h1 : star α * α = ((r ^ 2 : ℝ) : ℂ) := by
        dsimp [r]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, h1]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hrC]
    let d' : M → ℂ := fun i => ζ * d i
    let U' : CMatrix M M := Matrix.diagonal d' + (r : ℂ) • H
    have hU'_eq : U' = ζ • (Matrix.diagonal d + α • H) := by
      ext i j; simp only [U', d', Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      by_cases h : i = j
      · simp [h, mul_add, ← mul_assoc, hζα]
      · simp [h, ← mul_assoc, hζα]
    have hU'l : U'ᴴ * U' = 1 := by
      rw [hU'_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hζ_norm,
        one_smul, hUl]
    have hU'r : U' * U'ᴴ = 1 := by
      rw [hU'_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm ζ,
        hζ_norm, one_smul, hUr]
    -- From `U'ᴴ U' = U' U'ᴴ`: `diag(d' - star d')` commutes with `H`!
    have hD_ct : (Matrix.diagonal d')ᴴ = Matrix.diagonal (fun i => star (d' i)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    have hCommIm : Matrix.diagonal (fun i => d' i - star (d' i)) * (Matrix.diagonal (fun _ => (0 : ℂ)) + (r : ℂ) • H) =
        (Matrix.diagonal (fun _ => (0 : ℂ)) + (r : ℂ) • H) * Matrix.diagonal (fun i => d' i - star (d' i)) := by
      have hEq := hU'r.trans hU'l.symm
      ext i j
      have hij := congrFun (congrFun hEq i) j
      have hL : (U' * U'ᴴ) i j = d' i * star (d' j) * (if i = j then 1 else 0) +
          (r : ℂ) * (d' i + star (d' j)) * H i j + ((r : ℂ) * (r : ℂ)) * (H * H) i j := by
        have hExp : U' * U'ᴴ = Matrix.diagonal (fun k => d' k * star (d' k)) +
            (r : ℂ) • (Matrix.diagonal d' * H + H * Matrix.diagonal (fun k => star (d' k))) +
            ((r : ℂ) * (r : ℂ)) • (H * H) := by
          have hU'h : U'ᴴ = Matrix.diagonal (fun k => star (d' k)) + (r : ℂ) • H := by
            simp only [U', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hD_ct, hH.eq,
              Complex.star_def, Complex.conj_ofReal]
          rw [hU'h]
          simp only [U', Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; abel
        rw [hExp]
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, smul_eq_mul]
        by_cases h : i = j <;> (simp [h]; ring)
      have hR : (U'ᴴ * U') i j = star (d' i) * d' j * (if i = j then 1 else 0) +
          (r : ℂ) * (star (d' i) + d' j) * H i j + ((r : ℂ) * (r : ℂ)) * (H * H) i j := by
        have hExp : U'ᴴ * U' = Matrix.diagonal (fun k => star (d' k) * d' k) +
            (r : ℂ) • (Matrix.diagonal (fun k => star (d' k)) * H + H * Matrix.diagonal d') +
            ((r : ℂ) * (r : ℂ)) • (H * H) := by
          have hU'h : U'ᴴ = Matrix.diagonal (fun k => star (d' k)) + (r : ℂ) • H := by
            simp only [U', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hD_ct, hH.eq,
              Complex.star_def, Complex.conj_ofReal]
          rw [hU'h]
          simp only [U', Matrix.add_mul, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; abel
        rw [hExp]
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, smul_eq_mul]
        by_cases h : i = j <;> (simp [h]; ring)
      rw [hL, hR] at hij
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp [hDiag i]
      · simp only [h, ↓reduceIte, mul_zero, zero_add] at hij ⊢
        linear_combination hij
    obtain ⟨cIm, hcIm⟩ := strictB2_diagonal_normal_scalar_on_connected H hConn
      (fun _ => (0 : ℂ)) (r : ℂ) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
      (fun i => d' i - star (d' i)) hCommIm
    -- Write `μ : ℝ := (d' a).im`, so `d' i = (d' i).re + I * μ` for ALL `i`!
    let μ : ℝ := (d' a).im
    have him_eq : ∀ i : M, (d' i).im = μ := by
      intro i
      have h1 := hcIm i
      have h2 := hcIm a
      have h3 : d' i - star (d' i) = d' a - star (d' a) := h1.trans h2.symm
      have h4 := congrArg Complex.im h3
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im] at h4
      dsimp [μ]; linarith
    let x : M → ℂ := fun i => (((d' i).re : ℝ) : ℂ)
    let K : CMatrix M M := Matrix.diagonal x + (r : ℂ) • H
    have hU'_split : U' = ((μ : ℂ) * Complex.I) • (1 : CMatrix M M) + K := by
      ext i j
      simp only [U', K, x, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, mul_one]
        apply Complex.ext <;> simp [him_eq i]
      · simp [h]
    have hK_herm : K.IsHermitian := by
      rw [Matrix.IsHermitian]
      have hx_h : (Matrix.diagonal x)ᴴ = Matrix.diagonal x := by
        ext i j; simp only [x, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [K, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hx_h, hH.eq,
        Complex.star_def, Complex.conj_ofReal]
    have hK_sq : K * K = (((1 - μ ^ 2 : ℝ)) : ℂ) • (1 : CMatrix M M) := by
      have hU'h : U'ᴴ = (-((μ : ℂ) * Complex.I)) • (1 : CMatrix M M) + K := by
        rw [hU'_split, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, hK_herm.eq]
        congr 1; congr 1
        simp [Complex.conj_I]
      have h1 : U'ᴴ * U' = ((μ ^ 2 : ℝ) : ℂ) • (1 : CMatrix M M) + K * K := by
        rw [hU'h, hU'_split]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; linear_combination -(((μ : ℂ) ^ 2) * (1 : CMatrix M M) i j) * Complex.I_sq
      rw [hU'l] at h1
      ext i j
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      push_cast at hij ⊢; linear_combination -hij
    -- Show `1 - μ^2 > 0` from `(K * K) a a ≥ r^2 * ‖H a b‖^2 > 0`:
    have h1mμ : 0 < 1 - μ ^ 2 := by
      have haa := congrArg Complex.re (congrFun (congrFun hK_sq a) a)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at haa
      rw [← haa, Matrix.mul_apply, Complex.re_sum]
      have hTerm : ∀ j : M, Complex.re (K a j * K j a) = ‖K a j‖ ^ 2 := by
        intro j
        have hja : K j a = star (K a j) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hK_herm.eq j) a).symm
        rw [hja, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hTerm]
      have hGe : ‖K a b‖ ^ 2 ≤ ∑ j : M, ‖K a j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖K a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ b)
      have hab_ne : a ≠ b := fun h0 => hab (by rw [h0]; exact hDiag b)
      have hKab : K a b = (r : ℂ) * H a b := by simp [K, hab_ne]
      have hPos : 0 < ‖K a b‖ ^ 2 := by
        rw [hKab]; exact sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hab))
      linarith
    let ν : ℝ := Real.sqrt (1 - μ ^ 2)
    have hν_pos : 0 < ν := Real.sqrt_pos.mpr h1mμ
    have hν_sq : ν ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt h1mμ.le
    let d1 : M → ℂ := fun i => ((ν⁻¹ : ℝ) : ℂ) * x i
    let γ1 : ℂ := ((ν⁻¹ * r : ℝ) : ℂ)
    have hγ1_ne : γ1 ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero hν_pos.ne') hr_pos.ne')
    have hG1_eq : Matrix.diagonal d1 + γ1 • H = ((ν⁻¹ : ℝ) : ℂ) • K := by
      ext i j; simp only [K, d1, γ1, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      by_cases h : i = j
      · simp only [h, ↓reduceIte]; push_cast; ring
      · simp only [h, ↓reduceIte, zero_add]; push_cast; ring
    have hG1_sq : (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1 := by
      rw [hG1_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hK_sq, smul_smul]
      have h1 : ((ν⁻¹ : ℝ) : ℂ) * ((ν⁻¹ : ℝ) : ℂ) * ((1 - μ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hν_sq]; push_cast; field_simp [hν_pos.ne']
      rw [h1, one_smul]
    -- By Law 3, `ν⁻¹ K = ± G0`, so `K = ± ν G0`, hence `U = star ζ • ((i μ) 1 ± ν G0)`!
    have hK_pm : K = (ν : ℂ) • G0 ∨ K = (-(ν : ℂ)) • G0 := by
      have hνC : (ν : ℂ) * ((ν⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp [hν_pos.ne']
      rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
          (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 d1 γ0 γ1 hγ0 hγ1_ne
          hG0_sq hG1_sq with ⟨hγEq, hdEq⟩ | ⟨hγEq, hdEq⟩
      · left
        have hEq : Matrix.diagonal d1 + γ1 • H = G0 := by
          ext i j; by_cases h : i = j
          · subst h; simp [G0, hdEq i trivial, hDiag i]
          · simp [G0, h, hγEq]
        calc K = (ν : ℂ) • (((ν⁻¹ : ℝ) : ℂ) • K) := by rw [smul_smul, hνC, one_smul]
          _ = (ν : ℂ) • G0 := by rw [← hG1_eq, hEq]
      · right
        have hEq : Matrix.diagonal d1 + γ1 • H = -G0 := by
          ext i j; by_cases h : i = j
          · subst h; simp [G0, hdEq i trivial, hDiag i]
          · simp [G0, h, hγEq]
        calc K = (ν : ℂ) • (((ν⁻¹ : ℝ) : ℂ) • K) := by rw [smul_smul, hνC, one_smul]
          _ = (-(ν : ℂ)) • G0 := by rw [← hG1_eq, hEq, smul_neg, neg_smul]
    have hU_from_U' : Matrix.diagonal d + α • H = star ζ • U' := by
      rw [hU'_eq, smul_smul, hζ_norm, one_smul]
    have hPsum := invSectorP_sum G0
    have hPsub := invSectorP_sub_eq G0
    have hNormP : star (star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ))) *
        (star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ))) = 1 := by
      have h1 : star ((μ : ℂ) * Complex.I + (ν : ℂ)) * ((μ : ℂ) * Complex.I + (ν : ℂ)) = 1 := by
        have hν2 : (ν : ℂ) * (ν : ℂ) + (μ : ℂ) * (μ : ℂ) = 1 := by
          have : ν ^ 2 + μ ^ 2 = 1 := by linarith [hν_sq]
          exact_mod_cast (by nlinarith only [this] : ν * ν + μ * μ = 1)
        simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        linear_combination hν2 - (μ : ℂ) ^ 2 * Complex.I_sq
      simp only [star_mul', star_star]
      calc (ζ * star ((μ : ℂ) * Complex.I + (ν : ℂ))) * (star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ)))
          = (star ((μ : ℂ) * Complex.I + (ν : ℂ)) * ((μ : ℂ) * Complex.I + (ν : ℂ))) * (star ζ * ζ) := by ring
        _ = 1 := by rw [h1, hζ_norm, mul_one]
    have hNormM : star (star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ))) *
        (star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ))) = 1 := by
      have h1 : star ((μ : ℂ) * Complex.I - (ν : ℂ)) * ((μ : ℂ) * Complex.I - (ν : ℂ)) = 1 := by
        have hν2 : (ν : ℂ) * (ν : ℂ) + (μ : ℂ) * (μ : ℂ) = 1 := by
          have : ν ^ 2 + μ ^ 2 = 1 := by linarith [hν_sq]
          exact_mod_cast (by nlinarith only [this] : ν * ν + μ * μ = 1)
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        linear_combination hν2 - (μ : ℂ) ^ 2 * Complex.I_sq
      simp only [star_mul', star_star]
      calc (ζ * star ((μ : ℂ) * Complex.I - (ν : ℂ))) * (star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ)))
          = (star ((μ : ℂ) * Complex.I - (ν : ℂ)) * ((μ : ℂ) * Complex.I - (ν : ℂ))) * (star ζ * ζ) := by ring
        _ = 1 := by rw [h1, hζ_norm, mul_one]
    let P0 := invSectorP G0 0
    let P1 := invSectorP G0 1
    have h1_eq : (1 : CMatrix M M) = P0 + P1 := hPsum.symm
    have hG_eq : G0 = P0 - P1 := hPsub.symm
    rcases hK_pm with hKeq | hKeq
    · refine ⟨star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ)), star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ)),
        ?_, hNormP, hNormM⟩
      rw [hU_from_U', hU'_split, hKeq, h1_eq]
      change star ζ • (((μ : ℂ) * Complex.I) • (P0 + P1) + (ν : ℂ) • G0) =
        (star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ))) • P0 +
        (star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ))) • P1
      rw [hG_eq]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · refine ⟨star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ)), star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ)),
        ?_, hNormM, hNormP⟩
      rw [hU_from_U', hU'_split, hKeq, h1_eq]
      change star ζ • (((μ : ℂ) * Complex.I) • (P0 + P1) + (-(ν : ℂ)) • G0) =
        (star ζ * ((μ : ℂ) * Complex.I - (ν : ℂ))) • P0 +
        (star ζ * ((μ : ℂ) * Complex.I + (ν : ℂ))) • P1
      rw [hG_eq]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

end ShiftedNonBipartiteLiteralExtractor

/-!
================================================================================
SECTION 2B (PRIORITY 1 COMPLETION — 100% LITERAL CODEX FINDING 2 CLOSURE:
RANK-1 ORTHOGONAL COLLISION, UNIVERSAL `no_scal_W`, DIAGONAL-`V0` KILL VIA
`POP` + `MAT(g^2)`, TWO-SITE `(β)` `V0`-SYMMETRY, AND LITERAL-`ctx` MASTER!)
================================================================================
-/

section ShiftedNonBipartiteLiteralClosure

/-- Helper: every vertex of a connected graph with an edge has an incident edge. -/
theorem connected_has_incident_edge {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (a b : M) (hab_ne : a ≠ b) (hab : H a b ≠ 0) (u : M) :
    ∃ v : M, u ≠ v ∧ H u v ≠ 0 := by
  by_cases hua : u = a
  · subst hua; exact ⟨b, hab_ne, hab⟩
  · have hReach : graphReach H u a := hConn u a
    have hStep : ∀ {x y : M}, graphReach H x y → x ≠ y → ∃ v : M, x ≠ v ∧ H x v ≠ 0 := by
      intro x y hR
      induction hR with
      | refl => intro hne; exact absurd rfl hne
      | @tail z w _ hzw ih =>
        intro hxw
        by_cases hxz : x = z
        · subst hxz; exact ⟨w, hzw.1, hzw.2⟩
        · exact ih hxz
    exact hStep hReach hua

/-- **Rank-1 Orthogonal Collision Theorem (`nonbipartite_no_two_orth_rank1_in_L`):**
On ANY finite connected non-bipartite zero-diagonal Hermitian `H` (with triangle `a - b - c - a`)
and ANY diagonally shifted involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`), NO two orthogonal
unit eigenvectors `x ⊥ y` of `G0` can BOTH satisfy `ketBra x x ∈ InStrictB2L H` and
`ketBra y y ∈ InStrictB2L H`! -/
theorem nonbipartite_no_two_orth_rank1_in_L {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (sx sy : ℂ) (x y : M → ℂ)
    (hx_norm : dotProduct (star x) x = 1) (hy_norm : dotProduct (star y) y = 1)
    (hOrth : dotProduct (star x) y = 0)
    (hx_eig : (Matrix.diagonal d0 + γ0 • H).mulVec x = sx • x)
    (hy_eig : (Matrix.diagonal d0 + γ0 • H).mulVec y = sy • y)
    (hx_L : InStrictB2L H (ketBra x x))
    (hy_L : InStrictB2L H (ketBra y y)) : False := by
  have hSym : ∀ u v : M, H v u = star (H u v) := fun u v => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hbc_ne : b ≠ c := fun h => hbc (by rw [h]; exact hDiag c)
  have hca_ne : c ≠ a := fun h => hca (by rw [h]; exact hDiag a)
  have hNotSingle : ∀ (s : ℂ) (z : M → ℂ), dotProduct (star z) z = 1 →
      (Matrix.diagonal d0 + γ0 • H).mulVec z = s • z →
      ∃ i j : M, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 := by
    intro s z hz1 hze
    have hNe : ∃ i, z i ≠ 0 := by
      by_contra h0; push_neg at h0
      have : dotProduct (star z) z = 0 := by simp [dotProduct, h0]
      rw [this] at hz1; exact zero_ne_one hz1
    obtain ⟨i0, hi0⟩ := hNe
    obtain ⟨j0, hij0, hHij0⟩ := connected_has_incident_edge H hConn a b hab_ne hab i0
    by_contra hS; push_neg at hS
    have hOth : ∀ k, k ≠ i0 → z k = 0 := fun k hk => hS i0 k (Ne.symm hk) hi0
    have hHji : H j0 i0 ≠ 0 := by rw [hSym i0 j0]; exact star_ne_zero.mpr hHij0
    have hj0_eq := congrFun hze j0
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.smul_apply] at hj0_eq
    rw [Finset.sum_eq_single i0] at hj0_eq
    · simp only [Ne.symm hij0, ↓reduceIte, zero_add, hOth j0 (Ne.symm hij0), mul_zero] at hj0_eq
      exact mul_ne_zero (mul_ne_zero hγ0 hHji) hi0 hj0_eq
    · intro k _ hk; rw [hOth k hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rcases hx_L with ⟨dx, αx, hxeq⟩
  rcases hy_L with ⟨dy, αy, hyeq⟩
  have hαx_ne : αx ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij, hxi, hxj⟩ := hNotSingle sx x hx_norm hx_eig
    have h := congrFun (congrFun hxeq i) j
    simp [ketBra, Matrix.vecMulVec_apply, h0, hij] at h
    rcases h with h1 | h1
    · exact hxi h1
    · exact hxj h1
  have hαy_ne : αy ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij, hyi, hyj⟩ := hNotSingle sy y hy_norm hy_eig
    have h := congrFun (congrFun hyeq i) j
    simp [ketBra, Matrix.vecMulVec_apply, h0, hij] at h
    rcases h with h1 | h1
    · exact hyi h1
    · exact hyj h1
  have hEdgeX : ∀ i j : M, i ≠ j → x i * star (x j) = αx * H i j := fun i j hij => by
    have h := congrFun (congrFun hxeq i) j
    simpa [ketBra, Matrix.vecMulVec_apply, hij] using h
  have hEdgeY : ∀ i j : M, i ≠ j → y i * star (y j) = αy * H i j := fun i j hij => by
    have h := congrFun (congrFun hyeq i) j
    simpa [ketBra, Matrix.vecMulVec_apply, hij] using h
  have hy_all_ne : ∀ i : M, y i ≠ 0 := fun i => by
    obtain ⟨j, hij, hHij⟩ := connected_has_incident_edge H hConn a b hab_ne hab i
    have h := hEdgeY i j hij
    intro h0; rw [h0, zero_mul] at h
    exact mul_ne_zero hαy_ne hHij h.symm
  let q : M → ℂ := fun i => x i / y i
  let lam : ℂ := αx / αy
  have hlam_ne : lam ≠ 0 := div_ne_zero hαx_ne hαy_ne
  have hEdgeQ : ∀ i j : M, i ≠ j → H i j ≠ 0 → q i * star (q j) = lam := fun i j hij hHij => by
    have h1 := hEdgeX i j hij
    have h2 := hEdgeY i j hij
    have hyi := hy_all_ne i; have hyj := hy_all_ne j
    have hsyj : star (y j) ≠ 0 := star_ne_zero.mpr hyj
    dsimp [q, lam]
    rw [map_div₀]
    change x i / y i * (star (x j) / star (y j)) = αx / αy
    field_simp [hyi, hsyj, hαy_ne]
    calc x i * star (x j) * αy = (αx * H i j) * αy := by rw [h1]
      _ = (αy * H i j) * αx := by ring
      _ = y i * star (y j) * αx := by rw [← h2]
  have hlam_real : star lam = lam := by
    have h1 := hEdgeQ a b hab_ne hab
    have hba : H b a ≠ 0 := by rw [hSym a b]; exact star_ne_zero.mpr hab
    have h2 := hEdgeQ b a (Ne.symm hab_ne) hba
    calc star lam = star (q b * star (q a)) := by rw [h2]
      _ = q a * star (q b) := by simp [star_mul']; ring
      _ = lam := h1
  have hqab := hEdgeQ a b hab_ne hab
  have hqbc := hEdgeQ b c hbc_ne hbc
  have hqca := hEdgeQ c a hca_ne hca
  have hqac : q a * star (q c) = lam := by
    calc q a * star (q c) = star (q c * star (q a)) := by simp [star_mul']; ring
      _ = star lam := by rw [hqca]
      _ = lam := hlam_real
  have hqb_sq : star (q b) * q b = lam := by
    have hProd : lam * (star (q b) * q b) = lam * lam := by
      calc lam * (star (q b) * q b) = (q a * star (q c)) * (star (q b) * q b) := by rw [hqac]
        _ = (q a * star (q b)) * (q b * star (q c)) := by ring
        _ = lam * lam := by rw [hqab, hqbc]
    exact mul_left_cancel₀ hlam_ne hProd
  have hqb_ne : q b ≠ 0 := fun h0 => hlam_ne (by rw [← hqb_sq, h0, mul_zero])
  have hsqb_ne : star (q b) ≠ 0 := star_ne_zero.mpr hqb_ne
  have hq_const : ∀ i : M, q i = q b := by
    intro i
    have hR : graphReach H b i := hConn b i
    induction hR with
    | refl => rfl
    | @tail u v _ huv ih =>
      have h1 := hEdgeQ u v huv.1 huv.2
      rw [ih] at h1
      have h2 : q b * star (q v) = q b * star (q b) := by
        calc q b * star (q v) = lam := h1
          _ = star (q b) * q b := hqb_sq.symm
          _ = q b * star (q b) := by ring
      have h3 : star (q v) = star (q b) := mul_left_cancel₀ hqb_ne h2
      exact star_injective h3
  have hx_eq_qy : ∀ i : M, x i = q b * y i := fun i => by
    have h := hq_const i
    dsimp [q] at h
    exact (div_eq_iff (hy_all_ne i)).mp h
  have hContr : dotProduct (star x) y = star (q b) := by
    calc dotProduct (star x) y = ∑ i : M, star (q b * y i) * y i := by
          simp only [dotProduct, Pi.star_apply, hx_eq_qy]
      _ = star (q b) * ∑ i : M, star (y i) * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp [star_mul']; ring
      _ = star (q b) := by
          change star (q b) * dotProduct (star y) y = star (q b)
          rw [hy_norm, mul_one]
  rw [hOrth] at hContr
  exact hsqb_ne hContr.symm

set_option maxHeartbeats 400000 in
/-- **Universal Non-Bipartite / Shifted Involution `no_scal_W` Theorem (`nonbipartite_shifted_no_scal_W`):**
On ANY finite connected zero-diagonal Hermitian `H` with an edge and ANY diagonally shifted
Hermitian involution `G0 = diag(d0) + γ0 • H` (`γ0 ≠ 0`, **ZERO `H^2 = 1`**, **ZERO `card M = 4`**!),
if `Tr(invSectorP G0 0).re ≥ 2` and `Tr(invSectorP G0 1).re ≥ 2`, then for ANY active gate `g`
(`ActiveSliceFormGen G0 g` with `‖vecIP F.u0p F.u0m‖ < 1`) whose `F.Wᴴ` commutes with `Pp, Pm`
and satisfies real `POP(g)` (`p0, p1 > 0, p0 + p1 = 1`), NEITHER `Pp * F.W * Pp` NOR `Pm * F.W * Pm`
can be a scalar multiple of `Pp` or `Pm`! -/
theorem nonbipartite_shifted_no_scal_W {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b : M) (hab : H a b ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hUnit_l : gᴴ * g = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hWh_Pp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
              invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
              invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M,
      InStrictB2LReal H
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    (∀ μ : ℂ, invSectorP G0 0 * F.W * invSectorP G0 0 = μ • invSectorP G0 0 → False) ∧
    (∀ μ : ℂ, invSectorP G0 1 * F.W * invSectorP G0 1 = μ • invSectorP G0 1 → False) := by
  intro G0
  let Pp := invSectorP G0 0
  let Pm := invSectorP G0 1
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
  have hSym : ∀ u v : M, H v u = star (H u v) := fun u v => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
  obtain ⟨hd0_real, hγ0_real⟩ := shifted_involution_params_real H hH hDiag hNe d0 γ0 hG0_herm
  let d0R : M → ℝ := fun i => (d0 i).re
  let γ0R : ℝ := γ0.re
  have hd0_eq : ∀ i, d0 i = (d0R i : ℂ) := fun i => by
    have hi := hd0_real i; apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      have him := congrArg Complex.im hi
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hγ0_eq : γ0 = (γ0R : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]
      have him := congrArg Complex.im hγ0_real
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
  have hγ0R_ne : γ0R ≠ 0 := fun h0 => hγ0 (by rw [hγ0_eq, h0, Complex.ofReal_zero])
  have hd0_lt : ∀ i : M, -1 < d0R i ∧ d0R i < 1 := by
    intro i
    obtain ⟨j, hij, hHij⟩ := connected_has_incident_edge H hConn a b hab_ne hab i
    have hii := congrArg Complex.re (congrFun (congrFun hG0_sq i) i)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hii
    have hTerm : ∀ l : M, ((Matrix.diagonal d0 + γ0 • H) i l * (Matrix.diagonal d0 + γ0 • H) l i).re =
        if i = l then d0R i ^ 2 else (γ0R * ‖H i l‖) ^ 2 := by
      intro l
      by_cases hil : i = l
      · subst hil
        simp only [↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply,
          smul_eq_mul, hDiag i, mul_zero, add_zero, hd0_eq i]
        norm_cast; ring
      · simp only [hil, Ne.symm hil, ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul, zero_add, hγ0_eq, hSym i l]
        have h1 : ((γ0R : ℂ) * H i l) * ((γ0R : ℂ) * star (H i l)) =
            (((γ0R * ‖H i l‖) ^ 2 : ℝ) : ℂ) := by
          have hmc : H i l * star (H i l) = ((‖H i l‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((γ0R : ℂ) * H i l) * ((γ0R : ℂ) * star (H i l))
              = ((γ0R : ℂ) * (γ0R : ℂ)) * (H i l * star (H i l)) := by ring
            _ = ((γ0R : ℂ) * (γ0R : ℂ)) * ((‖H i l‖ ^ 2 : ℝ) : ℂ) := by rw [hmc]
            _ = (((γ0R * ‖H i l‖) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.ofReal_re]
    simp_rw [hTerm] at hii
    have hPair : d0R i ^ 2 + (γ0R * ‖H i j‖) ^ 2 ≤
        ∑ l : M, (if i = l then d0R i ^ 2 else (γ0R * ‖H i l‖) ^ 2) := by
      have hSub : ({i, j} : Finset M) ⊆ Finset.univ := Finset.subset_univ _
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun l => if i = l then d0R i ^ 2 else (γ0R * ‖H i l‖) ^ 2) hSub
        (fun l _ _ => by dsimp only; split_ifs <;> positivity)
      rw [Finset.sum_pair hij, if_pos rfl, if_neg hij] at hLe
      exact hLe
    have hSqLt : d0R i ^ 2 < 1 := by
      have hTermPos : 0 < (γ0R * ‖H i j‖) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hγ0R_ne (norm_ne_zero_iff.mpr hHij))
      linarith
    constructor <;> nlinarith
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSumP : Pp + Pm = 1 := invSectorP_sum G0
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  -- Choose real `dR k, cR k` for every `k : M`:
  choose dR cR hMk_eq using hPop
  let A0 : M → CMatrix M M := fun k =>
    ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
    ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))
  let A1 : M → CMatrix M M := fun k =>
    ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
    ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))
  have hSumA0 : ∑ k : M, A0 k = 1 := by
    have hCol0 : (gBlk g 0 0)ᴴ * gBlk g 0 0 + (gBlk g 1 0)ᴴ * gBlk g 1 0 = 1 := by
      ext i j
      have h := congrFun (congrFun hUnit_l (0, i)) (0, j)
      by_cases hij : i = j
      · subst hij; simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gBlk,
          Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · have hne : ((0 : Qubit), i) ≠ (0, j) := fun hp => hij (congrArg Prod.snd hp)
        simpa [hij, hne, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gBlk,
          Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [← hCol0]; ext i j
    simp only [A0, Matrix.sum_apply, Matrix.add_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]
  have hSumA1 : ∑ k : M, A1 k = 1 := by
    have hCol1 : (gBlk g 0 1)ᴴ * gBlk g 0 1 + (gBlk g 1 1)ᴴ * gBlk g 1 1 = 1 := by
      ext i j
      have h := congrFun (congrFun hUnit_l (1, i)) (1, j)
      by_cases hij : i = j
      · subst hij; simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gBlk,
          Matrix.conjTranspose_apply, Matrix.one_apply] using h
      · have hne : ((1 : Qubit), i) ≠ (1, j) := fun hp => hij (congrArg Prod.snd hp)
        simpa [hij, hne, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, gBlk,
          Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [← hCol1]; ext i j
    simp only [A1, Matrix.sum_apply, Matrix.add_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, star_star, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_add_distrib]
  have hcR_sum : ∑ k : M, cR k = 0 := by
    have hTot : ∑ k : M, ((p0 : ℂ) • A0 k + (p1 : ℂ) • A1 k) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hSumA0, hSumA1, ← add_smul]
      rw [show (p0 : ℂ) + (p1 : ℂ) = 1 by exact_mod_cast hpSum, one_smul]
    have hE := congrFun (congrFun hTot a) b
    rw [Matrix.one_apply_ne hab_ne] at hE
    have hMk' : ∀ k : M, (p0 : ℂ) • A0 k + (p1 : ℂ) • A1 k =
        Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H := hMk_eq
    simp only [Matrix.sum_apply, hMk', Matrix.add_apply, Matrix.diagonal_apply, hab_ne, ite_false,
      Matrix.smul_apply, smul_eq_mul, zero_add] at hE
    rw [← Finset.sum_mul] at hE
    have hZero := (mul_eq_zero.mp hE).resolve_right hab
    have hZero' : ((∑ k : M, cR k : ℝ) : ℂ) = 0 := by simpa [Complex.ofReal_sum] using hZero
    exact Complex.ofReal_eq_zero.mp hZero'
  have hdR_nn : ∀ k i : M, 0 ≤ dR k i := by
    intro k i
    have h := congrArg Complex.re (congrFun (congrFun (hMk_eq k) i) i)
    simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      hDiag i, mul_zero, add_zero, Complex.ofReal_re] at h
    rw [← h]
    have hkb : ∀ f : M → ℂ, (ketBra f f i i).re = ‖f i‖ ^ 2 := fun f => by
      simp only [ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hkb]
    positivity
  -- Express `A0 k` and `A1 k` in terms of `w k := fun m => star (F.V0 k m)`:
  have hA0_decomp : ∀ k : M,
      let wk : M → ℂ := fun m => star (F.V0 k m)
      let vp := Pp.mulVec wk
      let vm := Pm.mulVec wk
      A0 k = ketBra vp vp + ketBra vm vm +
        vecIP F.u0p F.u0m • ketBra vp vm + star (vecIP F.u0p F.u0m) • ketBra vm vp := by
    intro k wk vp vm
    have hRow0 : ∀ r : Qubit, (fun m => star (gBlk g r 0 k m)) =
        star (F.u0p r) • vp + star (F.u0m r) • vm := fun r => by
      ext m
      have hB := congrFun (congrFun (F.hBlk0 r) k) m
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hB
      rw [hB, star_add, star_mul', star_mul', star_sum, star_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vp, vm, Matrix.mulVec, dotProduct, wk]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun l _ => ?_
        have hP : star (Pp l m) = Pp m l := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPp_h m) l
        rw [star_mul', hP, mul_comm]
      · congr 1; refine Finset.sum_congr rfl fun l _ => ?_
        have hP : star (Pm l m) = Pm m l := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPm_h m) l
        rw [star_mul', hP, mul_comm]
    ext i j
    simp only [A0, hRow0, Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star]
    have hUp : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using F.hu0p
    have hUm : star (F.u0m 0) * F.u0m 0 + star (F.u0m 1) * F.u0m 1 = 1 := by
      simpa [vecIP, Fin.sum_univ_two] using F.hu0m
    have hIp : star (F.u0p 0) * F.u0m 0 + star (F.u0p 1) * F.u0m 1 = vecIP F.u0p F.u0m := by
      simp [vecIP, Fin.sum_univ_two]
    have hIpS : star (F.u0m 0) * F.u0p 0 + star (F.u0m 1) * F.u0p 1 = star (vecIP F.u0p F.u0m) := by
      simp [vecIP, Fin.sum_univ_two, star_add, star_mul']; ring
    linear_combination (vp i * star (vp j)) * hUp + (vm i * star (vm j)) * hUm +
      (vp i * star (vm j)) * hIp + (vm i * star (vp j)) * hIpS
  have hA1_decomp : ∀ k : M,
      let wk : M → ℂ := fun m => star (F.V0 k m)
      let vp := F.Wᴴ.mulVec (Pp.mulVec wk)
      let vm := F.Wᴴ.mulVec (Pm.mulVec wk)
      A1 k = ketBra vp vp + ketBra vm vm +
        star (vecIP F.u0p F.u0m) • ketBra vp vm + vecIP F.u0p F.u0m • ketBra vm vp := by
    intro k wk vp vm
    have hRow1 : ∀ r : Qubit, (fun m => star (gBlk g r 1 k m)) =
        star (orthQubitVec F.u0p r) • vp + star (orthQubitVec F.u0m r) • vm := fun r => by
      ext m
      have hB := congrFun (congrFun (F.hBlk1 r) k) m
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hB
      rw [hB, star_add, star_mul', star_mul']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vp, vm, wk]
      have hMul : ∀ (P : CMatrix M M), Pᴴ = P →
          star ((F.V0 * P * F.W) k m) = (F.Wᴴ.mulVec (P.mulVec (fun l => star (F.V0 k l)))) m := by
        intro P hP
        have h1 : star ((F.V0 * P * F.W) k m) = (F.Wᴴ * P * F.V0ᴴ) m k := by
          have hCT : (F.V0 * P * F.W)ᴴ = F.Wᴴ * P * F.V0ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, Matrix.mul_assoc]
          have hE := congrFun (congrFun hCT m) k
          simpa [Matrix.conjTranspose_apply] using hE
        rw [h1, Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hMul Pp hPp_h, hMul Pm hPm_h]
    ext i j
    simp only [A1, hRow1, Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star]
    have hUp : star (orthQubitVec F.u0p 0) * orthQubitVec F.u0p 0 +
        star (orthQubitVec F.u0p 1) * orthQubitVec F.u0p 1 = 1 := by
      have h := F.hu0p
      simp only [orthQubitVec, vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star, neg_mul, mul_neg, neg_neg] at h ⊢
      linear_combination h
    have hUm : star (orthQubitVec F.u0m 0) * orthQubitVec F.u0m 0 +
        star (orthQubitVec F.u0m 1) * orthQubitVec F.u0m 1 = 1 := by
      have h := F.hu0m
      simp only [orthQubitVec, vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star, neg_mul, mul_neg, neg_neg] at h ⊢
      linear_combination h
    have hIp : star (orthQubitVec F.u0p 0) * orthQubitVec F.u0m 0 +
        star (orthQubitVec F.u0p 1) * orthQubitVec F.u0m 1 = star (vecIP F.u0p F.u0m) := by
      simp only [orthQubitVec, vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_add, star_mul', star_neg, star_star]; ring
    have hIpS : star (orthQubitVec F.u0m 0) * orthQubitVec F.u0p 0 +
        star (orthQubitVec F.u0m 1) * orthQubitVec F.u0p 1 = vecIP F.u0p F.u0m := by
      simp only [orthQubitVec, vecIP, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star]; ring
    linear_combination (vp i * star (vp j)) * hUp + (vm i * star (vm j)) * hUm +
      (vp i * star (vm j)) * hIp + (vm i * star (vp j)) * hIpS
  have hMulKB : ∀ (Q : CMatrix M M), Qᴴ = Q → ∀ x y : M → ℂ,
      Q * ketBra x y * Q = ketBra (Q.mulVec x) (Q.mulVec y) := fun Q hQ x y => by
    ext i j; simp only [Matrix.mul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have hQjl : star (Q j l) = Q l j := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ l) j
    rw [hQjl]; ring
  have hkb0l : ∀ v : M → ℂ, ketBra (0 : M → ℂ) v = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  have hkb0r : ∀ v : M → ℂ, ketBra v (0 : M → ℂ) = 0 := fun v => by ext i j; simp [ketBra, Matrix.vecMulVec_apply]
  -- Abstract sector killer for either `(P, P', sgn)` = `(Pp, Pm, +1)` or `(Pm, Pp, -1)`:
  have hKillSector : ∀ (P P' : CMatrix M M) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) →
      Pᴴ = P → P * P = P → P * P' = 0 → P * G0 * P = (sgn : ℂ) • P →
      (∀ i j : M, i ≠ j → P i j = ((sgn / 2 : ℝ) : ℂ) * γ0 * H i j) →
      (2 : ℝ) ≤ (Matrix.trace P).re →
      F.Wᴴ * P = P * F.Wᴴ →
      (∀ k : M, let wk : M → ℂ := fun m => star (F.V0 k m)
        P * A0 k * P = ketBra (P.mulVec wk) (P.mulVec wk) ∧
        P * A1 k * P = ketBra (P.mulVec (F.Wᴴ.mulVec (P.mulVec wk))) (P.mulVec (F.Wᴴ.mulVec (P.mulVec wk))) ∧
        (∀ j : M, (A0 k j j).re ≥ (1 - ‖vecIP F.u0p F.u0m‖) * ‖(P.mulVec wk) j‖ ^ 2)) →
      (∀ μ : ℂ, P * F.W * P = μ • P → False) := by
    intro P P' sgn hsgn hPh hP2 hPP' hPG0 hPoff hTrP hWhP hAP μ hμ
    have hμ' : P * F.Wᴴ * P = star μ • P := by
      have h := congrArg Matrix.conjTranspose hμ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        hPh, ← Matrix.mul_assoc] at h
      exact h
    have hμ_n : star (star μ) * star μ = 1 := by
      have hW_id : (P * F.Wᴴ * P)ᴴ * (P * F.Wᴴ * P) = P := by
        have hAdj : (P * F.Wᴴ * P)ᴴ = P * F.W * P := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [hAdj]
        calc (P * F.W * P) * (P * F.Wᴴ * P) = P * F.W * (P * P) * F.Wᴴ * P := by simp only [Matrix.mul_assoc]
          _ = P * F.W * (P * F.Wᴴ) * P := by rw [hP2]; simp only [Matrix.mul_assoc]
          _ = P * F.W * (F.Wᴴ * P) * P := by rw [← hWhP]
          _ = P * (F.W * F.Wᴴ) * (P * P) := by simp only [Matrix.mul_assoc]
          _ = P := by rw [F.hW_r, Matrix.mul_one, hP2, hP2]
      rw [hμ', Matrix.conjTranspose_smul, hPh, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2] at hW_id
      have hTr := congrArg Matrix.trace hW_id
      rw [Matrix.trace_smul, smul_eq_mul] at hTr
      have hTr_ne : Matrix.trace P ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hTrP; linarith
      exact mul_right_cancel₀ hTr_ne (by rw [one_mul]; exact hTr)
    -- Pick `k` with `0 ≤ sgn * cR k / γ0R`:
    let β : M → ℝ := fun k => sgn * cR k / γ0R
    have hβ_sum : ∑ k : M, β k = 0 := by
      have : ∑ k : M, β k = (sgn / γ0R) * ∑ k : M, cR k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp [β]; ring
      rw [this, hcR_sum, mul_zero]
    have hEx : ∃ k : M, 0 ≤ β k := by
      by_contra hNeg; push_neg at hNeg
      have hSumNeg : ∑ k : M, β k < 0 := Finset.sum_neg (fun k _ => hNeg k) ⟨a, Finset.mem_univ a⟩
      linarith
    obtain ⟨k, hβk⟩ := hEx
    let wk : M → ℂ := fun m => star (F.V0 k m)
    let uk : M → ℂ := P.mulVec wk
    have hPuk : P.mulVec uk = uk := by rw [Matrix.mulVec_mulVec, hP2]
    have hWu : F.Wᴴ.mulVec uk = star μ • uk := by
      have h1 : F.Wᴴ * P = P * F.Wᴴ * P := by
        calc F.Wᴴ * P = F.Wᴴ * (P * P) := by rw [hP2]
          _ = (F.Wᴴ * P) * P := by rw [Matrix.mul_assoc]
          _ = P * F.Wᴴ * P := by rw [hWhP]
      calc F.Wᴴ.mulVec uk = (F.Wᴴ * P).mulVec wk := by simp [uk, Matrix.mulVec_mulVec]
        _ = (star μ • P).mulVec wk := by rw [h1, hμ']
        _ = star μ • uk := by simp [uk, Matrix.smul_mulVec]
    have hRank1 : P * (Matrix.diagonal (fun i => (dR k i : ℂ)) + (cR k : ℂ) • H) * P = ketBra uk uk := by
      rw [← hMk_eq k, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      obtain ⟨hA0P, hA1P, _⟩ := hAP k
      rw [hA0P, hA1P]
      have hPWu : P.mulVec (F.Wᴴ.mulVec uk) = star μ • uk := by
        rw [hWu, Matrix.mulVec_smul, hPuk]
      change (p0 : ℂ) • ketBra uk uk + (p1 : ℂ) • ketBra (P.mulVec (F.Wᴴ.mulVec uk)) (P.mulVec (F.Wᴴ.mulVec uk)) = ketBra uk uk
      rw [hPWu, ketBra_phase_inv (star μ) uk hμ_n, ← add_smul,
        show (p0 : ℂ) + (p1 : ℂ) = 1 by exact_mod_cast hpSum, one_smul]
    -- Rewrite `P * (diag(dR k) + cR k • H) * P = P * diag(wt) * P`:
    let wt : M → ℝ := fun i => dR k i + β k * (1 - sgn * d0R i)
    have hwt_nn : ∀ i : M, 0 ≤ wt i := fun i => by
      have h1 : 0 < 1 - sgn * d0R i := by
        rcases hsgn with rfl | rfl <;> linarith [hd0_lt i]
      dsimp [wt]; nlinarith [hdR_nn k i]
    have hDiagForm : P * Matrix.diagonal (fun i => (wt i : ℂ)) * P = ketBra uk uk := by
      rw [← hRank1]
      have hH_eq : (cR k : ℂ) • H = ((sgn * β k : ℝ) : ℂ) • (G0 - Matrix.diagonal (fun i => (d0R i : ℂ))) := by
        have hG0_sub : G0 - Matrix.diagonal (fun i => (d0R i : ℂ)) = (γ0R : ℂ) • H := by
          ext i j; by_cases h : i = j <;> simp [G0, hd0_eq, hγ0_eq, h]
        rw [hG0_sub, smul_smul]
        congr 1
        have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have h1 : sgn * β k * γ0R = cR k := by
          dsimp [β]
          calc sgn * (sgn * cR k / γ0R) * γ0R = (sgn * sgn) * cR k * (γ0R / γ0R) := by ring
            _ = 1 * cR k * 1 := by rw [hsgn2, div_self hγ0R_ne]
            _ = cR k := by ring
        exact_mod_cast h1.symm
      rw [Matrix.mul_add, Matrix.add_mul, hH_eq, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul, hPG0]
      have h1P : P * (1 : CMatrix M M) * P = P := by rw [Matrix.mul_one, hP2]
      have hsgn2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hSplit : Matrix.diagonal (fun i => (wt i : ℂ)) =
          Matrix.diagonal (fun i => (dR k i : ℂ)) +
          ((β k : ℝ) : ℂ) • (1 : CMatrix M M) -
          ((sgn * β k : ℝ) : ℂ) • Matrix.diagonal (fun i => (d0R i : ℂ)) := by
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, wt]; push_cast; ring
        · simp [h]
      rw [hSplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h1P]
      simp only [smul_sub, smul_smul]
      have hSc : ((sgn * β k : ℝ) : ℂ) * (sgn : ℂ) = (β k : ℂ) := by
        push_cast; linear_combination (β k : ℂ) * hsgn2
      rw [hSc]; abel
    -- Key orthogonality consequence: if `⟨uk, x⟩ = 0`, then `∀ i, 0 < wt i → (P.mulVec x) i = 0`!
    have hOrthKill : ∀ x : M → ℂ, dotProduct (star uk) x = 0 →
        ∀ i : M, 0 < wt i → (P.mulVec x) i = 0 := by
      intro x hx i hwi
      have hQuad : dotProduct (star x) ((P * Matrix.diagonal (fun l => (wt l : ℂ)) * P).mulVec x) =
          dotProduct (star x) ((ketBra uk uk).mulVec x) := by rw [hDiagForm]
      have hRHS : dotProduct (star x) ((ketBra uk uk).mulVec x) = 0 := by
        have hkbv : (ketBra uk uk).mulVec x = dotProduct (star uk) x • uk := by
          ext r; simp only [Matrix.mulVec, dotProduct, ketBra, Matrix.vecMulVec_apply,
            Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hkbv, hx, zero_smul, dotProduct_zero]
      have hLHS : (dotProduct (star x) ((P * Matrix.diagonal (fun l => (wt l : ℂ)) * P).mulVec x)).re =
          ∑ l : M, wt l * ‖(P.mulVec x) l‖ ^ 2 := by
        have h1 : dotProduct (star x) ((P * Matrix.diagonal (fun l => (wt l : ℂ)) * P).mulVec x) =
            ∑ l : M, (wt l : ℂ) * (star ((P.mulVec x) l) * (P.mulVec x) l) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hAdj : ∀ y : M → ℂ, dotProduct (star x) (P.mulVec y) = dotProduct (star (P.mulVec x)) y := by
            intro y
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
            have hPlr : star (P l r) = P r l := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh r) l
            rw [hPlr]; ring
          rw [hAdj]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
        norm_cast
      have hSumZero : ∑ l : M, wt l * ‖(P.mulVec x) l‖ ^ 2 = 0 := by
        rw [← hLHS, hQuad, hRHS, Complex.zero_re]
      have hTermZero : wt i * ‖(P.mulVec x) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (hwt_nn l) (sq_nonneg _))).mp
          hSumZero i (Finset.mem_univ i)
      have hNormZero : ‖(P.mulVec x) i‖ ^ 2 = 0 := (mul_eq_zero.mp hTermZero).resolve_left hwi.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNormZero)
    -- Show `∀ i, 0 < wt i` in BOTH subcases (`β k > 0` and `β k = 0`)!
    have hwt_pos : ∀ i : M, 0 < wt i := by
      rcases lt_or_eq_of_le hβk with hβpos | hβzero
      · intro i
        have h1 : 0 < 1 - sgn * d0R i := by rcases hsgn with rfl | rfl <;> linarith [hd0_lt i]
        have h2 : 0 ≤ dR k i := hdR_nn k i
        have h3 : 0 < β k * (1 - sgn * d0R i) := mul_pos hβpos h1
        dsimp [wt]; linarith
      · -- `β k = 0`, so `wt i = dR k i` and `cR k = 0`, i.e., `M_k = diag(dR k)`!
        have hcRk0 : cR k = 0 := by
          dsimp [β] at hβzero
          have h1 : sgn * cR k = 0 := (div_eq_zero_iff.mp hβzero.symm).resolve_right hγ0R_ne
          exact (mul_eq_zero.mp h1).resolve_left (by rcases hsgn with rfl | rfl <;> norm_num)
        have hwt_eq : ∀ i, wt i = dR k i := fun i => by dsimp [wt]; rw [← hβzero, zero_mul, add_zero]
        -- First `∃ i0, 0 < dR k i0` because `Tr(M_k) = 1`:
        have hTrMk : ∑ i : M, dR k i = 1 := by
          have hTrA0 : Matrix.trace (A0 k) = 1 := by
            have hV0_row : ∑ m : M, star (wk m) * wk m = 1 := by
              have h := congrFun (congrFun F.hV0_r k) k
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
              simpa only [wk, star_star, mul_comm] using h
            rw [hA0_decomp k]
            have hTrKB : ∀ x y : M → ℂ, Matrix.trace (ketBra x y) = dotProduct (star y) x := fun x y => by
              simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply,
                Pi.star_apply, dotProduct]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
            simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTrKB]
            have hAdjP : ∀ (Q1 Q2 : CMatrix M M), Q1ᴴ = Q1 →
                dotProduct (star (Q1.mulVec wk)) (Q2.mulVec wk) =
                  dotProduct (star wk) ((Q1 * Q2).mulVec wk) := fun Q1 Q2 hQ1 => by
              rw [← Matrix.mulVec_mulVec]
              generalize Q2.mulVec wk = y
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
              have hQ : star (Q1 r l) = Q1 l r := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ1 l) r
              rw [hQ]; ring
            rw [hAdjP Pp Pp hPp_h, hAdjP Pm Pm hPm_h, hAdjP Pm Pp hPm_h, hAdjP Pp Pm hPp_h,
              hPp2, hPm2, hPmPp, hPpPm, Matrix.zero_mulVec, dotProduct_zero, mul_zero, mul_zero,
              add_zero, add_zero, ← dotProduct_add, ← Matrix.add_mulVec, hSumP, Matrix.one_mulVec]
            exact hV0_row
          have hTrA1 : Matrix.trace (A1 k) = 1 := by
            have hV0_row : ∑ m : M, star (wk m) * wk m = 1 := by
              have h := congrFun (congrFun F.hV0_r k) k
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
              simpa only [wk, star_star, mul_comm] using h
            rw [hA1_decomp k]
            have hTrKB : ∀ x y : M → ℂ, Matrix.trace (ketBra x y) = dotProduct (star y) x := fun x y => by
              simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply,
                Pi.star_apply, dotProduct]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
            simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTrKB]
            have hW_iso : ∀ x y : M → ℂ, dotProduct (star (F.Wᴴ.mulVec x)) (F.Wᴴ.mulVec y) =
                dotProduct (star x) y := fun x y => by
              have h1 : dotProduct (star (F.Wᴴ.mulVec x)) (F.Wᴴ.mulVec y) =
                  dotProduct (star x) ((F.W * F.Wᴴ).mulVec y) := by
                rw [← Matrix.mulVec_mulVec]
                generalize F.Wᴴ.mulVec y = z
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                  Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
                simp only [Matrix.conjTranspose_apply, star_star]; ring
              rw [h1, F.hW_r, Matrix.one_mulVec]
            rw [hW_iso, hW_iso, hW_iso, hW_iso]
            have hAdjP : ∀ (Q1 Q2 : CMatrix M M), Q1ᴴ = Q1 →
                dotProduct (star (Q1.mulVec wk)) (Q2.mulVec wk) =
                  dotProduct (star wk) ((Q1 * Q2).mulVec wk) := fun Q1 Q2 hQ1 => by
              rw [← Matrix.mulVec_mulVec]
              generalize Q2.mulVec wk = y
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
              have hQ : star (Q1 r l) = Q1 l r := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ1 l) r
              rw [hQ]; ring
            rw [hAdjP Pp Pp hPp_h, hAdjP Pm Pm hPm_h, hAdjP Pm Pp hPm_h, hAdjP Pp Pm hPp_h,
              hPp2, hPm2, hPmPp, hPpPm, Matrix.zero_mulVec, dotProduct_zero, mul_zero, mul_zero,
              add_zero, add_zero, ← dotProduct_add, ← Matrix.add_mulVec, hSumP, Matrix.one_mulVec]
            exact hV0_row
          have hT := congrArg (fun X => (Matrix.trace X).re) (hMk_eq k)
          change ((p0 : ℂ) • A0 k + (p1 : ℂ) • A1 k).trace.re = _ at hT
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hTrA0, hTrA1] at hT
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.diagonal_apply,
            ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hDiag, mul_zero, add_zero,
            Complex.re_sum, Complex.ofReal_re, Complex.add_re, mul_one] at hT
          linarith
        have hNonemptyS : ∃ i0 : M, 0 < dR k i0 := by
          by_contra hAll0; push_neg at hAll0
          have hSum0 : ∑ i : M, dR k i ≤ 0 := Finset.sum_nonpos (fun i _ => hAll0 i)
          linarith
        obtain ⟨i0, hi0⟩ := hNonemptyS
        -- Show if `0 < dR k u` and `u ≠ v ∧ H u v ≠ 0`, then `0 < dR k v`!
        have hPropagate : ∀ u v : M, 0 < dR k u → u ≠ v → H u v ≠ 0 → 0 < dR k v := by
          intro u v hu huv hHuv
          by_contra hv; push_neg at hv
          have hv0 : dR k v = 0 := le_antisymm hv (hdR_nn k v)
          -- Then `uk v = 0` from `M_k v v = 0` and `(A0 k v v).re ≥ (1 - ‖ip‖) ‖uk v‖^2`!
          have hMkv : ((p0 : ℂ) • A0 k + (p1 : ℂ) • A1 k) v v = 0 := by
            rw [hMk_eq k]; simp [hv0, hDiag v]
          have hA1v_nn : 0 ≤ (A1 k v v).re := by
            have hkb : ∀ f : M → ℂ, (ketBra f f v v).re = ‖f v‖ ^ 2 := fun f => by
              simp only [ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            simp only [A1, Matrix.add_apply, Complex.add_re, hkb]; positivity
          have hA0v_ge := (hAP k).2.2 v
          have hMkv_re := congrArg Complex.re hMkv
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.zero_re] at hMkv_re
          have hA0v_le : (A0 k v v).re ≤ 0 := by nlinarith
          have hukv : uk v = 0 := by
            have h1 : (1 - ‖vecIP F.u0p F.u0m‖) * ‖uk v‖ ^ 2 ≤ 0 := le_trans hA0v_ge hA0v_le
            have h2 : 0 < 1 - ‖vecIP F.u0p F.u0m‖ := by linarith
            have h3 : ‖uk v‖ ^ 2 ≤ 0 := by nlinarith
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _)))
          -- Now `y := P.mulVec (Pi.single v 1)` is orthogonal to `uk`!
          let y : M → ℂ := P.mulVec (Pi.single v 1)
          have hOrthY : dotProduct (star uk) y = 0 := by
            have h1 : dotProduct (star uk) y = star (uk v) := by
              have hAdj : dotProduct (star uk) (P.mulVec (Pi.single v 1)) =
                  dotProduct (star (P.mulVec uk)) (Pi.single v 1) := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
                have hPlr : star (P l r) = P r l := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh r) l
                rw [hPlr]; ring
              rw [hAdj, hPuk]
              simp [dotProduct, Pi.single_apply]
            rw [h1, hukv, star_zero]
          have hPy : P.mulVec y = y := by rw [Matrix.mulVec_mulVec, hP2]
          have hPuv0 : P u v = 0 := by
            have h0 := hOrthKill y hOrthY u (by rw [hwt_eq]; exact hu)
            rw [hPy] at h0
            simpa [y, Matrix.mulVec, dotProduct, Pi.single_apply] using h0
          rw [hPoff u v huv] at hPuv0
          have hsgn_ne : ((sgn / 2 : ℝ) : ℂ) ≠ 0 := by
            rcases hsgn with rfl | rfl <;> norm_num
          exact mul_ne_zero (mul_ne_zero hsgn_ne hγ0) hHuv hPuv0
        intro i
        rw [hwt_eq i]
        have hR : graphReach H i0 i := hConn i0 i
        induction hR with
        | refl => exact hi0
        | @tail u v _ huv ih => exact hPropagate u v ih huv.1 huv.2
    -- NOW `∀ i, 0 < wt i`, so `∀ x, dotProduct (star uk) x = 0 → P.mulVec x = 0`, forcing `Tr(P).re ≤ 1`!
    have hAllZero : ∀ x : M → ℂ, dotProduct (star uk) x = 0 → P.mulVec x = 0 := fun x hx => by
      ext i; exact hOrthKill x hx i (hwt_pos i)
    by_cases huk0 : uk = 0
    · have hP0 : P = 0 := by
        ext i j
        have h := congrFun (hAllZero (Pi.single j 1) (by simp [huk0])) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
      rw [hP0, Matrix.trace_zero, Complex.zero_re] at hTrP; linarith
    · let n2 : ℝ := ∑ m : M, ‖uk m‖ ^ 2
      have hn2_pos : 0 < n2 := by
        have hExM : ∃ m : M, uk m ≠ 0 := by
          by_contra h0; push_neg at h0; exact huk0 (funext h0)
        obtain ⟨m, hm⟩ := hExM
        have hLe : ‖uk m‖ ^ 2 ≤ n2 :=
          Finset.single_le_sum (f := fun l => ‖uk l‖ ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ m)
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hm)) hLe
      have hn2_eq : dotProduct (star uk) uk = (n2 : ℂ) := by
        simp only [dotProduct, Pi.star_apply, n2, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have hP_eq_Q : P = ((n2 : ℂ)⁻¹) • ketBra uk uk := by
        ext i j
        let vj : M → ℂ := P.mulVec (Pi.single j 1)
        let αj : ℂ := dotProduct (star uk) vj / (n2 : ℂ)
        let xj : M → ℂ := vj - αj • uk
        have hOrthX : dotProduct (star uk) xj = 0 := by
          simp only [xj, dotProduct_sub, dotProduct_smul, smul_eq_mul, hn2_eq, αj]
          have hn2C : (n2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn2_pos.ne'
          field_simp [hn2C]; ring
        have hPxj : P.mulVec xj = xj := by
          simp only [xj, Matrix.mulVec_sub, Matrix.mulVec_smul, vj, Matrix.mulVec_mulVec, hP2, hPuk]
        have hxj0 : xj = 0 := by rw [← hPxj]; exact hAllZero xj hOrthX
        have hvi : vj i = αj * uk i := by
          have := congrFun hxj0 i
          simp only [xj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
          exact this
        have hPij : P i j = vj i := by simp [vj]
        have hαj : dotProduct (star uk) vj = star (uk j) := by
          have hAdj : dotProduct (star uk) (P.mulVec (Pi.single j 1)) =
              dotProduct (star (P.mulVec uk)) (Pi.single j 1) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
            have hPlr : star (P l r) = P r l := by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hPh r) l
            rw [hPlr]; ring
          rw [hAdj, hPuk]; simp [dotProduct, Pi.single_apply]
        rw [hPij, hvi]
        simp only [αj, hαj, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
          smul_eq_mul, div_eq_mul_inv]
        ring
      have hTr1 : Matrix.trace P = 1 := by
        rw [hP_eq_Q, Matrix.trace_smul, smul_eq_mul]
        have hTrKB : Matrix.trace (ketBra uk uk) = (n2 : ℂ) := by
          rw [← hn2_eq]; simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.vecMulVec_apply,
            Pi.star_apply, dotProduct]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
        rw [hTrKB, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn2_pos.ne')]
      rw [hTr1, Complex.one_re] at hTrP; linarith
  -- Apply `hKillSector` to both `Pp` (`sgn = +1`) and `Pm` (`sgn = -1`):
  have hQuadBound : ∀ (a0 b0 ip : ℂ), ‖ip‖ < 1 →
      (a0 * star a0 + b0 * star b0 + ip * (a0 * star b0) + star ip * (b0 * star a0)).re ≥
        (1 - ‖ip‖) * ‖a0‖ ^ 2 := by
    intro a0 b0 ip hip
    have h1 : (a0 * star a0).re = ‖a0‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : (b0 * star b0).re = ‖b0‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h3 : (ip * (a0 * star b0) + star ip * (b0 * star a0)).re = 2 * (ip * (a0 * star b0)).re := by
      have hConj : star ip * (b0 * star a0) = star (ip * (a0 * star b0)) := by
        rw [star_mul', star_mul', star_star]; ring
      rw [hConj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hCS : |(ip * (a0 * star b0)).re| ≤ ‖ip‖ * ‖a0‖ * ‖b0‖ := by
      calc |(ip * (a0 * star b0)).re| ≤ ‖ip * (a0 * star b0)‖ := Complex.abs_re_le_norm _
        _ = ‖ip‖ * (‖a0‖ * ‖b0‖) := by simp
        _ = ‖ip‖ * ‖a0‖ * ‖b0‖ := by ring
    have hAM : 2 * (‖a0‖ * ‖b0‖) ≤ ‖a0‖ ^ 2 + ‖b0‖ ^ 2 := by nlinarith [sq_nonneg (‖a0‖ - ‖b0‖)]
    have hIneq : -(2 * (ip * (a0 * star b0)).re) ≤ ‖ip‖ * (‖a0‖ ^ 2 + ‖b0‖ ^ 2) := by
      have hA : -(ip * (a0 * star b0)).re ≤ ‖ip‖ * ‖a0‖ * ‖b0‖ := by linarith [(abs_le.mp hCS).1]
      have hB : ‖ip‖ * (2 * (‖a0‖ * ‖b0‖)) ≤ ‖ip‖ * (‖a0‖ ^ 2 + ‖b0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hAM (norm_nonneg ip)
      linarith
    have hReSum : (a0 * star a0 + b0 * star b0 + ip * (a0 * star b0) + star ip * (b0 * star a0)).re =
        ‖a0‖ ^ 2 + ‖b0‖ ^ 2 + 2 * (ip * (a0 * star b0)).re := by
      rw [add_assoc (a0 * star a0 + b0 * star b0), Complex.add_re, Complex.add_re, h1, h2, h3]
    rw [hReSum]
    have hB0 : 0 ≤ (1 - ‖ip‖) * ‖b0‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  constructor
  · apply hKillSector Pp Pm 1 (Or.inl rfl) hPp_h hPp2 hPpPm
    · rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPp2, hPp2, hPpPm, Matrix.zero_mul, sub_zero,
        Complex.ofReal_one, one_smul]
    · intro i j hij; simp [Pp, invSectorP, G0, hij]; ring
    · exact hTrPp
    · exact hWh_Pp
    · intro k; dsimp only
      let wk : M → ℂ := fun m => star (F.V0 k m)
      have hPu : Pp.mulVec (Pp.mulVec wk) = Pp.mulVec wk := by rw [Matrix.mulVec_mulVec, hPp2]
      have hPz : Pp.mulVec (Pm.mulVec wk) = 0 := by rw [Matrix.mulVec_mulVec, hPpPm, Matrix.zero_mulVec]
      have hPWz : Pp.mulVec (F.Wᴴ.mulVec (Pm.mulVec wk)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hWh_Pp, ← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hA0_decomp k]
        change Pp * (ketBra (Pp.mulVec wk) (Pp.mulVec wk) +
          ketBra (Pm.mulVec wk) (Pm.mulVec wk) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec wk) (Pm.mulVec wk) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec wk) (Pp.mulVec wk)) * Pp = _
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hMulKB Pp hPp_h, hPu, hPz, hkb0l, hkb0r, smul_zero, add_zero]; rfl
      · rw [hA1_decomp k]
        change Pp * (ketBra (F.Wᴴ.mulVec (Pp.mulVec wk)) (F.Wᴴ.mulVec (Pp.mulVec wk)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec wk)) (F.Wᴴ.mulVec (Pm.mulVec wk)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec wk)) (F.Wᴴ.mulVec (Pm.mulVec wk)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec wk)) (F.Wᴴ.mulVec (Pp.mulVec wk))) * Pp = _
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hMulKB Pp hPp_h, hPWz, hkb0l, hkb0r, smul_zero, add_zero]; rfl
      · intro j; rw [hA0_decomp k]
        simpa [wk, Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
          smul_eq_mul] using hQuadBound ((Pp.mulVec wk) j) ((Pm.mulVec wk) j) (vecIP F.u0p F.u0m) hAct
  · apply hKillSector Pm Pp (-1) (Or.inr rfl) hPm_h hPm2 hPmPp
    · rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPmPp, Matrix.zero_mul, zero_sub, hPm2, hPm2]
      simp
    · intro i j hij; simp [Pm, invSectorP, G0, hij]; ring
    · exact hTrPm
    · exact hWh_Pm
    · intro k; dsimp only
      let wk : M → ℂ := fun m => star (F.V0 k m)
      have hPu : Pm.mulVec (Pm.mulVec wk) = Pm.mulVec wk := by rw [Matrix.mulVec_mulVec, hPm2]
      have hPz : Pm.mulVec (Pp.mulVec wk) = 0 := by rw [Matrix.mulVec_mulVec, hPmPp, Matrix.zero_mulVec]
      have hPWz : Pm.mulVec (F.Wᴴ.mulVec (Pp.mulVec wk)) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hWh_Pm, ← Matrix.mulVec_mulVec, hPz, Matrix.mulVec_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hA0_decomp k]
        change Pm * (ketBra (Pp.mulVec wk) (Pp.mulVec wk) +
          ketBra (Pm.mulVec wk) (Pm.mulVec wk) +
          vecIP F.u0p F.u0m • ketBra (Pp.mulVec wk) (Pm.mulVec wk) +
          star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec wk) (Pp.mulVec wk)) * Pm = _
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hMulKB Pm hPm_h, hPu, hPz, hkb0l, hkb0r, smul_zero, add_zero, zero_add]; rfl
      · rw [hA1_decomp k]
        change Pm * (ketBra (F.Wᴴ.mulVec (Pp.mulVec wk)) (F.Wᴴ.mulVec (Pp.mulVec wk)) +
          ketBra (F.Wᴴ.mulVec (Pm.mulVec wk)) (F.Wᴴ.mulVec (Pm.mulVec wk)) +
          star (vecIP F.u0p F.u0m) • ketBra (F.Wᴴ.mulVec (Pp.mulVec wk)) (F.Wᴴ.mulVec (Pm.mulVec wk)) +
          vecIP F.u0p F.u0m • ketBra (F.Wᴴ.mulVec (Pm.mulVec wk)) (F.Wᴴ.mulVec (Pp.mulVec wk))) * Pm = _
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          hMulKB Pm hPm_h, hPWz, hkb0l, hkb0r, smul_zero, add_zero, zero_add]; rfl
      · intro j; rw [hA0_decomp k]
        have hQ := hQuadBound ((Pm.mulVec wk) j) ((Pp.mulVec wk) j) (star (vecIP F.u0p F.u0m))
          (by simpa [norm_star] using hAct)
        rw [norm_star] at hQ
        have hEq : (ketBra (Pp.mulVec wk) (Pp.mulVec wk) + ketBra (Pm.mulVec wk) (Pm.mulVec wk) +
            vecIP F.u0p F.u0m • ketBra (Pp.mulVec wk) (Pm.mulVec wk) +
            star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec wk) (Pp.mulVec wk)) j j =
          (Pm.mulVec wk j * star (Pm.mulVec wk j) + Pp.mulVec wk j * star (Pp.mulVec wk j) +
            star (vecIP F.u0p F.u0m) * (Pm.mulVec wk j * star (Pp.mulVec wk j)) +
            star (star (vecIP F.u0p F.u0m)) * (Pp.mulVec wk j * star (Pm.mulVec wk j))) := by
          simp only [Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
            Pi.star_apply, smul_eq_mul, star_star]; ring
        change ((ketBra (Pp.mulVec wk) (Pp.mulVec wk) + ketBra (Pm.mulVec wk) (Pm.mulVec wk) +
            vecIP F.u0p F.u0m • ketBra (Pp.mulVec wk) (Pm.mulVec wk) +
            star (vecIP F.u0p F.u0m) • ketBra (Pm.mulVec wk) (Pp.mulVec wk)) j j).re ≥ _
        rw [hEq]; exact hQ

/-- Helper: commutant of connected shifted `G0 = diag(d0) + γ0 • H` inside `InStrictB2L H` is `span{1, G0}`! -/
theorem nonbipartite_shifted_commutant_span {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hConn : IsConnectedGraph H)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (X : CMatrix M M) (hXL : InStrictB2L H X)
    (hComm : (Matrix.diagonal d0 + γ0 • H) * X = X * (Matrix.diagonal d0 + γ0 • H)) :
    ∃ α β : ℂ, X = α • (1 : CMatrix M M) + β • (Matrix.diagonal d0 + γ0 • H) := by
  rcases hXL with ⟨ax, b, rfl⟩
  let a0 : M := Classical.arbitrary M
  obtain ⟨c, hc⟩ := nonbipartite_comp_commutant_in_L H (fun _ => True)
    (fun i j _ _ => hConn i j) a0 trivial d0 γ0 hγ0 ax b hComm
  refine ⟨c, b * γ0⁻¹, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, hc i trivial]
    field_simp [hγ0]; ring
  · simp only [Matrix.add_apply, Matrix.diagonal_apply, hij, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add]
    field_simp [hγ0]

set_option maxHeartbeats 400000 in
/-- **Diagonal-`V0` Complete Kill (`nonbipartite_shifted_diag_V0_false`):**
On ANY connected non-bipartite `H` (triangle `a - b - c - a`) and ANY diagonally shifted Hermitian
involution `G0 = diag(d0) + γ0 • H` with `Tr(Pp).re ≥ 2` and `Tr(Pm).re ≥ 2` (**ZERO `H^2 = 1`**,
**ZERO `card M = 4`**!), NO active `(α)` gate `g` (`‖u0p 0‖^2 ≠ ‖u0m 0‖^2`) satisfying `MAT(gᴴ)`,
`POP(g)`, and `MAT(g^2)` can have `F.V0 * G0 * F.V0ᴴ = Matrix.diagonal s`! -/
theorem nonbipartite_shifted_diag_V0_false {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (s : M → ℂ) (hV0_diag : F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal s)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hRow11_L : InStrictB2L H (gBlk g 1 0 * (gBlk g 1 1)ᴴ))
    (hSq00_L : InStrictB2L H ((gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0))
    (p0 p1 : ℝ) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M,
      InStrictB2L H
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
  have hs_pm : ∀ i : M, s i = 1 ∨ s i = -1 := by
    have hsq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
      rw [← hV0_diag]
      calc (F.V0 * G0 * F.V0ᴴ) * (F.V0 * G0 * F.V0ᴴ)
          = F.V0 * G0 * (F.V0ᴴ * F.V0) * G0 * F.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = F.V0 * (G0 * G0) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG0_sq, Matrix.mul_one, F.hV0_r]
    intro i
    have hi := congrFun (congrFun hsq i) i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply_eq] at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [↓reduceIte] at hi
      have hfac : (s i - 1) * (s i + 1) = 0 := by linear_combination hi
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; linear_combination h2
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  let Dp : CMatrix M M := Matrix.diagonal (fun i => if s i = 1 then (1 : ℂ) else 0)
  let Dm : CMatrix M M := Matrix.diagonal (fun i => if s i = 1 then (0 : ℂ) else 1)
  have hDp_eq : F.V0 * Pp * F.V0ᴴ = Dp := by
    have h1 : F.V0 * Pp * F.V0ᴴ = ((1 / 2 : ℂ)) • (1 + Matrix.diagonal s) := by
      calc F.V0 * Pp * F.V0ᴴ
          = ((1 / 2 : ℂ)) • (F.V0 * F.V0ᴴ + F.V0 * G0 * F.V0ᴴ) := by
              simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; norm_num
        _ = ((1 / 2 : ℂ)) • (1 + Matrix.diagonal s) := by rw [F.hV0_r, hV0_diag]
    rw [h1]; ext i j; by_cases h : i = j
    · subst h; simp only [Dp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
      rcases hs_pm i with hs | hs <;> simp [hs] <;> norm_num
    · simp [Dp, h]
  have hDm_eq : F.V0 * Pm * F.V0ᴴ = Dm := by
    have h1 : F.V0 * Pm * F.V0ᴴ = ((1 / 2 : ℂ)) • (1 - Matrix.diagonal s) := by
      calc F.V0 * Pm * F.V0ᴴ
          = ((1 / 2 : ℂ)) • (F.V0 * F.V0ᴴ - F.V0 * G0 * F.V0ᴴ) := by
              simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
                Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; norm_num
        _ = ((1 / 2 : ℂ)) • (1 - Matrix.diagonal s) := by rw [F.hV0_r, hV0_diag]
    rw [h1]; ext i j; by_cases h : i = j
    · subst h; simp only [Dm, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
      rcases hs_pm i with hs | hs
      · simp [hs]
      · simp [hs]; norm_num
    · simp [Dm, h]
  have hDpV0 : Dp * F.V0 = F.V0 * Pp := by
    calc Dp * F.V0 = (F.V0 * Pp * F.V0ᴴ) * F.V0 := by rw [hDp_eq]
      _ = F.V0 * Pp * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
      _ = F.V0 * Pp := by rw [F.hV0_l, Matrix.mul_one]
  have hDmV0 : Dm * F.V0 = F.V0 * Pm := by
    calc Dm * F.V0 = (F.V0 * Pm * F.V0ᴴ) * F.V0 := by rw [hDm_eq]
      _ = F.V0 * Pm * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
      _ = F.V0 * Pm := by rw [F.hV0_l, Matrix.mul_one]
  have hDp_h : Dpᴴ = Dp := by
    ext i j; by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [Dp, Matrix.conjTranspose_apply, hs]
    · simp [Dp, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDm_h : Dmᴴ = Dm := by
    ext i j; by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [Dm, Matrix.conjTranspose_apply, hs]
    · simp [Dm, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hDp2 : Dp * Dp = Dp := by
    ext i j; simp only [Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h]
  have hDm2 : Dm * Dm = Dm := by
    ext i j; simp only [Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h]
  have hDpDm : Dp * Dm = 0 := by
    ext i j; simp only [Dp, Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h]
  have hDmDp : Dm * Dp = 0 := by
    ext i j; simp only [Dp, Dm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases h : i = j
    · subst h; by_cases hs : s i = 1 <;> simp [hs]
    · simp [h]
  -- Step 1: `g00 g01ᴴ + g10 g11ᴴ = δ (Dp K Dm - Dm K Dp) ∈ L_H` + triangle ⇒ `K` commutes with `Dp, Dm`!
  have hDiagMulDiag : ∀ (d1 d2 : M → ℂ) (X : CMatrix M M) (i j : M),
      (Matrix.diagonal d1 * X * Matrix.diagonal d2) i j = d1 i * X i j * d2 j :=
    fun d1 d2 X i j => by simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  let K : CMatrix M M := F.V0 * F.Wᴴ * F.V0ᴴ
  have hB01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (Dp * K * Dp) + (-(F.u0m 0 * F.u0m 1)) • (Dm * K * Dm) +
      (-(F.u0p 0 * F.u0m 1)) • (Dp * K * Dm) + (-(F.u0m 0 * F.u0p 1)) • (Dm * K * Dp) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 0
    rw [h00, h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    have hT : ∀ (P1 P2 D1 D2 : CMatrix M M), D1 * F.V0 = F.V0 * P1 → D2 * F.V0 = F.V0 * P2 →
        D1ᴴ = D1 → D2ᴴ = D2 → P1ᴴ = P1 → P2ᴴ = P2 →
        (F.V0 * P1) * (F.Wᴴ * (P2 * F.V0ᴴ)) = D1 * K * D2 := by
      intro P1 P2 D1 D2 h1 h2 hD1 hD2 hP1 hP2
      have h2' : P2 * F.V0ᴴ = F.V0ᴴ * D2 := by
        have := congrArg Matrix.conjTranspose h2
        simpa [Matrix.conjTranspose_mul, hD2, hP2] using this.symm
      rw [← h1, h2']
      simp only [K, Matrix.mul_assoc]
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
      hPp_h, hPm_h, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    have hT : ∀ (P1 P2 D1 D2 : CMatrix M M), D1 * F.V0 = F.V0 * P1 → D2 * F.V0 = F.V0 * P2 →
        D1ᴴ = D1 → D2ᴴ = D2 → P1ᴴ = P1 → P2ᴴ = P2 →
        (F.V0 * P1) * (F.Wᴴ * (P2 * F.V0ᴴ)) = D1 * K * D2 := by
      intro P1 P2 D1 D2 h1 h2 hD1 hD2 hP1 hP2
      have h2' : P2 * F.V0ᴴ = F.V0ᴴ * D2 := by
        have := congrArg Matrix.conjTranspose h2
        simpa [Matrix.conjTranspose_mul, hD2, hP2] using this.symm
      rw [← h1, h2']
      simp only [K, Matrix.mul_assoc]
    rw [hT Pp Pp Dp Dp hDpV0 hDpV0 hDp_h hDp_h hPp_h hPp_h,
        hT Pm Pm Dm Dm hDmV0 hDmV0 hDm_h hDm_h hPm_h hPm_h,
        hT Pp Pm Dp Dm hDpV0 hDmV0 hDp_h hDm_h hPp_h hPm_h,
        hT Pm Pp Dm Dp hDmV0 hDpV0 hDm_h hDp_h hPm_h hPp_h]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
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
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
    have hUm : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by
      have h := congrArg Complex.re F.hu0m
      simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
    apply hAlpha; nlinarith
  have hDiff_L : InStrictB2L H (Dp * K * Dm - Dm * K * Dp) := by
    have hAdd := inStrictB2L_add hRow01_L hRow11_L
    have hEq : gBlk g 0 0 * (gBlk g 0 1)ᴴ + gBlk g 1 0 * (gBlk g 1 1)ᴴ =
        δ • (Dp * K * Dm - Dm * K * Dp) := by
      rw [hB01, hB11]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, δ]; ring
    rw [hEq] at hAdd
    have hSc := inStrictB2L_smul δ⁻¹ hAdd
    rwa [smul_smul, inv_mul_cancel₀ hδ_ne, one_smul] at hSc
  -- By triangle `a - b - c - a`, two vertices have same `s`, so `Dp K Dm - Dm K Dp = 0`!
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
  -- Therefore `F.Wᴴ` commutes with `Pp` and `Pm`!
  have hWh_Pp : F.Wᴴ * Pp = Pp * F.Wᴴ := by
    have hKcomm : K * Dp = Dp * K := by
      have h1 : Dp + Dm = 1 := by
        ext i j; by_cases h : i = j
        · subst h; by_cases hs : s i = 1 <;> simp [Dp, Dm, hs]
        · simp [Dp, Dm, h]
      calc K * Dp = (Dp + Dm) * K * Dp := by rw [h1, Matrix.one_mul]
        _ = Dp * K * Dp + Dm * K * Dp := by simp only [Matrix.add_mul]
        _ = Dp * K * Dp := by rw [hOffK0.2, add_zero]
        _ = Dp * K * Dp + Dp * K * Dm := by rw [hOffK0.1, add_zero]
        _ = Dp * K * (Dp + Dm) := by rw [← Matrix.mul_add]
        _ = Dp * K := by rw [h1, Matrix.mul_one]
    have h1 : F.V0ᴴ * (K * Dp) * F.V0 = F.V0ᴴ * (Dp * K) * F.V0 := by rw [hKcomm]
    have h2 : F.V0ᴴ * (K * Dp) * F.V0 = F.Wᴴ * Pp := by
      have hV0D : F.V0ᴴ * Dp * F.V0 = Pp := by
        rw [← hDp_eq]; calc F.V0ᴴ * (F.V0 * Pp * F.V0ᴴ) * F.V0
            = (F.V0ᴴ * F.V0) * Pp * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      calc F.V0ᴴ * (K * Dp) * F.V0 = (F.V0ᴴ * F.V0) * F.Wᴴ * (F.V0ᴴ * Dp * F.V0) := by simp only [K, Matrix.mul_assoc]
        _ = F.Wᴴ * Pp := by rw [F.hV0_l, Matrix.one_mul, hV0D]
    have h3 : F.V0ᴴ * (Dp * K) * F.V0 = Pp * F.Wᴴ := by
      have hV0D : F.V0ᴴ * Dp * F.V0 = Pp := by
        rw [← hDp_eq]; calc F.V0ᴴ * (F.V0 * Pp * F.V0ᴴ) * F.V0
            = (F.V0ᴴ * F.V0) * Pp * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Pp := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      calc F.V0ᴴ * (Dp * K) * F.V0 = (F.V0ᴴ * Dp * F.V0) * F.Wᴴ * (F.V0ᴴ * F.V0) := by simp only [K, Matrix.mul_assoc]
        _ = Pp * F.Wᴴ := by rw [F.hV0_l, Matrix.mul_one, hV0D]
    rw [h2, h3] at h1; exact h1
  have hWh_Pm : F.Wᴴ * Pm = Pm * F.Wᴴ := by
    have hPm1 : Pm = 1 - Pp := by rw [← hSumP]; abel
    rw [hPm1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hWh_Pp]
  -- Count `S_+` and `S_-` from `Tr(Dp) = Tr(Pp) ≥ 2` and `Tr(Dm) = Tr(Pm) ≥ 2`:
  have hTwoPlus : ∃ k1 k2 : M, k1 ≠ k2 ∧ s k1 = 1 ∧ s k2 = 1 := by
    have hTrDp : Matrix.trace Dp = Matrix.trace Pp := by
      rw [← hDp_eq, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    have hCard : (2 : ℝ) ≤ ((Finset.univ.filter (fun i => s i = 1)).card : ℝ) := by
      have h1 : (Matrix.trace Dp).re = ((Finset.univ.filter (fun i => s i = 1)).card : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Dp, Matrix.diagonal_apply, ↓reduceIte,
          Complex.re_sum, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hs : s i = 1 <;> simp [hs]
      linarith [hTrDp ▸ hTrPp]
    have hCardR : (1 : ℝ) < ((Finset.univ.filter (fun i => s i = 1)).card : ℝ) := by linarith
    have hCardNat : 1 < (Finset.univ.filter (fun i => s i = 1)).card := by exact_mod_cast hCardR
    obtain ⟨k1, hk1, k2, hk2, hne⟩ := Finset.one_lt_card.mp hCardNat
    exact ⟨k1, k2, hne, (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk2).2⟩
  have hTwoMinus : ∃ k1 k2 : M, k1 ≠ k2 ∧ s k1 ≠ 1 ∧ s k2 ≠ 1 := by
    have hTrDm : Matrix.trace Dm = Matrix.trace Pm := by
      rw [← hDm_eq, Matrix.trace_mul_cycle, F.hV0_l, Matrix.one_mul]
    have hCard : (2 : ℝ) ≤ ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ) := by
      have h1 : (Matrix.trace Dm).re = ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Dm, Matrix.diagonal_apply, ↓reduceIte,
          Complex.re_sum, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hs : s i = 1 <;> simp [hs]
      linarith [hTrDm ▸ hTrPm]
    have hCardR : (1 : ℝ) < ((Finset.univ.filter (fun i => s i ≠ 1)).card : ℝ) := by linarith
    have hCardNat : 1 < (Finset.univ.filter (fun i => s i ≠ 1)).card := by exact_mod_cast hCardR
    obtain ⟨k1, hk1, k2, hk2, hne⟩ := Finset.one_lt_card.mp hCardNat
    exact ⟨k1, k2, hne, (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk2).2⟩
  -- Step 2: `g00 g01ᴴ ∈ L_H` is DIAGONAL (since `H` has an edge between `S_+` and `S_-`!)
  have hB01_diag : ∀ i j : M, i ≠ j → (gBlk g 0 0 * (gBlk g 0 1)ᴴ) i j = 0 := by
    rcases hRow01_L with ⟨dd, α, hEq⟩
    obtain ⟨kp, _, _, hkp, _⟩ := hTwoPlus
    obtain ⟨km, _, _, hkm, _⟩ := hTwoMinus
    have hCrossEdge : ∃ u v : M, u ≠ v ∧ H u v ≠ 0 ∧ (s u = 1 ↔ s v ≠ 1) := by
      have hReach : graphReach H kp km := hConn kp km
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
      exact hWalk hReach hkp hkm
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
  -- Helper: if `K` is diagonal on `S_+` (or `S_-`), then for EVERY `k ∈ S_+` (or `S_-`),
  -- `POP(g, k) = ketBra (v_k) (v_k) ∈ L_H` where `v_k = fun m => star (F.V0 k m)`!
  have hRowEig : ∀ k : M, (Matrix.diagonal d0 + γ0 • H).mulVec (fun m => star (F.V0 k m)) =
      s k • (fun m => star (F.V0 k m)) := fun k => by
    have h1 : G0 * F.V0ᴴ = F.V0ᴴ * Matrix.diagonal s := by
      calc G0 * F.V0ᴴ = (F.V0ᴴ * F.V0) * G0 * F.V0ᴴ := by rw [F.hV0_l, Matrix.one_mul]
        _ = F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = F.V0ᴴ * Matrix.diagonal s := by rw [hV0_diag]
    ext i
    have hi := congrFun (congrFun h1 i) k
    rw [Matrix.mul_diagonal] at hi
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hi
    simpa [G0, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have hRowGram : ∀ k1 k2 : M, dotProduct (star (fun m => star (F.V0 k1 m)))
      (fun m => star (F.V0 k2 m)) = if k1 = k2 then 1 else 0 := fun k1 k2 => by
    have h := congrFun (congrFun F.hV0_r k1) k2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    simpa only [dotProduct, Pi.star_apply, star_star] using h
  -- Case split on whether `u0p 0 * u0p 1 ≠ 0`, `u0m 0 * u0m 1 ≠ 0`, or both `= 0`!
  by_cases hup : F.u0p 0 * F.u0p 1 ≠ 0
  · -- `Dp * K * Dp` is diagonal, so `∀ k ∈ S_+, POP(g, k) = ketBra v_k v_k ∈ L_H`!
    have hK_diag_p : ∀ i j : M, i ≠ j → s i = 1 → s j = 1 → K i j = 0 := by
      intro i j hij hsi hsj
      have h0 := hB01_diag i j hij
      rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
        hsi, hsj, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hup)
    have hPopKB : ∀ k : M, s k = 1 →
        InStrictB2L H (ketBra (fun m => star (F.V0 k m)) (fun m => star (F.V0 k m))) := by
      intro k hsk
      let vk : M → ℂ := fun m => star (F.V0 k m)
      have hBlock0 : ∀ r : Qubit, (fun m => star (gBlk g r 0 k m)) = star (F.u0p r) • vk := fun r => by
        ext m
        have h1 : gBlk g r 0 = (F.u0p r • Dp + F.u0m r • Dm) * F.V0 := by
          rw [F.hBlk0 r, ← hDpV0, ← hDmV0, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        have hkm := congrFun (congrFun h1 k) m
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Dp, Dm,
          Matrix.diagonal_apply, smul_eq_mul] at hkm
        rw [Finset.sum_eq_single k] at hkm
        · simp only [↓reduceIte, hsk, mul_one, mul_zero, add_zero] at hkm
          rw [hkm, star_mul']; rfl
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hBlock1 : ∀ r : Qubit, (fun m => star (gBlk g r 1 k m)) =
          (star (orthQubitVec F.u0p r) * K k k) • vk := fun r => by
        ext m
        have h1 : gBlk g r 1 = (orthQubitVec F.u0p r • Dp + orthQubitVec F.u0m r • Dm) * (Kᴴ * F.V0) := by
          have hKadj : Kᴴ * F.V0 = F.V0 * F.W := by
            simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [F.hV0_l, Matrix.mul_one]
          rw [F.hBlk1 r, ← hDpV0, ← hDmV0, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_assoc, Matrix.mul_assoc, ← hKadj]
        have hkm := congrFun (congrFun h1 k) m
        have hRowK : ∀ l : M, Kᴴ k l = if l = k then star (K k k) else 0 := fun l => by
          by_cases hlk : l = k
          · subst hlk; simp [Matrix.conjTranspose_apply]
          · simp only [hlk, ↓reduceIte, Matrix.conjTranspose_apply]
            by_cases hsl : s l = 1
            · rw [hK_diag_p l k hlk hsl hsk, star_zero]
            · have h0 := congrFun (congrFun hOffK0.2 l) k
              simp only [Dm, Dp, hDiagMulDiag, hsl, hsk, ↓reduceIte, one_mul, mul_one,
                Matrix.zero_apply] at h0
              rw [h0, star_zero]
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Dp, Dm,
          Matrix.diagonal_apply, smul_eq_mul] at hkm
        rw [Finset.sum_eq_single k] at hkm
        · simp only [↓reduceIte, hsk, mul_one, mul_zero, add_zero] at hkm
          rw [Finset.sum_eq_single k] at hkm
          · rw [hRowK k] at hkm; simp only [↓reduceIte] at hkm
            rw [hkm, star_mul', star_mul', star_star]; simp [vk]; ring
          · intro l _ hl; rw [hRowK l]; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hKkk_n : star (K k k) * K k k = 1 := by
        have hU : Kᴴ * K = 1 := by
          simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          have h1 : F.V0ᴴ * (F.V0 * (F.Wᴴ * F.V0ᴴ)) = F.Wᴴ * F.V0ᴴ := by
            rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
          rw [h1]
          have h2 : F.W * (F.Wᴴ * F.V0ᴴ) = F.V0ᴴ := by
            rw [← Matrix.mul_assoc, F.hW_r, Matrix.one_mul]
          rw [h2, F.hV0_r]
        have hkk := congrFun (congrFun hU k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
        rw [Finset.sum_eq_single k] at hkk
        · exact hkk
        · intro l _ hl
          by_cases hsl : s l = 1
          · rw [hK_diag_p l k hl hsl hsk, star_zero, zero_mul]
          · have h0 := congrFun (congrFun hOffK0.2 l) k
            simp only [Dm, Dp, hDiagMulDiag, hsl, hsk, ↓reduceIte, one_mul, mul_one,
              Matrix.zero_apply] at h0
            rw [h0, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hPopEq : (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
            ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
          (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
            ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
          ketBra vk vk := by
        rw [hBlock0 0, hBlock0 1, hBlock1 0, hBlock1 1]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
          Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star]
        have hUp : star (F.u0p 0) * F.u0p 0 + star (F.u0p 1) * F.u0p 1 = 1 := by
          simpa [vecIP, Fin.sum_univ_two] using F.hu0p
        have hOp : star (orthQubitVec F.u0p 0) * orthQubitVec F.u0p 0 +
            star (orthQubitVec F.u0p 1) * orthQubitVec F.u0p 1 = 1 := by
          simp only [orthQubitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
            star_neg, star_star, neg_mul, mul_neg, neg_neg]
          linear_combination hUp
        have hpS : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
        linear_combination ((p0 : ℂ) * (vk i * star (vk j))) * hUp +
          ((p1 : ℂ) * (star (K k k) * K k k) * (vk i * star (vk j))) * hOp +
          ((p1 : ℂ) * (vk i * star (vk j))) * hKkk_n + (vk i * star (vk j)) * hpS
      have hL := hPop k
      rwa [hPopEq] at hL
    obtain ⟨k1, k2, hne, hk1, hk2⟩ := hTwoPlus
    exact nonbipartite_no_two_orth_rank1_in_L H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
      (s k1) (s k2) (fun m => star (F.V0 k1 m)) (fun m => star (F.V0 k2 m))
      (by simpa using hRowGram k1 k1) (by simpa using hRowGram k2 k2)
      (by simpa [hne] using hRowGram k1 k2)
      (hRowEig k1) (hRowEig k2) (hPopKB k1 hk1) (hPopKB k2 hk2)
  · push_neg at hup
    by_cases hum : F.u0m 0 * F.u0m 1 ≠ 0
    · -- Symmetrically, `Dm * K * Dm` is diagonal, so `∀ k ∈ S_-, POP(g, k) = ketBra v_k v_k ∈ L_H`!
      have hK_diag_m : ∀ i j : M, i ≠ j → s i ≠ 1 → s j ≠ 1 → K i j = 0 := by
        intro i j hij hsi hsj
        have h0 := hB01_diag i j hij
        rw [hB01, hOffK0.1, hOffK0.2, smul_zero, smul_zero, add_zero, add_zero] at h0
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Dp, Dm, hDiagMulDiag,
          hsi, hsj, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hum)
      have hPopKB : ∀ k : M, s k ≠ 1 →
          InStrictB2L H (ketBra (fun m => star (F.V0 k m)) (fun m => star (F.V0 k m))) := by
        intro k hsk
        let vk : M → ℂ := fun m => star (F.V0 k m)
        have hBlock0 : ∀ r : Qubit, (fun m => star (gBlk g r 0 k m)) = star (F.u0m r) • vk := fun r => by
          ext m
          have h1 : gBlk g r 0 = (F.u0p r • Dp + F.u0m r • Dm) * F.V0 := by
            rw [F.hBlk0 r, ← hDpV0, ← hDmV0, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
          have hkm := congrFun (congrFun h1 k) m
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Dp, Dm,
            Matrix.diagonal_apply, smul_eq_mul] at hkm
          rw [Finset.sum_eq_single k] at hkm
          · simp only [↓reduceIte, hsk, mul_one, mul_zero, zero_add] at hkm
            rw [hkm, star_mul']; rfl
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hBlock1 : ∀ r : Qubit, (fun m => star (gBlk g r 1 k m)) =
            (star (orthQubitVec F.u0m r) * K k k) • vk := fun r => by
          ext m
          have h1 : gBlk g r 1 = (orthQubitVec F.u0p r • Dp + orthQubitVec F.u0m r • Dm) * (Kᴴ * F.V0) := by
            have hKadj : Kᴴ * F.V0 = F.V0 * F.W := by
              simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              rw [F.hV0_l, Matrix.mul_one]
            rw [F.hBlk1 r, ← hDpV0, ← hDmV0, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.mul_assoc, Matrix.mul_assoc, ← hKadj]
          have hkm := congrFun (congrFun h1 k) m
          have hRowK : ∀ l : M, Kᴴ k l = if l = k then star (K k k) else 0 := fun l => by
            by_cases hlk : l = k
            · subst hlk; simp [Matrix.conjTranspose_apply]
            · simp only [hlk, ↓reduceIte, Matrix.conjTranspose_apply]
              by_cases hsl : s l = 1
              · have h0 := congrFun (congrFun hOffK0.1 l) k
                simp only [Dm, Dp, hDiagMulDiag, hsl, hsk, ↓reduceIte, one_mul, mul_one,
                  Matrix.zero_apply] at h0
                rw [h0, star_zero]
              · rw [hK_diag_m l k hlk hsl hsk, star_zero]
          simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Dp, Dm,
            Matrix.diagonal_apply, smul_eq_mul] at hkm
          rw [Finset.sum_eq_single k] at hkm
          · simp only [↓reduceIte, hsk, mul_one, mul_zero, zero_add] at hkm
            rw [Finset.sum_eq_single k] at hkm
            · rw [hRowK k] at hkm; simp only [↓reduceIte] at hkm
              rw [hkm, star_mul', star_mul', star_star]; simp [vk]; ring
            · intro l _ hl; rw [hRowK l]; simp [hl]
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hKkk_n : star (K k k) * K k k = 1 := by
          have hU : Kᴴ * K = 1 := by
            simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            have h1 : F.V0ᴴ * (F.V0 * (F.Wᴴ * F.V0ᴴ)) = F.Wᴴ * F.V0ᴴ := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [h1]
            have h2 : F.W * (F.Wᴴ * F.V0ᴴ) = F.V0ᴴ := by
              rw [← Matrix.mul_assoc, F.hW_r, Matrix.one_mul]
            rw [h2, F.hV0_r]
          have hkk := congrFun (congrFun hU k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
          rw [Finset.sum_eq_single k] at hkk
          · exact hkk
          · intro l _ hl
            by_cases hsl : s l = 1
            · have h0 := congrFun (congrFun hOffK0.1 l) k
              simp only [Dm, Dp, hDiagMulDiag, hsl, hsk, ↓reduceIte, one_mul, mul_one,
                Matrix.zero_apply] at h0
              rw [h0, star_zero, zero_mul]
            · rw [hK_diag_m l k hl hsl hsk, star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hPopEq : (p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
              ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
            (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
              ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))) =
            ketBra vk vk := by
          rw [hBlock0 0, hBlock0 1, hBlock1 0, hBlock1 1]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, ketBra, Matrix.vecMulVec_apply,
            Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_star]
          have hUm : star (F.u0m 0) * F.u0m 0 + star (F.u0m 1) * F.u0m 1 = 1 := by
            simpa [vecIP, Fin.sum_univ_two] using F.hu0m
          have hOm : star (orthQubitVec F.u0m 0) * orthQubitVec F.u0m 0 +
              star (orthQubitVec F.u0m 1) * orthQubitVec F.u0m 1 = 1 := by
            simp only [orthQubitVec, Matrix.cons_val_zero, Matrix.cons_val_one,
              star_neg, star_star, neg_mul, mul_neg, neg_neg]
            linear_combination hUm
          have hpS : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hpSum
          linear_combination ((p0 : ℂ) * (vk i * star (vk j))) * hUm +
            ((p1 : ℂ) * (star (K k k) * K k k) * (vk i * star (vk j))) * hOm +
            ((p1 : ℂ) * (vk i * star (vk j))) * hKkk_n + (vk i * star (vk j)) * hpS
        have hL := hPop k
        rwa [hPopEq] at hL
      obtain ⟨k1, k2, hne, hk1, hk2⟩ := hTwoMinus
      exact nonbipartite_no_two_orth_rank1_in_L H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
        (s k1) (s k2) (fun m => star (F.V0 k1 m)) (fun m => star (F.V0 k2 m))
        (by simpa using hRowGram k1 k1) (by simpa using hRowGram k2 k2)
        (by simpa [hne] using hRowGram k1 k2)
        (hRowEig k1) (hRowEig k2) (hPopKB k1 hk1) (hPopKB k2 hk2)
    · -- Case 3: BOTH `u0p 0 * u0p 1 = 0` AND `u0m 0 * u0m 1 = 0`!
      push_neg at hum
      have hSq00_eq : gBlk (g * g) 0 0 = gBlk g 0 0 * gBlk g 0 0 + gBlk g 0 1 * gBlk g 1 0 := by
        ext i j; simp [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hUp1 : ‖F.u0p 0‖ ^ 2 + ‖F.u0p 1‖ ^ 2 = 1 := by
        have h := congrArg Complex.re F.hu0p
        simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
      have hUm1 : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by
        have h := congrArg Complex.re F.hu0m
        simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
      have hKillBip : ∀ (Q1 Q2 : CMatrix M M),
          (Q1 = Pp ∧ Q2 = Pm ∨ Q1 = Pm ∧ Q2 = Pp) →
          InStrictB2L H (Pp * (F.V0ᴴ * Q1 * F.V0) * Pp + Pm * (F.V0ᴴ * Q2 * F.V0) * Pm) → False := by
        intro Q1 Q2 hQ hXL
        let X := Pp * (F.V0ᴴ * Q1 * F.V0) * Pp + Pm * (F.V0ᴴ * Q2 * F.V0) * Pm
        have hComm : G0 * X = X * G0 := by
          have hGPp : G0 * Pp = Pp ∧ Pp * G0 = Pp := by
            rw [← hSubP]; constructor
            · rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero]
            · rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero]
          have hGPm : G0 * Pm = -Pm ∧ Pm * G0 = -Pm := by
            rw [← hSubP]; constructor
            · rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub]
            · rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub]
          dsimp [X]
          simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
          rw [hGPp.1, hGPm.1]
          simp only [Matrix.mul_assoc, hGPp.2, hGPm.2, Matrix.neg_mul, Matrix.mul_neg]
        obtain ⟨α, β, hXspan⟩ := nonbipartite_shifted_commutant_span H hConn d0 γ0 hγ0 X hXL hComm
        have hX_Pp : Pp * (F.V0ᴴ * Q1 * F.V0) * Pp = (α + β) • Pp := by
          have h1 : Pp * X * Pp = Pp * (α • 1 + β • G0) * Pp := by rw [hXspan]
          have hL : Pp * X * Pp = Pp * (F.V0ᴴ * Q1 * F.V0) * Pp := by
            dsimp [X]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, hPp2, hPpPm,
              Matrix.zero_mul, add_zero]
            simp only [Matrix.mul_assoc, hPp2]
          have hR : Pp * (α • 1 + β • G0) * Pp = (α + β) • Pp := by
            have hGP : G0 * Pp = Pp := by rw [← hSubP, Matrix.sub_mul, hPp2, hPmPp, sub_zero]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc, hGP, hPp2, add_smul]
          rw [← hL, h1, hR]
        have hX_Pm : Pm * (F.V0ᴴ * Q2 * F.V0) * Pm = (α - β) • Pm := by
          have h1 : Pm * X * Pm = Pm * (α • 1 + β • G0) * Pm := by rw [hXspan]
          have hL : Pm * X * Pm = Pm * (F.V0ᴴ * Q2 * F.V0) * Pm := by
            dsimp [X]; simp only [Matrix.mul_add, ← Matrix.mul_assoc, hPm2, hPmPp,
              Matrix.zero_mul, zero_add]
            simp only [Matrix.mul_assoc, hPm2]
          have hR : Pm * (α • 1 + β • G0) * Pm = (α - β) • Pm := by
            have hGM : G0 * Pm = -Pm := by rw [← hSubP, Matrix.sub_mul, hPpPm, hPm2, zero_sub]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc, hGM, Matrix.mul_neg, hPm2, smul_neg]
            rw [sub_smul]; abel
          rw [← hL, h1, hR]
        have hDpQ1 : Dp * Q1 * Dp = (α + β) • Dp := by
          have h1 : F.V0 * (Pp * (F.V0ᴴ * Q1 * F.V0) * Pp) * F.V0ᴴ = F.V0 * ((α + β) • Pp) * F.V0ᴴ := by
            rw [hX_Pp]
          have hL : F.V0 * (Pp * (F.V0ᴴ * Q1 * F.V0) * Pp) * F.V0ᴴ = Dp * Q1 * Dp := by
            calc F.V0 * (Pp * (F.V0ᴴ * Q1 * F.V0) * Pp) * F.V0ᴴ
                = (F.V0 * Pp * F.V0ᴴ) * Q1 * (F.V0 * Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
              _ = Dp * Q1 * Dp := by rw [hDp_eq]
          rw [hL, Matrix.mul_smul, Matrix.smul_mul, hDp_eq] at h1; exact h1
        have hDmQ2 : Dm * Q2 * Dm = (α - β) • Dm := by
          have h1 : F.V0 * (Pm * (F.V0ᴴ * Q2 * F.V0) * Pm) * F.V0ᴴ = F.V0 * ((α - β) • Pm) * F.V0ᴴ := by
            rw [hX_Pm]
          have hL : F.V0 * (Pm * (F.V0ᴴ * Q2 * F.V0) * Pm) * F.V0ᴴ = Dm * Q2 * Dm := by
            calc F.V0 * (Pm * (F.V0ᴴ * Q2 * F.V0) * Pm) * F.V0ᴴ
                = (F.V0 * Pm * F.V0ᴴ) * Q2 * (F.V0 * Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
              _ = Dm * Q2 * Dm := by rw [hDm_eq]
          rw [hL, Matrix.mul_smul, Matrix.smul_mul, hDm_eq] at h1; exact h1
        have hNoEdgeP : ∀ i j : M, i ≠ j → s i = 1 → s j = 1 → H i j = 0 := by
          intro i j hij hsi hsj
          have h1 := congrFun (congrFun hDpQ1 i) j
          simp only [Dp, hDiagMulDiag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
            hij, hsi, hsj, ↓reduceIte, one_mul, mul_one, mul_zero] at h1
          rcases hQ with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · simp only [Pp, invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hij, ↓reduceIte, smul_eq_mul, zero_add] at h1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left hγ0
          · simp only [Pm, invSectorP, G0, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.diagonal_apply, hij, ↓reduceIte, smul_eq_mul, zero_add,
              zero_sub, mul_neg, neg_eq_zero] at h1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left hγ0
        have hNoEdgeM : ∀ i j : M, i ≠ j → s i ≠ 1 → s j ≠ 1 → H i j = 0 := by
          intro i j hij hsi hsj
          have h1 := congrFun (congrFun hDmQ2 i) j
          simp only [Dm, hDiagMulDiag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
            hij, hsi, hsj, ↓reduceIte, one_mul, mul_one, mul_zero] at h1
          rcases hQ with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp only [Pm, invSectorP, G0, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.diagonal_apply, hij, ↓reduceIte, smul_eq_mul, zero_add,
              zero_sub, mul_neg, neg_eq_zero] at h1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left hγ0
          · simp only [Pp, invSectorP, G0, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.diagonal_apply, hij, ↓reduceIte, smul_eq_mul, zero_add] at h1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left hγ0
        have hab_ne : a ≠ b := fun h => hab (by rw [h]; exact hDiag b)
        have hbc_ne : b ≠ c := fun h => hbc (by rw [h]; exact hDiag c)
        have hca_ne : c ≠ a := fun h => hca (by rw [h]; exact hDiag a)
        by_cases hsa : s a = 1 <;> by_cases hsb : s b = 1 <;> by_cases hsc : s c = 1
        · exact hab (hNoEdgeP a b hab_ne hsa hsb)
        · exact hab (hNoEdgeP a b hab_ne hsa hsb)
        · exact hca (hNoEdgeP c a hca_ne hsc hsa)
        · exact hbc (hNoEdgeM b c hbc_ne hsb hsc)
        · exact hbc (hNoEdgeP b c hbc_ne hsb hsc)
        · exact hca (hNoEdgeM c a hca_ne hsc hsa)
        · exact hab (hNoEdgeM a b hab_ne hsa hsb)
        · exact hab (hNoEdgeM a b hab_ne hsa hsb)
      rcases mul_eq_zero.mp hup with hup0 | hup1
      · have hum1 : F.u0m 1 = 0 := by
          rcases mul_eq_zero.mp hum with hum0 | hum1
          · exfalso; apply hAlpha; simp [hup0, hum0]
          · exact hum1
        have hup1_n : star (F.u0p 1) * F.u0p 1 = 1 := by
          have h := F.hu0p; simpa [vecIP, Fin.sum_univ_two, hup0] using h
        have hum0_n : star (F.u0m 0) * F.u0m 0 = 1 := by
          have h := F.hu0m; simpa [vecIP, Fin.sum_univ_two, hum1] using h
        have hSq_eval : (gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0 =
            Pp * (F.V0ᴴ * Pp * F.V0) * Pp + Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
          have h00 : gBlk g 0 0 = F.u0m 0 • (F.V0 * Pm) := by
            have h : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
            rw [h, hup0, zero_smul, zero_add]
          have h10 : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) := by
            have h : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
            rw [h, hum1, zero_smul, add_zero]
          have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) := by
            have h : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
              simpa [orthQubitVec] using F.hBlk1 0
            rw [h, hum1, star_zero, neg_zero, zero_smul, add_zero]
          have hG2 : gBlk (g * g) 0 0 =
              (F.u0m 0 * F.u0m 0) • (F.V0 * Pm * F.V0 * Pm) +
              (-1 : ℂ) • (F.V0 * Pp * F.W * F.V0 * Pp) := by
            rw [hSq00_eq, h00, h01, h10]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            have hC : F.u0p 1 * -star (F.u0p 1) = -1 := by
              rw [mul_neg, mul_comm (F.u0p 1), hup1_n]
            rw [hC]
          rw [hG2]
          have hCross1 : (F.V0 * Pm * F.V0 * Pm)ᴴ * (F.V0 * Pp * F.W * F.V0 * Pp) = 0 := by
            simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
            have hMid : F.V0ᴴ * (F.V0 * (Pp * (F.W * (F.V0 * Pp)))) = Pp * (F.W * (F.V0 * Pp)) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [hMid]
            have h0 : Pm * (Pp * (F.W * (F.V0 * Pp))) = 0 := by
              rw [← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
            rw [h0, Matrix.mul_zero, Matrix.mul_zero]
          have hCross2 : (F.V0 * Pp * F.W * F.V0 * Pp)ᴴ * (F.V0 * Pm * F.V0 * Pm) = 0 := by
            have := congrArg Matrix.conjTranspose hCross1
            simpa [Matrix.conjTranspose_mul] using this
          have hT1 : (F.V0 * Pm * F.V0 * Pm)ᴴ * (F.V0 * Pm * F.V0 * Pm) = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
            simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
            have h1 : F.V0ᴴ * (F.V0 * (Pm * (F.V0 * Pm))) = Pm * (F.V0 * Pm) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [h1]
            have h2 : Pm * (Pm * (F.V0 * Pm)) = Pm * (F.V0 * Pm) := by rw [← Matrix.mul_assoc, hPm2]
            rw [h2]
          have hT2 : (F.V0 * Pp * F.W * F.V0 * Pp)ᴴ * (F.V0 * Pp * F.W * F.V0 * Pp) = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by
            simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
            have h1 : F.V0ᴴ * (F.V0 * (Pp * (F.W * (F.V0 * Pp)))) = Pp * (F.W * (F.V0 * Pp)) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [h1]
            have h2 : Pp * (Pp * (F.W * (F.V0 * Pp))) = Pp * (F.W * (F.V0 * Pp)) := by
              rw [← Matrix.mul_assoc, hPp2]
            rw [h2]
            have h3 : F.Wᴴ * (Pp * (F.W * (F.V0 * Pp))) = Pp * (F.V0 * Pp) := by
              calc F.Wᴴ * (Pp * (F.W * (F.V0 * Pp))) = (F.Wᴴ * Pp) * (F.W * (F.V0 * Pp)) := by simp only [Matrix.mul_assoc]
                _ = (Pp * F.Wᴴ) * (F.W * (F.V0 * Pp)) := by rw [hWh_Pp]
                _ = Pp * ((F.Wᴴ * F.W) * (F.V0 * Pp)) := by simp only [Matrix.mul_assoc]
                _ = Pp * (F.V0 * Pp) := by rw [F.hW_l, Matrix.one_mul]
            rw [h3]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
            Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCross1, hCross2,
            hT1, hT2, smul_zero, add_zero, zero_add]
          have hC1 : (F.u0m 0 * F.u0m 0) * star (F.u0m 0 * F.u0m 0) = 1 := by
            simp only [star_mul']
            calc (F.u0m 0 * F.u0m 0) * (star (F.u0m 0) * star (F.u0m 0))
                = (star (F.u0m 0) * F.u0m 0) * (star (F.u0m 0) * F.u0m 0) := by ring
              _ = 1 := by rw [hum0_n, mul_one]
          rw [hC1]; norm_num; abel
        rw [hSq_eval] at hSq00_L
        exact hKillBip Pp Pm (Or.inl ⟨rfl, rfl⟩) hSq00_L
      · have hum0 : F.u0m 0 = 0 := by
          rcases mul_eq_zero.mp hum with hum0 | hum1
          · exact hum0
          · exfalso; apply hAlpha
            rw [hup1, norm_zero, zero_pow two_ne_zero, add_zero] at hUp1
            rw [hum1, norm_zero, zero_pow two_ne_zero, add_zero] at hUm1
            rw [hUp1, hUm1]
        have hup0_n : star (F.u0p 0) * F.u0p 0 = 1 := by
          have h := F.hu0p; simpa [vecIP, Fin.sum_univ_two, hup1] using h
        have hum1_n : star (F.u0m 1) * F.u0m 1 = 1 := by
          have h := F.hu0m; simpa [vecIP, Fin.sum_univ_two, hum0] using h
        have hSq_eval : (gBlk (g * g) 0 0)ᴴ * gBlk (g * g) 0 0 =
            Pp * (F.V0ᴴ * Pp * F.V0) * Pp + Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
          have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) := by
            have h : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
            rw [h, hum0, zero_smul, add_zero]
          have h10 : gBlk g 1 0 = F.u0m 1 • (F.V0 * Pm) := by
            have h : gBlk g 1 0 = F.u0p 1 • (F.V0 * Pp) + F.u0m 1 • (F.V0 * Pm) := F.hBlk0 1
            rw [h, hup1, zero_smul, zero_add]
          have h01 : gBlk g 0 1 = (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
            have h : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
              simpa [orthQubitVec] using F.hBlk1 0
            rw [h, hup1, star_zero, neg_zero, zero_smul, zero_add]
          have hG2 : gBlk (g * g) 0 0 =
              (F.u0p 0 * F.u0p 0) • (F.V0 * Pp * F.V0 * Pp) +
              (-1 : ℂ) • (F.V0 * Pm * F.W * F.V0 * Pm) := by
            rw [hSq00_eq, h00, h01, h10]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            have hC : F.u0m 1 * -star (F.u0m 1) = -1 := by
              rw [mul_neg, mul_comm (F.u0m 1), hum1_n]
            rw [hC]
          rw [hG2]
          have hCross1 : (F.V0 * Pp * F.V0 * Pp)ᴴ * (F.V0 * Pm * F.W * F.V0 * Pm) = 0 := by
            simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
            have hMid : F.V0ᴴ * (F.V0 * (Pm * (F.W * (F.V0 * Pm)))) = Pm * (F.W * (F.V0 * Pm)) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [hMid]
            have h0 : Pp * (Pm * (F.W * (F.V0 * Pm))) = 0 := by
              rw [← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
            rw [h0, Matrix.mul_zero, Matrix.mul_zero]
          have hCross2 : (F.V0 * Pm * F.W * F.V0 * Pm)ᴴ * (F.V0 * Pp * F.V0 * Pp) = 0 := by
            have := congrArg Matrix.conjTranspose hCross1
            simpa [Matrix.conjTranspose_mul] using this
          have hT1 : (F.V0 * Pp * F.V0 * Pp)ᴴ * (F.V0 * Pp * F.V0 * Pp) = Pp * (F.V0ᴴ * Pp * F.V0) * Pp := by
            simp only [Matrix.conjTranspose_mul, hPp_h, Matrix.mul_assoc]
            have h1 : F.V0ᴴ * (F.V0 * (Pp * (F.V0 * Pp))) = Pp * (F.V0 * Pp) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [h1]
            have h2 : Pp * (Pp * (F.V0 * Pp)) = Pp * (F.V0 * Pp) := by rw [← Matrix.mul_assoc, hPp2]
            rw [h2]
          have hT2 : (F.V0 * Pm * F.W * F.V0 * Pm)ᴴ * (F.V0 * Pm * F.W * F.V0 * Pm) = Pm * (F.V0ᴴ * Pm * F.V0) * Pm := by
            simp only [Matrix.conjTranspose_mul, hPm_h, Matrix.mul_assoc]
            have h1 : F.V0ᴴ * (F.V0 * (Pm * (F.W * (F.V0 * Pm)))) = Pm * (F.W * (F.V0 * Pm)) := by
              rw [← Matrix.mul_assoc, F.hV0_l, Matrix.one_mul]
            rw [h1]
            have h2 : Pm * (Pm * (F.W * (F.V0 * Pm))) = Pm * (F.W * (F.V0 * Pm)) := by
              rw [← Matrix.mul_assoc, hPm2]
            rw [h2]
            have h3 : F.Wᴴ * (Pm * (F.W * (F.V0 * Pm))) = Pm * (F.V0 * Pm) := by
              calc F.Wᴴ * (Pm * (F.W * (F.V0 * Pm))) = (F.Wᴴ * Pm) * (F.W * (F.V0 * Pm)) := by simp only [Matrix.mul_assoc]
                _ = (Pm * F.Wᴴ) * (F.W * (F.V0 * Pm)) := by rw [hWh_Pm]
                _ = Pm * ((F.Wᴴ * F.W) * (F.V0 * Pm)) := by simp only [Matrix.mul_assoc]
                _ = Pm * (F.V0 * Pm) := by rw [F.hW_l, Matrix.one_mul]
            rw [h3]
          simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul,
            Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCross1, hCross2,
            hT1, hT2, smul_zero, add_zero, zero_add]
          have hC1 : (F.u0p 0 * F.u0p 0) * star (F.u0p 0 * F.u0p 0) = 1 := by
            simp only [star_mul']
            calc (F.u0p 0 * F.u0p 0) * (star (F.u0p 0) * star (F.u0p 0))
                = (star (F.u0p 0) * F.u0p 0) * (star (F.u0p 0) * F.u0p 0) := by ring
              _ = 1 := by rw [hup0_n, mul_one]
          rw [hC1]; norm_num
        rw [hSq_eval] at hSq00_L
        exact hKillBip Pp Pm (Or.inl ⟨rfl, rfl⟩) hSq00_L

/-- **Complete Literal `(α)` Monomial Extraction on Connected Shifted Non-Bipartite `G0`
(`nonbipartite_shifted_alpha_monomial`):**
Combines `nonbipartite_shifted_active_slice_normal_form`, `nonbipartite_shifted_diag_V0_false`,
Law 4 (`nonbipartite_comp_W_comm_from_mat`), Law 1 (`nonbipartite_comp_commutant_in_L`), and
`nonbipartite_shifted_no_scal_W` to derive ALL FOUR monomial normal-form properties
(`V0 * G0 * V0ᴴ = ± G0`, `Wᴴ` commutes with `Pp, Pm`, AND `u0p 0 * u0p 1 = 0 ∧ u0m 0 * u0m 1 = 0`)
directly from raw literal `MAT(g)`, `MAT(gᴴ)`, `POP(g)`, and `MAT(g^2)` —
**ZERO `H^2 = 1`, ZERO `card M = 4`, ZERO pre-packaged `ActiveSliceFormGen`/`hV0_sym` wrappers!** -/
theorem nonbipartite_shifted_alpha_monomial {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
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
    (hNoBeta : ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g,
      ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    let G0 := Matrix.diagonal d0 + γ0 • H
    ∃ F : ActiveSliceFormGen G0 g,
      (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
      F.Wᴴ * invSectorP G0 0 = invSectorP G0 0 * F.Wᴴ ∧
      F.Wᴴ * invSectorP G0 1 = invSectorP G0 1 * F.Wᴴ ∧
      F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
  intro G0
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
  obtain ⟨F, hActIP, _⟩ := nonbipartite_shifted_active_slice_normal_form H hH hDiag hConn
    a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq g hgl hgr hGram0 hGram1 hAct0
  have hAlpha : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 := hNoBeta F
  -- Step 1: Extract `InStrictB2L H (F.V0 * G0 * F.V0ᴴ)` from `hAdj00`!
  have hV0G0_L : InStrictB2L H (F.V0 * G0 * F.V0ᴴ) := by
    have hAdjEq : gBlk g 0 0 * (gBlk g 0 0)ᴴ =
        (((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix M M) +
        (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (F.V0 * G0 * F.V0ᴴ) := by
      have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
      rw [h00]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      have h1 : Pp * (Pp * F.V0ᴴ) = Pp * F.V0ᴴ := by rw [← Matrix.mul_assoc, hPp2]
      have h2 : Pm * (Pm * F.V0ᴴ) = Pm * F.V0ᴴ := by rw [← Matrix.mul_assoc, hPm2]
      have h3 : Pp * (Pm * F.V0ᴴ) = 0 := by rw [← Matrix.mul_assoc, hPpPm, Matrix.zero_mul]
      have h4 : Pm * (Pp * F.V0ᴴ) = 0 := by rw [← Matrix.mul_assoc, hPmPp, Matrix.zero_mul]
      rw [h1, h2, h3, h4]
      simp only [Matrix.mul_zero, smul_zero, add_zero, zero_add]
      have hP1 : F.V0 * (Pp * F.V0ᴴ) = ((1 / 2 : ℂ)) • (1 + F.V0 * G0 * F.V0ᴴ) := by
        simp only [Pp, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, ← Matrix.mul_assoc, F.hV0_r]; norm_num
      have hP2 : F.V0 * (Pm * F.V0ᴴ) = ((1 / 2 : ℂ)) • (1 - F.V0 * G0 * F.V0ᴴ) := by
        simp only [Pm, invSectorP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, ← Matrix.mul_assoc, F.hV0_r]; norm_num
      rw [hP1, hP2]
      have hnp : star (F.u0p 0) * F.u0p 0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      have hnm : star (F.u0m 0) * F.u0m 0 = ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        ← Matrix.mul_assoc F.V0 G0 F.V0ᴴ]
      push_cast at hnp hnm ⊢
      linear_combination ((1 / 2 : ℂ) * ((1 : CMatrix M M) i j + (F.V0 * G0 * F.V0ᴴ) i j)) * hnp +
        ((1 / 2 : ℂ) * ((1 : CMatrix M M) i j - (F.V0 * G0 * F.V0ᴴ) i j)) * hnm
    rw [hAdjEq] at hAdj00
    have hDiffNe : (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hAlpha) (by norm_num))
    have h1L : InStrictB2L H (1 : CMatrix M M) := ⟨fun _ => 1, 0, by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]⟩
    have hSub := inStrictB2L_add hAdj00
      (inStrictB2L_smul (-(((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)) h1L)
    have hSc := inStrictB2L_smul (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹ hSub
    have hClean : (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)⁻¹ •
        ((((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (1 : CMatrix M M) +
         (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) • (F.V0 * G0 * F.V0ᴴ) +
         (-(((‖F.u0p 0‖ ^ 2 + ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)) • (1 : CMatrix M M)) =
        F.V0 * G0 * F.V0ᴴ := by
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      set c := (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ)
      field_simp [hDiffNe]; ring
    rwa [hClean] at hSc
  -- Step 2: By Law 3 + `nonbipartite_shifted_diag_V0_false`, `F.V0 * G0 * F.V0ᴴ = ± G0`!
  have hV0_sym : F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0 := by
    rcases hV0G0_L with ⟨d1, γ1, hEq⟩
    by_cases hγ1 : γ1 = 0
    · exfalso
      rw [hγ1, zero_smul, add_zero] at hEq
      exact nonbipartite_shifted_diag_V0_false H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0
        hG0_herm hG0_sq hTrPp hTrPm g F hAlpha d1 hEq hRow01_L hRow11_L hSq00_L p0 p1 hpSum
        (fun k => let ⟨dr, cr, he⟩ := hPop k; ⟨fun i => (dr i : ℂ), (cr : ℂ), he⟩)
    · have hG1_sq : (Matrix.diagonal d1 + γ1 • H) * (Matrix.diagonal d1 + γ1 • H) = 1 := by
        rw [← hEq]
        calc (F.V0 * G0 * F.V0ᴴ) * (F.V0 * G0 * F.V0ᴴ)
            = F.V0 * G0 * (F.V0ᴴ * F.V0) * G0 * F.V0ᴴ := by simp only [Matrix.mul_assoc]
          _ = F.V0 * (G0 * G0) * F.V0ᴴ := by rw [F.hV0_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hG0_sq, Matrix.mul_one, F.hV0_r]
      rcases nonbipartite_comp_involution_unique_on_J H hDiag (fun _ => True)
          (fun i j _ _ => hConn i j) a b c trivial hab hbc hca d0 d1 γ0 γ1 hγ0 hγ1
          hG0_sq hG1_sq with ⟨hγEq, hdEq⟩ | ⟨hγEq, hdEq⟩
      · left; rw [hEq]; ext i j; by_cases h : i = j
        · subst h; simp [G0, hdEq i trivial, hDiag i]
        · simp [G0, h, hγEq]
      · right; rw [hEq]; ext i j; by_cases h : i = j
        · subst h; simp [G0, hdEq i trivial, hDiag i]
        · simp [G0, h, hγEq]
  -- Step 3: Law 4 gives `F.Wᴴ` commutes with `Pp` and `Pm`!
  obtain ⟨hWh_Pp, hWh_Pm⟩ := nonbipartite_comp_W_comm_from_mat H hDiag (fun _ => True)
    (fun i j _ _ => hConn i j) (fun _ _ _ => ⟨trivial, trivial⟩) a b c trivial hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq g F hAlpha hV0_sym hRow01_L hRow11_L
  -- Step 4: `g00 g01ᴴ ∈ Comm(G0) ∩ L_H = span{1, G0}` + `nonbipartite_shifted_no_scal_W` forces monomial `u0p, u0m`!
  obtain ⟨hNoScalP, hNoScalM⟩ := nonbipartite_shifted_no_scal_W H hH hDiag hConn a b hab d0 γ0 hγ0
    hG0_herm hG0_sq hTrPp hTrPm g hgl F hActIP hWh_Pp hWh_Pm p0 p1 hp0 hp1 hpSum hPop
  have hB01_eq : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
      (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 0
    rw [h00, h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    have hZ1 : Pp * (F.Wᴴ * (Pm * F.V0ᴴ)) = 0 := by
      calc Pp * (F.Wᴴ * (Pm * F.V0ᴴ)) = (Pp * F.Wᴴ) * (Pm * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (F.Wᴴ * Pp) * (Pm * F.V0ᴴ) := by rw [hWh_Pp]
        _ = F.Wᴴ * ((Pp * Pm) * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPpPm, Matrix.zero_mul, Matrix.mul_zero]
    have hZ2 : Pm * (F.Wᴴ * (Pp * F.V0ᴴ)) = 0 := by
      calc Pm * (F.Wᴴ * (Pp * F.V0ᴴ)) = (Pm * F.Wᴴ) * (Pp * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (F.Wᴴ * Pm) * (Pp * F.V0ᴴ) := by rw [hWh_Pm]
        _ = F.Wᴴ * ((Pm * Pp) * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPmPp, Matrix.zero_mul, Matrix.mul_zero]
    rw [hZ1, hZ2]
    simp only [Matrix.mul_zero, smul_zero, add_zero, zero_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hB01_comm : G0 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) = (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * G0 := by
    let Y := (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)
    have hConjComm : (F.V0ᴴ * G0 * F.V0) * Y = Y * (F.V0ᴴ * G0 * F.V0) := by
      have hG0_conj : F.V0ᴴ * G0 * F.V0 = G0 ∨ F.V0ᴴ * G0 * F.V0 = -G0 := by
        rcases hV0_sym with h | h
        · left; calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [h]
            _ = (F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
            _ = G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
        · right; calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (-(F.V0 * G0 * F.V0ᴴ)) * F.V0 := by rw [h, neg_neg]
            _ = -((F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            _ = -G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      have hGPp : G0 * Pp = Pp ∧ Pp * G0 = Pp := by
        rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero],
          by rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero]⟩
      have hGPm : G0 * Pm = -Pm ∧ Pm * G0 = -Pm := by
        rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub],
          by rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub]⟩
      have hGY : G0 * Y = Y * G0 := by
        dsimp [Y]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          ← Matrix.mul_assoc, hGPp.1, hGPm.1]
        simp only [Matrix.mul_assoc, hGPp.2, hGPm.2, Matrix.mul_neg, Matrix.neg_mul]
      rcases hG0_conj with h | h
      · rw [h]; exact hGY
      · rw [h, Matrix.neg_mul, Matrix.mul_neg, hGY]
    have hPush : gBlk g 0 0 * (gBlk g 0 1)ᴴ = F.V0 * Y * F.V0ᴴ := by
      rw [hB01_eq]; dsimp [Y]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hPush]
    calc G0 * (F.V0 * Y * F.V0ᴴ) = (F.V0 * F.V0ᴴ) * G0 * (F.V0 * Y * F.V0ᴴ) := by rw [F.hV0_r, Matrix.one_mul]
      _ = F.V0 * ((F.V0ᴴ * G0 * F.V0) * Y) * F.V0ᴴ := by simp only [Matrix.mul_assoc]
      _ = F.V0 * (Y * (F.V0ᴴ * G0 * F.V0)) * F.V0ᴴ := by rw [hConjComm]
      _ = (F.V0 * Y * F.V0ᴴ) * G0 * (F.V0 * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (F.V0 * Y * F.V0ᴴ) * G0 := by rw [F.hV0_r, Matrix.mul_one]
  obtain ⟨α, β, hSpan⟩ := nonbipartite_shifted_commutant_span H hConn d0 γ0 hγ0 _ hRow01_L hB01_comm
  -- Conjugate `hSpan` by `F.V0ᴴ`, yielding `(-u0p0 u0p1) Pp Wᴴ Pp + (-u0m0 u0m1) Pm Wᴴ Pm = α 1 ± β G0`!
  have hConjSpan : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
      (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) =
      (α • (1 : CMatrix M M) + β • (F.V0ᴴ * G0 * F.V0)) := by
    have h1 : F.V0ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * F.V0 =
        F.V0ᴴ * (α • (1 : CMatrix M M) + β • G0) * F.V0 := by rw [hSpan]
    rw [hB01_eq] at h1
    have hL : ∀ X : CMatrix M M, F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = X := fun X => by
      calc F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = (F.V0ᴴ * F.V0) * X * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h1
    rw [hL, hL, F.hV0_l] at h1
    exact h1
  have hG0_conj : F.V0ᴴ * G0 * F.V0 = G0 ∨ F.V0ᴴ * G0 * F.V0 = -G0 := by
    rcases hV0_sym with h | h
    · left; calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [h]
        _ = (F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
        _ = G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    · right; calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (-(F.V0 * G0 * F.V0ᴴ)) * F.V0 := by rw [h, neg_neg]
        _ = -((F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
  have hup_m : F.u0p 0 * F.u0p 1 = 0 := by
    by_contra hne
    have h1 : Pp * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pp =
        Pp * (α • (1 : CMatrix M M) + β • (F.V0ᴴ * G0 * F.V0)) * Pp := by rw [hConjSpan]
    have hLHS : Pp * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pp =
        (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        hPp2, hPpPm, Matrix.zero_mul, smul_zero, add_zero]
      simp only [Matrix.mul_assoc, hPp2]
    rw [hLHS] at h1
    have hGP : G0 * Pp = Pp := by rw [← hSubP, Matrix.sub_mul, hPp2, hPmPp, sub_zero]
    rcases hG0_conj with hc | hc <;> rw [hc] at h1
    · have hRHS : Pp * (α • 1 + β • G0) * Pp = (α + β) • Pp := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_assoc, hGP, hPp2, add_smul]
      rw [hRHS] at h1
      set z : ℂ := -(F.u0p 0 * F.u0p 1)
      have hz : z ≠ 0 := neg_ne_zero.mpr hne
      have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * (α + β)) • Pp := by
        have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • ((α + β) • Pp) := by rw [h1]
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
      have hScal : Pp * F.W * Pp = star (z⁻¹ * (α + β)) • Pp := by
        have h2 := congrArg Matrix.conjTranspose hScalH
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
      exact hNoScalP _ hScal
    · have hRHS : Pp * (α • 1 + β • -G0) * Pp = (α - β) • Pp := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, hGP, hPp2, smul_neg]
        rw [sub_smul]; abel
      rw [hRHS] at h1
      set z : ℂ := -(F.u0p 0 * F.u0p 1)
      have hz : z ≠ 0 := neg_ne_zero.mpr hne
      have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * (α - β)) • Pp := by
        have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • ((α - β) • Pp) := by rw [h1]
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
      have hScal : Pp * F.W * Pp = star (z⁻¹ * (α - β)) • Pp := by
        have h2 := congrArg Matrix.conjTranspose hScalH
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
      exact hNoScalP _ hScal
  have hum_m : F.u0m 0 * F.u0m 1 = 0 := by
    by_contra hne
    have h1 : Pm * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pm =
        Pm * (α • (1 : CMatrix M M) + β • (F.V0ᴴ * G0 * F.V0)) * Pm := by rw [hConjSpan]
    have hLHS : Pm * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pm =
        (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        hPm2, hPmPp, Matrix.zero_mul, smul_zero, zero_add]
      simp only [Matrix.mul_assoc, hPm2]
    rw [hLHS] at h1
    have hGM : G0 * Pm = -Pm := by rw [← hSubP, Matrix.sub_mul, hPpPm, hPm2, zero_sub]
    rcases hG0_conj with hc | hc <;> rw [hc] at h1
    · have hRHS : Pm * (α • 1 + β • G0) * Pm = (α - β) • Pm := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_assoc, hGM, Matrix.mul_neg, hPm2, smul_neg]
        rw [sub_smul]; abel
      rw [hRHS] at h1
      set z : ℂ := -(F.u0m 0 * F.u0m 1)
      have hz : z ≠ 0 := neg_ne_zero.mpr hne
      have hScalH : Pm * F.Wᴴ * Pm = (z⁻¹ * (α - β)) • Pm := by
        have h2 : z⁻¹ • (z • (Pm * F.Wᴴ * Pm)) = z⁻¹ • ((α - β) • Pm) := by rw [h1]
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
      have hScal : Pm * F.W * Pm = star (z⁻¹ * (α - β)) • Pm := by
        have h2 := congrArg Matrix.conjTranspose hScalH
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPm_h, Matrix.mul_assoc] using h2
      exact hNoScalM _ hScal
    · have hRHS : Pm * (α • 1 + β • -G0) * Pm = (α + β) • Pm := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, hGM, neg_neg, hPm2, add_smul]
      rw [hRHS] at h1
      set z : ℂ := -(F.u0m 0 * F.u0m 1)
      have hz : z ≠ 0 := neg_ne_zero.mpr hne
      have hScalH : Pm * F.Wᴴ * Pm = (z⁻¹ * (α + β)) • Pm := by
        have h2 : z⁻¹ • (z • (Pm * F.Wᴴ * Pm)) = z⁻¹ • ((α + β) • Pm) := by rw [h1]
        rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
      have hScal : Pm * F.W * Pm = star (z⁻¹ * (α + β)) • Pm := by
        have h2 := congrArg Matrix.conjTranspose hScalH
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPm_h, Matrix.mul_assoc] using h2
      exact hNoScalM _ hScal
  exact ⟨F, hV0_sym, hWh_Pp, hWh_Pm, hup_m, hum_m⟩

/-- **100% Literal-`ctx` Arbitrary-Mediator Diagonally Shifted Non-Bipartite Involution Master
PPT Closure (`ctx_nonbipartite_shifted_involution_literal_ppt`):**
Closes Codex `00:17Z` Process Review Finding 2 with **ZERO `hActA`/`hActB` wrappers**,
**ZERO `H^2 = 1` assumption**, and **ZERO `Fintype.card (Qubit × B) = 4` assumption**!
Directly covers Codex's `G0 = 2 u u^T + 2 v v^T - I` (`u = (1,1,1,1)/2, v = (1,2,3,-6)/√50`)
and EVERY connected non-bipartite shifted involution `G0 = diag(d0) + γ0 • H` on ANY finite
mediator `Qubit × B` with `Tr(Pp).re ≥ 2` and `Tr(Pm).re ≥ 2`! -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt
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
    (hPassPresA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g)
    (hPassPresB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → PreservesZOnA h)
    (hNoBetaA : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
    r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
  have hActA : ∀ g, localLiftA g ∈ ctx.G → ¬ PreservesZOnA g →
      ∃ F : ActiveSliceFormGen G0 g,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
    intro g hg hNotPres
    have hAct0 : ¬ IsPassiveColSlice g 0 := fun hPass => hNotPres (hPassPresA g hg hPass)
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
    obtain ⟨F, hV0_sym, _, _, hup_m, hum_m⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr hGram0 hGram1 hAdj00
      hAdj10.1 hAdj10.2 hSq00_L p0 p1 hp0 hp1 hpSum hPop hAct0 (hNoBetaA g hg)
    exact ⟨F, hNoBetaA g hg F, hV0_sym, hup_m, hum_m⟩
  have hActB : ∀ h, localLiftB h ∈ ctx.G → ¬ PreservesZOnA h →
      ∃ F : ActiveSliceFormGen G0 h,
        ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 ∧
        (F.V0 * G0 * F.V0ᴴ = G0 ∨ F.V0 * G0 * F.V0ᴴ = -G0) ∧
        F.u0p 0 * F.u0p 1 = 0 ∧ F.u0m 0 * F.u0m 1 = 0 := by
    intro h hh hNotPres
    have hAct0 : ¬ IsPassiveColSlice h 0 := fun hPass => hNotPres (hPassPresB h hh hPass)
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
    obtain ⟨F, hV0_sym, _, _, hup_m, hum_m⟩ := nonbipartite_shifted_alpha_monomial H hH hDiag hConn
      a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm h hhl hhr hGram0 hGram1 hAdj00
      hAdj10.1 hAdj10.2 hSq00_L (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1)) hq0 hq1 hqSum hPop
      hAct0 (hNoBetaB h hh)
    exact ⟨F, hNoBetaB h hh F, hV0_sym, hup_m, hum_m⟩
  exact ctx_nonbipartite_shifted_involution_ppt ctx H hDiag (fun _ => True)
    (fun i j _ _ => hConn i j) (fun _ _ _ => ⟨trivial, trivial⟩) a b c trivial hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
    word hMem ρM hρM hActA hActB

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie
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
    (hPassPresA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → PreservesZOnA g)
    (hPassPresB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → PreservesZOnA h)
    (hNoBetaA : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_literal_ppt ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hPassPresA hPassPresB hNoBetaA hNoBetaB

end ShiftedNonBipartiteLiteralClosure

/-!
## Section 3: Priority 2B — Two-Site `(β)` Elimination

Proves:
1. `localLiftA_conjTranspose` & `localLiftB_conjTranspose`
2. `activeSliceFormGen_beta_coords_ne_zero`: any active `(β)` qubit vectors (`‖u0p 0‖^2 = ‖u0m 0‖^2`,
   `‖vecIP u0p u0m‖ < 1`) have ALL FOUR entries nonzero (`u0p 0 * u0p 1 ≠ 0 ∧ u0m 0 * u0m 1 ≠ 0`).
3. `nonbipartite_shifted_beta_V0_sym_false`: on ANY connected non-bipartite shifted involution
   `G0 = diag(d0) + γ0 • H` (`Tr(Pp).re ≥ 2, Tr(Pm).re ≥ 2`), NO active `(β)` gate can satisfy
   `V0 G0 V0ᴴ = ±G0` with `W` commuting with `Pp, Pm` (contradicts `nonbipartite_shifted_no_scal_W`!).
4. `nonbipartite_shifted_twoSite_beta_V0_in_L`: from literal two-site `twoSite_phiB_extract` against
   ANY active site-`B` gate `h`, forces `InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ)` for EVERY `(β)` gate
   with `‖Fg.u0p 0‖^2 ≠ 1/2` OR `(x0 + x1 ≠ 0)`!
5. `weightedSignedC4_beta_V0_sym_false`: on `weightedSignedC4H cs sn` with `tiltedGt cs sn ct st`,
   NO active `(β)` gate can satisfy `V0 Gt V0ᴴ = ±Gt` with `W` commuting with `Pp_t, Pm_t`!
6. `weightedSignedC4_beta_twoSite_kill_gbeta`: 100% literal two-site kill of our exact `g_beta`
   single-site countermodel (`countermodel_beta_single_site_group_exists`) against ANY active
   site-`B` gate `h` for EVERY rank-2 Type-I `ω` (including `p0 = p1 = q0 = q1 = 1/2`!) via
   `twoSite_phiB_extract` + `det([[9,16],[16,9]]) = -175 ≠ 0`!
-/

section TwoSiteBetaElimination

/-- `(localLiftA g)ᴴ = localLiftA gᴴ`. -/
theorem localLiftA_conjTranspose {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftA g)ᴴ = localLiftA gᴴ := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  by_cases hb : b' = b <;>
    simp [localLiftA, agLayout, Matrix.conjTranspose_apply, hb, Ne.symm]

/-- `(localLiftB h)ᴴ = localLiftB hᴴ`. -/
theorem localLiftB_conjTranspose {M : Type*} [DecidableEq M]
    (h : CMatrix (Qubit × M) (Qubit × M)) :
    (localLiftB h)ᴴ = localLiftB hᴴ := by
  ext ⟨⟨a', b'⟩, m'⟩ ⟨⟨a, b⟩, m⟩
  by_cases ha : a' = a <;>
    simp [localLiftB, bgLayout, Matrix.conjTranspose_apply, ha, Ne.symm]

/-- `gBlk gᴴ r s = (gBlk g s r)ᴴ`. -/
theorem gBlk_conjTranspose {M : Type*} (g : CMatrix (Qubit × M) (Qubit × M)) (r s : Qubit) :
    gBlk gᴴ r s = (gBlk g s r)ᴴ := by
  ext i j; rfl

/-- Any active `(β)` pair of unit qubit vectors (`‖u0p 0‖^2 = ‖u0m 0‖^2`, `‖vecIP u0p u0m‖ < 1`)
has ALL FOUR coordinates nonzero! -/
theorem activeSliceFormGen_beta_coords_ne_zero
    (u0p u0m : Qubit → ℂ)
    (hu0p : vecIP u0p u0p = 1) (hu0m : vecIP u0m u0m = 1)
    (hAct : ‖vecIP u0p u0m‖ < 1)
    (hBeta : ‖u0p 0‖ ^ 2 = ‖u0m 0‖ ^ 2) :
    u0p 0 ≠ 0 ∧ u0p 1 ≠ 0 ∧ u0m 0 ≠ 0 ∧ u0m 1 ≠ 0 := by
  have hUp : ‖u0p 0‖ ^ 2 + ‖u0p 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hu0p
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have hUm : ‖u0m 0‖ ^ 2 + ‖u0m 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hu0m
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have h0 : u0p 0 ≠ 0 := by
    intro hz
    have hm0 : u0m 0 = 0 := by
      have : ‖u0m 0‖ ^ 2 = 0 := by rw [← hBeta, hz, norm_zero, zero_pow (by norm_num)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hp1 : ‖u0p 1‖ = 1 := by
      have : ‖u0p 1‖ ^ 2 = 1 := by rw [hz, norm_zero, zero_pow (by norm_num), zero_add] at hUp; exact hUp
      nlinarith [norm_nonneg (u0p 1)]
    have hm1 : ‖u0m 1‖ = 1 := by
      have : ‖u0m 1‖ ^ 2 = 1 := by rw [hm0, norm_zero, zero_pow (by norm_num), zero_add] at hUm; exact hUm
      nlinarith [norm_nonneg (u0m 1)]
    have hip : ‖vecIP u0p u0m‖ = 1 := by
      simp [vecIP, Fin.sum_univ_two, hz, hm0, hp1, hm1]
    linarith
  have h1 : u0p 1 ≠ 0 := by
    intro hz
    have hp0 : ‖u0p 0‖ = 1 := by
      have : ‖u0p 0‖ ^ 2 = 1 := by rw [hz, norm_zero, zero_pow (by norm_num), add_zero] at hUp; exact hUp
      nlinarith [norm_nonneg (u0p 0)]
    have hm0 : ‖u0m 0‖ = 1 := by
      have : ‖u0m 0‖ ^ 2 = 1 := by rw [← hBeta, hp0, one_pow]
      nlinarith [norm_nonneg (u0m 0)]
    have hm1 : u0m 1 = 0 := by
      have : ‖u0m 1‖ ^ 2 = 0 := by rw [hm0, one_pow] at hUm; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hip : ‖vecIP u0p u0m‖ = 1 := by
      simp [vecIP, Fin.sum_univ_two, hz, hm1, hp0, hm0]
    linarith
  have hm0 : u0m 0 ≠ 0 := fun hz => h0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [hBeta, hz, norm_zero, zero_pow (by norm_num)])))
  have hm1 : u0m 1 ≠ 0 := fun hz => h1 (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    have : ‖u0m 0‖ ^ 2 = 1 := by rw [hz, norm_zero, zero_pow (by norm_num), add_zero] at hUm; exact hUm
    linarith)))
  exact ⟨h0, h1, hm0, hm1⟩

/-- **Shifted Non-Bipartite `(β)` Symmetry Obstruction (`nonbipartite_shifted_beta_V0_sym_false`):**
On ANY connected non-bipartite shifted involution `G0 = diag(d0) + γ0 • H` (`Tr(Pp).re ≥ 2, Tr(Pm).re ≥ 2`),
NO active `(β)` gate (`‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`, `‖vecIP F.u0p F.u0m‖ < 1`) can satisfy
`F.V0 * G0 * F.V0ᴴ = ±G0` with `F.Wᴴ` commuting with `Pp, Pm`! -/
theorem nonbipartite_shifted_beta_V0_sym_false
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b : M) (hab : H a b ≠ 0)
    (d0 : M → ℂ) (γ0 : ℂ) (hγ0 : γ0 ≠ 0)
    (hG0_herm : (Matrix.diagonal d0 + γ0 • H).IsHermitian)
    (hG0_sq : (Matrix.diagonal d0 + γ0 • H) * (Matrix.diagonal d0 + γ0 • H) = 1)
    (hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 0)).re)
    (hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal d0 + γ0 • H) 1)).re)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hgl : gᴴ * g = 1)
    (F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hV0_sym : F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = Matrix.diagonal d0 + γ0 • H ∨
               F.V0 * (Matrix.diagonal d0 + γ0 • H) * F.V0ᴴ = -(Matrix.diagonal d0 + γ0 • H))
    (hWh_Pp : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 0 =
              invSectorP (Matrix.diagonal d0 + γ0 • H) 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * invSectorP (Matrix.diagonal d0 + γ0 • H) 1 =
              invSectorP (Matrix.diagonal d0 + γ0 • H) 1 * F.Wᴴ)
    (hRow01_L : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : M,
      InStrictB2LReal H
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
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  obtain ⟨hup0, hup1, _, _⟩ := activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m hAct hBeta
  have hNoScalP := (nonbipartite_shifted_no_scal_W H hH hDiag hConn a b hab d0 γ0 hγ0 hG0_herm hG0_sq
    hTrPp hTrPm g hgl F hAct hWh_Pp hWh_Pm p0 p1 hp0 hp1 hpSum hPop).1
  have hB01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
      (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := F.hBlk0 0
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa [orthQubitVec] using F.hBlk1 0
    rw [h00, h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    have hT : ∀ P1 P2 : CMatrix M M,
        (F.V0 * P1) * (F.Wᴴ * (P2 * F.V0ᴴ)) = F.V0 * (P1 * F.Wᴴ * P2) * F.V0ᴴ := fun P1 P2 => by
      simp only [Matrix.mul_assoc]
    have hZ : ∀ P1 P2 : CMatrix M M, P1 * P2 = 0 → F.Wᴴ * P2 = P2 * F.Wᴴ →
        P1 * F.Wᴴ * P2 = 0 := fun P1 P2 h0 hc => by
      rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
    rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp,
      hZ Pp Pm hPpPm hWh_Pm, hZ Pm Pp hPmPp hWh_Pp]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hComm : G0 * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) = (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * G0 := by
    have hGP : G0 * Pp = Pp ∧ Pp * G0 = Pp := by
      rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero],
        by rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero]⟩
    have hGM : G0 * Pm = -Pm ∧ Pm * G0 = -Pm := by
      rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub],
        by rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub]⟩
    have hVG : ∀ X : CMatrix M M, G0 * X = X * G0 →
        G0 * (F.V0 * X * F.V0ᴴ) = (F.V0 * X * F.V0ᴴ) * G0 := by
      intro X hX
      rcases hV0_sym with hs | hs
      · have hs' : F.V0 * G0 * F.V0ᴴ = G0 := hs
        have hGV : G0 * F.V0 = F.V0 * G0 := by
          calc G0 * F.V0 = (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [hs']
            _ = F.V0 * G0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        have hVhG : F.V0ᴴ * G0 = G0 * F.V0ᴴ := by
          calc F.V0ᴴ * G0 = F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) := by rw [hs']
            _ = (F.V0ᴴ * F.V0) * (G0 * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
            _ = G0 * F.V0ᴴ := by rw [F.hV0_l, Matrix.one_mul]
        calc G0 * (F.V0 * X * F.V0ᴴ) = (G0 * F.V0) * X * F.V0ᴴ := by simp only [Matrix.mul_assoc]
          _ = F.V0 * (G0 * X) * F.V0ᴴ := by rw [hGV]; simp only [Matrix.mul_assoc]
          _ = F.V0 * X * (G0 * F.V0ᴴ) := by rw [hX]; simp only [Matrix.mul_assoc]
          _ = (F.V0 * X * F.V0ᴴ) * G0 := by rw [← hVhG]; simp only [Matrix.mul_assoc]
      · have hns : -(F.V0 * G0 * F.V0ᴴ) = G0 := by rw [show F.V0 * G0 * F.V0ᴴ = -G0 from hs, neg_neg]
        have hGV : G0 * F.V0 = -(F.V0 * G0) := by
          calc G0 * F.V0 = (-(F.V0 * G0 * F.V0ᴴ)) * F.V0 := by rw [hns]
            _ = -(F.V0 * G0) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        have hVhG : F.V0ᴴ * G0 = -(G0 * F.V0ᴴ) := by
          calc F.V0ᴴ * G0 = F.V0ᴴ * (-(F.V0 * G0 * F.V0ᴴ)) := by rw [hns]
            _ = -((F.V0ᴴ * F.V0) * (G0 * F.V0ᴴ)) := by rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
            _ = -(G0 * F.V0ᴴ) := by rw [F.hV0_l, Matrix.one_mul]
        calc G0 * (F.V0 * X * F.V0ᴴ) = (G0 * F.V0) * X * F.V0ᴴ := by simp only [Matrix.mul_assoc]
          _ = -(F.V0 * (G0 * X) * F.V0ᴴ) := by rw [hGV]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = F.V0 * X * (-(G0 * F.V0ᴴ)) := by rw [hX]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = (F.V0 * X * F.V0ᴴ) * G0 := by rw [← hVhG]; simp only [Matrix.mul_assoc]
    have hCPp : G0 * (Pp * F.Wᴴ * Pp) = (Pp * F.Wᴴ * Pp) * G0 := by
      simp only [← Matrix.mul_assoc, hGP.1]; simp only [Matrix.mul_assoc, hGP.2]
    have hCPm : G0 * (Pm * F.Wᴴ * Pm) = (Pm * F.Wᴴ * Pm) * G0 := by
      simp only [← Matrix.mul_assoc, hGM.1, Matrix.neg_mul]; simp only [Matrix.mul_assoc, hGM.2, Matrix.mul_neg]
    rw [hB01]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hVG _ hCPp, hVG _ hCPm]
  obtain ⟨α, β, hSpan⟩ := nonbipartite_shifted_commutant_span H hConn d0 γ0 hγ0 _ hRow01_L hComm
  have hConj : F.V0ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * F.V0 =
      (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) := by
    rw [hB01]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hC : ∀ X : CMatrix M M, F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = X := fun X => by
      calc F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = (F.V0ᴴ * F.V0) * X * (F.V0ᴴ * F.V0) := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    rw [hC, hC]
  have hConjR : F.V0ᴴ * (α • 1 + β • G0) * F.V0 = α • 1 + β • (F.V0ᴴ * G0 * F.V0) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, F.hV0_l]
  have hVhGV : F.V0ᴴ * G0 * F.V0 = G0 ∨ F.V0ᴴ * G0 * F.V0 = -G0 := by
    rcases hV0_sym with hs | hs
    · left
      calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (F.V0 * G0 * F.V0ᴴ) * F.V0 := by rw [show F.V0 * G0 * F.V0ᴴ = G0 from hs]
        _ = (F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
        _ = G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    · right
      have hns : -(F.V0 * G0 * F.V0ᴴ) = G0 := by rw [show F.V0 * G0 * F.V0ᴴ = -G0 from hs, neg_neg]
      calc F.V0ᴴ * G0 * F.V0 = F.V0ᴴ * (-(F.V0 * G0 * F.V0ᴴ)) * F.V0 := by rw [hns]
        _ = -((F.V0ᴴ * F.V0) * G0 * (F.V0ᴴ * F.V0)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -G0 := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
  have hEq0 : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) =
      α • 1 + β • (F.V0ᴴ * G0 * F.V0) := by
    rw [← hConj, hSpan, hConjR]
  have h1 := congrArg (fun X => Pp * X * Pp) hEq0
  dsimp only at h1
  have hLHS : Pp * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
      (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pp =
      (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hA : Pp * (Pp * F.Wᴴ * Pp) * Pp = Pp * F.Wᴴ * Pp := by
      calc Pp * (Pp * F.Wᴴ * Pp) * Pp = (Pp * Pp) * F.Wᴴ * (Pp * Pp) := by simp only [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pp := by rw [hPp2]
    have hB : Pp * (Pm * F.Wᴴ * Pm) * Pp = 0 := by
      calc Pp * (Pm * F.Wᴴ * Pm) * Pp = (Pp * Pm) * F.Wᴴ * (Pm * Pp) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPpPm, Matrix.zero_mul, Matrix.zero_mul]
    rw [hA, hB, smul_zero, add_zero]
  rw [hLHS] at h1
  have hGP : G0 * Pp = Pp := by rw [← hSubP, Matrix.sub_mul, hPp2, hPmPp, sub_zero]
  set z : ℂ := -(F.u0p 0 * F.u0p 1)
  have hz : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hup0 hup1)
  rcases hVhGV with hs | hs <;> rw [hs] at h1
  · have hRHS : Pp * (α • 1 + β • G0) * Pp = (α + β) • Pp := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, hGP, hPp2, add_smul]
    rw [hRHS] at h1
    have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * (α + β)) • Pp := by
      have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • ((α + β) • Pp) := by rw [h1]
      rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
    have hScal : Pp * F.W * Pp = star (z⁻¹ * (α + β)) • Pp := by
      have h2 := congrArg Matrix.conjTranspose hScalH
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
    exact hNoScalP _ hScal
  · have hRHS : Pp * (α • 1 + β • -G0) * Pp = (α - β) • Pp := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, hGP, hPp2, smul_neg, sub_smul]
      abel
    rw [hRHS] at h1
    have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * (α - β)) • Pp := by
      have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • ((α - β) • Pp) := by rw [h1]
      rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
    have hScal : Pp * F.W * Pp = star (z⁻¹ * (α - β)) • Pp := by
      have h2 := congrArg Matrix.conjTranspose hScalH
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
    exact hNoScalP _ hScal

/-- **Two-Site Shifted Non-Bipartite `(β)` Projection into `L_H` (`nonbipartite_shifted_twoSite_beta_V0_in_L`):**
Directly from literal two-site `ctx.hAnn (localLiftB h * localLiftA gᴴ)` via `twoSite_phiB_extract`,
for ANY shifted non-bipartite involution `G0 = diag(d0) + γ0 • H`, ANY active `(β)` site-`A` gate `g`
with `Fg.W * G0 * Fg.Wᴴ = sW • G0` (`sW ∈ {1, -1}`), and ANY active site-`B` gate `h` with
`Fh.Wᴴ * G0 * Fh.W = σ • G0` (`σ ∈ {1, -1}`), proves `InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ)` whenever
`‖Fg.u0p 0‖^2 ≠ 1/2` OR `(w(0,0) - σ w(0,1)) + (w(1,0) - σ w(1,1)) ≠ 0`! -/
theorem nonbipartite_shifted_twoSite_beta_V0_in_L
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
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
    (G0 : CMatrix (Qubit × B) (Qubit × B)) (hG0_herm : G0.IsHermitian) (hG0_sq : G0 * G0 = 1)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (Fg : ActiveSliceFormGen G0 g) (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (sW : ℝ) (hsW : sW = 1 ∨ sW = -1) (hFgW : Fg.W * G0 * Fg.Wᴴ = (sW : ℂ) • G0)
    (Fh : ActiveSliceFormGen G0 h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hFhW : Fh.Wᴴ * G0 * Fh.W = (σ : ℂ) • G0)
    (hNonDeg : ‖Fg.u0p 0‖ ^ 2 ≠ 1 / 2 ∨ (w (0, 0) - σ * w (0, 1)) + (w (1, 0) - σ * w (1, 1)) ≠ 0) :
    InStrictB2L H (Fg.V0 * G0 * Fg.V0ᴴ) := by
  let Pp := invSectorP G0 0; let Pm := invSectorP G0 1
  have hPp_h : Ppᴴ = Pp := (invSectorP_herm G0 hG0_herm 0).eq
  have hPm_h : Pmᴴ = Pm := (invSectorP_herm G0 hG0_herm 1).eq
  have hPp2 : Pp * Pp = Pp := invSectorP_idem G0 hG0_sq 0
  have hPm2 : Pm * Pm = Pm := invSectorP_idem G0 hG0_sq 1
  have hPpPm : Pp * Pm = 0 := invSectorP_orth G0 hG0_sq 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := invSectorP_orth G0 hG0_sq 1 0 (by decide)
  have hSubP : Pp - Pm = G0 := invSectorP_sub_eq G0
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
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
        have := (hIndep 1 0 (by rw [hB0z, smul_zero, zero_smul, add_zero])).1
        exact one_ne_zero this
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
  have hX0 : (w (0, 0) : ℂ) • G0 - (w (0, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x0 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • G0 - (w (1, 1) : ℂ) • (Fh.Wᴴ * G0 * Fh.W) = (x1 : ℂ) • G0 := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hL0 := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 0 0
  have hL1 := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hgH hh G0 hG0_herm hG0_sq Fh hipB 1 1
  dsimp only at hL0 hL1
  rw [hX0, hX1] at hL0 hL1
  have hUp1 : ‖Fg.u0p 0‖ ^ 2 + ‖Fg.u0p 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re Fg.hu0p
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have hUm1 : ‖Fg.u0m 0‖ ^ 2 + ‖Fg.u0m 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re Fg.hu0m
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  let c : ℝ := ‖Fg.u0p 0‖ ^ 2
  have hc1 : ‖Fg.u0p 1‖ ^ 2 = 1 - c := by dsimp [c]; linarith
  have hcm0 : ‖Fg.u0m 0‖ ^ 2 = c := hBeta.symm
  have hcm1 : ‖Fg.u0m 1‖ ^ 2 = 1 - c := by linarith
  have hP0G : Pp * G0 * Pp = Pp := by
    rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPp2, hPp2, hPpPm, Matrix.zero_mul, sub_zero]
  have hP1G : Pm * G0 * Pm = -Pm := by
    rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPmPp, Matrix.zero_mul, zero_sub, hPm2, hPm2]
  have hP01G : Pp * G0 * Pm = 0 := by
    rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPp2, hPpPm, Matrix.zero_mul, sub_self]
  have hP10G : Pm * G0 * Pp = 0 := by
    rw [← hSubP, Matrix.mul_sub, Matrix.sub_mul, hPmPp, Matrix.zero_mul, zero_sub, hPm2, hPmPp, neg_zero]
  have hConj0 : ∀ a : Qubit, gBlk g a 0 * G0 * (gBlk g a 0)ᴴ =
      ((‖Fg.u0p a‖ ^ 2 : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    intro a
    have hEqN : ‖Fg.u0p a‖ ^ 2 = ‖Fg.u0m a‖ ^ 2 := by
      have ha01 : a = 0 ∨ a = 1 := match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases ha01 with rfl | rfl
      · exact hBeta
      · linarith [hUp1, hUm1, hBeta]
    have ha0 : gBlk g a 0 = Fg.u0p a • (Fg.V0 * Pp) + Fg.u0m a • (Fg.V0 * Pm) := Fg.hBlk0 a
    rw [ha0]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have hT : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
        Fg.V0 * P1 * G0 * (P2 * Fg.V0ᴴ) = Fg.V0 * (P1 * G0 * P2) * Fg.V0ᴴ := fun P1 P2 => by
      simp only [Matrix.mul_assoc]
    rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hP0G, hP1G, hP01G, hP10G]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul]
    have hnp : Fg.u0p a * star (Fg.u0p a) = ((‖Fg.u0p a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnm : Fg.u0m a * star (Fg.u0m a) = ((‖Fg.u0p a‖ ^ 2 : ℝ) : ℂ) := by
      rw [hEqN, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hSubV : Fg.V0 * Pp * Fg.V0ᴴ - Fg.V0 * Pm * Fg.V0ᴴ = Fg.V0 * G0 * Fg.V0ᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
    rw [← hSubV]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (Fg.V0 * Pp * Fg.V0ᴴ) i j * hnp - (Fg.V0 * Pm * Fg.V0ᴴ) i j * hnm
  have hConj1 : ∀ a : Qubit, gBlk g a 1 * G0 * (gBlk g a 1)ᴴ =
      ((sW * ‖orthQubitVec Fg.u0p a‖ ^ 2 : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
    intro a
    have hEqN : ‖orthQubitVec Fg.u0p a‖ ^ 2 = ‖orthQubitVec Fg.u0m a‖ ^ 2 := by
      have ha01 : a = 0 ∨ a = 1 := match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases ha01 with rfl | rfl
      · simp only [orthQubitVec, Matrix.cons_val_zero, norm_neg, norm_star]; linarith [hUp1, hUm1, hBeta]
      · simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, norm_star]; exact hBeta
    have ha1 : gBlk g a 1 = orthQubitVec Fg.u0p a • (Fg.V0 * Pp * Fg.W) +
        orthQubitVec Fg.u0m a • (Fg.V0 * Pm * Fg.W) := Fg.hBlk1 a
    rw [ha1]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have hT : ∀ P1 P2 : CMatrix (Qubit × B) (Qubit × B),
        Fg.V0 * P1 * Fg.W * G0 * (Fg.Wᴴ * (P2 * Fg.V0ᴴ)) =
          (sW : ℂ) • (Fg.V0 * (P1 * G0 * P2) * Fg.V0ᴴ) := fun P1 P2 => by
      calc Fg.V0 * P1 * Fg.W * G0 * (Fg.Wᴴ * (P2 * Fg.V0ᴴ))
          = Fg.V0 * P1 * (Fg.W * G0 * Fg.Wᴴ) * P2 * Fg.V0ᴴ := by simp only [Matrix.mul_assoc]
        _ = (sW : ℂ) • (Fg.V0 * (P1 * G0 * P2) * Fg.V0ᴴ) := by
            rw [hFgW]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp, hP0G, hP1G, hP01G, hP10G]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul]
    have hnp : orthQubitVec Fg.u0p a * star (orthQubitVec Fg.u0p a) =
        ((‖orthQubitVec Fg.u0p a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnm : orthQubitVec Fg.u0m a * star (orthQubitVec Fg.u0m a) =
        ((‖orthQubitVec Fg.u0p a‖ ^ 2 : ℝ) : ℂ) := by
      rw [hEqN, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hSubV : Fg.V0 * Pp * Fg.V0ᴴ - Fg.V0 * Pm * Fg.V0ᴴ = Fg.V0 * G0 * Fg.V0ᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSubP]
    rw [← hSubV]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast at hnp hnm ⊢
    linear_combination ((sW : ℂ) * (Fg.V0 * Pp * Fg.V0ᴴ) i j) * hnp -
      ((sW : ℂ) * (Fg.V0 * Pm * Fg.V0ᴴ) i j) * hnm
  have hL0_s : InStrictB2L H (((c * x0 + (1 - c) * x1 : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ)) := by
    have hEq : (gBlk gᴴ 0 0)ᴴ * ((x0 : ℂ) • G0) * gBlk gᴴ 0 0 +
        (gBlk gᴴ 0 1)ᴴ * ((x1 : ℂ) • G0) * gBlk gᴴ 0 1 =
        (((c * x0 + (1 - c) * x1 : ℝ) : ℂ)) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
      simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, hConj0 0, hConj0 1, smul_smul, ← add_smul]
      congr 1; rw [hc1]; dsimp only [c]; push_cast; ring
    rwa [hEq] at hL0
  have hL1_s : InStrictB2L H (((sW * ((1 - c) * x0 + c * x1) : ℝ) : ℂ) • (Fg.V0 * G0 * Fg.V0ᴴ)) := by
    have hEq : (gBlk gᴴ 1 0)ᴴ * ((x0 : ℂ) • G0) * gBlk gᴴ 1 0 +
        (gBlk gᴴ 1 1)ᴴ * ((x1 : ℂ) • G0) * gBlk gᴴ 1 1 =
        (((sW * ((1 - c) * x0 + c * x1) : ℝ) : ℂ)) • (Fg.V0 * G0 * Fg.V0ᴴ) := by
      simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, hConj1 0, hConj1 1, smul_smul, ← add_smul]
      congr 1
      have ho0 : ‖orthQubitVec Fg.u0p 0‖ ^ 2 = 1 - c := by
        simp only [orthQubitVec, Matrix.cons_val_zero, norm_neg, norm_star]; exact hc1
      have ho1 : ‖orthQubitVec Fg.u0p 1‖ ^ 2 = c := by
        simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero, norm_star]; rfl
      rw [ho0, ho1]; push_cast; ring
    rwa [hEq] at hL1
  have hOneNe : (c * x0 + (1 - c) * x1 ≠ 0) ∨ (sW * ((1 - c) * x0 + c * x1) ≠ 0) := by
    by_contra hBoth; push_neg at hBoth
    rcases hBoth with ⟨hA, hB⟩
    have hB' : (1 - c) * x0 + c * x1 = 0 := by
      rcases hsW with rfl | rfl <;> linarith
    have hSum0 : x0 + x1 = 0 := by linarith
    rcases hNonDeg with hc_ne | hSum_ne
    · have hDet : (2 * c - 1) * x0 = 0 := by nlinarith [hA, hB', hSum0]
      have hx0 : x0 = 0 := (mul_eq_zero.mp hDet).resolve_left (by dsimp [c]; intro h0; apply hc_ne; linarith)
      have hx1 : x1 = 0 := by linarith
      rcases hx_ne with h | h <;> exact h (by assumption)
    · exact hSum_ne hSum0
  rcases hOneNe with hA | hB
  · have hC : (((c * x0 + (1 - c) * x1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
    have := inStrictB2L_smul (((c * x0 + (1 - c) * x1 : ℝ) : ℂ))⁻¹ hL0_s
    rwa [smul_smul, inv_mul_cancel₀ hC, one_smul] at this
  · have hC : (((sW * ((1 - c) * x0 + c * x1) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
    have := inStrictB2L_smul (((sW * ((1 - c) * x0 + c * x1) : ℝ) : ℂ))⁻¹ hL1_s
    rwa [smul_smul, inv_mul_cancel₀ hC, one_smul] at this

/-- **Weighted Signed-`C_4` `(β)` Symmetry Obstruction (`weightedSignedC4_beta_V0_sym_false`):**
On `Hc = weightedSignedC4H cs sn` with `Gt = tiltedGt cs sn ct st` (`cs ≠ 0, sn ≠ 0, st ≠ 0`),
NO active `(β)` gate (`‖F.u0p 0‖^2 = ‖F.u0m 0‖^2`) can satisfy `F.V0 * Gt * F.V0ᴴ = ±Gt` with
`F.Wᴴ` commuting with `Pp_t, Pm_t` (contradicts `weightedSignedC4_alpha_tilted_no_scal_W`!). -/
theorem weightedSignedC4_beta_V0_sym_false
    (cs sn ct st : ℝ)
    (hcs : cs ^ 2 + sn ^ 2 = 1) (hcs_ne : cs ≠ 0) (hsn_ne : sn ≠ 0)
    (hct : ct ^ 2 + st ^ 2 = 1) (hst_ne : st ≠ 0)
    (g : CMatrix (Qubit × Fin 4) (Qubit × Fin 4)) (hUnit_r : g * gᴴ = 1)
    (F : ActiveSliceForm (weightedSignedC4H cs sn) g)
    (hGt : F.Gtilde = tiltedGt cs sn ct st)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hV0_sym : F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = tiltedGt cs sn ct st ∨
               F.V0 * tiltedGt cs sn ct st * F.V0ᴴ = -(tiltedGt cs sn ct st))
    (hWh_Pp : F.Wᴴ * tiltedP cs sn ct st 0 = tiltedP cs sn ct st 0 * F.Wᴴ)
    (hWh_Pm : F.Wᴴ * tiltedP cs sn ct st 1 = tiltedP cs sn ct st 1 * F.Wᴴ)
    (hRow01_L : InStrictB2L (weightedSignedC4H cs sn) (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hPop : ∀ k : Fin 4,
      InStrictB2L (weightedSignedC4H cs sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk g 0 0 k m)) (fun m => star (gBlk g 0 0 k m)) +
                     ketBra (fun m => star (gBlk g 1 0 k m)) (fun m => star (gBlk g 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk g 0 1 k m)) (fun m => star (gBlk g 0 1 k m)) +
                     ketBra (fun m => star (gBlk g 1 1 k m)) (fun m => star (gBlk g 1 1 k m))))) :
    False := by
  let H := weightedSignedC4H cs sn
  let Gt := tiltedGt cs sn ct st
  let Pp := tiltedP cs sn ct st 0; let Pm := tiltedP cs sn ct st 1
  have hPp_h : Ppᴴ = Pp := (tiltedP_herm cs sn ct st 0).eq
  have hPm_h : Pmᴴ = Pm := (tiltedP_herm cs sn ct st 1).eq
  have hPp2 : Pp * Pp = Pp := tiltedP_idem cs sn ct st hcs hct 0
  have hPm2 : Pm * Pm = Pm := tiltedP_idem cs sn ct st hcs hct 1
  have hPpPm : Pp * Pm = 0 := tiltedP_orth cs sn ct st hcs hct 0 1 (by decide)
  have hPmPp : Pm * Pp = 0 := tiltedP_orth cs sn ct st hcs hct 1 0 (by decide)
  have hSubP : Pp - Pm = Gt := by
    ext i j; simp only [Pp, Pm, tiltedP_zero, tiltedP_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]; push_cast; ring
  obtain ⟨hup0, hup1, _, _⟩ := activeSliceFormGen_beta_coords_ne_zero F.u0p F.u0m F.hu0p F.hu0m F.hip_lt hBeta
  have hNoScalP := (weightedSignedC4_alpha_tilted_no_scal_W cs sn ct st hcs hcs_ne hsn_ne hct hst_ne
    g hUnit_r F hGt hWh_Pp hWh_Pm p0 p1 hp0 hp1 hpSum hPop).1
  have hB01 : gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      (-(F.u0p 0 * F.u0p 1)) • (F.V0 * (Pp * F.Wᴴ * Pp) * F.V0ᴴ) +
      (-(F.u0m 0 * F.u0m 1)) • (F.V0 * (Pm * F.Wᴴ * Pm) * F.V0ᴴ) := by
    have h00 : gBlk g 0 0 = F.u0p 0 • (F.V0 * Pp) + F.u0m 0 • (F.V0 * Pm) := by
      simpa only [hGt, Pp, Pm, tiltedP_zero, tiltedP_one] using F.hBlk0 0
    have h01 : gBlk g 0 1 = (-star (F.u0p 1)) • (F.V0 * Pp * F.W) + (-star (F.u0m 1)) • (F.V0 * Pm * F.W) := by
      simpa only [orthQubitVec, Matrix.cons_val_zero, hGt, Pp, Pm, tiltedP_zero, tiltedP_one] using F.hBlk1 0
    rw [h00, h01]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      hPp_h, hPm_h, star_neg, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    have hT : ∀ P1 P2 : CMatrix (Fin 4) (Fin 4),
        (F.V0 * P1) * (F.Wᴴ * (P2 * F.V0ᴴ)) = F.V0 * (P1 * F.Wᴴ * P2) * F.V0ᴴ := fun P1 P2 => by
      simp only [Matrix.mul_assoc]
    have hZ : ∀ P1 P2 : CMatrix (Fin 4) (Fin 4), P1 * P2 = 0 → F.Wᴴ * P2 = P2 * F.Wᴴ →
        P1 * F.Wᴴ * P2 = 0 := fun P1 P2 h0 hc => by
      rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
    rw [hT Pp Pp, hT Pm Pm, hT Pp Pm, hT Pm Pp,
      hZ Pp Pm hPpPm hWh_Pm, hZ Pm Pp hPmPp hWh_Pp]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hComm : (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * Gt = Gt * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
    have hGP : Gt * Pp = Pp ∧ Pp * Gt = Pp := by
      rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPp2, hPmPp, sub_zero],
        by rw [Matrix.mul_sub, hPp2, hPpPm, sub_zero]⟩
    have hGM : Gt * Pm = -Pm ∧ Pm * Gt = -Pm := by
      rw [← hSubP]; exact ⟨by rw [Matrix.sub_mul, hPpPm, hPm2, zero_sub],
        by rw [Matrix.mul_sub, hPmPp, hPm2, zero_sub]⟩
    have hVG : ∀ X : CMatrix (Fin 4) (Fin 4), X * Gt = Gt * X →
        (F.V0 * X * F.V0ᴴ) * Gt = Gt * (F.V0 * X * F.V0ᴴ) := by
      intro X hX
      rcases hV0_sym with hs | hs
      · have hGV : Gt * F.V0 = F.V0 * Gt := by
          calc Gt * F.V0 = (F.V0 * Gt * F.V0ᴴ) * F.V0 := by rw [hs]
            _ = F.V0 * Gt := by rw [Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        have hVhG : F.V0ᴴ * Gt = Gt * F.V0ᴴ := by
          calc F.V0ᴴ * Gt = F.V0ᴴ * (F.V0 * Gt * F.V0ᴴ) := by rw [hs]
            _ = (F.V0ᴴ * F.V0) * (Gt * F.V0ᴴ) := by simp only [Matrix.mul_assoc]
            _ = Gt * F.V0ᴴ := by rw [F.hV0_l, Matrix.one_mul]
        calc (F.V0 * X * F.V0ᴴ) * Gt = F.V0 * X * (F.V0ᴴ * Gt) := by simp only [Matrix.mul_assoc]
          _ = F.V0 * (X * Gt) * F.V0ᴴ := by rw [hVhG]; simp only [Matrix.mul_assoc]
          _ = (F.V0 * Gt) * X * F.V0ᴴ := by rw [hX]; simp only [Matrix.mul_assoc]
          _ = Gt * (F.V0 * X * F.V0ᴴ) := by rw [← hGV]; simp only [Matrix.mul_assoc]
      · have hns : -(F.V0 * Gt * F.V0ᴴ) = Gt := by rw [show F.V0 * Gt * F.V0ᴴ = -Gt from hs, neg_neg]
        have hGV : Gt * F.V0 = -(F.V0 * Gt) := by
          calc Gt * F.V0 = (-(F.V0 * Gt * F.V0ᴴ)) * F.V0 := by rw [hns]
            _ = -(F.V0 * Gt) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, F.hV0_l, Matrix.mul_one]
        have hVhG : F.V0ᴴ * Gt = -(Gt * F.V0ᴴ) := by
          calc F.V0ᴴ * Gt = F.V0ᴴ * (-(F.V0 * Gt * F.V0ᴴ)) := by rw [hns]
            _ = -((F.V0ᴴ * F.V0) * (Gt * F.V0ᴴ)) := by rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
            _ = -(Gt * F.V0ᴴ) := by rw [F.hV0_l, Matrix.one_mul]
        calc (F.V0 * X * F.V0ᴴ) * Gt = F.V0 * X * (F.V0ᴴ * Gt) := by simp only [Matrix.mul_assoc]
          _ = -(F.V0 * (X * Gt) * F.V0ᴴ) := by rw [hVhG]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = -((F.V0 * Gt) * X * F.V0ᴴ) := by rw [hX]; simp only [Matrix.mul_assoc]
          _ = (-(F.V0 * Gt)) * X * F.V0ᴴ := by simp only [Matrix.neg_mul]
          _ = Gt * (F.V0 * X * F.V0ᴴ) := by rw [← hGV]; simp only [Matrix.mul_assoc]
    have hCPp : (Pp * F.Wᴴ * Pp) * Gt = Gt * (Pp * F.Wᴴ * Pp) := by
      simp only [Matrix.mul_assoc, hGP.2]; simp only [← Matrix.mul_assoc, hGP.1]
    have hCPm : (Pm * F.Wᴴ * Pm) * Gt = Gt * (Pm * F.Wᴴ * Pm) := by
      simp only [Matrix.mul_assoc, hGM.2, Matrix.mul_neg]; simp only [← Matrix.mul_assoc, hGM.1, Matrix.neg_mul]
    rw [hB01]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      hVG _ hCPp, hVG _ hCPm]
  obtain ⟨α, β, hSpan⟩ := weightedSignedC4_tilted_commutant_in_L cs sn ct st hcs_ne hsn_ne hst_ne
    _ hRow01_L hComm
  have hConj : F.V0ᴴ * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * F.V0 =
      (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) := by
    rw [hB01]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hC : ∀ X : CMatrix (Fin 4) (Fin 4), F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = X := fun X => by
      calc F.V0ᴴ * (F.V0 * X * F.V0ᴴ) * F.V0 = (F.V0ᴴ * F.V0) * X * (F.V0ᴴ * F.V0) := by
            simp only [Matrix.mul_assoc]
        _ = X := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    rw [hC, hC]
  have hVhP : (F.V0ᴴ * Pp * F.V0 = Pp ∧ F.V0ᴴ * Pm * F.V0 = Pm) ∨
      (F.V0ᴴ * Pp * F.V0 = Pm ∧ F.V0ᴴ * Pm * F.V0 = Pp) := by
    have hVhGV : F.V0ᴴ * Gt * F.V0 = Gt ∨ F.V0ᴴ * Gt * F.V0 = -Gt := by
      rcases hV0_sym with hs | hs
      · left; calc F.V0ᴴ * Gt * F.V0 = F.V0ᴴ * (F.V0 * Gt * F.V0ᴴ) * F.V0 := by rw [show F.V0 * Gt * F.V0ᴴ = Gt from hs]
          _ = (F.V0ᴴ * F.V0) * Gt * (F.V0ᴴ * F.V0) := by simp only [Matrix.mul_assoc]
          _ = Gt := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
      · right
        have hns : -(F.V0 * Gt * F.V0ᴴ) = Gt := by rw [show F.V0 * Gt * F.V0ᴴ = -Gt from hs, neg_neg]
        calc F.V0ᴴ * Gt * F.V0 = F.V0ᴴ * (-(F.V0 * Gt * F.V0ᴴ)) * F.V0 := by rw [hns]
          _ = -((F.V0ᴴ * F.V0) * Gt * (F.V0ᴴ * F.V0)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -Gt := by rw [F.hV0_l, Matrix.one_mul, Matrix.mul_one]
    rcases hVhGV with hs | hs
    · left; constructor
      · calc F.V0ᴴ * Pp * F.V0 = (((1 / 2 : ℝ) : ℂ)) • (F.V0ᴴ * F.V0 + F.V0ᴴ * Gt * F.V0) := by
              simp only [Pp, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one]; rfl
          _ = Pp := by rw [F.hV0_l, hs]; exact (tiltedP_zero cs sn ct st).symm
      · calc F.V0ᴴ * Pm * F.V0 = (((1 / 2 : ℝ) : ℂ)) • (F.V0ᴴ * F.V0 - F.V0ᴴ * Gt * F.V0) := by
              simp only [Pm, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
                Matrix.sub_mul, Matrix.mul_one]; rfl
          _ = Pm := by rw [F.hV0_l, hs]; exact (tiltedP_one cs sn ct st).symm
    · right; constructor
      · calc F.V0ᴴ * Pp * F.V0 = (((1 / 2 : ℝ) : ℂ)) • (F.V0ᴴ * F.V0 + F.V0ᴴ * Gt * F.V0) := by
              simp only [Pp, tiltedP_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
                Matrix.add_mul, Matrix.mul_one]; rfl
          _ = Pm := by rw [F.hV0_l, hs, ← sub_eq_add_neg]; exact (tiltedP_one cs sn ct st).symm
      · calc F.V0ᴴ * Pm * F.V0 = (((1 / 2 : ℝ) : ℂ)) • (F.V0ᴴ * F.V0 - F.V0ᴴ * Gt * F.V0) := by
              simp only [Pm, tiltedP_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
                Matrix.sub_mul, Matrix.mul_one]; rfl
          _ = Pp := by rw [F.hV0_l, hs, sub_neg_eq_add]; exact (tiltedP_zero cs sn ct st).symm
  have hEq0 : (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) + (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm) =
      α • (F.V0ᴴ * Pp * F.V0) + β • (F.V0ᴴ * Pm * F.V0) := by
    have hSpan' : gBlk g 0 0 * (gBlk g 0 1)ᴴ = α • Pp + β • Pm := hSpan
    rw [← hConj, hSpan']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := congrArg (fun X => Pp * X * Pp) hEq0
  dsimp only at h1
  have hLHS : Pp * ((-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) +
      (-(F.u0m 0 * F.u0m 1)) • (Pm * F.Wᴴ * Pm)) * Pp =
      (-(F.u0p 0 * F.u0p 1)) • (Pp * F.Wᴴ * Pp) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hA : Pp * (Pp * F.Wᴴ * Pp) * Pp = Pp * F.Wᴴ * Pp := by
      calc Pp * (Pp * F.Wᴴ * Pp) * Pp = (Pp * Pp) * F.Wᴴ * (Pp * Pp) := by simp only [Matrix.mul_assoc]
        _ = Pp * F.Wᴴ * Pp := by rw [hPp2]
    have hB : Pp * (Pm * F.Wᴴ * Pm) * Pp = 0 := by
      calc Pp * (Pm * F.Wᴴ * Pm) * Pp = (Pp * Pm) * F.Wᴴ * (Pm * Pp) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hPpPm, Matrix.zero_mul, Matrix.zero_mul]
    rw [hA, hB, smul_zero, add_zero]
  rw [hLHS] at h1
  set z : ℂ := -(F.u0p 0 * F.u0p 1)
  have hz : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hup0 hup1)
  rcases hVhP with ⟨h1p, h1m⟩ | ⟨h1p, h1m⟩
  · rw [h1p, h1m] at h1
    have hRHS : Pp * (α • Pp + β • Pm) * Pp = α • Pp := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hPp2, hPpPm,
        smul_zero, add_zero]
    rw [hRHS] at h1
    have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * α) • Pp := by
      have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • (α • Pp) := by rw [h1]
      rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
    have hScal : Pp * F.W * Pp = star (z⁻¹ * α) • Pp := by
      have h2 := congrArg Matrix.conjTranspose hScalH
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
    exact hNoScalP _ hScal
  · rw [h1p, h1m] at h1
    have hRHS : Pp * (α • Pm + β • Pp) * Pp = β • Pp := by
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hPp2, hPpPm,
        smul_zero, zero_add]
    rw [hRHS] at h1
    have hScalH : Pp * F.Wᴴ * Pp = (z⁻¹ * β) • Pp := by
      have h2 : z⁻¹ • (z • (Pp * F.Wᴴ * Pp)) = z⁻¹ • (β • Pp) := by rw [h1]
      rwa [smul_smul, inv_mul_cancel₀ hz, one_smul, smul_smul] at h2
    have hScal : Pp * F.W * Pp = star (z⁻¹ * β) • Pp := by
      have h2 := congrArg Matrix.conjTranspose hScalH
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hPp_h, Matrix.mul_assoc] using h2
    exact hNoScalP _ hScal

/-- Exact public `g_beta` witness blocks on `Fin 4` (matching `countermodel_beta_single_site_group_exists`). -/
def gBetaWitnessFin4 : CMatrix (Qubit × Fin 4) (Qubit × Fin 4) :=
  let Hc := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
  let V0 := blockDiag2 1 matY2
  let W := blockDiag2 (-matY2) (-matY2)
  Matrix.of fun ⟨a', i⟩ ⟨a, j⟩ =>
    match a', a with
    | 0, 0 => (((3 / 5 : ℝ) : ℂ) • V0) i j
    | 1, 0 => (((4 / 5 : ℝ) : ℂ) • (V0 * Hc)) i j
    | 0, 1 => (((-4 / 5 : ℝ) : ℂ) • (V0 * Hc * W)) i j
    | 1, 1 => (((3 / 5 : ℝ) : ℂ) • (V0 * W)) i j

set_option maxHeartbeats 800000 in
/-- **Literal Two-Site Kill of `g_beta` (`weightedSignedC4_beta_twoSite_kill_gbeta`):**
Proves that our exact single-site `(β)` countermodel `gBetaWitnessFin4` (transported along ANY
`e : Fin 4 ≃ (Qubit × B)`) is **KILLED DEAD** by literal two-site `ctx.hAnn (localLiftB h * localLiftA g)`
against **ANY** active site-`B` gate `h` (`GtB = ctB • Zbip + stB • Hc`, `stB ≠ 0`, `Fh.W` commuting OR
anticommuting with `GtB`) for **EVERY** rank-2 Type-I `ω` (INCLUDING `p0 = p1 = q0 = q1 = 1/2`!)
via `twoSite_phiB_extract` + `det([[9,16],[16,9]]) = -175 ≠ 0`! -/
theorem weightedSignedC4_beta_twoSite_kill_gbeta
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (e : Fin 4 ≃ (Qubit × B))
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (((weightedSignedC4H (3 / 5) (4 / 5)).submatrix e.symm e.symm) * X) = 0)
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
    (hg_mem : localLiftA (gBetaWitnessFin4.submatrix
        (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
        (Equiv.prodCongr (Equiv.refl Qubit) e.symm)) ∈ ctx.G)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh_mem : localLiftB h ∈ ctx.G)
    (ctB stB : ℝ) (hctB : ctB ^ 2 + stB ^ 2 = 1) (hstB : stB ≠ 0)
    (Fh : ActiveSliceFormGen ((tiltedGt (3 / 5) (4 / 5) ctB stB).submatrix e.symm e.symm) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFhW : Fh.Wᴴ * ((tiltedGt (3 / 5) (4 / 5) ctB stB).submatrix e.symm e.symm) * Fh.W =
      (σ : ℂ) • ((tiltedGt (3 / 5) (4 / 5) ctB stB).submatrix e.symm e.symm)) :
    False := by
  let Hc4 : CMatrix (Fin 4) (Fin 4) := weightedSignedC4H (3 / 5 : ℝ) (4 / 5 : ℝ)
  let Z4 : CMatrix (Fin 4) (Fin 4) := weightedSignedC4Zbip
  let V0_4 : CMatrix (Fin 4) (Fin 4) := blockDiag2 1 matY2
  let W_4 : CMatrix (Fin 4) (Fin 4) := blockDiag2 (-matY2) (-matY2)
  let HcM : CMatrix (Qubit × B) (Qubit × B) := Hc4.submatrix e.symm e.symm
  let Gt4 : CMatrix (Fin 4) (Fin 4) := tiltedGt (3 / 5 : ℝ) (4 / 5 : ℝ) ctB stB
  let GtM : CMatrix (Qubit × B) (Qubit × B) := Gt4.submatrix e.symm e.symm
  let gM := gBetaWitnessFin4.submatrix
    (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
    (Equiv.prodCongr (Equiv.refl Qubit) e.symm)
  have hDiagM : ∀ i : Qubit × B, HcM i i = 0 := fun i => weightedSignedC4H_diag_zero _ _ (e.symm i)
  have hNeM : HcM ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 (e 0)) (e 2)
    simp [HcM, Hc4, weightedSignedC4H] at this
  have hSubMul : ∀ A B : CMatrix (Fin 4) (Fin 4),
      (A.submatrix e.symm e.symm) * (B.submatrix e.symm e.symm) = (A * B).submatrix e.symm e.symm := by
    intro A B; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hSubCT : ∀ A : CMatrix (Fin 4) (Fin 4),
      (A.submatrix e.symm e.symm)ᴴ = Aᴴ.submatrix e.symm e.symm := fun A => by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hGt_herm : GtM.IsHermitian := by
    rw [Matrix.IsHermitian, hSubCT]
    have h4 : Gt4.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Gt4, tiltedGt, weightedSignedC4Zbip, weightedSignedC4H, Matrix.conjTranspose_apply]
    rw [h4.eq]
  have hGt_sq : GtM * GtM = 1 := by
    rw [hSubMul]
    have h4 : Gt4 * Gt4 = 1 := by
      have hH2 : Hc4 * Hc4 = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
      have hZ2 : Z4 * Z4 = 1 := weightedSignedC4Zbip_sq
      have hAnti : Z4 * Hc4 + Hc4 * Z4 = 0 := weightedSignedC4Zbip_anticomm_H (3 / 5) (4 / 5)
      calc Gt4 * Gt4
          = ((ctB : ℂ) ^ 2) • (Z4 * Z4) + ((stB : ℂ) ^ 2) • (Hc4 * Hc4) +
            ((ctB : ℂ) * (stB : ℂ)) • (Z4 * Hc4 + Hc4 * Z4) := by
              simp only [Gt4, tiltedGt, Z4, Hc4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
                Matrix.mul_smul, smul_add, smul_smul]
              ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        _ = 1 := by
              rw [hZ2, hH2, hAnti, smul_zero, add_zero, ← add_smul]
              have h1 : (ctB : ℂ) ^ 2 + (stB : ℂ) ^ 2 = 1 := by exact_mod_cast hctB
              rw [h1, one_smul]
    rw [h4]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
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
  have hX0 : (w (0, 0) : ℂ) • GtM - (w (0, 1) : ℂ) • (Fh.Wᴴ * GtM * Fh.W) = (x0 : ℂ) • GtM := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • GtM - (w (1, 1) : ℂ) • (Fh.Wᴴ * GtM * Fh.W) = (x1 : ℂ) • GtM := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hL0 := twoSite_phiB_extract ctx HcM hDiagM hNeM hKern w hω_diag gM h hg_mem hh_mem GtM hGt_herm hGt_sq Fh hipB 0 0
  have hL1 := twoSite_phiB_extract ctx HcM hDiagM hNeM hKern w hω_diag gM h hg_mem hh_mem GtM hGt_herm hGt_sq Fh hipB 1 1
  dsimp only at hL0 hL1
  rw [hX0, hX1] at hL0 hL1
  -- Pull `InStrictB2L HcM (A.submatrix e.symm e.symm)` back to `InStrictB2L Hc4 A`:
  have hPullL : ∀ A : CMatrix (Fin 4) (Fin 4),
      InStrictB2L HcM (A.submatrix e.symm e.symm) → InStrictB2L Hc4 A := by
    intro A ⟨d, γ, hA⟩
    refine ⟨fun i => d (e i), γ, ?_⟩
    ext i j
    have h1 := congrFun (congrFun hA (e i)) (e j)
    by_cases hij : i = j
    · subst hij; simp [HcM] at h1 ⊢; exact h1
    · have hne : e i ≠ e j := fun h0 => hij (e.injective h0)
      simp [HcM, hij, hne] at h1 ⊢; exact h1
  have hBlkEq : ∀ r a : Qubit, gBlk gM r a = (gBlk gBetaWitnessFin4 r a).submatrix e.symm e.symm := fun r a => by
    ext i j; rfl
  have hL0_4 : InStrictB2L Hc4
      ((x0 : ℂ) • ((gBlk gBetaWitnessFin4 0 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 0) +
       (x1 : ℂ) • ((gBlk gBetaWitnessFin4 0 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 1)) := by
    apply hPullL
    have hEq : (gBlk gM 0 0)ᴴ * ((x0 : ℂ) • GtM) * gBlk gM 0 0 +
        (gBlk gM 0 1)ᴴ * ((x1 : ℂ) • GtM) * gBlk gM 0 1 =
        ((x0 : ℂ) • ((gBlk gBetaWitnessFin4 0 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 0) +
         (x1 : ℂ) • ((gBlk gBetaWitnessFin4 0 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 1)).submatrix e.symm e.symm := by
      dsimp only [GtM]
      simp only [hBlkEq, Matrix.mul_smul, Matrix.smul_mul, hSubCT, hSubMul]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]
    rwa [hEq] at hL0
  have hL1_4 : InStrictB2L Hc4
      ((x0 : ℂ) • ((gBlk gBetaWitnessFin4 1 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 0) +
       (x1 : ℂ) • ((gBlk gBetaWitnessFin4 1 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 1)) := by
    apply hPullL
    have hEq : (gBlk gM 1 0)ᴴ * ((x0 : ℂ) • GtM) * gBlk gM 1 0 +
        (gBlk gM 1 1)ᴴ * ((x1 : ℂ) • GtM) * gBlk gM 1 1 =
        ((x0 : ℂ) • ((gBlk gBetaWitnessFin4 1 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 0) +
         (x1 : ℂ) • ((gBlk gBetaWitnessFin4 1 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 1)).submatrix e.symm e.symm := by
      dsimp only [GtM]
      simp only [hBlkEq, Matrix.mul_smul, Matrix.smul_mul, hSubCT, hSubMul]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]
    rwa [hEq] at hL1
  -- Direct finite evaluation of off-diagonal entries `(0, 2)` and `(0, 3)` of both matrices in `L_{Hc4}`!
  -- In `Hc4 = weightedSignedC4H (3/5) (4/5)`, `Hc4 0 2 = 3/5`, `Hc4 0 3 = 4/5`,
  -- while `-(Hc4 * W_4) 0 2 = -4/5 * I`, `-(Hc4 * W_4) 0 3 = 3/5 * I` (not proportional to `(3/5, 4/5)`!).
  have hRatio : ∀ M : CMatrix (Fin 4) (Fin 4), InStrictB2L Hc4 M →
      (4 / 5 : ℂ) * M 0 2 - (3 / 5 : ℂ) * M 0 3 = 0 := by
    intro M ⟨d, γ, hM⟩
    have h02 := congrFun (congrFun hM 0) 2
    have h03 := congrFun (congrFun hM 0) 3
    simp [Hc4, weightedSignedC4H] at h02 h03
    rw [h02, h03]; ring
  have hY2 : matY2 * matY2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matY2, Matrix.mul_apply, Fin.sum_univ_two]
  have hV0_h : V0_4ᴴ = V0_4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V0_4, blockDiag2, matY2, Matrix.conjTranspose_apply]
  have hW_h : W_4ᴴ = W_4 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_4, blockDiag2, matY2, Matrix.conjTranspose_apply]
  have hHc_h : Hc4ᴴ = Hc4 := (weightedSignedC4H_herm (3 / 5) (4 / 5)).eq
  have hV0_Z : V0_4 * Z4 * V0_4 = Z4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V0_4, Z4, blockDiag2, matY2, weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four]
  have hW_Z : W_4 * Z4 * W_4 = Z4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W_4, Z4, blockDiag2, matY2, weightedSignedC4Zbip, Matrix.mul_apply, Fin.sum_univ_four]
  have hHc_Z : Hc4 * Z4 * Hc4 = -Z4 := by
    have h1 := weightedSignedC4Zbip_anticomm_H (3 / 5) (4 / 5)
    have h2 : Hc4 * Z4 = -(Z4 * Hc4) := eq_neg_of_add_eq_zero_right h1
    rw [h2, Matrix.neg_mul, Matrix.mul_assoc, weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num),
      Matrix.mul_one]
  have hV0_Hc : V0_4 * Hc4 * V0_4 = -(Hc4 * W_4) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [V0_4, W_4, Hc4, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four];
       try ring)
  have hW_Hc : W_4 * Hc4 = Hc4 * W_4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [W_4, Hc4, blockDiag2, matY2, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four];
       try ring)
  have hW2 : W_4 * W_4 = 1 := by
    simp only [W_4, blockDiag2_mul, neg_mul_neg, hY2]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]
  have hHc2 : Hc4 * Hc4 = 1 := weightedSignedC4H_sq (3 / 5) (4 / 5) (by norm_num)
  have hHW_02 : (Hc4 * W_4) 0 2 = (-4 / 5 : ℂ) * Complex.I := by
    simp [Hc4, W_4, weightedSignedC4H, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]
    apply Complex.ext
    · simp
    · simp; norm_num
  have hHW_03 : (Hc4 * W_4) 0 3 = (3 / 5 : ℂ) * Complex.I := by
    simp [Hc4, W_4, weightedSignedC4H, blockDiag2, matY2, Matrix.mul_apply, Fin.sum_univ_four]
  have hZ_02 : Z4 0 2 = 0 := rfl
  have hZ_03 : Z4 0 3 = 0 := rfl
  have hB00_eq : gBlk gBetaWitnessFin4 0 0 = ((3 / 5 : ℝ) : ℂ) • V0_4 := by ext i j; rfl
  have hB10_eq : gBlk gBetaWitnessFin4 1 0 = ((4 / 5 : ℝ) : ℂ) • (V0_4 * Hc4) := by ext i j; rfl
  have hB01_eq : gBlk gBetaWitnessFin4 0 1 = ((-4 / 5 : ℝ) : ℂ) • (V0_4 * Hc4 * W_4) := by ext i j; rfl
  have hB11_eq : gBlk gBetaWitnessFin4 1 1 = ((3 / 5 : ℝ) : ℂ) • (V0_4 * W_4) := by ext i j; rfl
  have hC00 : (gBlk gBetaWitnessFin4 0 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 0 =
      (9 / 25 : ℂ) • ((ctB : ℂ) • Z4 - (stB : ℂ) • (Hc4 * W_4)) := by
    rw [hB00_eq, Matrix.conjTranspose_smul, hV0_h]
    simp only [Gt4, tiltedGt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    have h1 : V0_4 * Z4 * V0_4 = Z4 := hV0_Z
    have h2 : V0_4 * Hc4 * V0_4 = -(Hc4 * W_4) := hV0_Hc
    rw [h1, h2]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hC01 : (gBlk gBetaWitnessFin4 0 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 0 1 =
      (16 / 25 : ℂ) • (-(ctB : ℂ) • Z4 - (stB : ℂ) • (Hc4 * W_4)) := by
    rw [hB01_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hV0_h, hHc_h, hW_h]
    have hAZ : W_4 * (Hc4 * V0_4) * Z4 * (V0_4 * Hc4 * W_4) = -Z4 := by
      calc W_4 * (Hc4 * V0_4) * Z4 * (V0_4 * Hc4 * W_4)
          = W_4 * (Hc4 * (V0_4 * Z4 * V0_4) * Hc4) * W_4 := by simp only [Matrix.mul_assoc]
        _ = W_4 * (-Z4) * W_4 := by rw [hV0_Z, hHc_Z]
        _ = -(W_4 * Z4 * W_4) := by simp only [Matrix.mul_neg, Matrix.neg_mul]
        _ = -Z4 := by rw [hW_Z]
    have hAH : W_4 * (Hc4 * V0_4) * Hc4 * (V0_4 * Hc4 * W_4) = -(Hc4 * W_4) := by
      calc W_4 * (Hc4 * V0_4) * Hc4 * (V0_4 * Hc4 * W_4)
          = W_4 * Hc4 * (V0_4 * Hc4 * V0_4) * Hc4 * W_4 := by simp only [Matrix.mul_assoc]
        _ = -(W_4 * (Hc4 * Hc4) * W_4 * Hc4 * W_4) := by
            rw [hV0_Hc]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((W_4 * W_4) * Hc4 * W_4) := by rw [hHc2, Matrix.mul_one]
        _ = -(Hc4 * W_4) := by rw [hW2, Matrix.one_mul]
    simp only [Gt4, tiltedGt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    rw [hAZ, hAH]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hC10 : (gBlk gBetaWitnessFin4 1 0)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 0 =
      (16 / 25 : ℂ) • (-(ctB : ℂ) • Z4 - (stB : ℂ) • (Hc4 * W_4)) := by
    rw [hB10_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hHc_h]
    have hAZ : Hc4 * V0_4 * Z4 * (V0_4 * Hc4) = -Z4 := by
      calc Hc4 * V0_4 * Z4 * (V0_4 * Hc4) = Hc4 * (V0_4 * Z4 * V0_4) * Hc4 := by simp only [Matrix.mul_assoc]
        _ = -Z4 := by rw [hV0_Z, hHc_Z]
    have hAH : Hc4 * V0_4 * Hc4 * (V0_4 * Hc4) = -(Hc4 * W_4) := by
      calc Hc4 * V0_4 * Hc4 * (V0_4 * Hc4) = Hc4 * (V0_4 * Hc4 * V0_4) * Hc4 := by simp only [Matrix.mul_assoc]
        _ = -((Hc4 * Hc4) * W_4 * Hc4) := by rw [hV0_Hc]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Hc4 * W_4) := by rw [hHc2, Matrix.one_mul, hW_Hc]
    simp only [Gt4, tiltedGt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    rw [hAZ, hAH]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hC11 : (gBlk gBetaWitnessFin4 1 1)ᴴ * Gt4 * gBlk gBetaWitnessFin4 1 1 =
      (9 / 25 : ℂ) • ((ctB : ℂ) • Z4 - (stB : ℂ) • (Hc4 * W_4)) := by
    rw [hB11_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hV0_h, hW_h]
    have hAZ : W_4 * V0_4 * Z4 * (V0_4 * W_4) = Z4 := by
      calc W_4 * V0_4 * Z4 * (V0_4 * W_4) = W_4 * (V0_4 * Z4 * V0_4) * W_4 := by simp only [Matrix.mul_assoc]
        _ = Z4 := by rw [hV0_Z, hW_Z]
    have hAH : W_4 * V0_4 * Hc4 * (V0_4 * W_4) = -(Hc4 * W_4) := by
      calc W_4 * V0_4 * Hc4 * (V0_4 * W_4) = W_4 * (V0_4 * Hc4 * V0_4) * W_4 := by simp only [Matrix.mul_assoc]
        _ = -(W_4 * Hc4 * (W_4 * W_4)) := by rw [hV0_Hc]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(Hc4 * W_4) := by rw [hW2, Matrix.mul_one, hW_Hc]
    simp only [Gt4, tiltedGt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    rw [hAZ, hAH]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hR0 := hRatio _ hL0_4
  have hR1 := hRatio _ hL1_4
  rw [hC00, hC01] at hR0
  rw [hC10, hC11] at hR1
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hZ_02, hZ_03, hHW_02, hHW_03] at hR0 hR1
  have hEqA : ((stB : ℂ) * Complex.I / 25) * (9 * (x0 : ℂ) + 16 * (x1 : ℂ)) = 0 := by
    linear_combination hR0
  have hEqB : ((stB : ℂ) * Complex.I / 25) * (16 * (x0 : ℂ) + 9 * (x1 : ℂ)) = 0 := by
    linear_combination hR1
  have hFacNe : ((stB : ℂ) * Complex.I / 25) ≠ 0 := by
    have hstC : (stB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hstB
    exact div_ne_zero (mul_ne_zero hstC Complex.I_ne_zero) (by norm_num)
  have hLin1 : 9 * (x0 : ℂ) + 16 * (x1 : ℂ) = 0 := (mul_eq_zero.mp hEqA).resolve_left hFacNe
  have hLin2 : 16 * (x0 : ℂ) + 9 * (x1 : ℂ) = 0 := (mul_eq_zero.mp hEqB).resolve_left hFacNe
  have hx0C : (x0 : ℂ) = 0 := by
    have h175 : (-175 : ℂ) * (x0 : ℂ) = 0 := by linear_combination 9 * hLin1 - 16 * hLin2
    exact (mul_eq_zero.mp h175).resolve_left (by norm_num)
  have hx1C : (x1 : ℂ) = 0 := by
    have h175 : (175 : ℂ) * (x1 : ℂ) = 0 := by linear_combination 16 * hLin1 - 9 * hLin2
    exact (mul_eq_zero.mp h175).resolve_left (by norm_num)
  rcases hx_ne with h0 | h1
  · exact h0 (Complex.ofReal_eq_zero.mp hx0C)
  · exact h1 (Complex.ofReal_eq_zero.mp hx1C)

end TwoSiteBetaElimination

/-!
## Section 4: Priority 2A — Passive-Gate Elimination & 6-Word Group Closure

Proves:
1. `HasActiveSixWordClosure g g0`: one of `{g * g0, g0 * g, gᴴ * g0, g0 * gᴴ, (g * g0)ᴴ, (g0 * g)ᴴ}`
   has a non-passive column-0 slice (`¬ IsPassiveColSlice _ 0`).
2. `productLocal_unitary_factors` & `productLocal_mul_active_is_active`:
   For EVERY unitary product-local gate `g1 = U ⊗ₖ V` (including `Had_A ⊗ I_M`!) and EVERY active
   gate `g0`, `g1 * g0` is AUTOMATICALLY active (`¬ IsPassiveColSlice (g1 * g0) 0`), hence satisfies
   `HasActiveSixWordClosure g1 g0`!
3. `preservesZ_mul_active_nondiag_is_active` & `activeSliceFormGen_monomial_has_nondiag_gram`:
   For EVERY unitary `PreservesZOnA g1` and EVERY active sector-monomial gate `g0` on non-diagonal `G0`,
   `g1 * g0` is AUTOMATICALLY active (`HasActiveSixWordClosure g1 g0`)!
4. `siteA_passive_mul_active_isSectorMonomial` & `siteB_passive_mul_active_isSectorMonomial`:
   6-Word Group Closure Theorem — if `g0` is `IsSectorMonomialABPerm P` and every active gate on that
   site is `IsSectorMonomialABPerm P`, then ANY gate `g` satisfying `HasActiveSixWordClosure g g0` is
   AUTOMATICALLY `IsSectorMonomialABPerm P`!
5. `active_siteA_kills_nonZ_productLocal` & `active_siteB_kills_nonZ_productLocal`:
   Whenever site `A` (resp. `B`) has an active gate and all active gates on that site are
   `IsSectorMonomialABPerm P`, EVERY product-local gate `g = U ⊗ₖ V` in `ctx.G` MUST satisfy
   `PreservesZOnA g` (killing `Had_A ⊗ I_M` automatically without `hPassPresA`!)
6. `siteA_twoSite_diag_passive_dist2_eq`, `siteA_twoSite_diag_passive_nonbipartite_const`, and
   `siteA_twoSite_diag_passive_kills_had0_I123`:
   Directly from `twoSite_phiB_extract`, proves distance-2 rigidity `D * U j1 = D * U j2` for
   mediator-diagonal passive gates against ANY active site-`B` gate, forcing global constancy on
   non-bipartite `H` (`x0 ≠ 0 ∧ x1 ≠ 0`) and killing `Had_A ⊗ |m0⟩⟨m0| + I_A ⊗ (1 - |m0⟩⟨m0|)`
   for EVERY rank-2 Type-I `ω`!
-/

section PassiveEliminationAndSixWordClosure

/-- Six-word active closure predicate for a local gate `g` relative to an active anchor `g0`. -/
def HasActiveSixWordClosure {M : Type*} [Fintype M] [DecidableEq M]
    (g g0 : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ¬ IsPassiveColSlice (g * g0) 0 ∨
  ¬ IsPassiveColSlice (g0 * g) 0 ∨
  ¬ IsPassiveColSlice (gᴴ * g0) 0 ∨
  ¬ IsPassiveColSlice (g0 * gᴴ) 0 ∨
  ¬ IsPassiveColSlice ((g * g0)ᴴ) 0 ∨
  ¬ IsPassiveColSlice ((g0 * g)ᴴ) 0

/-- A unitary Kronecker product `U ⊗ₖ V` on `Qubit × M` (`M` nonempty) has scaled-unitary factors
`Uᴴ * U = c • 1` and `Vᴴ * V = c⁻¹ • 1` with `c ≠ 0`. -/
theorem productLocal_unitary_factors {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (U : CMatrix Qubit Qubit) (V : CMatrix M M)
    (hUnit : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Uᴴ * U = c • 1 ∧ Vᴴ * V = c⁻¹ • 1 := by
  have hKron : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = (Uᴴ * U) ⊗ₖ (Vᴴ * V) := by
    ext ⟨a1, i1⟩ ⟨a2, i2⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hKron] at hUnit
  let i0 : M := Classical.arbitrary M
  let c : ℂ := (Uᴴ * U) 0 0
  have h00 : c * (Vᴴ * V) i0 i0 = 1 := by
    have h := congrFun (congrFun hUnit (0, i0)) (0, i0)
    simpa [c, Matrix.kroneckerMap_apply] using h
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul_eq_one h00
  have hV_eq : Vᴴ * V = c⁻¹ • 1 := by
    ext i j
    have h := congrFun (congrFun hUnit (0, i)) (0, j)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    have hmul : c * (Vᴴ * V) i j = if i = j then 1 else 0 := h
    have h2 : c⁻¹ * (c * (Vᴴ * V) i j) = c⁻¹ * (if i = j then 1 else 0) := congrArg (c⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul] at h2
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [h2]
  have hVi0 : (Vᴴ * V) i0 i0 = c⁻¹ := by
    rw [hV_eq]; simp
  have hU_eq : Uᴴ * U = c • 1 := by
    ext a b
    have h := congrFun (congrFun hUnit (a, i0)) (b, i0)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, and_true, hVi0] at h
    have h2 : ((Uᴴ * U) a b * c⁻¹) * c = (if a = b then 1 else 0) * c := congrArg (· * c) h
    rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one] at h2
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [h2]; split_ifs <;> ring
  exact ⟨c, hc_ne, hU_eq, hV_eq⟩

/-- **Product-Local × Active Is Automatically Active (`productLocal_mul_active_is_active`):**
For ANY unitary product-local gate `g1 = U ⊗ₖ V` (e.g. `Had_A ⊗ I_M`!) and ANY active gate `g0`,
`g1 * g0` is ALWAYS active (`¬ IsPassiveColSlice (g1 * g0) 0`)! -/
theorem productLocal_mul_active_is_active {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g1 g0 : CMatrix (Qubit × M) (Qubit × M))
    (hProd : IsProductLocalA g1) (hUnit1 : g1ᴴ * g1 = 1)
    (hAct0 : ¬ IsPassiveColSlice g0 0) :
    ¬ IsPassiveColSlice (g1 * g0) 0 := by
  obtain ⟨U, V, rfl⟩ := hProd
  obtain ⟨c, hc_ne, hUU, hVV⟩ := productLocal_unitary_factors U V hUnit1
  intro hPass
  apply hAct0
  intro a b i j hij
  have hBlkMul : ∀ r : Qubit,
      gBlk ((U ⊗ₖ V) * g0) r 0 = ∑ t : Qubit, U r t • (V * gBlk g0 t 0) := by
    intro r; ext m1 m2
    simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  have hGram : ∀ r s : Qubit,
      (gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0 =
        ∑ t1 : Qubit, ∑ t2 : Qubit,
          (star (U r t1) * U s t2 * c⁻¹) • ((gBlk g0 t1 0)ᴴ * gBlk g0 t2 0) := by
    intro r s
    rw [hBlkMul r, hBlkMul s, Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hV : (gBlk g0 t1 0)ᴴ * Vᴴ * (V * gBlk g0 t2 0) = c⁻¹ • ((gBlk g0 t1 0)ᴴ * gBlk g0 t2 0) := by
      calc (gBlk g0 t1 0)ᴴ * Vᴴ * (V * gBlk g0 t2 0)
          = (gBlk g0 t1 0)ᴴ * (Vᴴ * V) * gBlk g0 t2 0 := by simp only [Matrix.mul_assoc]
        _ = c⁻¹ • ((gBlk g0 t1 0)ᴴ * gBlk g0 t2 0) := by
            rw [hVV]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hV, smul_smul, mul_assoc]
  have hSumZero : (∑ r : Qubit, ∑ s : Qubit,
      (U r a * star (U s b)) • ((gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0)) i j = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero; intro r _
    apply Finset.sum_eq_zero; intro s _
    rw [hPass r s i j hij, mul_zero]
  have hSumEq : (∑ r : Qubit, ∑ s : Qubit,
      (U r a * star (U s b)) • ((gBlk ((U ⊗ₖ V) * g0) r 0)ᴴ * gBlk ((U ⊗ₖ V) * g0) s 0)) =
      c • ((gBlk g0 a 0)ᴴ * gBlk g0 b 0) := by
    ext m1 m2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hGram, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hSwap :
        (∑ r : Qubit, ∑ s : Qubit,
          U r a * star (U s b) *
            ∑ t1 : Qubit, ∑ t2 : Qubit,
              star (U r t1) * U s t2 * c⁻¹ * ((gBlk g0 t1 0)ᴴ * gBlk g0 t2 0) m1 m2) =
        ∑ t1 : Qubit, ∑ t2 : Qubit,
          ((∑ r : Qubit, star (U r t1) * U r a) * (∑ s : Qubit, star (U s b) * U s t2) * c⁻¹) *
            ((gBlk g0 t1 0)ᴴ * gBlk g0 t2 0) m1 m2 := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      -- Both sides are 4-fold sums over `Qubit = Fin 2`: direct `Fin.sum_univ_two` + `ring`!
      simp only [Fin.sum_univ_two]; ring
    rw [hSwap]
    have hU1 : ∀ t1 : Qubit, (∑ r : Qubit, star (U r t1) * U r a) = if t1 = a then c else 0 := by
      intro t1
      have h := congrFun (congrFun hUU t1) a
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hU2 : ∀ t2 : Qubit, (∑ s : Qubit, star (U s b) * U s t2) = if b = t2 then c else 0 := by
      intro t2
      have h := congrFun (congrFun hUU b) t2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hU1, hU2]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]; field_simp [hc_ne]
      · intro t2 _ ht2; simp [Ne.symm ht2]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro t1 _ ht1; apply Finset.sum_eq_zero; intro t2 _; simp [ht1]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hSumEq, Matrix.smul_apply, smul_eq_mul] at hSumZero
  exact (mul_eq_zero.mp hSumZero).resolve_left hc_ne

/-- Corollary: every unitary product-local gate `g1` satisfies `HasActiveSixWordClosure g1 g0`
relative to ANY active gate `g0`! -/
theorem productLocal_hasActiveSixWordClosure {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g1 g0 : CMatrix (Qubit × M) (Qubit × M))
    (hProd : IsProductLocalA g1) (hUnit1 : g1ᴴ * g1 = 1)
    (hAct0 : ¬ IsPassiveColSlice g0 0) :
    HasActiveSixWordClosure g1 g0 :=
  Or.inl (productLocal_mul_active_is_active g1 g0 hProd hUnit1 hAct0)

/-- **`PreservesZOnA` × Active-with-Nondiagonal-Gram Is Automatically Active
(`preservesZ_mul_active_nondiag_is_active`):** -/
theorem preservesZ_mul_active_nondiag_is_active {M : Type*} [Fintype M] [DecidableEq M]
    (g1 g0 : CMatrix (Qubit × M) (Qubit × M))
    (hPres : PreservesZOnA g1) (hUnit1 : g1ᴴ * g1 = 1)
    (a : Qubit) (i j : M) (hij : i ≠ j)
    (hNondiag : ((gBlk g0 a 0)ᴴ * gBlk g0 a 0) i j ≠ 0) :
    ¬ IsPassiveColSlice (g1 * g0) 0 := by
  obtain ⟨π, hπ⟩ := hPres
  have hV_unit : (gBlk g1 (π a) a)ᴴ * gBlk g1 (π a) a = 1 := by
    ext m1 m2
    have h := congrFun (congrFun hUnit1 (a, m1)) (a, m2)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply, Prod.mk.injEq, true_and] at h
    rw [Finset.sum_eq_single (π a)] at h
    · simpa [gBlk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · intro r _ hr
      apply Finset.sum_eq_zero; intro m _
      rw [hπ r a m m1 hr, hπ r a m m2 hr, star_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ (π a)) h0
  have hBlkEq : gBlk (g1 * g0) (π a) 0 = gBlk g1 (π a) a * gBlk g0 a 0 := by
    ext m1 m2
    simp only [gBlk, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · intro r _ hr
      apply Finset.sum_eq_zero; intro m _
      have hne : π a ≠ π r := fun h0 => hr (π.injective h0).symm
      rw [hπ (π a) r m1 m hne, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ a) h0
  have hGramEq : (gBlk (g1 * g0) (π a) 0)ᴴ * gBlk (g1 * g0) (π a) 0 =
      (gBlk g0 a 0)ᴴ * gBlk g0 a 0 := by
    rw [hBlkEq, Matrix.conjTranspose_mul]
    calc (gBlk g0 a 0)ᴴ * (gBlk g1 (π a) a)ᴴ * (gBlk g1 (π a) a * gBlk g0 a 0)
        = (gBlk g0 a 0)ᴴ * ((gBlk g1 (π a) a)ᴴ * gBlk g1 (π a) a) * gBlk g0 a 0 := by
            simp only [Matrix.mul_assoc]
      _ = (gBlk g0 a 0)ᴴ * gBlk g0 a 0 := by rw [hV_unit, Matrix.mul_one]
  intro hPass
  have hz := hPass (π a) (π a) i j hij
  rw [hGramEq] at hz
  exact hNondiag hz

/-- Every active sector-monomial gate `g0` on a non-diagonal involution `G0` has a non-diagonal
column-0 Gram `(gBlk g0 0 0)ᴴ * gBlk g0 0 0`! -/
theorem activeSliceFormGen_monomial_has_nondiag_gram {M : Type*} [Fintype M] [DecidableEq M]
    (G0 : CMatrix M M) (hHerm : G0.IsHermitian) (hSq : G0 * G0 = 1)
    (i j : M) (hij : i ≠ j) (hG0ij : G0 i j ≠ 0)
    (g0 : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G0 g0)
    (hAct : ‖vecIP F.u0p F.u0m‖ < 1)
    (hup_m : F.u0p 0 * F.u0p 1 = 0) (_hum_m : F.u0m 0 * F.u0m 1 = 0) :
    ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) i j ≠ 0 := by
  have hUp : ‖F.u0p 0‖ ^ 2 + ‖F.u0p 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re F.hu0p
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have hUm : ‖F.u0m 0‖ ^ 2 + ‖F.u0m 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re F.hu0m
    simp only [vecIP, Fin.sum_univ_two, Complex.add_re, Complex.one_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have hG00 := (activeSliceFormGen_col_grams G0 hHerm hSq g0 F 0 0).1
  have hEntry : ((gBlk g0 0 0)ᴴ * gBlk g0 0 0) i j =
      (((‖F.u0p 0‖ ^ 2 - ‖F.u0m 0‖ ^ 2) / 2 : ℝ) : ℂ) * G0 i j := by
    rw [hG00]
    simp only [Matrix.add_apply, Matrix.smul_apply, invSectorP, Matrix.sub_apply, Matrix.one_apply,
      hij, ↓reduceIte, zero_add, zero_sub, smul_eq_mul]
    have hnp : star (F.u0p 0) * F.u0p 0 = ((‖F.u0p 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hnm : star (F.u0m 0) * F.u0m 0 = ((‖F.u0m 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [hnp, hnm]; push_cast; ring
  rw [hEntry]
  have hDiff : ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2 := by
    intro hEq
    rcases mul_eq_zero.mp hup_m with hp0 | hp1
    · have hm0 : F.u0m 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [← hEq, hp0, norm_zero, zero_pow (by norm_num)]))
      have hp1n : ‖F.u0p 1‖ = 1 := by
        have : ‖F.u0p 1‖ ^ 2 = 1 := by rw [hp0, norm_zero, zero_pow (by norm_num), zero_add] at hUp; exact hUp
        nlinarith [norm_nonneg (F.u0p 1)]
      have hm1n : ‖F.u0m 1‖ = 1 := by
        have : ‖F.u0m 1‖ ^ 2 = 1 := by rw [hm0, norm_zero, zero_pow (by norm_num), zero_add] at hUm; exact hUm
        nlinarith [norm_nonneg (F.u0m 1)]
      have : ‖vecIP F.u0p F.u0m‖ = 1 := by simp [vecIP, Fin.sum_univ_two, hp0, hm0, hp1n, hm1n]
      linarith
    · have hp0n : ‖F.u0p 0‖ = 1 := by
        have : ‖F.u0p 0‖ ^ 2 = 1 := by rw [hp1, norm_zero, zero_pow (by norm_num), add_zero] at hUp; exact hUp
        nlinarith [norm_nonneg (F.u0p 0)]
      have hm0n : ‖F.u0m 0‖ = 1 := by
        have : ‖F.u0m 0‖ ^ 2 = 1 := by rw [← hEq, hp0n, one_pow]
        nlinarith [norm_nonneg (F.u0m 0)]
      have hm1 : F.u0m 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        have : ‖F.u0m 0‖ ^ 2 = 1 := by rw [hm0n, one_pow]
        linarith))
      have : ‖vecIP F.u0p F.u0m‖ = 1 := by simp [vecIP, Fin.sum_univ_two, hp1, hm1, hp0n, hm0n]
      linarith
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hDiff) (by norm_num))) hG0ij

/-- **Site-`A` 6-Word Group Closure Theorem (`siteA_passive_mul_active_isSectorMonomial`):**
If `g0` (`localLiftA g0 ∈ ctx.G`) is `IsSectorMonomialABPerm P`, and EVERY active site-`A` gate in
`ctx.G` is `IsSectorMonomialABPerm P`, then ANY gate `g` (`localLiftA g ∈ ctx.G`) satisfying
`HasActiveSixWordClosure g g0` is AUTOMATICALLY `IsSectorMonomialABPerm P (localLiftA g)`! -/
theorem siteA_passive_mul_active_isSectorMonomial
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg0 : localLiftA g0 ∈ ctx.G)
    (hMono0 : IsSectorMonomialABPerm P (localLiftA g0))
    (hAllAct : ∀ x, localLiftA x ∈ ctx.G → ¬ IsPassiveColSlice x 0 →
      IsSectorMonomialABPerm P (localLiftA x))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hSix : HasActiveSixWordClosure g g0) :
    IsSectorMonomialABPerm P (localLiftA g) := by
  have hg0_u := ctx.hG_unit _ hg0
  have hg_adj : localLiftA gᴴ ∈ ctx.G := by rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hgg0_mem : localLiftA (g * g0) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg _ hg0
  have hg0g_mem : localLiftA (g0 * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg0 _ hg
  have hghg0_mem : localLiftA (gᴴ * g0) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg_adj _ hg0
  have hg0gh_mem : localLiftA (g0 * gᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]; exact ctx.hG_mul _ hg0 _ hg_adj
  have hMono0_adj : IsSectorMonomialABPerm P (localLiftA g0)ᴴ :=
    isSectorMonomialABPerm_conjTranspose P hPherm _ hMono0
  have hFromLeft : IsSectorMonomialABPerm P (localLiftA (g * g0)) →
      IsSectorMonomialABPerm P (localLiftA g) := fun hM => by
    have hEq : localLiftA g = localLiftA (g * g0) * (localLiftA g0)ᴴ := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, Matrix.mul_assoc, hg0_u.2, Matrix.mul_one]
    rw [hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hM hMono0_adj
  have hFromRight : IsSectorMonomialABPerm P (localLiftA (g0 * g)) →
      IsSectorMonomialABPerm P (localLiftA g) := fun hM => by
    have hEq : localLiftA g = (localLiftA g0)ᴴ * localLiftA (g0 * g) := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, ← Matrix.mul_assoc, hg0_u.1, Matrix.one_mul]
    rw [hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hMono0_adj hM
  rcases hSix with h1 | h2 | h3 | h4 | h5 | h6
  · exact hFromLeft (hAllAct (g * g0) hgg0_mem h1)
  · exact hFromRight (hAllAct (g0 * g) hg0g_mem h2)
  · have hM := hAllAct (gᴴ * g0) hghg0_mem h3
    have hEq : localLiftA gᴴ = localLiftA (gᴴ * g0) * (localLiftA g0)ᴴ := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, Matrix.mul_assoc, hg0_u.2, Matrix.mul_one]
    have hMgH : IsSectorMonomialABPerm P (localLiftA g)ᴴ := by
      rw [localLiftA_conjTranspose, hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hM hMono0_adj
    simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hMgH
  · have hM := hAllAct (g0 * gᴴ) hg0gh_mem h4
    have hEq : localLiftA gᴴ = (localLiftA g0)ᴴ * localLiftA (g0 * gᴴ) := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, ← Matrix.mul_assoc, hg0_u.1, Matrix.one_mul]
    have hMgH : IsSectorMonomialABPerm P (localLiftA g)ᴴ := by
      rw [localLiftA_conjTranspose, hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hMono0_adj hM
    simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hMgH
  · have hMem : localLiftA (g * g0)ᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hgg0_mem
    have hM := hAllAct (g * g0)ᴴ hMem h5
    rw [← localLiftA_conjTranspose] at hM
    exact hFromLeft (by simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hM)
  · have hMem : localLiftA (g0 * g)ᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]; exact ctx.hG_adj _ hg0g_mem
    have hM := hAllAct (g0 * g)ᴴ hMem h6
    rw [← localLiftA_conjTranspose] at hM
    exact hFromRight (by simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hM)

/-- **Site-`B` 6-Word Group Closure Theorem (`siteB_passive_mul_active_isSectorMonomial`):** -/
theorem siteB_passive_mul_active_isSectorMonomial
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (h0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh0 : localLiftB h0 ∈ ctx.G)
    (hMono0 : IsSectorMonomialABPerm P (localLiftB h0))
    (hAllAct : ∀ x, localLiftB x ∈ ctx.G → ¬ IsPassiveColSlice x 0 →
      IsSectorMonomialABPerm P (localLiftB x))
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (hSix : HasActiveSixWordClosure h h0) :
    IsSectorMonomialABPerm P (localLiftB h) := by
  have hh0_u := ctx.hG_unit _ hh0
  have hh_adj : localLiftB hᴴ ∈ ctx.G := by rw [← localLiftB_conjTranspose]; exact ctx.hG_adj _ hh
  have hhh0_mem : localLiftB (h * h0) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh _ hh0
  have hh0h_mem : localLiftB (h0 * h) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh0 _ hh
  have hhhh0_mem : localLiftB (hᴴ * h0) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh_adj _ hh0
  have hh0hh_mem : localLiftB (h0 * hᴴ) ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]; exact ctx.hG_mul _ hh0 _ hh_adj
  have hMono0_adj : IsSectorMonomialABPerm P (localLiftB h0)ᴴ :=
    isSectorMonomialABPerm_conjTranspose P hPherm _ hMono0
  have hFromLeft : IsSectorMonomialABPerm P (localLiftB (h * h0)) →
      IsSectorMonomialABPerm P (localLiftB h) := fun hM => by
    have hEq : localLiftB h = localLiftB (h * h0) * (localLiftB h0)ᴴ := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul, Matrix.mul_assoc, hh0_u.2, Matrix.mul_one]
    rw [hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hM hMono0_adj
  have hFromRight : IsSectorMonomialABPerm P (localLiftB (h0 * h)) →
      IsSectorMonomialABPerm P (localLiftB h) := fun hM => by
    have hEq : localLiftB h = (localLiftB h0)ᴴ * localLiftB (h0 * h) := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul, ← Matrix.mul_assoc, hh0_u.1, Matrix.one_mul]
    rw [hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hMono0_adj hM
  rcases hSix with h1 | h2 | h3 | h4 | h5 | h6
  · exact hFromLeft (hAllAct (h * h0) hhh0_mem h1)
  · exact hFromRight (hAllAct (h0 * h) hh0h_mem h2)
  · have hM := hAllAct (hᴴ * h0) hhhh0_mem h3
    have hEq : localLiftB hᴴ = localLiftB (hᴴ * h0) * (localLiftB h0)ᴴ := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul, Matrix.mul_assoc, hh0_u.2, Matrix.mul_one]
    have hMhH : IsSectorMonomialABPerm P (localLiftB h)ᴴ := by
      rw [localLiftB_conjTranspose, hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hM hMono0_adj
    simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hMhH
  · have hM := hAllAct (h0 * hᴴ) hh0hh_mem h4
    have hEq : localLiftB hᴴ = (localLiftB h0)ᴴ * localLiftB (h0 * hᴴ) := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul, ← Matrix.mul_assoc, hh0_u.1, Matrix.one_mul]
    have hMhH : IsSectorMonomialABPerm P (localLiftB h)ᴴ := by
      rw [localLiftB_conjTranspose, hEq]; exact isSectorMonomialABPerm_mul P hPidem hPorth _ _ hMono0_adj hM
    simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hMhH
  · have hMem : localLiftB (h * h0)ᴴ ∈ ctx.G := by
      rw [← localLiftB_conjTranspose]; exact ctx.hG_adj _ hhh0_mem
    have hM := hAllAct (h * h0)ᴴ hMem h5
    rw [← localLiftB_conjTranspose] at hM
    exact hFromLeft (by simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hM)
  · have hMem : localLiftB (h0 * h)ᴴ ∈ ctx.G := by
      rw [← localLiftB_conjTranspose]; exact ctx.hG_adj _ hh0h_mem
    have hM := hAllAct (h0 * h)ᴴ hMem h6
    rw [← localLiftB_conjTranspose] at hM
    exact hFromRight (by simpa [Matrix.conjTranspose_conjTranspose] using
      isSectorMonomialABPerm_conjTranspose P hPherm _ hM)

/-- **Active Site-`A` Kills Every Non-`Z` Product-Local Gate (`active_siteA_kills_nonZ_productLocal`):**
Directly discharges `countermodel_passive_not_preservesZ_hadA` (`Had_A ⊗ I_M`) WITHOUT `hPassPresA`!
Whenever site `A` has an active anchor `g0` and all active site-`A` gates are `IsSectorMonomialABPerm P`
(with `P 0 + P 1 = 1`), EVERY product-local gate `g = U ⊗ₖ V` in `ctx.G` MUST satisfy `PreservesZOnA g`! -/
theorem active_siteA_kills_nonZ_productLocal
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (hPsum : P 0 + P 1 = 1)
    (g0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg0 : localLiftA g0 ∈ ctx.G) (hAct0 : ¬ IsPassiveColSlice g0 0)
    (hAllAct : ∀ x, localLiftA x ∈ ctx.G → ¬ IsPassiveColSlice x 0 →
      IsSectorMonomialABPerm P (localLiftA x))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (hProd : IsProductLocalA g) :
    PreservesZOnA g := by
  have hg_l : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hMono : IsSectorMonomialABPerm P (localLiftA g) :=
    siteA_passive_mul_active_isSectorMonomial ctx P hPherm hPidem hPorth g0 hg0
      (hAllAct g0 hg0 hAct0) hAllAct g hg
      (productLocal_hasActiveSixWordClosure g g0 hProd hg_l hAct0)
  obtain ⟨U, V, rfl⟩ := hProd
  obtain ⟨c, hc_ne, _, hVV⟩ := productLocal_unitary_factors U V hg_l
  obtain ⟨πA, πB, σ, W, hE⟩ := hMono
  have hPs0 : ∃ s0 : Qubit, P s0 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    have h0 : (1 : CMatrix (Qubit × B) (Qubit × B)) = 0 := by
      rw [← hPsum, hAll0 0, hAll0 1, add_zero]
    have := congrFun (congrFun h0 (Classical.arbitrary _)) (Classical.arbitrary _)
    simp at this
  obtain ⟨s0, hs0_ne⟩ := hPs0
  have hVPs0_ne : V * P s0 ≠ 0 := by
    intro h0
    have h1 : Vᴴ * (V * P s0) = 0 := by rw [h0, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, hVV, Matrix.smul_mul, Matrix.one_mul] at h1
    have h2 : c • (c⁻¹ • P s0) = 0 := by rw [h1, smul_zero]
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul] at h2
    exact hs0_ne h2
  have hExEntry : ∃ m' m : Qubit × B, (V * P s0) m' m ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    exact hVPs0_ne (by ext m' m; exact hAll0 m' m)
  obtain ⟨m', m, hm_ne⟩ := hExEntry
  refine ⟨πA s0, ?_⟩
  intro a' a m1 m2 ha
  have hSum : (∑ x : Qubit × B, localLiftA (U ⊗ₖ V) ((a', 0), m') ((a, 0), x) * P s0 x m) = 0 := by
    have hRHS : (∑ x : Qubit × B,
        (∑ s : Qubit, if a' = πA s a ∧ (0 : Qubit) = πB s 0 then
          (P (σ s) * W a 0 s * P s) m' x else 0) * P s0 x m) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro s _
      by_cases hs : s = s0
      · subst hs; apply Finset.sum_eq_zero; intro x _; simp [ha]
      · by_cases hc : a' = πA s a ∧ (0 : Qubit) = πB s 0
        · simp_rw [if_pos hc]
          change ((P (σ s) * W a 0 s * P s) * P s0) m' m = 0
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPorth s s0 hs, Matrix.mul_zero, Matrix.mul_zero,
            Matrix.zero_apply]
        · apply Finset.sum_eq_zero; intro x _; simp [hc]
    rw [← hRHS]
    refine Finset.sum_congr rfl fun x _ => by rw [hE a' 0 m' a 0 x]
  have hLHS : (∑ x : Qubit × B, localLiftA (U ⊗ₖ V) ((a', 0), m') ((a, 0), x) * P s0 x m) =
      U a' a * (V * P s0) m' m := by
    simp [localLiftA, agLayout, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS] at hSum
  have hU0 : U a' a = 0 := (mul_eq_zero.mp hSum).resolve_right hm_ne
  simp [Matrix.kroneckerMap_apply, hU0]

/-- **Active Site-`B` Kills Every Non-`Z` Product-Local Gate (`active_siteB_kills_nonZ_productLocal`):** -/
theorem active_siteB_kills_nonZ_productLocal
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (P : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hPherm : ∀ s, (P s)ᴴ = P s)
    (hPidem : ∀ s, P s * P s = P s)
    (hPorth : ∀ s t, s ≠ t → P s * P t = 0)
    (hPsum : P 0 + P 1 = 1)
    (h0 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh0 : localLiftB h0 ∈ ctx.G) (hAct0 : ¬ IsPassiveColSlice h0 0)
    (hAllAct : ∀ x, localLiftB x ∈ ctx.G → ¬ IsPassiveColSlice x 0 →
      IsSectorMonomialABPerm P (localLiftB x))
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (hProd : IsProductLocalA h) :
    PreservesZOnA h := by
  have hh_l : hᴴ * h = 1 := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
  have hMono : IsSectorMonomialABPerm P (localLiftB h) :=
    siteB_passive_mul_active_isSectorMonomial ctx P hPherm hPidem hPorth h0 hh0
      (hAllAct h0 hh0 hAct0) hAllAct h hh
      (productLocal_hasActiveSixWordClosure h h0 hProd hh_l hAct0)
  obtain ⟨U, V, rfl⟩ := hProd
  obtain ⟨c, hc_ne, _, hVV⟩ := productLocal_unitary_factors U V hh_l
  obtain ⟨πA, πB, σ, W, hE⟩ := hMono
  have hPs0 : ∃ s0 : Qubit, P s0 ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    have h0 : (1 : CMatrix (Qubit × B) (Qubit × B)) = 0 := by
      rw [← hPsum, hAll0 0, hAll0 1, add_zero]
    have := congrFun (congrFun h0 (Classical.arbitrary _)) (Classical.arbitrary _)
    simp at this
  obtain ⟨s0, hs0_ne⟩ := hPs0
  have hVPs0_ne : V * P s0 ≠ 0 := by
    intro h0
    have h1 : Vᴴ * (V * P s0) = 0 := by rw [h0, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, hVV, Matrix.smul_mul, Matrix.one_mul] at h1
    have h2 : c • (c⁻¹ • P s0) = 0 := by rw [h1, smul_zero]
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul] at h2
    exact hs0_ne h2
  have hExEntry : ∃ m' m : Qubit × B, (V * P s0) m' m ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    exact hVPs0_ne (by ext m' m; exact hAll0 m' m)
  obtain ⟨m', m, hm_ne⟩ := hExEntry
  refine ⟨πB s0, ?_⟩
  intro b' b m1 m2 hb
  have hSum : (∑ x : Qubit × B, localLiftB (U ⊗ₖ V) ((0, b'), m') ((0, b), x) * P s0 x m) = 0 := by
    have hRHS : (∑ x : Qubit × B,
        (∑ s : Qubit, if (0 : Qubit) = πA s 0 ∧ b' = πB s b then
          (P (σ s) * W 0 b s * P s) m' x else 0) * P s0 x m) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro s _
      by_cases hs : s = s0
      · subst hs; apply Finset.sum_eq_zero; intro x _; simp [hb]
      · by_cases hc : (0 : Qubit) = πA s 0 ∧ b' = πB s b
        · simp_rw [if_pos hc]
          change ((P (σ s) * W 0 b s * P s) * P s0) m' m = 0
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPorth s s0 hs, Matrix.mul_zero, Matrix.mul_zero,
            Matrix.zero_apply]
        · apply Finset.sum_eq_zero; intro x _; simp [hc]
    rw [← hRHS]
    refine Finset.sum_congr rfl fun x _ => by rw [hE 0 b' m' 0 b x]
  have hLHS : (∑ x : Qubit × B, localLiftB (U ⊗ₖ V) ((0, b'), m') ((0, b), x) * P s0 x m) =
      U b' b * (V * P s0) m' m := by
    simp [localLiftB, bgLayout, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hLHS] at hSum
  have hU0 : U b' b = 0 := (mul_eq_zero.mp hSum).resolve_right hm_ne
  simp [Matrix.kroneckerMap_apply, hU0]

/-- **Two-Site Mediator-Diagonal Passive Distance-2 Rigidity (`siteA_twoSite_diag_passive_dist2_eq`):**
Directly from `twoSite_phiB_extract`, for ANY mediator-diagonal site-`A` gate
`g (a', m') (a, m) = if m' = m then U m a' a else 0` in `ctx.G` and ANY active site-`B` gate `h`
with `GtB = diag(dB) + γB • H` (`γB ≠ 0`, `Fh.Wᴴ * GtB * Fh.W = σ • GtB`),
for EVERY distance-2 pair `j1 ~ i ~ j2` (`H i j1 ≠ 0 ∧ H i j2 ≠ 0`) and EVERY `r : Qubit`:
`(w(0,0) - σ w(0,1)) * U j1 r 0 = (w(0,0) - σ w(0,1)) * U j2 r 0` AND
`(w(1,0) - σ w(1,1)) * U j1 r 1 = (w(1,0) - σ w(1,1)) * U j2 r 1`! -/
theorem siteA_twoSite_diag_passive_dist2_eq
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hg_diag : ∀ a' a m' m, g (a', m') (a, m) = if m' = m then U m a' a else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (dB : (Qubit × B) → ℂ) (γB : ℂ) (hγB : γB ≠ 0)
    (hGtB_herm : (Matrix.diagonal dB + γB • H).IsHermitian)
    (hGtB_sq : (Matrix.diagonal dB + γB • H) * (Matrix.diagonal dB + γB • H) = 1)
    (Fh : ActiveSliceFormGen (Matrix.diagonal dB + γB • H) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal dB + γB • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal dB + γB • H))
    (i j1 j2 : Qubit × B) (hH1 : H i j1 ≠ 0) (hH2 : H i j2 ≠ 0) (r : Qubit) :
    (((w (0, 0) - σ * w (0, 1) : ℝ) : ℂ) * U j1 r 0 =
      ((w (0, 0) - σ * w (0, 1) : ℝ) : ℂ) * U j2 r 0) ∧
    (((w (1, 0) - σ * w (1, 1) : ℝ) : ℂ) * U j1 r 1 =
      ((w (1, 0) - σ * w (1, 1) : ℝ) : ℂ) * U j2 r 1) := by
  let GtB := Matrix.diagonal dB + γB • H
  let x0 : ℂ := ((w (0, 0) - σ * w (0, 1) : ℝ) : ℂ)
  let x1 : ℂ := ((w (1, 0) - σ * w (1, 1) : ℝ) : ℂ)
  have hij1 : i ≠ j1 := fun h0 => hH1 (by rw [h0]; exact hDiag j1)
  have hij2 : i ≠ j2 := fun h0 => hH2 (by rw [h0]; exact hDiag j2)
  have hUi_unit : (U i)ᴴ * U i = 1 := by
    have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    ext a' a
    have h1 := congrFun (congrFun hgl (a', i)) (a, i)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true, hg_diag] at h1
    rw [Matrix.one_apply, ← h1]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [hm]
    · intro h0; exact absurd (Finset.mem_univ i) h0
  have hX0 : (w (0, 0) : ℂ) • GtB - (w (0, 1) : ℂ) • (Fh.Wᴴ * GtB * Fh.W) = x0 • GtB := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x0]; ring
  have hX1 : (w (1, 0) : ℂ) • GtB - (w (1, 1) : ℂ) • (Fh.Wᴴ * GtB * Fh.W) = x1 • GtB := by
    rw [hFhW, smul_smul, ← sub_smul]; congr 1; push_cast [x1]; ring
  have hEdgeConst : ∀ s : Qubit,
      star (U i s 0) * (x0 * U j1 r 0) + star (U i s 1) * (x1 * U j1 r 1) =
      star (U i s 0) * (x0 * U j2 r 0) + star (U i s 1) * (x1 * U j2 r 1) := by
    intro s
    have hL := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag g h hg hh GtB hGtB_herm
      hGtB_sq Fh hipB r s
    dsimp only at hL
    rw [hX0, hX1] at hL
    obtain ⟨d, lam, hM⟩ := hL
    have hBlk : ∀ r' a' : Qubit, gBlk g r' a' = Matrix.diagonal (fun m => U m r' a') := fun r' a' => by
      ext m1 m2
      by_cases hm : m1 = m2
      · subst hm; simp [gBlk, hg_diag]
      · simp [gBlk, hg_diag, hm]
    have hEval : ∀ j : Qubit × B, i ≠ j → H i j ≠ 0 →
        star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1) = lam * γB⁻¹ := by
      intro j hij hHij
      have h1 := congrFun (congrFun hM i) j
      simp only [hBlk, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply,
        Matrix.diagonal_apply, hij, ↓reduceIte, zero_add, smul_eq_mul, GtB] at h1
      have h2 : (star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1)) * (γB * H i j) =
          lam * H i j := by linear_combination h1
      have h3 : (star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1)) * γB = lam :=
        mul_right_cancel₀ hHij (by linear_combination h2)
      calc star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1)
          = ((star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1)) * γB) * γB⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hγB, mul_one]
        _ = lam * γB⁻¹ := by rw [h3]
    rw [hEval j1 hij1 hH1, hEval j2 hij2 hH2]
  have hProj : ∀ a : Qubit,
      ∑ s : Qubit, U i s a * (star (U i s 0) * (x0 * U j1 r 0) + star (U i s 1) * (x1 * U j1 r 1)) =
      ∑ s : Qubit, U i s a * (star (U i s 0) * (x0 * U j2 r 0) + star (U i s 1) * (x1 * U j2 r 1)) := by
    intro a; refine Finset.sum_congr rfl fun s _ => by rw [hEdgeConst s]
  have hOrtho : ∀ b a : Qubit, (∑ s : Qubit, U i s a * star (U i s b)) = if b = a then 1 else 0 := by
    intro b a
    have h := congrFun (congrFun hUi_unit b) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
    rw [← h]; refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hSimp : ∀ (j : Qubit × B) (a : Qubit),
      (∑ s : Qubit, U i s a * (star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1))) =
      if a = 0 then x0 * U j r 0 else x1 * U j r 1 := by
    intro j a
    have h1 : (∑ s : Qubit, U i s a * (star (U i s 0) * (x0 * U j r 0) + star (U i s 1) * (x1 * U j r 1))) =
        (∑ s : Qubit, U i s a * star (U i s 0)) * (x0 * U j r 0) +
        (∑ s : Qubit, U i s a * star (U i s 1)) * (x1 * U j r 1) := by
      simp only [Fin.sum_univ_two]; ring
    rw [h1, hOrtho 0 a, hOrtho 1 a]
    fin_cases a <;> simp
  constructor
  · have h0 := hProj 0; rw [hSimp j1 0, hSimp j2 0] at h0; exact h0
  · have h1 := hProj 1; rw [hSimp j1 1, hSimp j2 1] at h1; exact h1

/-- **Two-Site Mediator-Diagonal Passive Global Constancy on Connected Non-Bipartite `H`
(`siteA_twoSite_diag_passive_nonbipartite_const`):**
On ANY connected non-bipartite `H` (triangle `a-b-c-a`), if `x0 ≠ 0 ∧ x1 ≠ 0`, then ANY
mediator-diagonal site-`A` gate in `ctx.G` MUST have constant `U m = U m0` (hence `IsProductLocalA g`!) -/
theorem siteA_twoSite_diag_passive_nonbipartite_const
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hg_diag : ∀ a' a m' m, g (a', m') (a, m) = if m' = m then U m a' a else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (dB : (Qubit × B) → ℂ) (γB : ℂ) (hγB : γB ≠ 0)
    (hGtB_herm : (Matrix.diagonal dB + γB • H).IsHermitian)
    (hGtB_sq : (Matrix.diagonal dB + γB • H) * (Matrix.diagonal dB + γB • H) = 1)
    (Fh : ActiveSliceFormGen (Matrix.diagonal dB + γB • H) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal dB + γB • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal dB + γB • H))
    (hx0 : w (0, 0) - σ * w (0, 1) ≠ 0) (hx1 : w (1, 0) - σ * w (1, 1) ≠ 0) :
    (∀ m1 m2 : Qubit × B, U m1 = U m2) ∧ IsProductLocalA g := by
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hSym : ∀ u v : Qubit × B, H u v ≠ 0 → H v u ≠ 0 := by
    intro u v huv h0
    have h1 := congrFun (congrFun hH.eq u) v
    rw [Matrix.conjTranspose_apply, h0, star_zero] at h1
    exact huv h1.symm
  have hDist2 : ∀ i j1 j2 : Qubit × B, H i j1 ≠ 0 → H i j2 ≠ 0 → U j1 = U j2 := by
    intro i j1 j2 h1 h2
    ext r col
    have hEq := siteA_twoSite_diag_passive_dist2_eq ctx H hDiag hNe hKern w hω_diag g hg U hg_diag
      h hh dB γB hγB hGtB_herm hGtB_sq Fh hipB σ hFhW i j1 j2 h1 h2 r
    fin_cases col
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx0) hEq.1
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx1) hEq.2
  -- Triangle `a ~ b ~ c ~ a` collapses `U a = U b`, then induction along `graphReach H a x`
  -- proves `U x = U a ∧ (∀ y, H x y ≠ 0 → U y = U a)` for EVERY vertex `x`!
  have hUab : U a = U b := hDist2 c a b hca (hSym b c hbc)
  have hReach : ∀ x : Qubit × B, graphReach H a x → U x = U a ∧ (∀ y, H x y ≠ 0 → U y = U a) := by
    intro x hrx
    induction hrx with
    | refl =>
      refine ⟨rfl, fun y hay => ?_⟩
      exact (hDist2 a b y hab hay).symm.trans hUab.symm
    | @tail u z _ huz ih =>
      refine ⟨ih.2 z huz.2, fun w hzw => ?_⟩
      exact (hDist2 z u w (hSym u z huz.2) hzw).symm.trans ih.1
  have hConst : ∀ m1 m2 : Qubit × B, U m1 = U m2 := fun m1 m2 =>
    (hReach m1 (hConn a m1)).1.trans (hReach m2 (hConn a m2)).1.symm
  refine ⟨hConst, U a, (1 : CMatrix (Qubit × B) (Qubit × B)), ?_⟩
  ext ⟨a', m'⟩ ⟨a1, m1⟩
  by_cases hm : m' = m1
  · subst hm; simp [hg_diag, Matrix.kroneckerMap_apply, hConst m' a]
  · simp [hg_diag, hm, Matrix.kroneckerMap_apply]

/-- **Two-Site Direct Kill of `Had_A ⊗ |m0⟩⟨m0| + I_A ⊗ (1 - |m0⟩⟨m0|)`
(`siteA_twoSite_diag_passive_kills_had0_I123`):**
For **EVERY** rank-2 Type-I `ω` (ZERO condition on `x0 ≠ 0 ∧ x1 ≠ 0`!), NO mediator-diagonal gate
in `ctx.G` can have `U m0 0 1 ≠ 0 ∧ U m0 1 0 ≠ 0` (e.g. `Had_A`) and `U m1 = 1` at a distance-2
pair `m0 ~ v ~ m1` whenever site `B` has ANY active gate `h` (`GtB = diag(dB) + γB • H`)! -/
theorem siteA_twoSite_diag_passive_kills_had0_I123
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0)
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
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hg_diag : ∀ a' a m' m, g (a', m') (a, m) = if m' = m then U m a' a else 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh : localLiftB h ∈ ctx.G)
    (dB : (Qubit × B) → ℂ) (γB : ℂ) (hγB : γB ≠ 0)
    (hGtB_herm : (Matrix.diagonal dB + γB • H).IsHermitian)
    (hGtB_sq : (Matrix.diagonal dB + γB • H) * (Matrix.diagonal dB + γB • H) = 1)
    (Fh : ActiveSliceFormGen (Matrix.diagonal dB + γB • H) h)
    (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hFhW : Fh.Wᴴ * (Matrix.diagonal dB + γB • H) * Fh.W = (σ : ℂ) • (Matrix.diagonal dB + γB • H))
    (v m0 m1 : Qubit × B) (hHv0 : H v m0 ≠ 0) (hHv1 : H v m1 ≠ 0)
    (hHad01 : U m0 0 1 ≠ 0) (hHad10 : U m0 1 0 ≠ 0)
    (hId1 : U m1 = 1) :
    False := by
  have hNe : H ≠ 0 := fun h0 => hHv0 (by rw [h0]; rfl)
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
  have hEq1 := (siteA_twoSite_diag_passive_dist2_eq ctx H hDiag hNe hKern w hω_diag g hg U hg_diag
    h hh dB γB hγB hGtB_herm hGtB_sq Fh hipB σ hFhW v m0 m1 hHv0 hHv1 1).1
  have hEq0 := (siteA_twoSite_diag_passive_dist2_eq ctx H hDiag hNe hKern w hω_diag g hg U hg_diag
    h hh dB γB hγB hGtB_herm hGtB_sq Fh hipB σ hFhW v m0 m1 hHv0 hHv1 0).2
  rw [hId1] at hEq1 hEq0
  simp only [Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0), mul_zero] at hEq1
  simp only [Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1), mul_zero] at hEq0
  rcases hx_ne with hx0 | hx1
  · exact hHad10 ((mul_eq_zero.mp hEq1).resolve_left (Complex.ofReal_ne_zero.mpr hx0))
  · exact hHad01 ((mul_eq_zero.mp hEq0).resolve_left (Complex.ofReal_ne_zero.mpr hx1))

end PassiveEliminationAndSixWordClosure

/-!
## Section 5: Upgraded Master Exports (`v2` Shifted Non-Bipartite & `v3` Connected 4-Vertex)

Replaces the passive hypothesis `hPassPresA / hPassPresB` on the active-active branch with the
strictly weaker 6-word group closure hypothesis `HasActiveSixWordClosure` (automatically satisfied
by ALL `PreservesZOnA` gates AND ALL `IsProductLocalA` gates such as `Had_A ⊗ I_M`), while closing
all-passive one-site branches via ALL THREE passive closures (`PreservesZOnA`, `IsProductLocalA`,
`IsMediatorDiag`)!
-/

section UpgradedMasterExportsV3

/-- **Upgraded 100% Literal-`ctx` Shifted Non-Bipartite Involution Master PPT Closure (`v2`):**
- Arbitrary finite mediator `Qubit × B` (ZERO `Fintype.card = 4`, ZERO `H^2 = 1`, ZERO `hActA/B`).
- Replaces `hPassPresA / hPassPresB` on the active-active branch with 6-word group closure
  (`HasActiveSixWordClosure`, automatically satisfied by all `PreservesZOnA` and `IsProductLocalA`
  gates including `Had_A ⊗ I_M`).
- Closes all-passive one-site branches via `PreservesZOnA`, `IsProductLocalA`, OR `IsMediatorDiag`. -/
theorem ctx_nonbipartite_shifted_involution_literal_ppt_v2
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
      (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
      (∀ g, localLiftA g ∈ ctx.G → IsProductLocalA g) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
      (∀ h, localLiftB h ∈ ctx.G → IsProductLocalA h) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaA : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let G0 := Matrix.diagonal d0 + γ0 • H
  let P := invSectorP G0
  have hNe : H ≠ 0 := fun h0 => hab (by rw [h0]; rfl)
  have hω_psd : IsPSDProductSum ctx.ω.matrix := by
    rw [hω_diag]; exact isPSDProductSum_diagonal_nonneg w hw
  have hωZA : ∀ a1 a2 b1 b2 : Qubit, a1 ≠ a2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 ha; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => ha (congrArg Prod.fst h0)
    simp [hne]
  have hωZB : ∀ a1 a2 b1 b2 : Qubit, b1 ≠ b2 → ctx.ω.matrix (a1, b1) (a2, b2) = 0 := by
    intro a1 a2 b1 b2 hb; rw [hω_diag, Matrix.diagonal_apply]
    have hne : (a1, b1) ≠ (a2, b2) := fun h0 => hb (congrArg Prod.snd h0)
    simp [hne]
  by_cases hAllPassA : ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0
  · rcases hOneSitePassA hAllPassA with hPres | hProd | ⟨hDA, hDB⟩
    · exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
        (fun g hg => hPres g (hMem (.siteA g) hg)) ρM hρM
    · exact oneSite_productLocalA_ppt ctx.ω.matrix hω_psd word
        (fun g hg => hProd g (hMem (.siteA g) hg)) ρM hρM
    · exact classical_mediator_controlled_ppt ctx.ω.matrix hω_psd word
        (fun g hg => hDA g (hMem (.siteA g) hg))
        (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
  · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
    · rcases hOneSitePassB hAllPassB with hPres | hProd | ⟨hDA, hDB⟩
      · exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt ctx.ω.matrix ctx.ω.positive
          hωZB word (fun h hh => hPres h (hMem (.siteB h) hh)) ρM hρM
      · exact oneSite_productLocalB_ppt ctx.ω.matrix hω_psd word
          (fun h hh => hProd h (hMem (.siteB h) hh)) ρM hρM
      · exact classical_mediator_controlled_ppt ctx.ω.matrix hω_psd word
          (fun g hg => hDA g (hMem (.siteA g) hg))
          (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
    · push_neg at hAllPassA hAllPassB
      obtain ⟨g0, hg0_mem, hg0_act⟩ := hAllPassA
      obtain ⟨h0, hh0_mem, hh0_act⟩ := hAllPassB
      obtain ⟨_, hIndepB, hω_r2B, ⟨hq0, hq1, hqSum⟩, hMargB, _⟩ :=
        r2_typeI_diag_siteB_auto ctx.ω.matrix w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hpSum hMargA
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
        obtain ⟨F, hV0_sym, hWh_Pp, hWh_Pm, hup_m, hum_m⟩ := nonbipartite_shifted_alpha_monomial
          H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm g hgl hgr
          hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L p0 p1 hp0 hp1 hpSum hPop hAct0 (hNoBetaA g hg)
        exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteA G0 hG0_herm hG0_sq g F
          hV0_sym hWh_Pp hWh_Pm hup_m hum_m
      have hAllActB : ∀ h, localLiftB h ∈ ctx.G → ¬ IsPassiveColSlice h 0 →
          IsSectorMonomialABPerm P (localLiftB h) := by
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
        obtain ⟨F, hV0_sym, hWh_Pp, hWh_Pm, hup_m, hum_m⟩ := nonbipartite_shifted_alpha_monomial
          H hH hDiag hConn a b c hab hbc hca d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm h hhl hhr
          hGram0 hGram1 hAdj00 hAdj10.1 hAdj10.2 hSq00_L (w (0, 0) + w (1, 0)) (w (0, 1) + w (1, 1))
          hq0 hq1 hqSum hPop hAct0 (hNoBetaB h hh)
        exact activeSliceFormGen_monomial_to_isSectorMonomialABPerm_siteB G0 hG0_herm hG0_sq h F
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
      apply signedC4_all_structI_arbitrary_depth_ppt P (invSectorP_herm G0 hG0_herm)
        (invSectorP_orth G0 hG0_sq) _ _ w hw ρM hρM
      apply isSectorMonomialAB_list_prod P (invSectorP_idem G0 hG0_sq)
        (invSectorP_orth G0 hG0_sq) (invSectorP_sum G0)
      intro W hW
      rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
      have hl' : l ∈ word := List.mem_reverse.mp hl
      cases l with
      | siteA g => exact (hAllMonoA g (hMem (.siteA g) hl')).toAB
      | siteB h => exact (hAllMonoB h (hMem (.siteB h) hl')).toAB

/-- Direct `not_gie` return of `ctx_nonbipartite_shifted_involution_literal_ppt_v2`. -/
theorem ctx_nonbipartite_shifted_involution_literal_not_gie_v2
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
      (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
      (∀ g, localLiftA g ∈ ctx.G → IsProductLocalA g) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
      (∀ h, localLiftB h ∈ ctx.G → IsProductLocalA h) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaA : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen (Matrix.diagonal d0 + γ0 • H) h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut, ← hT]
  exact ctx_nonbipartite_shifted_involution_literal_ppt_v2 ctx H hH hDiag hConn a b c hab hbc hca
    d0 γ0 hγ0 hG0_herm hG0_sq hTrPp hTrPm hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1
    hpSum hMargA word hMem ρM hρM hOneSitePassA hOneSitePassB hSixWordA hSixWordB hNoBetaA hNoBetaB

/-- **Upgraded Connected 4-Vertex Involution Master PPT Closure (`ctx_connected_4vertex_involution_r2_typeI_ppt_v3`):**
Upgrades `FourVertexClose`'s `ctx_connected_4vertex_involution_r2_typeI_ppt_upgraded` across BOTH
branches (bipartite weighted signed-`C_4` AND non-bipartite triangle) by:
- **COMPLETELY DROPPING `hPassPresA / hPassPresB` on the active-active branch**, replacing it with
  the strictly weaker 6-word closure hypothesis `HasActiveSixWordClosure` (automatically satisfied by
  ALL `PreservesZOnA` AND ALL `IsProductLocalA` gates including `Had_A ⊗ I_M`!).
- Closing all-passive one-site branches via ANY of `PreservesZOnA`, `IsProductLocalA`, or `IsMediatorDiag`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_ppt_v3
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
      (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
      (∀ g, localLiftA g ∈ ctx.G → IsProductLocalA g) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
      (∀ h, localLiftB h ∈ ctx.G → IsProductLocalA h) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaA_tri : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen H g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB_tri : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen H h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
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
  have hω_psd : IsPSDProductSum ctx.ω.matrix := by
    rw [hω_diag]; exact isPSDProductSum_diagonal_nonneg w hw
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
    · rcases hOneSitePassA hAllPassA with hPres | hProd | ⟨hDA, hDB⟩
      · exact oneSite_Z_invariance_ppt ctx.ω.matrix ctx.ω.positive hωZA word
          (fun g hg => hPres g (hMem (.siteA g) hg)) ρM hρM
      · exact oneSite_productLocalA_ppt ctx.ω.matrix hω_psd word
          (fun g hg => hProd g (hMem (.siteA g) hg)) ρM hρM
      · exact classical_mediator_controlled_ppt ctx.ω.matrix hω_psd word
          (fun g hg => hDA g (hMem (.siteA g) hg))
          (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
    · by_cases hAllPassB : ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0
      · rcases hOneSitePassB hAllPassB with hPres | hProd | ⟨hDA, hDB⟩
        · exact signedC4_interleaved_structI_II_oneSite_arbitrary_depth_ppt ctx.ω.matrix ctx.ω.positive
            hωZB word (fun h hh => hPres h (hMem (.siteB h) hh)) ρM hρM
        · exact oneSite_productLocalB_ppt ctx.ω.matrix hω_psd word
            (fun h hh => hProd h (hMem (.siteB h) hh)) ρM hρM
        · exact classical_mediator_controlled_ppt ctx.ω.matrix hω_psd word
            (fun g hg => hDA g (hMem (.siteA g) hg))
            (fun h hh => hDB h (hMem (.siteB h) hh)) ρM hρM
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
            h0 hh0_mem hh0_act (hNoBetaB_G G h0 hh0_mem)
        have hLock0 : ct0 * stB0 - st0 * ctB0 = 0 :=
          ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h0
            hg0_mem hh0_mem ct0 st0 ctB0 stB0 hct0 hst0_ne hctB0 Fg0 hGt0
            (hNoBetaA_G G g0 hg0_mem Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
            Fh0 hGtB0 (hNoBetaB_G G h0 hh0_mem Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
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
              h hh hAct (hNoBetaB_G G h hh)
          have hLock : ct0 * sth - st0 * cth = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g0 h
              hg0_mem hh ct0 st0 cth sth hct0 hst0_ne hcth Fg0 hGt0
              (hNoBetaA_G G g0 hg0_mem Fg0) hV0_sym0 hWh0_Pp hWh0_Pm hu0p_m hu0m_m hNoScalP0 hNoScalM0
              Fh hGth (hNoBetaB_G G h hh Fh) hWh_Pp hWh_Pm hup_m hum_m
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
              hω_r2 p0 p1 hp0 hp1 hpSum hMargA g hg hAct (hNoBetaA_G G g hg)
          have hLock_g : ctg * stB0 - stg * ctB0 = 0 :=
            ctx_weightedSignedC4_cross_tilt_lock ctx H hDiag hNe G hKern w hω_diag hα_or g h0
              hg hh0_mem ctg stg ctB0 stB0 hctg hstg_ne hctB0 Fg hGtg
              (hNoBetaA_G G g hg Fg) hV_sym hWh_Pp hWh_Pm hup_m hum_m hNoScalP hNoScalM
              Fh0 hGtB0 (hNoBetaB_G G h0 hh0_mem Fh0) hWhB0_Pp hWhB0_Pm huB0p_m huB0m_m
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
        apply signedC4_all_structI_arbitrary_depth_ppt P hP_herm hP_orth _ _ w hw ρM hρM
        apply isSectorMonomialAB_list_prod P hP_idem hP_orth hP_sum
        intro W hW
        rcases List.mem_map.mp hW with ⟨l, hl, rfl⟩
        have hl' : l ∈ word := List.mem_reverse.mp hl
        cases l with
        | siteA g => exact (hAllMonoA g (hMem (.siteA g) hl')).toAB
        | siteB h => exact (hAllMonoB h (hMem (.siteB h) hl')).toAB
  · -- Non-bipartite 4-vertex triangle branch: apply `ctx_nonbipartite_shifted_involution_literal_ppt_v2`
    -- with `d0 = 0, γ0 = 1`, where `Tr(Pp) = Tr(Pm) = (4 ± 0)/2 = 2`!
    have hG0_eq : Matrix.diagonal (fun _ : Qubit × B => (0 : ℂ)) + (1 : ℂ) • H = H := by
      simp [Matrix.diagonal_zero]
    have hTrH : Matrix.trace H = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hDiag]
    have hTr1 : Matrix.trace (1 : CMatrix (Qubit × B) (Qubit × B)) = (4 : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, hCard]
    have hTrPp : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 0)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_add, Matrix.trace_smul, hTr1, hTrH]; norm_num
    have hTrPm : (2 : ℝ) ≤ (Matrix.trace (invSectorP (Matrix.diagonal (fun _ => (0 : ℂ)) + (1 : ℂ) • H) 1)).re := by
      rw [hG0_eq]; simp [invSectorP, Matrix.trace_sub, Matrix.trace_smul, hTr1, hTrH]; norm_num
    exact ctx_nonbipartite_shifted_involution_literal_ppt_v2 ctx H hHerm hDiag hConn a b c
      hab hbc hca (fun _ => 0) 1 one_ne_zero (by rwa [hG0_eq]) (by rwa [hG0_eq]) hTrPp hTrPm
      hKern w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
      hOneSitePassA hOneSitePassB hSixWordA hSixWordB
      (fun g hg F =>
        hNoBetaA_tri g hg
          { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
            W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
            u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
            hBlk0 := fun a' => by simpa only [hG0_eq] using F.hBlk0 a',
            hBlk1 := fun a' => by simpa only [hG0_eq] using F.hBlk1 a' })
      (fun h hh F =>
        hNoBetaB_tri h hh
          { V0 := F.V0, hV0_l := F.hV0_l, hV0_r := F.hV0_r,
            W := F.W, hW_l := F.hW_l, hW_r := F.hW_r,
            u0p := F.u0p, u0m := F.u0m, hu0p := F.hu0p, hu0m := F.hu0m,
            hBlk0 := fun a' => by simpa only [hG0_eq] using F.hBlk0 a',
            hBlk1 := fun a' => by simpa only [hG0_eq] using F.hBlk1 a' })

/-- Direct `not_gie` return of `ctx_connected_4vertex_involution_r2_typeI_ppt_v3`. -/
theorem ctx_connected_4vertex_involution_r2_typeI_not_gie_v3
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
      (∀ g, localLiftA g ∈ ctx.G → PreservesZOnA g) ∨
      (∀ g, localLiftA g ∈ ctx.G → IsProductLocalA g) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hOneSitePassB : (∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0) →
      (∀ h, localLiftB h ∈ ctx.G → PreservesZOnA h) ∨
      (∀ h, localLiftB h ∈ ctx.G → IsProductLocalA h) ∨
      ((∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g) ∧
       (∀ h, localLiftB h ∈ ctx.G → IsMediatorDiag h)))
    (hSixWordA : ∀ g0, localLiftA g0 ∈ ctx.G → ¬ IsPassiveColSlice g0 0 →
      ∀ g, localLiftA g ∈ ctx.G → IsPassiveColSlice g 0 → HasActiveSixWordClosure g g0)
    (hSixWordB : ∀ h0, localLiftB h0 ∈ ctx.G → ¬ IsPassiveColSlice h0 0 →
      ∀ h, localLiftB h ∈ ctx.G → IsPassiveColSlice h 0 → HasActiveSixWordClosure h h0)
    (hNoBetaA_tri : ∀ g, localLiftA g ∈ ctx.G →
      ∀ F : ActiveSliceFormGen H g, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB_tri : ∀ h, localLiftB h ∈ ctx.G →
      ∀ F : ActiveSliceFormGen H h, ‖F.u0p 0‖ ^ 2 ≠ ‖F.u0m 0‖ ^ 2)
    (hNoBetaB_G : ∀ (G : WeightedSignedC4Gauge (Qubit × B) H)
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
  exact ctx_connected_4vertex_involution_r2_typeI_ppt_v3 ctx H hCard hHerm hDiag hSq hConn hKern
    w hw hω_diag B0 B1 hIndep hω_r2 p0 p1 hp0 hp1 hpSum hMargA word hMem ρM hρM
    hOneSitePassA hOneSitePassB hSixWordA hSixWordB hNoBetaA_tri hNoBetaB_tri hNoBetaB_G hNoBetaA_G

end UpgradedMasterExportsV3

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2ShiftedAndR2Close

