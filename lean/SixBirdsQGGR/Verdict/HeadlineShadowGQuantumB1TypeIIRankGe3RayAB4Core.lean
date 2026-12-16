import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayB2Step

/-!
# Cell-1 (`dim ker(ω) ≤ 1`) Automaton Core for `ColRayAB4` (`L0-Routing`, Topology Laws, `L3-Mono`)

Strictly additive child module on top of `HeadlineShadowGQuantumB1TypeIIRankGe3RayB2Step`.
Provides:
1. Pure `ℂ²` unit-vector & rank-1 outer-product rigidity helpers.
2. `ColRayAB4` / `RowRayAB4` structural laws (`ab4_row_to_colAB4`, `L0-Routing-V9(1)–(3)`
   `ab4_disjoint_pairA_align`, `ab4_col_supp_card_le_four`, `ab4_row_pairA_split`).
3. Universal `RayAB4` phase & 4th-column laws across all 4 topologies (`ab4_b_ring_lambda_eq_one`,
   `ab4_a_ring_mu_eq_one`, `ab4_closed_4x4_phases`).
4. Complete **`ab4_l3_mono`** (`L3-Mono`: all 4 `MonoA` rows preserve `ColRayAB4`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3RayAB4Core

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 6A: Pure `ℂ²` Unit-Vector & Rank-1 Outer-Product Rigidity Helpers -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma qubit_eq_one_sub_of_ne {a b : Qubit} (h : a ≠ b) : a = 1 - b := by
  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
  · exact (h rfl).elim
  · decide
  · decide
  · exact (h rfl).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_vec_ne_zero {v : Qubit → ℂ} (hv : ∑ i : Qubit, star (v i) * v i = 1) :
    ∃ i : Qubit, v i ≠ 0 := by
  by_contra hAll; push_neg at hAll
  simp [hAll] at hv

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_vec_eq_smul_of_outer_eq {u1 v1 u2 v2 : Qubit → ℂ}
    (hu1 : ∑ i : Qubit, star (u1 i) * u1 i = 1) (hv1 : ∑ i : Qubit, star (v1 i) * v1 i = 1)
    (_hu2 : ∑ i : Qubit, star (u2 i) * u2 i = 1) (hv2 : ∑ i : Qubit, star (v2 i) * v2 i = 1)
    (hEq : ∀ c1 c2 : Qubit, u1 c1 * star (v1 c2) = u2 c1 * star (v2 c2)) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ (∀ c : Qubit, u2 c = γ * u1 c) ∧ (∀ c : Qubit, v2 c = γ * v1 c) := by
  let γ : ℂ := ∑ j : Qubit, star (u1 j) * u2 j
  have hvEq : ∀ c : Qubit, star (v1 c) = γ * star (v2 c) := by
    intro c
    calc star (v1 c) = (∑ j : Qubit, star (u1 j) * u1 j) * star (v1 c) := by rw [hu1, one_mul]
      _ = ∑ j : Qubit, star (u1 j) * (u1 j * star (v1 c)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Qubit, star (u1 j) * (u2 j * star (v2 c)) := by simp_rw [hEq]
      _ = (∑ j : Qubit, star (u1 j) * u2 j) * star (v2 c) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  have hγ_norm_sq : star γ * γ = 1 := by
    have h1 : ∑ c : Qubit, star (v1 c) * v1 c = (γ * star γ) * (∑ c : Qubit, star (v2 c) * v2 c) := by
      calc ∑ c : Qubit, star (v1 c) * v1 c
          = ∑ c : Qubit, (γ * star (v2 c)) * star (γ * star (v2 c)) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have h := hvEq c; have hs := congrArg star h; simp only [star_star] at hs
              rw [h, hs]
        _ = (γ * star γ) * ∑ c : Qubit, star (v2 c) * v2 c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul', star_star]; ring
    rw [hv1, hv2, mul_one] at h1; linear_combination -h1
  have hγ_norm : ‖γ‖ = 1 := by
    have hRe := congrArg Complex.re hγ_norm_sq
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg γ]
  have hv2_eq : ∀ c : Qubit, v2 c = γ * v1 c := by
    intro c
    have hs := congrArg star (hvEq c)
    simp only [star_star, star_mul'] at hs
    have hMul := congrArg (fun x => γ * x) hs
    dsimp only at hMul
    rw [← mul_assoc, norm_one_mul_star hγ_norm, one_mul] at hMul
    exact hMul.symm
  have hu2_eq : ∀ c : Qubit, u2 c = γ * u1 c := by
    intro c
    calc u2 c = u2 c * (∑ j : Qubit, star (v2 j) * v2 j) := by rw [hv2, mul_one]
      _ = ∑ j : Qubit, (u2 c * star (v2 j)) * v2 j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Qubit, (u1 c * star (v1 j)) * (γ * v1 j) := by
            refine Finset.sum_congr rfl fun j _ => by rw [← hEq c j, hv2_eq j]
      _ = γ * u1 c * (∑ j : Qubit, star (v1 j) * v1 j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = γ * u1 c := by rw [hv1, mul_one]
  exact ⟨γ, hγ_norm, hu2_eq, hv2_eq⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_vec_eq_smul_of_proj_eq {u1 u2 : Qubit → ℂ}
    (hu1 : ∑ i : Qubit, star (u1 i) * u1 i = 1) (hu2 : ∑ i : Qubit, star (u2 i) * u2 i = 1)
    (hEq : ∀ c1 c2 : Qubit, u1 c1 * star (u1 c2) = u2 c1 * star (u2 c2)) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ c : Qubit, u2 c = γ * u1 c := by
  obtain ⟨γ, hγ, hu, _⟩ := unit_vec_eq_smul_of_outer_eq hu1 hu1 hu2 hu2 hEq
  exact ⟨γ, hγ, hu⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_orth_vec_eq_smul {u v1 v2 : Qubit → ℂ}
    (hu : ∑ i : Qubit, star (u i) * u i = 1)
    (hv1 : ∑ i : Qubit, star (v1 i) * v1 i = 1) (hv2 : ∑ i : Qubit, star (v2 i) * v2 i = 1)
    (h1 : ∑ i : Qubit, star (u i) * v1 i = 0) (h2 : ∑ i : Qubit, star (u i) * v2 i = 0) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ c : Qubit, v2 c = γ * v1 c := by
  -- Both `{u, v1}` and `{u, v2}` are ONBs of `ℂ²`, so `|v1⟩⟨v1| = I - |u⟩⟨u| = |v2⟩⟨v2|`!
  have hComp : ∀ (v : Qubit → ℂ), (∑ i : Qubit, star (v i) * v i = 1) →
      (∑ i : Qubit, star (u i) * v i = 0) →
      ∀ c1 c2 : Qubit, u c1 * star (u c2) + v c1 * star (v c2) = if c1 = c2 then 1 else 0 := by
    intro v hv huv
    let M : CMatrix Qubit Qubit := fun c j => if j = 0 then u c else v c
    have hML : Mᴴ * M = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa using hu
      · simpa using huv
      · have hs := congrArg star huv
        simp only [star_sum, star_mul', star_star, star_zero] at hs
        simpa [Fin.sum_univ_two, mul_comm] using hs
      · simpa using hv
    have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
    intro c1 c2
    have hAt := congrFun (congrFun hMR c1) c2
    simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two] using hAt
  apply unit_vec_eq_smul_of_proj_eq hv1 hv2
  intro c1 c2
  have hc1 := hComp v1 hv1 h1 c1 c2
  have hc2 := hComp v2 hv2 h2 c1 c2
  linear_combination hc1 - hc2

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma uY_align_of_orth {v : Qubit → ℂ} {t : Qubit}
    (hv : ∑ i : Qubit, star (v i) * v i = 1)
    (hOrth : (∑ i : Qubit, star (uY t i) * v i) = 0 ∨ (∑ i : Qubit, star (uY (1 - t) i) * v i) = 0) :
    ∃ (t0 : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c : Qubit, v c = φ * uY t0 c := by
  have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
  rcases hOrth with h0 | h1
  · obtain ⟨φ, hφ, hvEq⟩ := unit_orth_vec_eq_smul (by simpa using uY_orth t t)
      (by simpa using uY_orth (1 - t) (1 - t)) hv
      (by simpa [ht_ne] using uY_orth t (1 - t)) h0
    exact ⟨1 - t, φ, hφ, hvEq⟩
  · obtain ⟨φ, hφ, hvEq⟩ := unit_orth_vec_eq_smul (by simpa using uY_orth (1 - t) (1 - t))
      (by simpa using uY_orth t t) hv
      (by simpa [ht_ne.symm] using uY_orth (1 - t) t) h1
    exact ⟨t, φ, hφ, hvEq⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_mulVec_unit {A : CMatrix Qubit Qubit} (hAL : Aᴴ * A = 1)
    {v : Qubit → ℂ} (hv : ∑ i : Qubit, star (v i) * v i = 1) :
    ∑ c : Qubit, star (A.mulVec v c) * A.mulVec v c = 1 := by
  have h1 : ∑ c : Qubit, star (A.mulVec v c) * A.mulVec v c =
      ∑ i : Qubit, ∑ j : Qubit, star (v i) * (Aᴴ * A) i j * v j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, star_add, star_mul']; ring
  rw [h1, hAL]
  simpa [Matrix.one_apply, Fin.sum_univ_two] using hv

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_mulVec_orth {A : CMatrix Qubit Qubit} (hAL : Aᴴ * A = 1)
    {u v : Qubit → ℂ} (huv : ∑ i : Qubit, star (u i) * v i = 0) :
    ∑ c : Qubit, star (A.mulVec u c) * A.mulVec v c = 0 := by
  have h1 : ∑ c : Qubit, star (A.mulVec u c) * A.mulVec v c =
      ∑ i : Qubit, ∑ j : Qubit, star (u i) * (Aᴴ * A) i j * v j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, star_add, star_mul']; ring
  rw [h1, hAL]
  simpa [Matrix.one_apply, Fin.sum_univ_two] using huv

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **2×2 Rank-1 Nilpotent Difference Determinant Law:**
If `E1 = |u1⟩⟨v1|` and `E2 = |u2⟩⟨v2|` with `{u1, v1}` and `{u2, v2}` ONBs of `ℂ²`,
and `det(E1 - c • E2) = 0` (`c ≠ 0`), then `u2` is proportional to `u1` (`∃ γ, ‖γ‖ = 1 ∧ u2 = γ • u1`). -/
lemma unit_vec_prop_of_det_sub_nilp_eq_zero {u1 v1 u2 v2 : Qubit → ℂ} {c : ℂ}
    (hu1 : ∑ i : Qubit, star (u1 i) * u1 i = 1) (hv1 : ∑ i : Qubit, star (v1 i) * v1 i = 1)
    (h1 : ∑ i : Qubit, star (u1 i) * v1 i = 0)
    (hu2 : ∑ i : Qubit, star (u2 i) * u2 i = 1) (hv2 : ∑ i : Qubit, star (v2 i) * v2 i = 1)
    (h2 : ∑ i : Qubit, star (u2 i) * v2 i = 0) (hc : c ≠ 0)
    (hDet : (Matrix.vecMulVec u1 (star v1) - c • Matrix.vecMulVec u2 (star v2)).det = 0) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ i : Qubit, u2 i = γ * u1 i := by
  let M1 : CMatrix Qubit Qubit := fun i j => if j = 0 then u1 i else v1 i
  have hM1L : M1ᴴ * M1 = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M1]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hu1
    · simpa using h1
    · have hs := congrArg star h1; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hv1
  have hM1R : M1 * M1ᴴ = 1 := mul_eq_one_comm.mp hM1L
  let M2 : CMatrix Qubit Qubit := fun i j => if j = 0 then u2 i else v2 i
  have hM2L : M2ᴴ * M2 = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M2]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hu2
    · simpa using h2
    · have hs := congrArg star h2; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hv2
  let U : CMatrix Qubit Qubit := M1ᴴ * M2
  have hUL : Uᴴ * U = 1 := by
    calc Uᴴ * U = M2ᴴ * (M1 * M1ᴴ) * M2 := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hM1R, Matrix.mul_one, hM2L]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hE1 : M1ᴴ * Matrix.vecMulVec u1 (star v1) * M1 = matUnit 0 1 := by
    ext i j
    have h1' : (M1ᴴ * Matrix.vecMulVec u1 (star v1) * M1) i j =
        (M1ᴴ * M1) i 0 * (M1ᴴ * M1) 1 j := by
      simp only [M1, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
    rw [h1', hM1L]; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [matUnit]
  have hE2 : M1ᴴ * Matrix.vecMulVec u2 (star v2) * M1 = U * matUnit 0 1 * Uᴴ := by
    ext i j
    have h1' : (M1ᴴ * Matrix.vecMulVec u2 (star v2) * M1) i j = U i 0 * star (U j 1) := by
      simp only [U, M1, M2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false,
        star_add, star_mul', star_star]; ring
    rw [h1']; simp [matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hDetConj : (matUnit (0 : Qubit) 1 - c • (U * matUnit 0 1 * Uᴴ)).det = 0 := by
    have hEq : M1ᴴ * (Matrix.vecMulVec u1 (star v1) - c • Matrix.vecMulVec u2 (star v2)) * M1 =
        matUnit 0 1 - c • (U * matUnit 0 1 * Uᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hE1, hE2]
    rw [← hEq, Matrix.det_mul, Matrix.det_mul, hDet, mul_zero, zero_mul]
  have hDetVal : (matUnit (0 : Qubit) 1 - c • (U * matUnit 0 1 * Uᴴ)).det = c * U 1 0 * star (U 0 1) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, ite_true, ite_false,
      show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, and_self, and_false, false_and,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    ring
  rw [hDetVal] at hDetConj
  have hProd0 : U 1 0 * star (U 0 1) = 0 := by
    have h1' : c * (U 1 0 * star (U 0 1)) = 0 := by linear_combination hDetConj
    exact (mul_eq_zero.mp h1').resolve_left hc
  have hU10_zero : U 1 0 = 0 := by
    rcases mul_eq_zero.mp hProd0 with h | h
    · exact h
    · have h01 : U 0 1 = 0 := star_eq_zero.mp h
      have h00_norm : star (U 0 0) * U 0 0 = 1 := by
        have h' := congrFun (congrFun hUR 0) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01, mul_comm] using h'
      have hCol0 := congrFun (congrFun hUL 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Fin.sum_univ_two] at hCol0
      have h10_sq : star (U 1 0) * U 1 0 = 0 := by linear_combination hCol0 - h00_norm
      have hRe := congrArg Complex.re h10_sq
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re,
        Complex.normSq_eq_norm_sq] at hRe
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hRe)
  have hOrth : ∑ i : Qubit, star (v1 i) * u2 i = 0 := by
    simpa [U, M1, M2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hU10_zero
  exact unit_orth_vec_eq_smul hv1 hu1 hu2
    (by have hs := congrArg star h1; simp only [star_sum, star_mul', star_star, star_zero] at hs
        simpa [Fin.sum_univ_two, mul_comm] using hs) hOrth

/-! ### Section 6B: `RowRayAB4` & `L0-Routing-V9(1)–(3)` -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every `RowRayAB4 W r` row has 4 distinct columns with nonzero `mediatorBlock W r q`. -/
lemma ab4_row_has_four_nonzero_cols {W : JointMat} {r : Bus} (hRow : RowRayAB4 W r) :
    ∃ (q0 q1 q2 q3 : Bus),
      q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
      mediatorBlock W r q0 ≠ 0 ∧ mediatorBlock W r q1 ≠ 0 ∧
      mediatorBlock W r q2 ≠ 0 ∧ mediatorBlock W r q3 ≠ 0 := by
  have hFromA : ∀ (U : JointMat), RowRayAB4A U r →
      ∃ (q0 q1 q2 q3 : Bus),
        q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
        mediatorBlock U r q0 ≠ 0 ∧ mediatorBlock U r q1 ≠ 0 ∧
        mediatorBlock U r q2 ≠ 0 ∧ mediatorBlock U r q3 ≠ 0 := by
    rintro U ⟨col, UA, UB, ζ, ψ, hInj, hUAL, _, hUB, hζ, hψ, _, hW⟩
    have hNZ : ∀ i j, mediatorBlock U r (col i j) ≠ 0 := by
      intro i j h0
      have hUA_ex : ∃ c, UA c i ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h := congrFun (congrFun hUAL i) i; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
      have hUB_ex : ∃ d, UB i d j ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h := congrFun (congrFun (hUB i).1 j) j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h
      have hψ_ex : ∃ p : Path, ψ p ≠ 0 := by
        by_contra hAll; push_neg at hAll; simp [hAll] at hψ
      obtain ⟨c, hc⟩ := hUA_ex; obtain ⟨d, hd⟩ := hUB_ex; obtain ⟨⟨a, b⟩, hp⟩ := hψ_ex
      have hAt := congrFun (congrFun h0 (c, d)) (a, b)
      change U ((c, d), r) ((a, b), col i j) = 0 at hAt
      rw [hW i j a b c d] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ i j)) hc) hd)
        (star_ne_zero.mpr hp) hAt
    refine ⟨col 0 0, col 0 1, col 1 0, col 1 1, ?_, ?_, ?_, ?_, ?_, ?_,
      hNZ 0 0, hNZ 0 1, hNZ 1 0, hNZ 1 1⟩
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).2
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1
    · intro h; exact (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).2
  rcases hRow with hA | hB
  · exact hFromA W hA
  · obtain ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, hz0, hz1, hz2, hz3⟩ := hFromA _ hB
    exact ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23,
      fun h => hz0 (mediatorBlock_swapWholeMatrix_zero h),
      fun h => hz1 (mediatorBlock_swapWholeMatrix_zero h),
      fun h => hz2 (mediatorBlock_swapWholeMatrix_zero h),
      fun h => hz3 (mediatorBlock_swapWholeMatrix_zero h)⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- If `AutoStateRankGe3 W` holds, `RowRayAB4 W r`, and `mediatorBlock W r q ≠ 0`, then `q` is
`ColRayAB4 W q ∨ ColHalfMergeA W q ∨ ColHalfMergeB W q`! -/
theorem ab4_row_to_colAB4_or_hm {W : JointMat} (hAuto : AutoStateRankGe3 W)
    {r q : Bus} (hRow : RowRayAB4 W r) (hNZ : mediatorBlock W r q ≠ 0) :
    ColRayAB4 W q ∨ ColHalfMergeA W q ∨ ColHalfMergeB W q := by
  obtain ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, hz0, hz1, hz2, hz3⟩ :=
    ab4_row_has_four_nonzero_cols hRow
  rcases hAuto q with ⟨r0, hCol, hRowS⟩ |
      ⟨m1, r0, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppCol, hSuppRow, _, _, _, _⟩ |
      ⟨m1, r0, r1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppCol, hSuppRow, _, _, _, _⟩ |
      hAB4 | hHMA | hHMB
  · exfalso
    have hr : r = r0 := by by_contra hne; exact hNZ (hCol r hne)
    subst hr
    have hEq0 : q0 = q := by by_contra hne; exact hz0 (hRowS q0 hne)
    have hEq1 : q1 = q := by by_contra hne; exact hz1 (hRowS q1 hne)
    exact h01 (hEq0.trans hEq1.symm)
  · exfalso
    have hr : r = r0 ∨ r = r1 := by
      by_contra hne; push_neg at hne; exact hNZ (hSuppCol r hne.1 hne.2).1
    have hIn : ∀ c : Bus, mediatorBlock W r c ≠ 0 → c = q ∨ c = m1 := by
      intro c hc; by_contra hne; push_neg at hne
      rcases hr with rfl | rfl
      · exact hc (hSuppRow c hne.1 hne.2).1
      · exact hc (hSuppRow c hne.1 hne.2).2
    rcases hIn q0 hz0 with rfl | rfl <;> rcases hIn q1 hz1 with h1' | h1' <;>
      rcases hIn q2 hz2 with h2' | h2'
    all_goals first | exact h01 h1'.symm | exact h02 h2'.symm | exact h12 (h1'.trans h2'.symm)
  · exfalso
    have hNZs : mediatorBlock (swapWholeMatrix W) r q ≠ 0 := fun h =>
      hNZ (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero h)
    have hr : r = r0 ∨ r = r1 := by
      by_contra hne; push_neg at hne; exact hNZs (hSuppCol r hne.1 hne.2).1
    have hIn : ∀ c : Bus, mediatorBlock W r c ≠ 0 → c = q ∨ c = m1 := by
      intro c hc; by_contra hne; push_neg at hne
      have hzs : mediatorBlock (swapWholeMatrix W) r c = 0 := by
        rcases hr with rfl | rfl
        · exact (hSuppRow c hne.1 hne.2).1
        · exact (hSuppRow c hne.1 hne.2).2
      exact hc (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hzs)
    rcases hIn q0 hz0 with rfl | rfl <;> rcases hIn q1 hz1 with h1' | h1' <;>
      rcases hIn q2 hz2 with h2' | h2'
    all_goals first | exact h01 h1'.symm | exact h02 h2'.symm | exact h12 (h1'.trans h2'.symm)
  · exact Or.inl hAB4
  · exact Or.inr (Or.inl hHMA)
  · exact Or.inr (Or.inr hHMB)

omit [Fintype B] [Nonempty B] in
/-- Under 6-state `AutoStateRankGe3 W`, EVERY column `q` touching a `RowRayAB4` row `r0` carries a
SINGLE constant unit product ray `|vA4, vB4⟩` across ALL `RowRayAB4` rows where `q` is nonzero! -/
theorem ab4_row_col_const_ray {W : JointMat} (hAuto : AutoStateRankGe3 W)
    {r0 q : Bus} (hRow0 : RowRayAB4 W r0) (hNZ0 : mediatorBlock W r0 q ≠ 0) :
    ∃ (vA4 vB4 : Qubit → ℂ),
      (∑ c : Qubit, star (vA4 c) * vA4 c = 1) ∧
      (∑ d : Qubit, star (vB4 d) * vB4 d = 1) ∧
      (∀ r : Bus, RowRayAB4 W r → mediatorBlock W r q ≠ 0 →
        ∃ (η : ℂ) (ψ : Path → ℂ), ‖η‖ = 1 ∧ (∑ p : Path, star (ψ p) * ψ p = 1) ∧
          ∀ x y c d, W ((c, d), r) ((x, y), q) = η * vA4 c * vB4 d * star (ψ (x, y))) := by
  have hNoTwoCols : ∀ (r : Bus) (c1 c2 : Bus), RowRayAB4 W r →
      (∀ c : Bus, c ≠ c1 → c ≠ c2 → mediatorBlock W r c = 0) → False := by
    intro r c1 c2 hR hSupp2
    obtain ⟨q0, q1, q2, _, h01, h02, _, h12, _, _, hz0, hz1, hz2, _⟩ := ab4_row_has_four_nonzero_cols hR
    have hIn : ∀ c, mediatorBlock W r c ≠ 0 → c = c1 ∨ c = c2 := fun c hc => by
      by_contra h; push_neg at h; exact hc (hSupp2 c h.1 h.2)
    rcases hIn q0 hz0 with rfl | rfl <;> rcases hIn q1 hz1 with h1 | h1 <;> rcases hIn q2 hz2 with h2 | h2
    all_goals first | exact h01 h1.symm | exact h02 h2.symm | exact h12 (h1.trans h2.symm)
  rcases ab4_row_to_colAB4_or_hm hAuto hRow0 hNZ0 with hAB4 | hHMA | hHMB
  · obtain ⟨r4, vA4, vB4, η4, ψ4, _, _, _, _, _, _, _, _, _, hSupp4, hvA4, hvB4, hη4, hψ4, hW4, _⟩ := hAB4
    refine ⟨vA4, vB4, hvA4, hvB4, fun r _ hrz => ?_⟩
    have hIn : ∃ i j, r = r4 i j := by by_contra h; push_neg at h; exact hrz (hSupp4 r h)
    obtain ⟨i, j, rfl⟩ := hIn
    exact ⟨η4 i j, ψ4 i j, hη4 i j, by simpa using hψ4 i j i j, hW4 i j⟩
  · obtain ⟨mB, _, k0, l0, l1, wA, _, vB, _, _, _, _, η0, η1, _, _, _, _, ψ0, ψ1,
      _, _, _, _, _, _, hwA, _, _, hvB, _, _, _, _, _, _, hη0, hη1, _, _, _, _,
      hψ0, hψ1, _, _, _, _, _, hSupp, hSuppK0, _, _, hWl0, hWl1, _⟩ := hHMA
    refine ⟨wA, vB, hwA, hvB, fun r hRr hrz => ?_⟩
    have hIn : r = k0 ∨ r = l0 ∨ r = l1 := by
      by_contra h; push_neg at h; exact hrz (hSupp r h.1 h.2.1 h.2.2).1
    rcases hIn with rfl | rfl | rfl
    · exact (hNoTwoCols r q mB hRr hSuppK0).elim
    · exact ⟨η0, ψ0, hη0, hψ0, hWl0⟩
    · exact ⟨η1, ψ1, hη1, hψ1, hWl1⟩
  · obtain ⟨mA, _, k0, l0, l1, wB, _, vA, _, _, _, _, η0, η1, _, _, _, _, ψ0, ψ1,
      _, _, _, _, _, _, hwB, _, _, hvA, _, _, _, _, _, _, hη0, hη1, _, _, _, _,
      hψ0, hψ1, _, _, _, _, _, hSupp, hSuppK0, _, _, hWl0, hWl1, _⟩ := hHMB
    refine ⟨vA, wB, hvA, hwB, fun r hRr hrz => ?_⟩
    have hIn : r = k0 ∨ r = l0 ∨ r = l1 := by
      by_contra h; push_neg at h
      have hz := mediatorBlock_swapWholeMatrix_zero (hSupp r h.1 h.2.1 h.2.2).1
      rw [swapWholeMatrix_involutive] at hz; exact hrz hz
    rcases hIn with rfl | rfl | rfl
    · exact (hNoTwoCols r q mA hRr fun c h1 h2 => by
        have hz := mediatorBlock_swapWholeMatrix_zero (hSuppK0 c h1 h2)
        simpa [swapWholeMatrix_involutive] using hz).elim
    · refine ⟨η0, fun p => ψ0 p.swap, hη0, ?_, fun x y c d => ?_⟩
      · have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ0 p) * ψ0 p)
        simpa using hSw.trans hψ0
      · have h := hWl0 y x d c; change W ((c, d), r) ((x, y), q) = _ at h; rw [h]; dsimp only [Prod.swap]; ring
    · refine ⟨η1, fun p => ψ1 p.swap, hη1, ?_, fun x y c d => ?_⟩
      · have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ1 p) * ψ1 p)
        simpa using hSw.trans hψ1
      · have h := hWl1 y x d c; change W ((c, d), r) ((x, y), q) = _ at h; rw [h]; dsimp only [Prod.swap]; ring

/-- **Pre-Lemma `L0-Routing-V9(1)` (`ab4_disjoint_pairA_align`):**
For ANY rank-1 product block `W_{r0, q} = η * |vA, vB⟩ ⟨ψ|` (`‖η‖ = 1`, `vB` unit, `ψ` unit)
paired by `g` with `r'` missing column `q` (`mediatorBlock W r' q = 0`), adjoint population
`(ctx.hAnn W'ᴴ _ (matUnit k0 k1) _).2 q` forces `⟨uY t | vA⟩ = 0 ∨ ⟨uY (1 - t) | vA⟩ = 0`! -/
theorem ab4_disjoint_pairA_align
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r0 r' k0 k1 q : Bus} {s t : Qubit} {z00 z10 z01 z11 η : ℂ}
    {vA vB : Qubit → ℂ} {ψ : Path → ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hη : ‖η‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hψ : ∑ p : Path, star (ψ p) * ψ p = 1)
    (hW0 : ∀ a b c d, W ((c, d), r0) ((a, b), q) = η * vA c * vB d * star (ψ (a, b)))
    (hW' : mediatorBlock W r' q = 0)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s c * (if r = k0 then z00 * star (uY t a) else if r = k1 then z10 * star (uY (1 - t) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r') =
      uY (1 - s) c * (if r = k0 then z01 * star (uY t a) else if r = k1 then z11 * star (uY (1 - t) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG0' : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r') :
    (∑ a : Qubit, star (uY t a) * vA a) = 0 ∨ (∑ a : Qubit, star (uY (1 - t) a) * vA a) = 0 := by
  set W' : JointMat := localLiftA g * W
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr' hColG0 hColG0' hRowG0 hRowG0'
  let α : ℂ := ∑ a : Qubit, star (uY t a) * vA a
  let β : ℂ := ∑ a : Qubit, star (uY (1 - t) a) * vA a
  have hE0 : ∀ c d a b, W' ((c, d), k0) ((a, b), q) = (uY s c * vB d) * (z00 * η * α * star (ψ (a, b))) := by
    intro c d a b; change (localLiftA g * W) ((c, d), k0) ((a, b), q) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), r') ((a, b), q) = 0 := fun a' => congrFun (congrFun hW' (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0]
    simp only [α, Fin.sum_univ_two]; ring
  have hE1 : ∀ c d a b, W' ((c, d), k1) ((a, b), q) = (uY s c * vB d) * (z10 * η * β * star (ψ (a, b))) := by
    intro c d a b; change (localLiftA g * W) ((c, d), k1) ((a, b), q) = _; rw [hK1]
    have hz : ∀ a', W ((a', d), r') ((a, b), q) = 0 := fun a' => congrFun (congrFun hW' (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0]
    simp only [β, Fin.sum_univ_two]; ring
  have hPop := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k1) (data.hB1 k0 k1 hk01)).2 q
  rw [trace_compressedEffect_mul_matUnit_eq] at hPop
  have hBlk : ∀ k, mediatorBlock W'ᴴ q k = (mediatorBlock W' k q)ᴴ := fun _ => by ext p1 p2; rfl
  rw [hBlk k0, hBlk k1, Matrix.conjTranspose_conjTranspose] at hPop
  let cB : ℂ := ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
    star (uY s c1) * star (vB d1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2 * vB d2
  have hcB_nz : cB ≠ 0 := by
    have hEq : cB = (2 : ℂ)⁻¹ * (star vB ⬝ᵥ (reducedB ctx.ω.matrix).mulVec vB) := by
      have h1 : cB = ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2) * vB d2 := by
        dsimp only [cB]; simp only [Fin.sum_univ_two]; ring
      rw [h1]; simp_rw [data.hDiagA s]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
    rw [hEq]
    have hvB_nz : vB ≠ 0 := by
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB; exact fun h0 => hd0 (congrFun h0 d0)
    have hPos := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := vB) hvB_nz
    exact mul_ne_zero (by norm_num) (ne_of_gt hPos)
  have hTrEq : Matrix.trace ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) =
      (star z00 * z10) * (η * star η) * (star α * β) * cB * (∑ p : Path, star (ψ p) * ψ p) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hInner : ∀ p : Path,
        ∑ p2 : Path, (∑ p1 : Path, star (W' (p1, k0) (p, q)) * ctx.ω.matrix p1 p2) * W' (p2, k1) (p, q) =
        ((star z00 * z10) * (η * star η) * (star α * β) * cB) * (star (ψ p) * ψ p) := by
      intro ⟨a, b⟩
      simp only [Fintype.sum_prod_type, hE0, hE1, star_mul', star_star]
      dsimp only [cB]; simp only [Fin.sum_univ_two]; ring
    simp_rw [hInner, ← Finset.mul_sum]
  rw [hTrEq, norm_one_mul_star hη, hψ, mul_one, mul_one] at hPop
  have hNZ : (star z00 * z10) * cB ≠ 0 :=
    mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)) hcB_nz
  have hFac : ((star z00 * z10) * cB) * (star α * β) = 0 := by linear_combination hPop
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hNZ) with hA | hB
  · exact Or.inl (star_eq_zero.mp hA)
  · exact Or.inr hB

/-- **Pre-Lemma `L0-Routing-V9(2)` (`ab4_col_supp_card_le_four`):**
For EVERY `ColRayAB4 W q` column and EVERY `localLiftA g ∈ ctx.G`, `typeIISuppCard (localLiftA g * W) q ≤ 4`! -/
theorem ab4_col_supp_card_le_four
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {q : Bus} (hCol : ColRayAB4 W q) :
    typeIISuppCard (localLiftA g * W) q ≤ 4 := by
  set W' : JointMat := localLiftA g * W
  obtain ⟨r, vA, vB, η, ψ, _, _, _, _, _, _, _, _,
    _, hSupp, hvA, hvB, hη, hψ, hWcol, _, _⟩ := hCol
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  -- For each `(a, b)`, pick ONE output row `f (a, b) : Bus` carrying `r a b`'s contribution to `q`!
  -- Wait: if `{r a b, r a' b'}` is a shared PairA inside `S(W, q)`, assign `k0` to one and `k1` to the other;
  -- even simpler: define `S_out : Finset Bus` of size `≤ 4` containing every nonzero output row of `W'` on `q`!
  let S : Finset Bus := {r 0 0, r 0 1, r 1 0, r 1 1}
  have hS_card : S.card ≤ 4 := by
    calc S.card ≤ ({r 0 1, r 1 0, r 1 1} : Finset Bus).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({r 1 0, r 1 1} : Finset Bus).card + 1 + 1 := by
            have := Finset.card_insert_le (r 0 1) ({r 1 0, r 1 1} : Finset Bus); omega
      _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := r 1 0) (b := r 1 1); omega
      _ = 4 := by omega
  have hS_supp : ∀ row : Bus, row ∉ S → mediatorBlock W row q = 0 := by
    intro row hrow
    apply hSupp row; intro a b hEq; apply hrow; subst hEq
    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [S]
  unfold typeIISuppCard
  set Out : Finset Bus := Finset.univ.filter fun k : Bus => mediatorBlock W' k q ≠ 0
  by_cases hUY : ∃ (t0 : Qubit) (φ : ℂ), ‖φ‖ = 1 ∧ ∀ c : Qubit, vA c = φ * uY t0 c
  · obtain ⟨t0, φ, _, hvA_eq⟩ := hUY
    have hEach : ∀ p : Path, ∃ k : Bus, ∀ k' : Bus, k' ≠ k →
        ∀ c d a b, ∑ a' : Qubit, g (c, k') (a', r p.1 p.2) * W ((a', d), r p.1 p.2) ((a, b), q) = 0 := by
      intro ⟨i, j⟩
      rcases hgDich (r i j) with ⟨l, A, _, _, hColG⟩ |
          ⟨r', k0, k1, s, t, z00, z10, _, _, _, _, _, _, _, _, _, hColG, _, _, _⟩
      · refine ⟨l, fun k' hk' c d a b => ?_⟩
        apply Finset.sum_eq_zero; intro a' _; rw [hColG a' c k', if_neg hk', zero_mul]
      · by_cases ht : t = t0
        · refine ⟨k0, fun k' hk' c d a b => ?_⟩
          by_cases hk1 : k' = k1
          · rw [hk1] at hk' ⊢; subst ht
            have h1 : ∀ a', g (c, k1) (a', r i j) * W ((a', d), r i j) ((a, b), q) =
                (uY s c * z10 * η i j * φ * vB d * star (ψ i j (a, b))) * (star (uY (1 - t) a') * uY t a') := fun a' => by
              rw [hColG a' c k1, if_neg hk', if_pos rfl, hWcol i j a b a' d, hvA_eq a']; ring
            simp_rw [h1]; rw [← Finset.mul_sum]
            have hO := uY_orth (1 - t) t
            rw [if_neg (by rcases qubit_cases t with rfl | rfl <;> decide)] at hO
            rw [hO, mul_zero]
          · apply Finset.sum_eq_zero; intro a' _; rw [hColG a' c k', if_neg hk', if_neg hk1, mul_zero, zero_mul]
        · have ht' : 1 - t = t0 := (qubit_eq_one_sub_of_ne (Ne.symm ht)).symm
          refine ⟨k1, fun k' hk' c d a b => ?_⟩
          by_cases hk0 : k' = k0
          · rw [hk0] at hk' ⊢; subst ht'
            have h1 : ∀ a', g (c, k0) (a', r i j) * W ((a', d), r i j) ((a, b), q) =
                (uY s c * z00 * η i j * φ * vB d * star (ψ i j (a, b))) * (star (uY t a') * uY (1 - t) a') := fun a' => by
              rw [hColG a' c k0, if_pos rfl, hWcol i j a b a' d, hvA_eq a']; ring
            simp_rw [h1]; rw [← Finset.mul_sum]
            have hO := uY_orth t (1 - t)
            rw [if_neg (by rcases qubit_cases t with rfl | rfl <;> decide)] at hO
            rw [hO, mul_zero]
          · apply Finset.sum_eq_zero; intro a' _; rw [hColG a' c k', if_neg hk0, if_neg hk', mul_zero, zero_mul]
    choose f hf using hEach
    have hSub : Out ⊆ Finset.univ.image f := by
      intro k hk
      simp only [Out, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_image]
      by_contra hNot; push_neg at hNot; apply hk
      ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), k) ((a, b), q) = 0
      rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
      by_cases hIn : row ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with rfl | rfl | rfl | rfl
        · exact hf (0, 0) k (hNot (0, 0) (Finset.mem_univ _)).symm c d a b
        · exact hf (0, 1) k (hNot (0, 1) (Finset.mem_univ _)).symm c d a b
        · exact hf (1, 0) k (hNot (1, 0) (Finset.mem_univ _)).symm c d a b
        · exact hf (1, 1) k (hNot (1, 1) (Finset.mem_univ _)).symm c d a b
      · apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d), row) ((a, b), q) = 0 := congrFun (congrFun (hS_supp row hIn) (a', d)) (a, b)
        rw [hz, mul_zero]
    calc Out.card ≤ (Finset.univ.image f).card := Finset.card_le_card hSub
      _ ≤ (Finset.univ : Finset Path).card := Finset.card_image_le
      _ = 4 := by decide
  · -- No `uY` alignment ⇒ every `PairA` row in `S` has partner ALSO in `S`! Double count `2 * Out.card ≤ 2 * S.card ≤ 8`!
    have hNoDisj : ∀ row ∈ S, ∀ r' k0 k1 s t z00 z10 z01 z11,
        r' ≠ row → k0 ≠ k1 → ‖z00‖ = 1 → ‖z10‖ = 1 →
        (∀ a c m', g (c, m') (a, row) = uY s c * (if m' = k0 then z00 * star (uY t a) else if m' = k1 then z10 * star (uY (1 - t) a) else 0)) →
        (∀ a c m', g (c, m') (a, r') = uY (1 - s) c * (if m' = k0 then z01 * star (uY t a) else if m' = k1 then z11 * star (uY (1 - t) a) else 0)) →
        (∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = row ∨ i' = r') →
        (∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = row ∨ i' = r') → r' ∈ S := by
      intro row hrow r' k0 k1 s t z00 z10 z01 z11 hr' hk01 hz00 hz10 hCG hCG' hRG hRG'
      by_contra hNotS
      have hW'0 : mediatorBlock W r' q = 0 := hS_supp r' hNotS
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrow
      rcases hrow with rfl | rfl | rfl | rfl
      · exact hUY (uY_align_of_orth hvA (ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hη 0 0) hvB
          (by simpa using hψ 0 0 0 0) (hWcol 0 0) hW'0 hCG hCG' hRG hRG'))
      · exact hUY (uY_align_of_orth hvA (ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hη 0 1) hvB
          (by simpa using hψ 0 1 0 1) (hWcol 0 1) hW'0 hCG hCG' hRG hRG'))
      · exact hUY (uY_align_of_orth hvA (ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hη 1 0) hvB
          (by simpa using hψ 1 0 1 0) (hWcol 1 0) hW'0 hCG hCG' hRG hRG'))
      · exact hUY (uY_align_of_orth hvA (ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hη 1 1) hvB
          (by simpa using hψ 1 1 1 1) (hWcol 1 1) hW'0 hCG hCG' hRG hRG'))
    let wt : Bus → Bus → ℕ := fun k row =>
      if (∃ c a : Qubit, g (c, k) (a, row) ≠ 0) then (if IsMonomialCol g row then 2 else 1) else 0
    have hLeft : ∀ k ∈ Out, 2 ≤ ∑ row ∈ S, wt k row := by
      intro k hk
      simp only [Out, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hEx : ∃ row ∈ S, ∃ c a : Qubit, g (c, k) (a, row) ≠ 0 := by
        by_contra hAll; push_neg at hAll; apply hk
        ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), k) ((a, b), q) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
        by_cases hIn : row ∈ S
        · apply Finset.sum_eq_zero; intro a' _; rw [hAll row hIn c a', zero_mul]
        · apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), row) ((a, b), q) = 0 := congrFun (congrFun (hS_supp row hIn) (a', d)) (a, b)
          rw [hz, mul_zero]
      obtain ⟨row, hrowS, c0, a0, hGnz⟩ := hEx
      rcases hgDich row with hM | ⟨r', k0, k1, s, t, z00, z10, z01, z11, hr', hk01, hz00, hz10, hz01, hz11,
          _, hCG, hCG', hRG, hRG'⟩
      · have hGe : wt k row ≤ ∑ r0 ∈ S, wt k r0 :=
          Finset.single_le_sum (f := fun r0 => wt k r0) (fun _ _ => Nat.zero_le _) hrowS
        have hVal : wt k row = 2 := by dsimp only [wt]; rw [if_pos ⟨c0, a0, hGnz⟩, if_pos hM]
        omega
      · have hr'S : r' ∈ S := hNoDisj row hrowS r' k0 k1 s t z00 z10 z01 z11 hr' hk01 hz00 hz10 hCG hCG' hRG hRG'
        have hk_in : k = k0 ∨ k = k1 := by
          by_contra hne; push_neg at hne
          exact hGnz (by rw [hCG a0 c0 k, if_neg hne.1, if_neg hne.2, mul_zero])
        have hG'nz : ∃ c a : Qubit, g (c, k) (a, r') ≠ 0 := by
          refine ⟨0, 0, ?_⟩
          rcases hk_in with hEq | hEq
          · rw [hEq, hCG' 0 0 k0, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (uY_ne_zero _ _)))
          · rw [hEq, hCG' 0 0 k1, if_neg hk01.symm, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (uY_ne_zero _ _)))
        have h1 : 1 ≤ wt k row := by
          dsimp only [wt]; rw [if_pos ⟨c0, a0, hGnz⟩]; split_ifs <;> omega
        have h2 : 1 ≤ wt k r' := by
          dsimp only [wt]; rw [if_pos hG'nz]; split_ifs <;> omega
        have hPair : wt k row + wt k r' ≤ ∑ r0 ∈ S, wt k r0 := by
          have hSub : ({row, r'} : Finset Bus) ⊆ S := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hrowS; exact hr'S
          calc wt k row + wt k r' = ∑ r0 ∈ ({row, r'} : Finset Bus), wt k r0 := (Finset.sum_pair hr'.symm).symm
            _ ≤ ∑ r0 ∈ S, wt k r0 := Finset.sum_le_sum_of_subset hSub
        omega
    have hRight : ∀ row ∈ S, ∑ k ∈ Out, wt k row ≤ 2 := by
      intro row _
      rcases hgDich row with hM | ⟨r', k0, k1, s, t, z00, z10, z01, z11, hr', hk01, hz00, hz10, hz01, hz11,
          _, hCG, hCG', hRG, hRG'⟩
      · obtain ⟨l, A, _, _, hColG⟩ := hM
        have hZero : ∀ k ∈ Out, k ≠ l → wt k row = 0 := by
          intro k _ hkl; dsimp only [wt]; rw [if_neg]; push_neg; intro c a; rw [hColG a c k, if_neg hkl]
        by_cases hl : l ∈ Out
        · rw [Finset.sum_eq_single l hZero (fun h => (h hl).elim)]
          dsimp only [wt]; split_ifs <;> omega
        · rw [Finset.sum_eq_zero fun k hk => hZero k hk fun h => hl (h ▸ hk)]; omega
      · have hNotM : ¬ IsMonomialCol g row := by
          rintro ⟨l, A, _, _, hColM⟩
          have hnz0 : g (0, k0) (0, row) ≠ 0 := by
            rw [hCG 0 0 k0, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (uY_ne_zero _ _)))
          have hnz1 : g (0, k1) (0, row) ≠ 0 := by
            rw [hCG 0 0 k1, if_neg hk01.symm, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hz10) (star_ne_zero.mpr (uY_ne_zero _ _)))
          have h0l : k0 = l := by by_contra hne; exact hnz0 (by rw [hColM 0 0 k0, if_neg hne])
          have h1l : k1 = l := by by_contra hne; exact hnz1 (by rw [hColM 0 0 k1, if_neg hne])
          exact hk01 (h0l.trans h1l.symm)
        have hSub : ∀ k ∈ Out, k ∉ ({k0, k1} : Finset Bus) → wt k row = 0 := by
          intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          dsimp only [wt]; rw [if_neg]; push_neg; intro c a; rw [hCG a c k, if_neg hk.1, if_neg hk.2, mul_zero]
        have hLe : ∑ k ∈ Out, wt k row ≤ ∑ k ∈ ({k0, k1} : Finset Bus), wt k row := by
          calc ∑ k ∈ Out, wt k row = ∑ k ∈ Out ∩ ({k0, k1} : Finset Bus), wt k row := by
                refine (Finset.sum_subset Finset.inter_subset_left fun k hk hni => ?_).symm
                exact hSub k hk fun hm => hni (Finset.mem_inter.mpr ⟨hk, hm⟩)
            _ ≤ ∑ k ∈ ({k0, k1} : Finset Bus), wt k row := Finset.sum_le_sum_of_subset Finset.inter_subset_right
        have hVal : ∀ k, wt k row ≤ 1 := fun k => by dsimp only [wt]; rw [if_neg hNotM]; split_ifs <;> omega
        rw [Finset.sum_pair hk01] at hLe
        have := hVal k0; have := hVal k1; omega
    have hDbl1 : 2 * Out.card ≤ ∑ k ∈ Out, ∑ row ∈ S, wt k row := by
      calc 2 * Out.card = ∑ _k ∈ Out, 2 := by simp [mul_comm]
        _ ≤ ∑ k ∈ Out, ∑ row ∈ S, wt k row := Finset.sum_le_sum hLeft
    have hDbl2 : ∑ k ∈ Out, ∑ row ∈ S, wt k row ≤ 2 * S.card := by
      rw [Finset.sum_comm]
      calc ∑ row ∈ S, ∑ k ∈ Out, wt k row ≤ ∑ _row ∈ S, 2 := Finset.sum_le_sum hRight
        _ = 2 * S.card := by simp [mul_comm]
    omega

omit [Nonempty B] in
/-- If a column `m'` of a unitary `W` has 4 distinct rows `r a b` each of Frobenius norm squared `1`
(e.g., rank-1 product blocks with unit rays and unit input kets), then `W` vanishes on ALL other rows of `m'`. -/
lemma ab4_col_supp_eq_four_of_full {W : JointMat} (hWL : Wᴴ * W = 1) {m' : Bus}
    {r : Qubit → Qubit → Bus}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    {vA vB : Qubit → Qubit → Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    (hvA : ∀ a b, ∑ c : Qubit, star (vA a b c) * vA a b c = 1)
    (hvB : ∀ a b, ∑ d : Qubit, star (vB a b d) * vB a b d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1)
    (hW : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m') = η a b * vA a b c * vB a b d * star (ψ a b (x, y))) :
    ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m' = 0 := by
  let S : Finset Bus := {r 0 0, r 0 1, r 1 0, r 1 1}
  have hFrobRow : ∀ a b : Qubit,
      ∑ p : Path, ∑ q : Path, star (W (q, r a b) (p, m')) * W (q, r a b) (p, m') = 1 := by
    intro a b
    have h1 : ∑ p : Path, ∑ q : Path, star (W (q, r a b) (p, m')) * W (q, r a b) (p, m') =
        (η a b * star (η a b)) * (∑ c : Qubit, star (vA a b c) * vA a b c) *
        (∑ d : Qubit, star (vB a b d) * vB a b d) * (∑ p : Path, star (ψ a b p) * ψ a b p) := by
      simp only [Fintype.sum_prod_type, hW, star_mul', star_star, Fin.sum_univ_two]; ring
    rw [h1, norm_one_mul_star (hη a b), hvA a b, hvB a b, hψ a b]; ring
  have hTot : ∑ k : Bus, ∑ p : Path, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m') = 4 := by
    have hCol : ∀ p : Path, ∑ k : Bus, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m') = 1 := by
      intro p
      have h := congrFun (congrFun hWL (p, m')) (p, m')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
      rw [Fintype.sum_prod_type, Finset.sum_comm] at h
      exact h
    calc ∑ k : Bus, ∑ p : Path, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m')
        = ∑ p : Path, ∑ k : Bus, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m') := Finset.sum_comm
      _ = ∑ _p : Path, (1 : ℂ) := Finset.sum_congr rfl fun p _ => hCol p
      _ = 4 := by simp
  have hS_sum : ∑ k ∈ S, ∑ p : Path, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m') = 4 := by
    have hne : ∀ a1 b1 a2 b2 : Qubit, (a1 ≠ a2 ∨ b1 ≠ b2) → r a1 b1 ≠ r a2 b2 := fun a1 b1 a2 b2 h hEq => by
      have ⟨h1, h2⟩ := hrInj _ _ _ _ hEq; rcases h with h | h; exact h h1; exact h h2
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne 0 0 0 1 (Or.inr (by decide)), hne 0 0 1 0 (Or.inl (by decide)), hne 0 0 1 1 (Or.inl (by decide))⟩),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne 0 1 1 0 (Or.inl (by decide)), hne 0 1 1 1 (Or.inl (by decide))⟩),
        Finset.sum_pair (hne 1 0 1 1 (Or.inr (by decide))),
        hFrobRow 0 0, hFrobRow 0 1, hFrobRow 1 0, hFrobRow 1 1]
    norm_num
  have hRest : ∑ k ∈ Finset.univ \ S, ∑ p : Path, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m') = 0 := by
    have hSplit := Finset.sum_sdiff (f := fun k => ∑ p : Path, ∑ q : Path, star (W (q, k) (p, m')) * W (q, k) (p, m')) (Finset.subset_univ S)
    rw [hTot, hS_sum] at hSplit; linear_combination hSplit
  have hRe := congrArg Complex.re hRest
  have hNormSum : ∑ k ∈ Finset.univ \ S, ∑ p : Path, ∑ q : Path, ‖W (q, k) (p, m')‖ ^ 2 = 0 := by
    have hE : ∀ k p q, (star (W (q, k) (p, m')) * W (q, k) (p, m')).re = ‖W (q, k) (p, m')‖ ^ 2 := fun k p q => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    simpa only [hE] using hRe
  intro k hk
  have hkMem : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hk 0 0, hk 0 1, hk 1 0, hk 1 1⟩⟩
  have hK0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hNormSum k hkMem
  ext q p
  have hP0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hK0 p (Finset.mem_univ p)
  have hQ0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hP0 q (Finset.mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hQ0)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Rank-1 product forward matter term evaluation at `⟨ψ | ω | ψ⟩ = 1/4`. -/
lemma ab4_rank1_matter_term {ω : CMatrix Path Path} {W : JointMat} {row col1 col2 : Bus}
    {c1 c2 : ℂ} {u1 u2 v1 v2 : Qubit → ℂ} {ψ : Path → ℂ}
    (hP : ∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ω x1 x2 * ψ x2 = (4 : ℂ)⁻¹)
    (h1 : ∀ x y p q, W ((p, q), row) ((x, y), col1) = c1 * u1 p * v1 q * star (ψ (x, y)))
    (h2 : ∀ x y p q, W ((p, q), row) ((x, y), col2) = c2 * u2 p * v2 q * star (ψ (x, y)))
    (p1 q1 p2 q2 : Qubit) :
    (mediatorBlock W row col1 * ω * (mediatorBlock W row col2)ᴴ) (p1, q1) (p2, q2) =
      (4 : ℂ)⁻¹ * (c1 * star c2) * (u1 p1 * star (u2 p2)) * (v1 q1 * star (v2 q2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
  have hStep : ∀ x2 : Path,
      (∑ x1 : Path, W ((p1, q1), row) (x1, col1) * ω x1 x2) * star (W ((p2, q2), row) (x2, col2)) =
      ((c1 * star c2) * (u1 p1 * star (u2 p2)) * (v1 q1 * star (v2 q2))) *
        (∑ x1 : Path, star (ψ x1) * ω x1 x2 * ψ x2) := by
    intro ⟨x2a, x2b⟩; rw [h2 x2a x2b p2 q2, star_mul', star_mul', star_mul', star_star]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨x1a, x1b⟩ _ => by rw [h1 x1a x1b p1 q1]; ring
  simp_rw [hStep, ← Finset.mul_sum]; rw [Finset.sum_comm, hP]; ring

/-- **Split-Alice `B`-Ring `λ = 1` Law (`ab4_b_ring_lambda_eq_one`):**
When `mB 0 = mB 1 =: mB` (`vAB 1 = vAB 0`) AND `hDisjA : ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0`,
`ctx.hAnn W hW (matUnit mB (mA 0)) = 0` forces `ηB 0 0 * star (η 0 0) = ηB 1 0 * star (η 1 0)` (`λ = 1`)! -/
theorem ab4_b_ring_lambda_eq_one
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {r : Qubit → Qubit → Bus} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hη : ∀ a b, ‖η a b‖ = 1) (hψ : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1)
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hmBeq : mB 0 = mB 1) (hvABeq : vAB 1 = vAB 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hDisjA : ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b) :
    ηB 0 0 * star (η 0 0) = ηB 1 0 * star (η 1 0) ∧
    ηB 0 1 * star (η 0 1) = ηB 1 1 * star (η 1 1) := by
  have hSuppB : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mB 0) = 0 :=
    ab4_col_supp_eq_four_of_full (ctx.hG_unit W hW).1 hrInj (fun a _ => hvAB a) (fun _ _ => hvBp) hηB hψ
      (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq]; exact hWB 1 b x y c d)
  have hAnn := (ctx.hAnn W hW (matUnit (mB 0) (mA 0)) (data.hB1 _ _ (hmBneA 0 0))).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hr01 : r 0 0 ≠ r 1 0 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).1
  have hSub : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
      mediatorBlock W (r 0 0) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r 0 0) (mA 0))ᴴ +
      mediatorBlock W (r 1 0) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r 1 0) (mA 0))ᴴ := by
    have h1 : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
        ∑ k ∈ ({r 0 0, r 1 0} : Finset Bus),
          mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases h1b : k = r 0 1 ∨ k = r 1 1
      · rcases h1b with rfl | rfl
        · rw [show r 0 1 = r 0 (1 - 0) by simp, hDisjA 0 0, Matrix.conjTranspose_zero, Matrix.mul_zero]
        · rw [show r 1 1 = r 1 (1 - 0) by simp, hDisjA 1 0, Matrix.conjTranspose_zero, Matrix.mul_zero]
      · push_neg at h1b
        have hz : mediatorBlock W k (mB 0) = 0 := hSuppB k fun a b => by
          rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
            first | exact hk.1 | exact hk.2 | exact h1b.1 | exact h1b.2
        rw [hz, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, Finset.sum_pair hr01]
  rw [hSub] at hAnn
  obtain ⟨c1, hc1⟩ := unit_vec_ne_zero (hvAB 0)
  obtain ⟨c2, hc2⟩ := unit_vec_ne_zero hvAp
  obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvBp
  obtain ⟨d2, hd2⟩ := unit_vec_ne_zero (hvBA 0)
  have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
  rw [Matrix.add_apply, Matrix.zero_apply,
    ab4_rank1_matter_term (hP 0 0) (hWB 0 0) (hWA 0 0),
    ab4_rank1_matter_term (hP 1 0) (fun x y c d => by rw [hmBeq, hWB 1 0, hvABeq]) (hWA 1 0)] at hAt
  have hFac : ((4 : ℂ)⁻¹ * (vAB 0 c1 * star (vAperp c2)) * (vBperp d1 * star (vBA 0 d2))) *
      (ηB 0 0 * star (ηA 0 0) + ηB 1 0 * star (ηA 1 0)) = 0 := by linear_combination hAt
  have hSum0 := (mul_eq_zero.mp hFac).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc1 (star_ne_zero.mpr hc2)))
      (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
  have hEq0 : ηB 0 0 * star (η 0 0) = ηB 1 0 * star (η 1 0) := by
    have hA0 := hηAorth 0
    have hMul : (η 0 0 * star (ηA 0 0)) * (ηB 0 0 * star (η 0 0) - ηB 1 0 * star (η 1 0)) = 0 := by
      have h1 : η 0 0 * star (η 0 0) = 1 := norm_one_mul_star (hη 0 0)
      have h2 : η 1 0 * star (η 1 0) = 1 := norm_one_mul_star (hη 1 0)
      have h3 : (η 0 0 * star (ηA 0 0)) * (ηB 1 0 * star (η 1 0)) =
          -(η 1 0 * star (ηA 1 0)) * (ηB 1 0 * star (η 1 0)) := by linear_combination (ηB 1 0 * star (η 1 0)) * hA0
      have h4 : -(η 1 0 * star (ηA 1 0)) * (ηB 1 0 * star (η 1 0)) =
          -(ηB 1 0 * star (ηA 1 0)) := by
        calc -(η 1 0 * star (ηA 1 0)) * (ηB 1 0 * star (η 1 0))
            = -(η 1 0 * star (η 1 0)) * (ηB 1 0 * star (ηA 1 0)) := by ring
          _ = -(ηB 1 0 * star (ηA 1 0)) := by rw [h2, neg_mul, one_mul]
      calc (η 0 0 * star (ηA 0 0)) * (ηB 0 0 * star (η 0 0) - ηB 1 0 * star (η 1 0))
          = (η 0 0 * star (η 0 0)) * (ηB 0 0 * star (ηA 0 0)) - (η 0 0 * star (ηA 0 0)) * (ηB 1 0 * star (η 1 0)) := by ring
        _ = (ηB 0 0 * star (ηA 0 0)) + (ηB 1 0 * star (ηA 1 0)) := by rw [h1, one_mul, h3, h4]; ring
        _ = 0 := hSum0
    have hNZ : η 0 0 * star (ηA 0 0) ≠ 0 :=
      mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηA 0 0)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hNZ)
  refine ⟨hEq0, ?_⟩
  have hB0 := congrArg star (hηBorth 0)
  have hB1 := congrArg star (hηBorth 1)
  simp only [star_add, star_mul', star_star, star_zero] at hB0 hB1
  linear_combination hB0 - hB1 - hEq0

/-- **Split-Bob `A`-Ring `μ = 1` Law (`ab4_a_ring_mu_eq_one`):**
Exact `A ↔ B` dual of `ab4_b_ring_lambda_eq_one`: when `mA 0 = mA 1` (`vBA 1 = vBA 0`)
and `hDisjB : ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0`, `ctx.hAnn W hW (matUnit (mB 0) (mA 0)) = 0`
forces `ηA 0 0 * star (η 0 0) = ηA 0 1 * star (η 0 1)` (`μ = 1`)! -/
theorem ab4_a_ring_mu_eq_one
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {r : Qubit → Qubit → Bus} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hη : ∀ a b, ‖η a b‖ = 1) (hψ : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1)
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hDisjB : ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmAeq : mA 0 = mA 1) (hvBAeq : vBA 1 = vBA 0)
    (hmBneA : ∀ a b, mB a ≠ mA b) :
    ηA 0 0 * star (η 0 0) = ηA 0 1 * star (η 0 1) ∧
    ηA 1 0 * star (η 1 0) = ηA 1 1 * star (η 1 1) := by
  have hSuppA : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 :=
    ab4_col_supp_eq_four_of_full (ctx.hG_unit W hW).1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψ
      (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
  have hAnn := (ctx.hAnn W hW (matUnit (mB 0) (mA 0)) (data.hB1 _ _ (hmBneA 0 0))).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hr01 : r 0 0 ≠ r 0 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).2
  have hSub : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
      mediatorBlock W (r 0 0) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r 0 0) (mA 0))ᴴ +
      mediatorBlock W (r 0 1) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r 0 1) (mA 0))ᴴ := by
    have h1 : ∑ k : Bus, mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ =
        ∑ k ∈ ({r 0 0, r 0 1} : Finset Bus),
          mediatorBlock W k (mB 0) * ctx.ω.matrix * (mediatorBlock W k (mA 0))ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_cases h1a : k = r 1 0 ∨ k = r 1 1
      · rcases h1a with rfl | rfl
        · rw [show r 1 0 = r (1 - 0) 0 by simp, hDisjB 0 0, Matrix.zero_mul, Matrix.zero_mul]
        · rw [show r 1 1 = r (1 - 0) 1 by simp, hDisjB 0 1, Matrix.zero_mul, Matrix.zero_mul]
      · push_neg at h1a
        have hz : mediatorBlock W k (mA 0) = 0 := hSuppA k fun a b => by
          rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
            first | exact hk.1 | exact hk.2 | exact h1a.1 | exact h1a.2
        rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]
    rw [h1, Finset.sum_pair hr01]
  rw [hSub] at hAnn
  obtain ⟨c1, hc1⟩ := unit_vec_ne_zero (hvAB 0)
  obtain ⟨c2, hc2⟩ := unit_vec_ne_zero hvAp
  obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvBp
  obtain ⟨d2, hd2⟩ := unit_vec_ne_zero (hvBA 0)
  have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
  rw [Matrix.add_apply, Matrix.zero_apply,
    ab4_rank1_matter_term (hP 0 0) (hWB 0 0) (hWA 0 0),
    ab4_rank1_matter_term (hP 0 1) (hWB 0 1) (fun x y c d => by rw [hmAeq, hWA 0 1, hvBAeq])] at hAt
  have hFac : ((4 : ℂ)⁻¹ * (vAB 0 c1 * star (vAperp c2)) * (vBperp d1 * star (vBA 0 d2))) *
      (ηB 0 0 * star (ηA 0 0) + ηB 0 1 * star (ηA 0 1)) = 0 := by linear_combination hAt
  have hSum0 := (mul_eq_zero.mp hFac).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc1 (star_ne_zero.mpr hc2)))
      (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
  have hEq0 : ηA 0 0 * star (η 0 0) = ηA 0 1 * star (η 0 1) := by
    have hB0 := congrArg star (hηBorth 0)
    simp only [star_add, star_mul', star_star, star_zero] at hB0
    have hMul : (ηB 0 0 * star (η 0 0)) * (star (ηA 0 0) * η 0 0 - star (ηA 0 1) * η 0 1) = 0 := by
      have h1 : η 0 0 * star (η 0 0) = 1 := norm_one_mul_star (hη 0 0)
      have h2 : η 0 1 * star (η 0 1) = 1 := norm_one_mul_star (hη 0 1)
      have h3 : (ηB 0 0 * star (η 0 0)) * (star (ηA 0 1) * η 0 1) =
          -(ηB 0 1 * star (η 0 1)) * (star (ηA 0 1) * η 0 1) := by linear_combination (star (ηA 0 1) * η 0 1) * hB0
      have h4 : -(ηB 0 1 * star (η 0 1)) * (star (ηA 0 1) * η 0 1) =
          -(ηB 0 1 * star (ηA 0 1)) := by
        calc -(ηB 0 1 * star (η 0 1)) * (star (ηA 0 1) * η 0 1)
            = -(η 0 1 * star (η 0 1)) * (ηB 0 1 * star (ηA 0 1)) := by ring
          _ = -(ηB 0 1 * star (ηA 0 1)) := by rw [h2, neg_mul, one_mul]
      calc (ηB 0 0 * star (η 0 0)) * (star (ηA 0 0) * η 0 0 - star (ηA 0 1) * η 0 1)
          = (η 0 0 * star (η 0 0)) * (ηB 0 0 * star (ηA 0 0)) - (ηB 0 0 * star (η 0 0)) * (star (ηA 0 1) * η 0 1) := by ring
        _ = (ηB 0 0 * star (ηA 0 0)) + (ηB 0 1 * star (ηA 0 1)) := by rw [h1, one_mul, h3, h4]; ring
        _ = 0 := hSum0
    have hNZ : ηB 0 0 * star (η 0 0) ≠ 0 :=
      mul_ne_zero (norm_one_ne_zero (hηB 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0)))
    have hSt := sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hNZ)
    have hUn := congrArg star hSt
    simpa [star_mul', star_star, mul_comm] using hUn
  refine ⟨hEq0, ?_⟩
  have hA0 := congrArg star (hηAorth 0)
  have hA1 := congrArg star (hηAorth 1)
  simp only [star_add, star_mul', star_star, star_zero] at hA0 hA1
  linear_combination hA0 - hA1 - hEq0

omit [Nonempty B] in
/-- `MonoA` preserves `RowRayAB4` verbatim (`A`-split → `A`-split, `B`-split → `B`-split)! -/
lemma ab4_row_monoA_preserves {W : JointMat} {g : SiteMat} (hgUnitR : g * gᴴ = 1)
    {row l : Bus} {A : CMatrix Qubit Qubit} (hAL : Aᴴ * A = 1) (hAR : A * Aᴴ = 1)
    (hColG : ∀ a c m', g (c, m') (a, row) = if m' = l then A c a else 0)
    (hRow : RowRayAB4 W row) :
    RowRayAB4 (localLiftA g * W) l := by
  have hMul : ∀ a b c d q, (localLiftA g * W) ((c, d), l) ((a, b), q) =
      ∑ a' : Qubit, A c a' * W ((a', d), row) ((a, b), q) := by
    intro a b c d q; rw [localLiftA_mul_apply, Finset.sum_eq_single row]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a' c l, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hAR hColG a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ row)).elim
  rcases hRow with ⟨col, UA, UB, ζ, ψ, hInj, hUAL, hUAR, hUB, hζ, hψ, hSupp, hW⟩ |
      ⟨col, UB, UA, ζ, ψ, hInj, hUBL, hUBR, hUA, hζ, hψ, hSupp, hW⟩
  · left
    refine ⟨col, A * UA, UB, ζ, ψ, hInj, ?_, ?_, hUB, hζ, hψ, ?_, ?_⟩
    · calc (A * UA)ᴴ * (A * UA) = UAᴴ * (Aᴴ * A) * UA := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hAL, Matrix.mul_one, hUAL]
    · calc (A * UA) * (A * UA)ᴴ = A * (UA * UAᴴ) * Aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUAR, Matrix.mul_one, hAR]
    · intro q hq; ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), l) ((a, b), q) = 0
      rw [hMul]; apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), row) ((a, b), q) = 0 := congrFun (congrFun (hSupp q hq) (a', d)) (a, b)
      rw [hz, mul_zero]
    · intro i j a b c d; rw [hMul]; simp_rw [hW i j a b]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · right
    refine ⟨col, UB, fun i => A * UA i, ζ, ψ, hInj, hUBL, hUBR, fun i => ⟨?_, ?_⟩, hζ, hψ, ?_, ?_⟩
    · calc (A * UA i)ᴴ * (A * UA i) = (UA i)ᴴ * (Aᴴ * A) * UA i := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hAL, Matrix.mul_one, (hUA i).1]
    · calc (A * UA i) * (A * UA i)ᴴ = A * (UA i * (UA i)ᴴ) * Aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [(hUA i).2, Matrix.mul_one, hAR]
    · intro q hq; apply mediatorBlock_swapWholeMatrix_zero
      ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), l) ((a, b), q) = 0
      rw [hMul]; apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), row) ((a, b), q) = 0 := congrFun (congrFun (hSupp q hq) (d, a')) (b, a)
      rw [hz, mul_zero]
    · intro i j a b c d
      change (localLiftA g * W) ((d, c), l) ((b, a), col i j) = _
      rw [hMul]
      have hW' : ∀ a', W ((a', c), row) ((b, a), col i j) = ζ i j * UB c i * UA i a' j * star (ψ (a, b)) := fun a' =>
        hW i j a b c a'
      simp_rw [hW']; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **5-Line Unitary-Difference Rigidity (`unit_diff_nilp_ne_smul_diag`):**
For two `2×2` unitaries `U0, U1` and ONB `{v, vperp}` of `ℂ²`, let
`Z0 := U0 (|vperp⟩⟨vperp| - |v⟩⟨v|) U0ᴴ`, `Z1 := U1 (|vperp⟩⟨vperp| - |v⟩⟨v|) U1ᴴ`,
`E0 := U0 |v⟩⟨vperp| U0ᴴ`, `E1 := U1 |v⟩⟨vperp| U1ᴴ`.
If `E0 - E1 = γ • (Z0 - Z1)` for ANY `γ : ℂ`, then `Z0 = Z1` AND `E0 = E1`! -/
lemma unit_diff_nilp_ne_smul_diag {U0 U1 : CMatrix Qubit Qubit} {v vperp : Qubit → ℂ} {γ : ℂ}
    (hU0L : U0ᴴ * U0 = 1) (hU0R : U0 * U0ᴴ = 1) (hU1L : U1ᴴ * U1 = 1) (_hU1R : U1 * U1ᴴ = 1)
    (hv : ∑ i : Qubit, star (v i) * v i = 1) (hvp : ∑ i : Qubit, star (vperp i) * vperp i = 1)
    (horth : ∑ i : Qubit, star (v i) * vperp i = 0)
    (hEq : U0 * Matrix.vecMulVec v (star vperp) * U0ᴴ - U1 * Matrix.vecMulVec v (star vperp) * U1ᴴ =
      γ • (U0 * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * U0ᴴ -
           U1 * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * U1ᴴ)) :
    U0 * Matrix.vecMulVec v (star v) * U0ᴴ = U1 * Matrix.vecMulVec v (star v) * U1ᴴ ∧
    U0 * Matrix.vecMulVec v (star vperp) * U0ᴴ = U1 * Matrix.vecMulVec v (star vperp) * U1ᴴ := by
  let M : CMatrix Qubit Qubit := fun i j => if j = 0 then v i else vperp i
  have hML : Mᴴ * M = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hv
    · simpa using horth
    · have hs := congrArg star horth; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hvp
  have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
  let V : CMatrix Qubit Qubit := Mᴴ * U0ᴴ * U1 * M
  have hVL : Vᴴ * V = 1 := by
    calc Vᴴ * V = Mᴴ * U1ᴴ * (U0 * (M * Mᴴ) * U0ᴴ) * U1 * M := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Mᴴ * (U1ᴴ * U1) * M := by rw [hMR, Matrix.mul_one, hU0R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU1L, Matrix.mul_one, hML]
  have hVR : V * Vᴴ = 1 := mul_eq_one_comm.mp hVL
  -- Conjugate `hEq` by `(U0 * M)ᴴ · (U0 * M)`!
  have hConj : matUnit (0 : Qubit) 1 - V * matUnit 0 1 * Vᴴ =
      γ • ((matUnit 1 1 - matUnit 0 0) - V * (matUnit 1 1 - matUnit 0 0) * Vᴴ) := by
    have h1 := congrArg (fun X => (U0 * M)ᴴ * X * (U0 * M)) hEq
    dsimp only at h1
    rw [Matrix.mul_smul, Matrix.smul_mul] at h1
    have hE0 : (U0 * M)ᴴ * (U0 * Matrix.vecMulVec v (star vperp) * U0ᴴ) * (U0 * M) = matUnit 0 1 := by
      have hS : (U0 * M)ᴴ * (U0 * Matrix.vecMulVec v (star vperp) * U0ᴴ) * (U0 * M) =
          Mᴴ * Matrix.vecMulVec v (star vperp) * M := by
        calc _ = Mᴴ * (U0ᴴ * U0) * Matrix.vecMulVec v (star vperp) * (U0ᴴ * U0) * M := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Mᴴ * Matrix.vecMulVec v (star vperp) * M := by rw [hU0L, Matrix.mul_one, Matrix.mul_one]
      rw [hS]; ext i j
      have h2 : (Mᴴ * Matrix.vecMulVec v (star vperp) * M) i j = (Mᴴ * M) i 0 * (Mᴴ * M) 1 j := by
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      rw [h2, hML]; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp [matUnit]
    have hZ0 : (U0 * M)ᴴ * (U0 * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * U0ᴴ) * (U0 * M) =
        matUnit 1 1 - matUnit 0 0 := by
      have hS : (U0 * M)ᴴ * (U0 * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * U0ᴴ) * (U0 * M) =
          Mᴴ * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * M := by
        calc _ = Mᴴ * (U0ᴴ * U0) * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * (U0ᴴ * U0) * M := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Mᴴ * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * M := by
              rw [hU0L, Matrix.mul_one, Matrix.mul_one]
      rw [hS]; ext i j
      have h2 : (Mᴴ * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * M) i j =
          (Mᴴ * M) i 1 * (Mᴴ * M) 1 j - (Mᴴ * M) i 0 * (Mᴴ * M) 0 j := by
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      rw [h2, hML]; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> simp [matUnit]
    have hE1 : (U0 * M)ᴴ * (U1 * Matrix.vecMulVec v (star vperp) * U1ᴴ) * (U0 * M) = V * matUnit 0 1 * Vᴴ := by
      have hM : Matrix.vecMulVec v (star vperp) = M * matUnit 0 1 * Mᴴ := by
        ext i j; simp [M, matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      rw [hM]; simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hZ1 : (U0 * M)ᴴ * (U1 * (Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v)) * U1ᴴ) * (U0 * M) =
        V * (matUnit 1 1 - matUnit 0 0) * Vᴴ := by
      have hM : Matrix.vecMulVec vperp (star vperp) - Matrix.vecMulVec v (star v) = M * (matUnit 1 1 - matUnit 0 0) * Mᴴ := by
        ext i j; simp [M, matUnit, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]; ring
      rw [hM]; simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hE0, hE1, hZ0, hZ1] at h1; exact h1
  -- Extract entries `(0, 0)` and `(1, 0)` of `hConj`!
  have h00 := congrFun (congrFun hConj 0) 0
  have h10 := congrFun (congrFun hConj 1) 0
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, ite_true, ite_false,
    show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, and_self, and_false, false_and,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub] at h00 h10
  have hNorm0 : V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1) = 1 := by
    have h := congrFun (congrFun hVR 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hNormC0 : star (V 0 0) * V 0 0 + star (V 1 0) * V 1 0 = 1 := by
    have h := congrFun (congrFun hVL 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hOrthR : V 1 0 * star (V 0 0) + V 1 1 * star (V 0 1) = 0 := by
    have h := congrFun (congrFun hVR 1) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hZ00 : -(1 : ℂ) - (V 0 1 * star (V 0 1) - V 0 0 * star (V 0 0)) = -2 * (V 0 1 * star (V 0 1)) := by
    linear_combination hNorm0
  have hZ10 : -(V 1 1 * star (V 0 1) - V 1 0 * star (V 0 0)) = 2 * (V 1 0 * star (V 0 0)) := by
    linear_combination -hOrthR
  have hE00' : -(V 0 0 * star (V 0 1)) = γ * (-2 * (V 0 1 * star (V 0 1))) := by
    rw [← hZ00]; linear_combination h00
  have hE10' : -(V 1 0 * star (V 0 1)) = γ * (2 * (V 1 0 * star (V 0 0))) := by
    rw [← hZ10]; linear_combination h10
  -- Eliminate `γ`: `2 * (V 1 0 * star (V 0 1)) * (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1))`?
  -- Better: `V 1 0 * star (V 0 0) * (-(V 0 0 * star (V 0 1))) + V 0 1 * star (V 0 1) * (-(V 1 0 * star (V 0 1))) = 0`!
  have hElim : V 1 0 * star (V 0 1) * (V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1)) = 0 := by
    linear_combination -(V 1 0 * star (V 0 0)) * hE00' - (V 0 1 * star (V 0 1)) * hE10'
  rw [hNorm0, mul_one] at hElim
  have hV10_zero : V 1 0 = 0 := by
    rcases mul_eq_zero.mp hElim with h | h
    · exact h
    · have h01 : V 0 1 = 0 := star_eq_zero.mp h
      rw [h01, zero_mul, add_zero] at hNorm0
      have hSq : star (V 1 0) * V 1 0 = 0 := by linear_combination hNormC0 - hNorm0
      have hRe := congrArg Complex.re hSq
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re,
        Complex.normSq_eq_norm_sq] at hRe
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hRe)
  have hV01_zero : V 0 1 = 0 := by
    rw [hV10_zero, star_zero, zero_mul, add_zero] at hNormC0
    have hSq : V 0 1 * star (V 0 1) = 0 := by linear_combination hNorm0 - hNormC0
    have hRe := congrArg Complex.re hSq
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re,
      Complex.normSq_eq_norm_sq] at hRe
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hRe)
  -- Since `V 0 1 = 0` and `V 1 0 = 0`, `V` is diagonal (`V * diag * Vᴴ = diag`), so `Z0 = Z1` AND `E0 = E1`!
  have hV00_norm : V 0 0 * star (V 0 0) = 1 := by rw [hV01_zero, zero_mul, add_zero] at hNorm0; exact hNorm0
  have hV11_norm : V 1 1 * star (V 1 1) = 1 := by
    have h := congrFun (congrFun hVR 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hV10_zero] using h
  have hPconj : V * matUnit (0 : Qubit) 0 * Vᴴ = matUnit 0 0 := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp only [matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ite_true, ite_false,
        show (1 : Qubit) ≠ 0 by decide, and_self, and_false, false_and,
        hV01_zero, hV10_zero, star_zero, mul_one, mul_zero, zero_mul, add_zero]
    exact hV00_norm
  have hZeq : V * (matUnit (1 : Qubit) 1 - matUnit 0 0) * Vᴴ = matUnit 1 1 - matUnit 0 0 := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp only [matUnit, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ite_true, ite_false,
        show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, and_self, and_false, false_and,
        hV01_zero, hV10_zero, star_zero, mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
    · linear_combination -hV00_norm
    · exact hV11_norm
  have hEconj : matUnit (0 : Qubit) 1 - V * matUnit 0 1 * Vᴴ = 0 := by rw [hZeq, sub_self, smul_zero] at hConj; exact hConj
  have hUM_L : (U0 * M)ᴴ * (U0 * M) = 1 := by
    calc _ = Mᴴ * (U0ᴴ * U0) * M := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU0L, Matrix.mul_one, hML]
  constructor
  · have hP0 : (U0 * M) * matUnit (0 : Qubit) 0 * (U0 * M)ᴴ = U0 * Matrix.vecMulVec v (star v) * U0ᴴ := by
      have hM : M * matUnit (0 : Qubit) 0 * Mᴴ = Matrix.vecMulVec v (star v) := by
        ext i j; simp [M, matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      calc (U0 * M) * matUnit 0 0 * (U0 * M)ᴴ = U0 * (M * matUnit 0 0 * Mᴴ) * U0ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U0 * Matrix.vecMulVec v (star v) * U0ᴴ := by rw [hM]
    have hP1 : (U0 * M) * (V * matUnit (0 : Qubit) 0 * Vᴴ) * (U0 * M)ᴴ = U1 * Matrix.vecMulVec v (star v) * U1ᴴ := by
      have hUMV : (U0 * M) * V = U1 * M := by
        calc (U0 * M) * (Mᴴ * U0ᴴ * U1 * M) = U0 * (M * Mᴴ) * U0ᴴ * U1 * M := by simp only [Matrix.mul_assoc]
          _ = (U0 * U0ᴴ) * U1 * M := by rw [hMR, Matrix.mul_one]
          _ = U1 * M := by rw [hU0R, Matrix.one_mul]
      have hM : M * matUnit (0 : Qubit) 0 * Mᴴ = Matrix.vecMulVec v (star v) := by
        ext i j; simp [M, matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      calc (U0 * M) * (V * matUnit 0 0 * Vᴴ) * (U0 * M)ᴴ
          = ((U0 * M) * V) * matUnit 0 0 * ((U0 * M) * V)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U1 * (M * matUnit 0 0 * Mᴴ) * U1ᴴ := by rw [hUMV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U1 * Matrix.vecMulVec v (star v) * U1ᴴ := by rw [hM]
    rw [← hP0, ← hP1, hPconj]
  · have hE0 : (U0 * M) * matUnit (0 : Qubit) 1 * (U0 * M)ᴴ = U0 * Matrix.vecMulVec v (star vperp) * U0ᴴ := by
      have hM : M * matUnit (0 : Qubit) 1 * Mᴴ = Matrix.vecMulVec v (star vperp) := by
        ext i j; simp [M, matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      calc _ = U0 * (M * matUnit 0 1 * Mᴴ) * U0ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hM]
    have hE1 : (U0 * M) * (V * matUnit (0 : Qubit) 1 * Vᴴ) * (U0 * M)ᴴ = U1 * Matrix.vecMulVec v (star vperp) * U1ᴴ := by
      have hUMV : (U0 * M) * V = U1 * M := by
        calc (U0 * M) * (Mᴴ * U0ᴴ * U1 * M) = U0 * (M * Mᴴ) * U0ᴴ * U1 * M := by simp only [Matrix.mul_assoc]
          _ = (U0 * U0ᴴ) * U1 * M := by rw [hMR, Matrix.mul_one]
          _ = U1 * M := by rw [hU0R, Matrix.one_mul]
      have hM : M * matUnit (0 : Qubit) 1 * Mᴴ = Matrix.vecMulVec v (star vperp) := by
        ext i j; simp [M, matUnit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      calc _ = ((U0 * M) * V) * matUnit 0 1 * ((U0 * M) * V)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U1 * (M * matUnit 0 1 * Mᴴ) * U1ᴴ := by rw [hUMV]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hM]
    rw [← hE0, ← hE1, (sub_eq_zero.mp hEconj).symm]

/-! ### Section 6C: `RowRayAB4` Pairwise-Column Matching & Closed `4×4` Law -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any two rank-1 product columns `q1, q2` sitting on the same `RowRayAB4 W row` share the SAME
1D input bra `ψ` (up to unit phase) and have orthogonal output kets whenever `q1 ≠ q2`! -/
lemma ab4_row_two_cols_match {W : JointMat} {row q1 q2 : Bus}
    {η1 η2 : ℂ} {u1 w1 u2 w2 : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hRow : RowRayAB4 W row)
    (hη1 : ‖η1‖ = 1) (hη2 : ‖η2‖ = 1)
    (hu1 : ∑ c : Qubit, star (u1 c) * u1 c = 1) (hw1 : ∑ d : Qubit, star (w1 d) * w1 d = 1)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1)
    (hu2 : ∑ c : Qubit, star (u2 c) * u2 c = 1) (hw2 : ∑ d : Qubit, star (w2 d) * w2 d = 1)
    (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hW1 : ∀ x y c d, W ((c, d), row) ((x, y), q1) = η1 * u1 c * w1 d * star (ψ1 (x, y)))
    (hW2 : ∀ x y c d, W ((c, d), row) ((x, y), q2) = η2 * u2 c * w2 d * star (ψ2 (x, y))) :
    (∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ p : Path, ψ2 p = φ * ψ1 p) ∧
    (q1 ≠ q2 → (∑ c : Qubit, star (u1 c) * u2 c) * (∑ d : Qubit, star (w1 d) * w2 d) = 0) := by
  have hFromA : ∀ (U : JointMat) (u1' w1' u2' w2' : Qubit → ℂ) (ψ1' ψ2' : Path → ℂ),
      RowRayAB4A U row →
      (∑ c : Qubit, star (u1' c) * u1' c = 1) → (∑ d : Qubit, star (w1' d) * w1' d = 1) →
      (∑ p : Path, star (ψ1' p) * ψ1' p = 1) →
      (∑ c : Qubit, star (u2' c) * u2' c = 1) → (∑ d : Qubit, star (w2' d) * w2' d = 1) →
      (∑ p : Path, star (ψ2' p) * ψ2' p = 1) →
      (∀ x y c d, U ((c, d), row) ((x, y), q1) = η1 * u1' c * w1' d * star (ψ1' (x, y))) →
      (∀ x y c d, U ((c, d), row) ((x, y), q2) = η2 * u2' c * w2' d * star (ψ2' (x, y))) →
      (∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ p : Path, ψ2' p = φ * ψ1' p) ∧
      (q1 ≠ q2 → (∑ c : Qubit, star (u1' c) * u2' c) * (∑ d : Qubit, star (w1' d) * w2' d) = 0) := by
    intro U u1' w1' u2' w2' ψ1' ψ2' hRA hu1' hw1' hψ1' hu2' hw2' hψ2' hU1 hU2
    rcases hRA with ⟨col, UA, UB, ζ, ψ0, hInj, hUAL, _, hUB, hζ, hψ0, hSupp, hU⟩
    have hMatchOne : ∀ (q : Bus) (η' : ℂ) (u' w' : Qubit → ℂ) (ψ' : Path → ℂ),
        ‖η'‖ = 1 → (∑ c, star (u' c) * u' c = 1) → (∑ d, star (w' d) * w' d = 1) →
        (∑ p, star (ψ' p) * ψ' p = 1) →
        (∀ x y c d, U ((c, d), row) ((x, y), q) = η' * u' c * w' d * star (ψ' (x, y))) →
        ∃ (i j : Qubit) (φ : ℂ) (γ : ℂ), q = col i j ∧ ‖φ‖ = 1 ∧ γ ≠ 0 ∧
          (∀ p : Path, ψ' p = φ * ψ0 p) ∧
          (∀ c d : Qubit, u' c * w' d = γ * (UA c i * UB i d j)) := by
      intro q η' u' w' ψ' hη' hu' hw' hψ' hUq
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hu'
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hw'
      have hp0_ex : ∃ p : Path, ψ' p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ'
      obtain ⟨⟨x0, y0⟩, hp0⟩ := hp0_ex
      have hNZ : mediatorBlock U row q ≠ 0 := by
        intro h0; have hAt := congrFun (congrFun h0 (c0, d0)) (x0, y0)
        change U ((c0, d0), row) ((x0, y0), q) = 0 at hAt; rw [hUq] at hAt
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη') hc0) hd0)
          (star_ne_zero.mpr hp0) hAt
      have hIn : ∃ i j, q = col i j := by by_contra h; push_neg at h; exact hNZ (hSupp q h)
      obtain ⟨i, j, rfl⟩ := hIn
      have hEqAt : ∀ x y c d, η' * u' c * w' d * star (ψ' (x, y)) =
          ζ i j * UA c i * UB i d j * star (ψ0 (x, y)) := fun x y c d => by rw [← hUq, hU]
      let φ : ℂ := star ((ζ i j * UA c0 i * UB i d0 j) / (η' * u' c0 * w' d0))
      have hDen : η' * u' c0 * w' d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη') hc0) hd0
      have hψEq : ∀ p : Path, ψ' p = φ * ψ0 p := by
        intro ⟨x, y⟩
        have h1 := hEqAt x y c0 d0
        have h2 : star (ψ' (x, y)) = ((ζ i j * UA c0 i * UB i d0 j) / (η' * u' c0 * w' d0)) * star (ψ0 (x, y)) := by
          rw [div_mul_eq_mul_div, eq_div_iff hDen]; linear_combination h1
        have h3 := congrArg star h2; simpa only [star_star, star_mul', φ] using h3
      have hφNorm : ‖φ‖ = 1 := by
        have h1 : (1 : ℂ) = (star φ * φ) * 1 := by
          calc (1 : ℂ) = ∑ p : Path, star (ψ' p) * ψ' p := hψ'.symm
            _ = ∑ p : Path, star (φ * ψ0 p) * (φ * ψ0 p) := Finset.sum_congr rfl fun p _ => by rw [hψEq]
            _ = (star φ * φ) * ∑ p : Path, star (ψ0 p) * ψ0 p := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by simp only [star_mul']; ring
            _ = (star φ * φ) * 1 := by rw [hψ0]
        have hRe := congrArg Complex.re h1
        rw [mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
          Complex.normSq_eq_norm_sq] at hRe
        nlinarith [norm_nonneg φ]
      have hψ0_nz : ψ0 (x0, y0) ≠ 0 := by
        intro h0; apply hp0; rw [hψEq, h0, mul_zero]
      let γ : ℂ := (ζ i j * star (ψ0 (x0, y0))) / (η' * star (ψ' (x0, y0)))
      have hγNZ : γ ≠ 0 := by
        have h1 : ζ i j * star (ψ0 (x0, y0)) ≠ 0 := mul_ne_zero (norm_one_ne_zero (hζ i j)) (star_ne_zero.mpr hψ0_nz)
        have h2 : η' * star (ψ' (x0, y0)) ≠ 0 := mul_ne_zero (norm_one_ne_zero hη') (star_ne_zero.mpr hp0)
        exact div_ne_zero h1 h2
      refine ⟨i, j, φ, γ, rfl, hφNorm, hγNZ, hψEq, fun c d => ?_⟩
      have h1 := hEqAt x0 y0 c d
      have hDen2 : η' * star (ψ' (x0, y0)) ≠ 0 := mul_ne_zero (norm_one_ne_zero hη') (star_ne_zero.mpr hp0)
      dsimp only [γ]; rw [div_mul_eq_mul_div, eq_div_iff hDen2]; linear_combination h1
    obtain ⟨i1, j1, φ1, γ1, hq1, hφ1, hγ1, hψ1_eq, huw1⟩ := hMatchOne q1 η1 u1' w1' ψ1' hη1 hu1' hw1' hψ1' hU1
    obtain ⟨i2, j2, φ2, γ2, hq2, hφ2, hγ2, hψ2_eq, huw2⟩ := hMatchOne q2 η2 u2' w2' ψ2' hη2 hu2' hw2' hψ2' hU2
    constructor
    · refine ⟨φ2 * star φ1, by simp [hφ1, hφ2], fun p => ?_⟩
      rw [hψ2_eq p, hψ1_eq p]
      have h1 : star φ1 * φ1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hφ1
      calc φ2 * ψ0 p = φ2 * ((star φ1 * φ1) * ψ0 p) := by rw [h1, one_mul]
        _ = φ2 * star φ1 * (φ1 * ψ0 p) := by ring
    · intro hne
      have hneIJ : i1 ≠ i2 ∨ j1 ≠ j2 := by
        by_contra hEq; push_neg at hEq; apply hne; rw [hq1, hq2, hEq.1, hEq.2]
      have hSum : (∑ c : Qubit, star (u1' c) * u2' c) * (∑ d : Qubit, star (w1' d) * w2' d) =
          (star γ1 * γ2) * (∑ c : Qubit, star (UA c i1) * UA c i2) * (∑ d : Qubit, star (UB i1 d j1) * UB i2 d j2) := by
        have hL : (∑ c : Qubit, star (u1' c) * u2' c) * (∑ d : Qubit, star (w1' d) * w2' d) =
            ∑ c : Qubit, ∑ d : Qubit, star (u1' c * w1' d) * (u2' c * w2' d) := by
          simp only [Fin.sum_univ_two, star_mul']; ring
        rw [hL]; simp_rw [huw1, huw2]
        simp only [Fin.sum_univ_two, star_mul']; ring
      rw [hSum]
      by_cases hi : i1 = i2
      · subst hi
        have hj : j1 ≠ j2 := hneIJ.resolve_left (fun h => h rfl)
        have hB0 : ∑ d : Qubit, star (UB i1 d j1) * UB i1 d j2 = 0 := by
          have h := congrFun (congrFun (hUB i1).1 j1) j2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hj] using h
        rw [hB0, mul_zero]
      · have hA0 : ∑ c : Qubit, star (UA c i1) * UA c i2 = 0 := by
          have h := congrFun (congrFun hUAL i1) i2
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hi] using h
        rw [hA0, mul_zero, zero_mul]
  rcases hRow with hA | hB
  · exact hFromA W u1 w1 u2 w2 ψ1 ψ2 hA hu1 hw1 hψ1 hu2 hw2 hψ2 hW1 hW2
  · obtain ⟨hψEq, hOrth⟩ := hFromA (swapWholeMatrix W) w1 u1 w2 u2 (fun p => ψ1 (p.2, p.1)) (fun p => ψ2 (p.2, p.1)) hB
      hw1 hu1 (by rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψ1; exact hψ1)
      hw2 hu2 (by rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψ2; exact hψ2)
      (fun x y c d => by change W ((d, c), row) ((y, x), q1) = _; rw [hW1]; ring)
      (fun x y c d => by change W ((d, c), row) ((y, x), q2) = _; rw [hW2]; ring)
    refine ⟨?_, fun hne => by rw [mul_comm]; exact hOrth hne⟩
    obtain ⟨φ, hφ, hp⟩ := hψEq
    exact ⟨φ, hφ, fun ⟨x, y⟩ => hp (y, x)⟩

/-- On a Closed `4×4` `ColRayAB4` block (`mB 0 = mB 1`, `mA 0 = mA 1`), `ctx.hAnn W (matUnit mB mA)`
forces `λ_0 = λ_1 ∨ μ_0 = μ_1`, AND exhibits the unique 4th column `mAB` supported on the exact same
4 rows `{r 0 0, r 0 1, r 1 0, r 1 1}` with orthogonal product ket `|vA4, vB4⟩` and exact phases `ηAB`! -/
theorem ab4_closed_4x4_phases
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hAuto : AutoStateRankGe3 W) {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1)
    (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hmBeq : mB 0 = mB 1) (hvABeq : vAB 1 = vAB 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1)
    (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hmAeq : mA 0 = mA 1) (hvBAeq : vBA 1 = vBA 0)
    (hmBneA : ∀ a b, mB a ≠ mA b) :
    (ηB 0 0 * star (η 0 0) = ηB 1 0 * star (η 1 0) ∨ ηA 0 0 * star (η 0 0) = ηA 0 1 * star (η 0 1)) ∧
    ∃ (mAB : Bus) (vA4 vB4 : Qubit → ℂ) (ηAB : Qubit → Qubit → ℂ),
      mAB ≠ m ∧ mAB ≠ mB 0 ∧ mAB ≠ mA 0 ∧
      (∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k mAB = 0) ∧
      (∑ c : Qubit, star (vA4 c) * vA4 c = 1) ∧
      (∑ d : Qubit, star (vB4 d) * vB4 d = 1) ∧
      (∀ a b, ‖ηAB a b‖ = 1) ∧
      (∀ a b x y c d, W ((c, d), r a b) ((x, y), mAB) = ηAB a b * vA4 c * vB4 d * star (ψ a b (x, y))) ∧
      ((∑ c : Qubit, star (vA c) * vA4 c) * (∑ d : Qubit, star (vB d) * vB4 d) = 0) ∧
      ((∑ c : Qubit, star (vAB 0 c) * vA4 c) * (∑ d : Qubit, star (vBperp d) * vB4 d) = 0) ∧
      ((∑ c : Qubit, star (vAperp c) * vA4 c) * (∑ d : Qubit, star (vBA 0 d) * vB4 d) = 0) ∧
      (∑ a : Qubit, ∑ b : Qubit, η a b * star (ηAB a b) = 0) ∧
      (∑ a : Qubit, ∑ b : Qubit, ηB a b * star (ηAB a b) = 0) ∧
      (∑ a : Qubit, ∑ b : Qubit, ηA a b * star (ηAB a b) = 0) := by
  have hUnitW := ctx.hG_unit W hW
  have hψN : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1 := fun a b => by simpa using hψ a b a b
  have hSuppB : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mB 0) = 0 :=
    ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun a _ => hvAB a) (fun _ _ => hvBp) hηB hψN
      (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq]; exact hWB 1 b x y c d)
  have hSuppA : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 :=
    ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψN
      (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
  have hSumGrid : ∀ (f : Bus → CMatrix Path Path), (∀ k, (∀ a b, k ≠ r a b) → f k = 0) →
      ∑ k : Bus, f k = ∑ a : Qubit, ∑ b : Qubit, f (r a b) := by
    intro f hf
    let S : Finset Bus := {r 0 0, r 0 1, r 1 0, r 1 1}
    have h1 : ∑ k : Bus, f k = ∑ k ∈ S, f k := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k fun a b => by
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          first | exact hk.1 | exact hk.2.1 | exact hk.2.2.1 | exact hk.2.2.2
    rw [h1]
    have h00_01 : r 0 0 ≠ r 0 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).2
    have h00_10 : r 0 0 ≠ r 1 0 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).1
    have h00_11 : r 0 0 ≠ r 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).1
    have h01_10 : r 0 1 ≠ r 1 0 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).1
    have h01_11 : r 0 1 ≠ r 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).1
    have h10_11 : r 1 0 ≠ r 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj _ _ _ _ h).2
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h00_01, h00_10, h00_11, h01_10, h01_11, h10_11, or_self, not_false_eq_true,
      Finset.sum_singleton, Fin.sum_univ_two]; abel
  let lam0 := ηB 0 0 * star (η 0 0); let lam1 := ηB 1 0 * star (η 1 0)
  let mu0 := ηA 0 0 * star (η 0 0); let mu1 := ηA 0 1 * star (η 0 1)
  have hB01 : ηB 0 1 * star (η 0 1) = -lam0 := by
    have h := congrArg star (hηBorth 0); simp only [star_add, star_mul', star_star, star_zero] at h; linear_combination h
  have hB11 : ηB 1 1 * star (η 1 1) = -lam1 := by
    have h := congrArg star (hηBorth 1); simp only [star_add, star_mul', star_star, star_zero] at h; linear_combination h
  have hA10 : ηA 1 0 * star (η 1 0) = -mu0 := by
    have h := congrArg star (hηAorth 0); simp only [star_add, star_mul', star_star, star_zero] at h; linear_combination h
  have hA11 : ηA 1 1 * star (η 1 1) = -mu1 := by
    have h := congrArg star (hηAorth 1); simp only [star_add, star_mul', star_star, star_zero] at h; linear_combination h
  -- Step 1: `λ_0 = λ_1 ∨ μ_0 = μ_1` from `ctx.hAnn W hW (matUnit (mB 0) (mA 0)) = 0`!
  have hLamOrMu : lam0 = lam1 ∨ mu0 = mu1 := by
    have hAnn := (ctx.hAnn W hW (matUnit (mB 0) (mA 0)) (data.hB1 _ _ (hmBneA 0 0))).1
    rw [partialTraceRight_mul_matUnit, hSumGrid _ fun k hk => by rw [hSuppB k hk, Matrix.zero_mul, Matrix.zero_mul]] at hAnn
    obtain ⟨c1, hc1⟩ := unit_vec_ne_zero (hvAB 0); obtain ⟨c2, hc2⟩ := unit_vec_ne_zero hvAp
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvBp; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero (hvBA 0)
    have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
    have hT : ∀ a b, (mediatorBlock W (r a b) (mB 0) * ctx.ω.matrix * (mediatorBlock W (r a b) (mA 0))ᴴ) (c1, d1) (c2, d2) =
        (4 : ℂ)⁻¹ * (ηB a b * star (ηA a b)) * (vAB 0 c1 * star (vAperp c2)) * (vBperp d1 * star (vBA 0 d2)) := fun a b =>
      ab4_rank1_matter_term (hP a b)
        (fun x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq])
        (fun x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq])
        c1 d1 c2 d2
    rw [hT 0 0, hT 0 1, hT 1 0, hT 1 1] at hAt
    have hFac : ((4 : ℂ)⁻¹ * (vAB 0 c1 * star (vAperp c2)) * (vBperp d1 * star (vBA 0 d2))) *
        (ηB 0 0 * star (ηA 0 0) + ηB 0 1 * star (ηA 0 1) + ηB 1 0 * star (ηA 1 0) + ηB 1 1 * star (ηA 1 1)) = 0 := by
      linear_combination hAt
    have hSum0 := (mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc1 (star_ne_zero.mpr hc2)))
        (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
    have hTerm : ∀ a b, ηB a b * star (ηA a b) = (ηB a b * star (η a b)) * star (ηA a b * star (η a b)) := fun a b => by
      have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
      simp only [star_mul', star_star]
      linear_combination -(ηB a b * star (ηA a b)) * h1
    rw [hTerm 0 0, hTerm 0 1, hTerm 1 0, hTerm 1 1, hB01, hB11, hA10, hA11] at hSum0
    simp only [star_neg] at hSum0
    have hProd : (lam0 - lam1) * (star mu0 - star mu1) = 0 := by linear_combination hSum0
    rcases mul_eq_zero.mp hProd with hL | hM
    · exact Or.inl (sub_eq_zero.mp hL)
    · have hMs : star mu0 = star mu1 := sub_eq_zero.mp hM
      exact Or.inr (by simpa using congrArg star hMs)
  -- Step 2: Find the 4th nonzero column `mAB` on row `r 0 0`!
  obtain ⟨q0, q1, q2, q3, h01, h02, h03, h12, h13, h23, hz0, hz1, hz2, hz3⟩ :=
    ab4_row_has_four_nonzero_cols (hRow 0 0)
  have hEx4 : ∃ mAB : Bus, mAB ≠ m ∧ mAB ≠ mB 0 ∧ mAB ≠ mA 0 ∧ mediatorBlock W (r 0 0) mAB ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have hIn : ∀ q : Bus, mediatorBlock W (r 0 0) q ≠ 0 → q = m ∨ q = mB 0 ∨ q = mA 0 := by
      intro q hq; by_contra hN; push_neg at hN; exact hq (hAll q hN.1 hN.2.1 hN.2.2)
    rcases hIn q0 hz0 with rfl | rfl | rfl <;> rcases hIn q1 hz1 with h1 | h1 | h1 <;>
      rcases hIn q2 hz2 with h2 | h2 | h2 <;> rcases hIn q3 hz3 with h3 | h3 | h3
    all_goals first
      | exact h01 h1.symm | exact h02 h2.symm | exact h03 h3.symm
      | exact h12 (h1.trans h2.symm) | exact h13 (h1.trans h3.symm) | exact h23 (h2.trans h3.symm)
  obtain ⟨mAB, hmAB_m, hmAB_B, hmAB_A, hmAB_nz⟩ := hEx4
  obtain ⟨vA4, vB4, hvA4, hvB4, hConstAB⟩ := ab4_row_col_const_ray hAuto (hRow 0 0) hmAB_nz
  -- Define `ζ a b : ℂ` (`0` if `mediatorBlock W (r a b) mAB = 0`, else the unit coefficient on `r a b`)!
  have hRowCoef : ∀ a b, ∃ ζab : ℂ, (mediatorBlock W (r a b) mAB = 0 → ζab = 0) ∧
      (mediatorBlock W (r a b) mAB ≠ 0 → ‖ζab‖ = 1) ∧
      (∀ x y c d, W ((c, d), r a b) ((x, y), mAB) = ζab * vA4 c * vB4 d * star (ψ a b (x, y))) := by
    intro a b
    by_cases hz : mediatorBlock W (r a b) mAB = 0
    · refine ⟨0, fun _ => rfl, fun h => (h hz).elim, fun x y c d => ?_⟩
      simpa using congrFun (congrFun hz (c, d)) (x, y)
    · obtain ⟨η4, ψ4, hη4, hψ4N, hW4'⟩ := hConstAB (r a b) (hRow a b) hz
      obtain ⟨⟨φ, hφ, hψEq⟩, _⟩ := ab4_row_two_cols_match (hRow a b) (hη a b) hη4 hvA hvB (hψN a b)
        hvA4 hvB4 hψ4N (hWm a b) hW4'
      refine ⟨η4 * star φ, fun h => (hz h).elim, fun _ => by simp [hη4, hφ], fun x y c d => ?_⟩
      rw [hW4' x y c d, hψEq (x, y), star_mul']; ring
  choose ηAB hηAB_zero hηAB_norm hWAB using hRowCoef
  -- Three linear equations on `z a b := η a b * star (ηAB a b)` from `(m, mAB)`, `(mB, mAB)`, `(mA, mAB)`!
  have hAnnSum : ∀ (q : Bus) (u w : Qubit → ℂ) (ηq : Qubit → Qubit → ℂ),
      q ≠ mAB → (∀ k, (∀ a b, k ≠ r a b) → mediatorBlock W k q = 0) →
      (∑ c, star (u c) * u c = 1) → (∑ d, star (w d) * w d = 1) →
      (∀ a b x y c d, W ((c, d), r a b) ((x, y), q) = ηq a b * u c * w d * star (ψ a b (x, y))) →
      ∑ a : Qubit, ∑ b : Qubit, ηq a b * star (ηAB a b) = 0 := by
    intro q u w ηq hne hSq hu hw hWq
    have hAnn := (ctx.hAnn W hW (matUnit q mAB) (data.hB1 q mAB hne)).1
    rw [partialTraceRight_mul_matUnit, hSumGrid _ fun k hk => by rw [hSq k hk, Matrix.zero_mul, Matrix.zero_mul]] at hAnn
    obtain ⟨c1, hc1⟩ := unit_vec_ne_zero hu; obtain ⟨c2, hc2⟩ := unit_vec_ne_zero hvA4
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hw; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvB4
    have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two] at hAt
    have hT : ∀ a b, (mediatorBlock W (r a b) q * ctx.ω.matrix * (mediatorBlock W (r a b) mAB)ᴴ) (c1, d1) (c2, d2) =
        (4 : ℂ)⁻¹ * (ηq a b * star (ηAB a b)) * (u c1 * star (vA4 c2)) * (w d1 * star (vB4 d2)) := fun a b =>
      ab4_rank1_matter_term (hP a b) (hWq a b) (hWAB a b) c1 d1 c2 d2
    rw [hT 0 0, hT 0 1, hT 1 0, hT 1 1] at hAt
    have hFac : ((4 : ℂ)⁻¹ * (u c1 * star (vA4 c2)) * (w d1 * star (vB4 d2))) *
        (∑ a : Qubit, ∑ b : Qubit, ηq a b * star (ηAB a b)) = 0 := by
      simp only [Fin.sum_univ_two]; linear_combination hAt
    exact (mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hc1 (star_ne_zero.mpr hc2)))
        (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
  have hS_m := hAnnSum m vA vB η hmAB_m.symm hSupp hvA hvB hWm
  have hS_B := hAnnSum (mB 0) (vAB 0) vBperp ηB hmAB_B.symm hSuppB (hvAB 0) hvBp
    (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq])
  have hS_A := hAnnSum (mA 0) vAperp (vBA 0) ηA hmAB_A.symm hSuppA hvAp (hvBA 0)
    (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq])
  -- Prove EVERY `mediatorBlock W (r a b) mAB ≠ 0` (so `‖ηAB a b‖ = 1` on all 4 rows)!
  let z : Qubit → Qubit → ℂ := fun a b => η a b * star (ηAB a b)
  have hz00_nz : z 0 0 ≠ 0 := mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηAB_norm 0 0 hmAB_nz)))
  have hAllZ_nz : ∀ a b, z a b ≠ 0 := by
    have hConvB : ∀ a b, ηB a b * star (ηAB a b) = (ηB a b * star (η a b)) * z a b := fun a b => by
      have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
      calc ηB a b * star (ηAB a b) = (η a b * star (η a b)) * (ηB a b * star (ηAB a b)) := by rw [h1, one_mul]
        _ = (ηB a b * star (η a b)) * (η a b * star (ηAB a b)) := by ring
    have hConvA : ∀ a b, ηA a b * star (ηAB a b) = (ηA a b * star (η a b)) * z a b := fun a b => by
      have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
      calc ηA a b * star (ηAB a b) = (η a b * star (η a b)) * (ηA a b * star (ηAB a b)) := by rw [h1, one_mul]
        _ = (ηA a b * star (η a b)) * (η a b * star (ηAB a b)) := by ring
    simp only [Fin.sum_univ_two] at hS_m hS_B hS_A
    rw [hConvB 0 0, hConvB 0 1, hConvB 1 0, hConvB 1 1, hB01, hB11] at hS_B
    rw [hConvA 0 0, hConvA 0 1, hConvA 1 0, hConvA 1 1, hA10, hA11] at hS_A
    have hLam0_nz : lam0 ≠ 0 := mul_ne_zero (norm_one_ne_zero (hηB 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0)))
    have hMu0_nz : mu0 ≠ 0 := mul_ne_zero (norm_one_ne_zero (hηA 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 0)))
    have hMu1_nz : mu1 ≠ 0 := mul_ne_zero (norm_one_ne_zero (hηA 0 1)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 1)))
    have hLam1_nz : lam1 ≠ 0 := mul_ne_zero (norm_one_ne_zero (hηB 1 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 1 0)))
    rcases hLamOrMu with hL | hM
    · -- `lam0 = lam1`: `z 0 0 + z 1 0 = 0`, `z 0 1 + z 1 1 = 0`, and `2 * mu0 * z 0 0 + 2 * mu1 * z 0 1 = 0`!
      dsimp only [lam0, lam1, mu0, mu1, z] at hS_m hS_B hS_A hL
      have hBdiv : z 0 0 - z 0 1 + z 1 0 - z 1 1 = 0 := by
        have h1 : lam0 * (z 0 0 - z 0 1 + z 1 0 - z 1 1) = 0 := by
          dsimp only [lam0, z]; rw [← hL] at hS_B; linear_combination hS_B
        exact (mul_eq_zero.mp h1).resolve_left hLam0_nz
      have hZ10 : z 1 0 = -z 0 0 := by dsimp only [z] at hBdiv ⊢; linear_combination (hS_m + hBdiv) / 2
      have hZ11 : z 1 1 = -z 0 1 := by dsimp only [z] at hBdiv ⊢; linear_combination (hS_m - hBdiv) / 2
      have hZ01_eq : mu1 * z 0 1 = -(mu0 * z 0 0) := by
        dsimp only [mu0, mu1, z] at hZ10 hZ11 ⊢; rw [hZ10, hZ11] at hS_A; linear_combination hS_A / 2
      have hz01_nz : z 0 1 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hZ01_eq
        exact mul_ne_zero hMu0_nz hz00_nz (neg_eq_zero.mp hZ01_eq.symm)
      intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · exact hz00_nz
      · exact hz01_nz
      · rw [hZ10]; exact neg_ne_zero.mpr hz00_nz
      · rw [hZ11]; exact neg_ne_zero.mpr hz01_nz
    · -- `mu0 = mu1`: `z 0 0 + z 0 1 = 0`, `z 1 0 + z 1 1 = 0`, and `2 * lam0 * z 0 0 + 2 * lam1 * z 1 0 = 0`!
      dsimp only [lam0, lam1, mu0, mu1, z] at hS_m hS_B hS_A hM
      have hAdiv : z 0 0 + z 0 1 - z 1 0 - z 1 1 = 0 := by
        have h1 : mu0 * (z 0 0 + z 0 1 - z 1 0 - z 1 1) = 0 := by
          dsimp only [mu0, z]; rw [← hM] at hS_A; linear_combination hS_A
        exact (mul_eq_zero.mp h1).resolve_left hMu0_nz
      have hZ01 : z 0 1 = -z 0 0 := by dsimp only [z] at hAdiv ⊢; linear_combination (hS_m + hAdiv) / 2
      have hZ11 : z 1 1 = -z 1 0 := by dsimp only [z] at hAdiv ⊢; linear_combination (hS_m - hAdiv) / 2
      have hZ10_eq : lam1 * z 1 0 = -(lam0 * z 0 0) := by
        dsimp only [lam0, lam1, z] at hZ01 hZ11 ⊢; rw [hZ01, hZ11] at hS_B; linear_combination hS_B / 2
      have hz10_nz : z 1 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hZ10_eq
        exact mul_ne_zero hLam0_nz hz00_nz (neg_eq_zero.mp hZ10_eq.symm)
      intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · exact hz00_nz
      · rw [hZ01]; exact neg_ne_zero.mpr hz00_nz
      · exact hz10_nz
      · rw [hZ11]; exact neg_ne_zero.mpr hz10_nz
  have hAllNZ : ∀ a b, mediatorBlock W (r a b) mAB ≠ 0 := fun a b h0 =>
    hAllZ_nz a b (by simp [z, hηAB_zero a b h0])
  have hηAB_unit : ∀ a b, ‖ηAB a b‖ = 1 := fun a b => hηAB_norm a b (hAllNZ a b)
  have hSuppAB : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k mAB = 0 :=
    ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvA4) (fun _ _ => hvB4) hηAB_unit hψN hWAB
  have hOrth_m := (ab4_row_two_cols_match (hRow 0 0) (hη 0 0) (hηAB_unit 0 0) hvA hvB (hψN 0 0) hvA4 hvB4 (hψN 0 0)
    (hWm 0 0) (hWAB 0 0)).2 hmAB_m.symm
  have hOrth_B := (ab4_row_two_cols_match (hRow 0 0) (hηB 0 0) (hηAB_unit 0 0) (hvAB 0) hvBp (hψN 0 0) hvA4 hvB4 (hψN 0 0)
    (hWB 0 0) (hWAB 0 0)).2 hmAB_B.symm
  have hOrth_A := (ab4_row_two_cols_match (hRow 0 0) (hηA 0 0) (hηAB_unit 0 0) hvAp (hvBA 0) (hψN 0 0) hvA4 hvB4 (hψN 0 0)
    (hWA 0 0) (hWAB 0 0)).2 hmAB_A.symm
  exact ⟨hLamOrMu, mAB, vA4, vB4, ηAB, hmAB_m, hmAB_B, hmAB_A, hSuppAB, hvA4, hvB4, hηAB_unit, hWAB,
    hOrth_m, hOrth_B, hOrth_A, hS_m, hS_B, hS_A⟩

/-! ### Section 6D: `L0-Routing-V9(3)` (`ab4_row_pairA_split`) -/

/-- **Pre-Lemma `L0-Routing-V9(3)` (`ab4_row_pairA_split`):**
If `r0` is a `RowRayAB4 W r0` row paired by `g` (`PairA`) with `r' ≠ r0` into `{k0, k1}` (`k0 ≠ k1`),
and ALL 4 columns of `r0` miss `r'` (`∀ q, mediatorBlock W r0 q ≠ 0 → mediatorBlock W r' q = 0`),
then EXACTLY 2 columns of `r0` (`c0 0 ≠ c0 1`) land on `k0` (and vanish on `k1`) with Alice ray `uY s`,
orthogonal Bob rays `{vB0, vB1}`, and bra `ψ`; and EXACTLY 2 columns of `r0` (`c1 0 ≠ c1 1`) land on `k1`
(and vanish on `k0`) with Alice ray `uY s`, orthogonal Bob rays `{vB0', vB1'}`, and bra `ψ`! -/
theorem ab4_row_pairA_split
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r0 r' k0 k1 : Bus} {s t : Qubit} {z00 z10 z01 z11 : ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s c * (if r = k0 then z00 * star (uY t a) else if r = k1 then z10 * star (uY (1 - t) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r') =
      uY (1 - s) c * (if r = k0 then z01 * star (uY t a) else if r = k1 then z11 * star (uY (1 - t) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG0' : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRow : RowRayAB4 W r0)
    (hDisj : ∀ q : Bus, mediatorBlock W r0 q ≠ 0 → mediatorBlock W r' q = 0) :
    ∃ (c0 c1 : Qubit → Bus) (UB0 UB1 : CMatrix Qubit Qubit) (ζ0 ζ1 : Qubit → ℂ) (ψ : Path → ℂ),
      c0 0 ≠ c0 1 ∧ c1 0 ≠ c1 1 ∧ (∀ j0 j1, c0 j0 ≠ c1 j1) ∧
      UB0ᴴ * UB0 = 1 ∧ UB0 * UB0ᴴ = 1 ∧ UB1ᴴ * UB1 = 1 ∧ UB1 * UB1ᴴ = 1 ∧
      (∀ j, ‖ζ0 j‖ = 1) ∧ (∀ j, ‖ζ1 j‖ = 1) ∧ (∑ p : Path, star (ψ p) * ψ p = 1) ∧
      (∀ q : Bus, (∀ j, q ≠ c0 j) → (∀ j, q ≠ c1 j) → mediatorBlock W r0 q = 0) ∧
      (∀ j, mediatorBlock (localLiftA g * W) k1 (c0 j) = 0) ∧
      (∀ j, mediatorBlock (localLiftA g * W) k0 (c1 j) = 0) ∧
      (∀ j x y c d, (localLiftA g * W) ((c, d), k0) ((x, y), c0 j) =
        ζ0 j * uY s c * UB0 d j * star (ψ (x, y))) ∧
      (∀ j x y c d, (localLiftA g * W) ((c, d), k1) ((x, y), c1 j) =
        ζ1 j * uY s c * UB1 d j * star (ψ (x, y))) := by
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr' hColG0 hColG0' hRowG0 hRowG0'
  have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
  have huY_unit : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth0 : ∑ a : Qubit, star (uY t a) * uY (1 - t) a = 0 := by simpa [ht_ne] using uY_orth t (1 - t)
  have huY_orth1 : ∑ a : Qubit, star (uY (1 - t) a) * uY t a = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t) t
  -- Helper: given a `4`-column representation `col, vAcol, vBcol, ζcol, ψ` of `r0`, every column aligns to `uY t` or `uY (1-t)`!
  -- Handle `RowRayAB4A W r0` and `RowRayAB4A (swapWholeMatrix W) r0` cleanly!
  rcases hRow with ⟨col, UA, UB, ζ, ψ, hInj, hUAL, _, hUB, hζ, hψ, hSupp, hW0⟩ |
      ⟨col, UB, UA, ζ, ψ, hInj, hUBL, _, hUA, hζ, hψ, hSupp, hW0⟩
  · -- **`A`-split row `r0`:** `UA · 0` aligns to `uY t` or `uY (1-t)`, so one `i0` goes to `k0` and `1 - i0` goes to `k1`!
    have hUA_u : ∀ i, ∑ c : Qubit, star (UA c i) * UA c i = 1 := fun i => by
      have h := congrFun (congrFun hUAL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUB_u : ∀ i j, ∑ d : Qubit, star (UB i d j) * UB i d j = 1 := fun i j => by
      have h := congrFun (congrFun (hUB i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hNZ : ∀ i j, mediatorBlock W r0 (col i j) ≠ 0 := by
      intro i j h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero (hUA_u i); obtain ⟨d, hd⟩ := unit_vec_ne_zero (hUB_u i j)
      have hp : ∃ p : Path, ψ p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), r0) ((x, y), col i j) = 0 at hAt
      rw [hW0] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ i j)) hc) hd) (star_ne_zero.mpr hxy) hAt
    have hAlign0 := ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hζ 0 0) (hUB_u 0 0) hψ
      (fun a b c d => hW0 0 0 a b c d) (hDisj (col 0 0) (hNZ 0 0)) hColG0 hColG0' hRowG0 hRowG0'
    obtain ⟨t0, φ0, hφ0, hUA0⟩ := uY_align_of_orth (hUA_u 0) hAlign0
    have hUA01_orth : ∑ c : Qubit, star (UA c 0) * UA c 1 = 0 := by
      have h := congrFun (congrFun hUAL 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, show (0 : Qubit) ≠ 1 by decide] using h
    have hUA1_orth : ∑ c : Qubit, star (uY t0 c) * UA c 1 = 0 := by
      have h1 : star φ0 * ∑ c : Qubit, star (uY t0 c) * UA c 1 = 0 := by
        calc star φ0 * ∑ c : Qubit, star (uY t0 c) * UA c 1
            = ∑ c : Qubit, star (φ0 * uY t0 c) * UA c 1 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
          _ = ∑ c : Qubit, star (UA c 0) * UA c 1 := Finset.sum_congr rfl fun c _ => by rw [hUA0]
          _ = 0 := hUA01_orth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ0))
    have ht0_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
    obtain ⟨φ1, hφ1, hUA1⟩ := unit_orth_vec_eq_smul (huY_unit t0) (huY_unit (1 - t0)) (hUA_u 1)
      (by simpa [ht0_ne] using uY_orth t0 (1 - t0)) hUA1_orth
    -- Pick `i0 : Qubit` with `UA · i0 = φ_i0 • uY t` and `UA · (1 - i0) = φ_{1-i0} • uY (1 - t)`!
    have hPick : ∃ (i0 : Qubit) (γ0 γ1 : ℂ), ‖γ0‖ = 1 ∧ ‖γ1‖ = 1 ∧
        (∀ c, UA c i0 = γ0 * uY t c) ∧ (∀ c, UA c (1 - i0) = γ1 * uY (1 - t) c) := by
      by_cases htEq : t0 = t
      · subst htEq; exact ⟨0, φ0, φ1, hφ0, hφ1, hUA0, hUA1⟩
      · have h1 : t0 = 1 - t := qubit_eq_one_sub_of_ne htEq
        subst h1
        have h2 : 1 - (1 - t) = t := by rcases qubit_cases t with rfl | rfl <;> decide
        exact ⟨1, φ1, φ0, hφ1, hφ0, fun c => by simpa [h2] using hUA1 c, hUA0⟩
    obtain ⟨i0, γ0, γ1, hγ0, hγ1, hUAt, hUAtp⟩ := hPick
    have hi0_ne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
    refine ⟨fun j => col i0 j, fun j => col (1 - i0) j, UB i0, UB (1 - i0),
      fun j => z00 * ζ i0 j * γ0, fun j => z10 * ζ (1 - i0) j * γ1, ψ,
      fun h => (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).2,
      fun h => (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).2,
      fun j0 j1 h => hi0_ne (hInj _ _ _ _ h).1,
      (hUB i0).1, (hUB i0).2, (hUB (1 - i0)).1, (hUB (1 - i0)).2,
      fun j => by simp [hz00, hζ, hγ0], fun j => by simp [hz10, hζ, hγ1], hψ,
      fun q h0 h1 => hSupp q fun i j hq => by
        by_cases hi : i = i0
        · subst hi; exact h0 j hq
        · have hi1 : i = 1 - i0 := qubit_eq_one_sub_of_ne hi
          subst hi1; exact h1 j hq,
      ?_, ?_, ?_, ?_⟩
    · intro j; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), col i0 j) = 0; rw [hK1]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i0 j) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i0 j)) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0, hUAt]
      have hS : ∑ a' : Qubit, star (uY (1 - t) a') * (ζ i0 j * (γ0 * uY t a') * UB i0 d j * star (ψ (x, y))) =
          (ζ i0 j * γ0 * UB i0 d j * star (ψ (x, y))) * ∑ a' : Qubit, star (uY (1 - t) a') * uY t a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_orth1, mul_zero, mul_zero]
    · intro j; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), col (1 - i0) j) = 0; rw [hK0]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col (1 - i0) j) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ (1 - i0) j)) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0, hUAtp]
      have hS : ∑ a' : Qubit, star (uY t a') * (ζ (1 - i0) j * (γ1 * uY (1 - t) a') * UB (1 - i0) d j * star (ψ (x, y))) =
          (ζ (1 - i0) j * γ1 * UB (1 - i0) d j * star (ψ (x, y))) * ∑ a' : Qubit, star (uY t a') * uY (1 - t) a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_orth0, mul_zero, mul_zero]
    · intro j x y c d; rw [hK0]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i0 j) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i0 j)) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0, hUAt]
      have hS : ∑ a' : Qubit, star (uY t a') * (ζ i0 j * (γ0 * uY t a') * UB i0 d j * star (ψ (x, y))) =
          (ζ i0 j * γ0 * UB i0 d j * star (ψ (x, y))) * ∑ a' : Qubit, star (uY t a') * uY t a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_unit t, mul_one]; ring
    · intro j x y c d; rw [hK1]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col (1 - i0) j) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ (1 - i0) j)) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0, hUAtp]
      have hS : ∑ a' : Qubit, star (uY (1 - t) a') * (ζ (1 - i0) j * (γ1 * uY (1 - t) a') * UB (1 - i0) d j * star (ψ (x, y))) =
          (ζ (1 - i0) j * γ1 * UB (1 - i0) d j * star (ψ (x, y))) * ∑ a' : Qubit, star (uY (1 - t) a') * uY (1 - t) a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_unit (1 - t), mul_one]; ring
  · -- **`B`-split row `r0`:** for EACH Bob branch `i ∈ {0, 1}`, `UA i` aligns to `{uY t, uY (1-t)}`!
    let ψs : Path → ℂ := fun p => ψ (p.2, p.1)
    have hψs : ∑ p : Path, star (ψs p) * ψs p = 1 := by
      dsimp only [ψs]; rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψ; exact hψ
    have hW0' : ∀ i j x y c d, W ((c, d), r0) ((x, y), col i j) =
        ζ i j * UA i c j * UB d i * star (ψs (x, y)) := fun i j x y c d => by
      have h := hW0 i j y x d c
      change W ((c, d), r0) ((x, y), col i j) = _ at h
      dsimp only [ψs]; linear_combination h
    have hUB_u : ∀ i, ∑ d : Qubit, star (UB d i) * UB d i = 1 := fun i => by
      have h := congrFun (congrFun hUBL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUA_u : ∀ i j, ∑ c : Qubit, star (UA i c j) * UA i c j = 1 := fun i j => by
      have h := congrFun (congrFun (hUA i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hNZ : ∀ i j, mediatorBlock W r0 (col i j) ≠ 0 := by
      intro i j h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero (hUA_u i j); obtain ⟨d, hd⟩ := unit_vec_ne_zero (hUB_u i)
      have hp : ∃ p : Path, ψs p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψs
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), r0) ((x, y), col i j) = 0 at hAt
      rw [hW0'] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hζ i j)) hc) hd) (star_ne_zero.mpr hxy) hAt
    have hAlignBranch : ∀ i : Qubit, ∃ (j0 : Qubit) (γ0 γ1 : ℂ), ‖γ0‖ = 1 ∧ ‖γ1‖ = 1 ∧
        (∀ c, UA i c j0 = γ0 * uY t c) ∧ (∀ c, UA i c (1 - j0) = γ1 * uY (1 - t) c) := by
      intro i
      have hAlign := ab4_disjoint_pairA_align data hW hg hr' hk01 hz00 hz10 (hζ i 0) (hUB_u i) hψs
        (fun a b c d => hW0' i 0 a b c d) (hDisj (col i 0) (hNZ i 0)) hColG0 hColG0' hRowG0 hRowG0'
      obtain ⟨t0, φ0, hφ0, hUA0⟩ := uY_align_of_orth (hUA_u i 0) hAlign
      have hUA01_orth : ∑ c : Qubit, star (UA i c 0) * UA i c 1 = 0 := by
        have h := congrFun (congrFun (hUA i).1 0) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, show (0 : Qubit) ≠ 1 by decide] using h
      have hUA1_orth : ∑ c : Qubit, star (uY t0 c) * UA i c 1 = 0 := by
        have h1 : star φ0 * ∑ c : Qubit, star (uY t0 c) * UA i c 1 = 0 := by
          calc star φ0 * ∑ c : Qubit, star (uY t0 c) * UA i c 1
              = ∑ c : Qubit, star (φ0 * uY t0 c) * UA i c 1 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
            _ = ∑ c : Qubit, star (UA i c 0) * UA i c 1 := Finset.sum_congr rfl fun c _ => by rw [hUA0]
            _ = 0 := hUA01_orth
        exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ0))
      have ht0_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
      obtain ⟨φ1, hφ1, hUA1⟩ := unit_orth_vec_eq_smul (huY_unit t0) (huY_unit (1 - t0)) (hUA_u i 1)
        (by simpa [ht0_ne] using uY_orth t0 (1 - t0)) hUA1_orth
      by_cases htEq : t0 = t
      · subst htEq; exact ⟨0, φ0, φ1, hφ0, hφ1, hUA0, hUA1⟩
      · have h1 : t0 = 1 - t := qubit_eq_one_sub_of_ne htEq
        subst h1
        have h2 : 1 - (1 - t) = t := by rcases qubit_cases t with rfl | rfl <;> decide
        exact ⟨1, φ1, φ0, hφ1, hφ0, fun c => by simpa [h2] using hUA1 c, hUA0⟩
    choose j0 γ0 γ1 hγ0 hγ1 hUAt hUAtp using hAlignBranch
    have hUBR : UB * UBᴴ = 1 := mul_eq_one_comm.mp hUBL
    refine ⟨fun i => col i (j0 i), fun i => col i (1 - j0 i), UB, UB,
      fun i => z00 * ζ i (j0 i) * γ0 i, fun i => z10 * ζ i (1 - j0 i) * γ1 i, ψs,
      fun h => (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1,
      fun h => (by decide : (0 : Qubit) ≠ 1) (hInj _ _ _ _ h).1,
      fun i0 i1 h => by
        obtain ⟨hi, hj⟩ := hInj _ _ _ _ h; subst hi
        exact (by rcases qubit_cases (j0 i0) with h' | h' <;> simp [h'] at hj),
      hUBL, hUBR, hUBL, hUBR,
      fun i => by simp [hz00, hζ, hγ0], fun i => by simp [hz10, hζ, hγ1], hψs,
      fun q h0 h1 => by
        have hs : mediatorBlock (swapWholeMatrix W) r0 q = 0 := hSupp q fun i j hq => by
          by_cases hj : j = j0 i
          · subst hj; exact h0 i hq
          · have hj1 : j = 1 - j0 i := qubit_eq_one_sub_of_ne hj
            subst hj1; exact h1 i hq
        simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hs,
      ?_, ?_, ?_, ?_⟩
    · intro i; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k1) ((x, y), col i (j0 i)) = 0; rw [hK1]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i (j0 i)) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i (j0 i))) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0', hUAt]
      have hS : ∑ a' : Qubit, star (uY (1 - t) a') * (ζ i (j0 i) * (γ0 i * uY t a') * UB d i * star (ψs (x, y))) =
          (ζ i (j0 i) * γ0 i * UB d i * star (ψs (x, y))) * ∑ a' : Qubit, star (uY (1 - t) a') * uY t a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_orth1, mul_zero, mul_zero]
    · intro i; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), col i (1 - j0 i)) = 0; rw [hK0]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i (1 - j0 i)) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i (1 - j0 i))) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0', hUAtp]
      have hS : ∑ a' : Qubit, star (uY t a') * (ζ i (1 - j0 i) * (γ1 i * uY (1 - t) a') * UB d i * star (ψs (x, y))) =
          (ζ i (1 - j0 i) * γ1 i * UB d i * star (ψs (x, y))) * ∑ a' : Qubit, star (uY t a') * uY (1 - t) a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_orth0, mul_zero, mul_zero]
    · intro i x y c d; rw [hK0]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i (j0 i)) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i (j0 i))) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0', hUAt]
      have hS : ∑ a' : Qubit, star (uY t a') * (ζ i (j0 i) * (γ0 i * uY t a') * UB d i * star (ψs (x, y))) =
          (ζ i (j0 i) * γ0 i * UB d i * star (ψs (x, y))) * ∑ a' : Qubit, star (uY t a') * uY t a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_unit t, mul_one]; ring
    · intro i x y c d; rw [hK1]
      have hz' : ∀ a', W ((a', d), r') ((x, y), col i (1 - j0 i)) = 0 := fun a' =>
        congrFun (congrFun (hDisj _ (hNZ i (1 - j0 i))) (a', d)) (x, y)
      simp only [hz', mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hW0', hUAtp]
      have hS : ∑ a' : Qubit, star (uY (1 - t) a') * (ζ i (1 - j0 i) * (γ1 i * uY (1 - t) a') * UB d i * star (ψs (x, y))) =
          (ζ i (1 - j0 i) * γ1 i * UB d i * star (ψs (x, y))) * ∑ a' : Qubit, star (uY (1 - t) a') * uY (1 - t) a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [hS, huY_unit (1 - t), mul_one]; ring

/-! ### Section 6E: Complete `L3-Mono` (`ab4_l3_mono`) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma unit_eq_smul_of_outer_eq {U0 U1 : CMatrix Qubit Qubit} {u v : Qubit → ℂ}
    (hU0L : U0ᴴ * U0 = 1) (hU1L : U1ᴴ * U1 = 1)
    (hu : ∑ i : Qubit, star (u i) * u i = 1) (hv : ∑ i : Qubit, star (v i) * v i = 1)
    (huv : ∑ i : Qubit, star (u i) * v i = 0)
    (hEq : U0 * Matrix.vecMulVec u (star v) * U0ᴴ = U1 * Matrix.vecMulVec u (star v) * U1ᴴ) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ U1 = γ • U0 := by
  have hAt : ∀ c1 c2 : Qubit, U0.mulVec u c1 * star (U0.mulVec v c2) = U1.mulVec u c1 * star (U1.mulVec v c2) := by
    intro c1 c2
    have h := congrFun (congrFun hEq c1) c2
    have hL : (U0 * Matrix.vecMulVec u (star v) * U0ᴴ) c1 c2 = U0.mulVec u c1 * star (U0.mulVec v c2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    have hR : (U1 * Matrix.vecMulVec u (star v) * U1ᴴ) c1 c2 = U1.mulVec u c1 * star (U1.mulVec v c2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    rw [hL, hR] at h; exact h
  obtain ⟨γ, hγ, huEq, hvEq⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit hU0L hu)
    (unit_mulVec_unit hU0L hv) (unit_mulVec_unit hU1L hu) (unit_mulVec_unit hU1L hv) hAt
  let M : CMatrix Qubit Qubit := fun i j => if j = 0 then u i else v i
  have hML : Mᴴ * M = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hu
    · simpa using huv
    · have hs := congrArg star huv; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hv
  have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
  have hMulM : U1 * M = (γ • U0) * M := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, M, Fin.sum_univ_two]
    rcases qubit_cases j with rfl | rfl
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc] using huEq i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_add, mul_assoc] using hvEq i
  refine ⟨γ, hγ, ?_⟩
  calc U1 = U1 * (M * Mᴴ) := by rw [hMR, Matrix.mul_one]
    _ = (U1 * M) * Mᴴ := by rw [Matrix.mul_assoc]
    _ = ((γ • U0) * M) * Mᴴ := by rw [hMulM]
    _ = (γ • U0) * (M * Mᴴ) := by rw [Matrix.mul_assoc]
    _ = γ • U0 := by rw [hMR, Matrix.mul_one]

/-- Reusable `MonoA` forward-matter sum extractor on a 4-row `ColRayAB4` grid! -/
lemma ab4_mono_ann_sum
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {r l : Qubit → Qubit → Bus} {U : Qubit → Qubit → CMatrix Qubit Qubit}
    {ψ : Qubit → Qubit → Path → ℂ} {q1 q2 : Bus}
    {η1 η2 : Qubit → Qubit → ℂ} {u1 u2 : Qubit → Qubit → Qubit → ℂ} {w1 w2 : Qubit → ℂ}
    (hlInj : ∀ a1 b1 a2 b2, l a1 b1 = l a2 b2 → a1 = a2 ∧ b1 = b2)
    (hUR : ∀ a b, U a b * (U a b)ᴴ = 1)
    (hColG : ∀ a b a' c m', g (c, m') (a', r a b) = if m' = l a b then U a b c a' else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hq12 : q1 ≠ q2)
    (hSupp : (∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k q1 = 0) ∨
      (∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k q2 = 0))
    (hw1 : ∑ d : Qubit, star (w1 d) * w1 d = 1) (hw2 : ∑ d : Qubit, star (w2 d) * w2 d = 1)
    (hW1 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), q1) = η1 a b * u1 a b c * w1 d * star (ψ a b (x, y)))
    (hW2 : ∀ a b x y c d, W ((c, d), r a b) ((x, y), q2) = η2 a b * u2 a b c * w2 d * star (ψ a b (x, y))) :
    ∑ a : Qubit, ∑ b : Qubit,
      (η1 a b * star (η2 a b)) • (U a b * Matrix.vecMulVec (u1 a b) (star (u2 a b)) * (U a b)ᴴ) = 0 := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hMulRow : ∀ a b x y c d q, W' ((c, d), l a b) ((x, y), q) =
      ∑ a' : Qubit, U a b c a' * W ((a', d), r a b) ((x, y), q) := by
    intro a b x y c d q; change (localLiftA g * W) ((c, d), l a b) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single (r a b)]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a b a' c (l a b), if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR (hUR a b) (hColG a b) a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hOffZero : ∀ k : Bus, (∀ a b, k ≠ l a b) →
      mediatorBlock W' k q1 = 0 ∨ mediatorBlock W' k q2 = 0 := by
    intro k hk
    have hLift : ∀ q, (∀ row, (∀ a b, row ≠ r a b) → mediatorBlock W row q = 0) → mediatorBlock W' k q = 0 := by
      intro q hSq; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), q) = 0
      rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _; apply Finset.sum_eq_zero; intro a' _
      by_cases hIn : ∃ a b, row = r a b
      · obtain ⟨a, b, rfl⟩ := hIn; rw [hColG a b a' c k, if_neg (hk a b), zero_mul]
      · push_neg at hIn; have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSq row hIn) (a', d)) (x, y)
        rw [hz, mul_zero]
    rcases hSupp with hS1 | hS2
    · exact Or.inl (hLift q1 hS1)
    · exact Or.inr (hLift q2 hS2)
  have hAnn := (ctx.hAnn W' hW'mem (matUnit q1 q2) (data.hB1 q1 q2 hq12)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  let SL : Finset Bus := {l 0 0, l 0 1, l 1 0, l 1 1}
  have hSumL : ∑ k : Bus, mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ =
      ∑ a : Qubit, ∑ b : Qubit, mediatorBlock W' (l a b) q1 * ctx.ω.matrix * (mediatorBlock W' (l a b) q2)ᴴ := by
    have h1 : ∑ k : Bus, mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ =
        ∑ k ∈ SL, mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
      simp only [SL, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases hOffZero k fun a b => by
        rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          first | exact hk.1 | exact hk.2.1 | exact hk.2.2.1 | exact hk.2.2.2 with hz | hz
      · rw [hz, Matrix.zero_mul, Matrix.zero_mul]
      · rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]
    rw [h1]
    have h00_01 : l 0 0 ≠ l 0 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).2
    have h00_10 : l 0 0 ≠ l 1 0 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).1
    have h00_11 : l 0 0 ≠ l 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).1
    have h01_10 : l 0 1 ≠ l 1 0 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).1
    have h01_11 : l 0 1 ≠ l 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).1
    have h10_11 : l 1 0 ≠ l 1 1 := fun h => (by decide : (0 : Qubit) ≠ 1) (hlInj _ _ _ _ h).2
    simp only [SL, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h00_01, h00_10, h00_11, h01_10, h01_11, h10_11, or_self, not_false_eq_true,
      Finset.sum_singleton, Fin.sum_univ_two]; abel
  rw [hSumL] at hAnn
  obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hw1; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hw2
  ext c1 c2
  have hAt := congrFun (congrFun hAnn (c1, d1)) (c2, d2)
  simp only [Matrix.sum_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at hAt ⊢
  have hTerm : ∀ a b, (mediatorBlock W' (l a b) q1 * ctx.ω.matrix * (mediatorBlock W' (l a b) q2)ᴴ) (c1, d1) (c2, d2) =
      ((4 : ℂ)⁻¹ * (w1 d1 * star (w2 d2))) * ((η1 a b * star (η2 a b)) *
        (U a b * Matrix.vecMulVec (u1 a b) (star (u2 a b)) * (U a b)ᴴ) c1 c2) := by
    intro a b
    have hW1' : ∀ x y c d, W' ((c, d), l a b) ((x, y), q1) = η1 a b * (U a b).mulVec (u1 a b) c * w1 d * star (ψ a b (x, y)) := by
      intro x y c d; rw [hMulRow]; simp_rw [hW1]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hW2' : ∀ x y c d, W' ((c, d), l a b) ((x, y), q2) = η2 a b * (U a b).mulVec (u2 a b) c * w2 d * star (ψ a b (x, y)) := by
      intro x y c d; rw [hMulRow]; simp_rw [hW2]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [ab4_rank1_matter_term (hP a b) hW1' hW2']
    have hMat : (U a b * Matrix.vecMulVec (u1 a b) (star (u2 a b)) * (U a b)ᴴ) c1 c2 =
        (U a b).mulVec (u1 a b) c1 * star ((U a b).mulVec (u2 a b) c2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    rw [hMat]; ring
  simp_rw [hTerm, ← Finset.mul_sum] at hAt
  exact (mul_eq_zero.mp hAt).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))

omit [Nonempty B] in
/-- Reusable `ColRayAB4 (localLiftA g * W) m` builder when all 4 rows `r a b` are `MonoA`
(`r a b ↦ l a b` with unitaries `U a b`) and all 4 `U a b` are proportional to `U 0 0` (`U a b = γ a b • U 0 0`)! -/
lemma ab4_l3_mono_of_all_prop
    {W : JointMat} {g : SiteMat} (hgUnitR : g * gᴴ = 1) {m : Bus}
    {r l : Qubit → Qubit → Bus} {U : Qubit → Qubit → CMatrix Qubit Qubit}
    {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hlInj : ∀ a1 b1 a2 b2, l a1 b1 = l a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (_hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1) (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (_hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1) (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hBtop : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (_hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1) (_hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1) (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hAtop : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b)
    (hUL : ∀ a b, (U a b)ᴴ * U a b = 1) (hUR : ∀ a b, U a b * (U a b)ᴴ = 1)
    (hColG : ∀ a b a' c m', g (c, m') (a', r a b) = if m' = l a b then U a b c a' else 0)
    {vA' vAperp' : Qubit → ℂ} {vAB' : Qubit → Qubit → ℂ}
    {φ χ θ : Qubit → Qubit → ℂ}
    (hvA' : ∑ c : Qubit, star (vA' c) * vA' c = 1)
    (hvAp' : ∑ c : Qubit, star (vAperp' c) * vAperp' c = 1)
    (hvAorth' : ∑ c : Qubit, star (vA' c) * vAperp' c = 0)
    (hvAB' : ∀ a, ∑ c : Qubit, star (vAB' a c) * vAB' a c = 1)
    (hvAB'eq : mB 0 = mB 1 → vAB' 1 = vAB' 0)
    (hφ : ∀ a b, ‖φ a b‖ = 1) (hχ : ∀ a b, ‖χ a b‖ = 1) (hθ : ∀ a b, ‖θ a b‖ = 1)
    (hUvA : ∀ a b c, (U a b).mulVec vA c = φ a b * vA' c)
    (hUvAp : ∀ a b c, (U a b).mulVec vAperp c = χ a b * vAperp' c)
    (hUvAB : ∀ a b c, (U a b).mulVec (vAB a) c = θ a b * vAB' a c)
    (hRelB : ∀ a, φ a 0 * star (θ a 0) = φ a 1 * star (θ a 1))
    (hRelA : ∀ b, φ 0 b * star (χ 0 b) = φ 1 b * star (χ 1 b)) :
    ColRayAB4 (localLiftA g * W) m := by
  have hMulRow : ∀ a b x y c d q, (localLiftA g * W) ((c, d), l a b) ((x, y), q) =
      ∑ a' : Qubit, U a b c a' * W ((a', d), r a b) ((x, y), q) := by
    intro a b x y c d q; rw [localLiftA_mul_apply, Finset.sum_eq_single (r a b)]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a b a' c (l a b), if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR (hUR a b) (hColG a b) a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  refine ⟨l, vA', vB, fun a b => φ a b * η a b, ψ, mB, vBperp, vAB', fun a b => θ a b * ηB a b,
    mA, vAperp', vBA, fun a b => χ a b * ηA a b,
    hlInj, ?_, hvA', hvB, fun a b => by simp [hφ, hη], hψ, ?_,
    fun a b => ab4_row_monoA_preserves hgUnitR (hUL a b) (hUR a b) (hColG a b) (hRow a b),
    hvBp, hvBorth, hmBne, hvAB', fun a b => by simp [hθ, hηB], ?_, ?_, ?_,
    hvAp', hvAorth', hmAne, hvBA, fun a b => by simp [hχ, hηA], ?_, ?_, ?_, hmBneA⟩
  · intro k hk; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _; apply Finset.sum_eq_zero; intro a' _
    by_cases hIn : ∃ a b, row = r a b
    · obtain ⟨a, b, rfl⟩ := hIn; rw [hColG a b a' c k, if_neg (hk a b), zero_mul]
    · push_neg at hIn; have hz : W ((a', d), row) ((x, y), m) = 0 := congrFun (congrFun (hSupp row hIn) (a', d)) (x, y)
      rw [hz, mul_zero]
  · intro a b x y c d; rw [hMulRow]; simp_rw [hWm]
    have h1 := hUvA a b c; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    simp only [Fin.sum_univ_two]; linear_combination (η a b * vB d * star (ψ a b (x, y))) * h1
  · intro a; simp only [star_mul']
    have h1 := hRelB a; have h2 := hηBorth a
    calc φ a 0 * η a 0 * (star (θ a 0) * star (ηB a 0)) + φ a 1 * η a 1 * (star (θ a 1) * star (ηB a 1))
        = (φ a 0 * star (θ a 0)) * (η a 0 * star (ηB a 0)) + (φ a 1 * star (θ a 1)) * (η a 1 * star (ηB a 1)) := by ring
      _ = (φ a 0 * star (θ a 0)) * (η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1)) := by rw [← h1]; ring
      _ = 0 := by rw [h2, mul_zero]
  · intro a b x y c d; rw [hMulRow]; simp_rw [hWB]
    have h1 := hUvAB a b c; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    simp only [Fin.sum_univ_two]; linear_combination (ηB a b * vBperp d * star (ψ a b (x, y))) * h1
  · rcases hBtop with ⟨hmBeq, _⟩ | hDisjB
    · exact Or.inl ⟨hmBeq, hvAB'eq hmBeq⟩
    · right; intro a b; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l (1 - a) b) ((x, y), mB a) = 0
      rw [hMulRow]; apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), r (1 - a) b) ((x, y), mB a) = 0 := congrFun (congrFun (hDisjB a b) (a', d)) (x, y)
      rw [hz, mul_zero]
  · intro b; simp only [star_mul']
    have h1 := hRelA b; have h2 := hηAorth b
    calc φ 0 b * η 0 b * (star (χ 0 b) * star (ηA 0 b)) + φ 1 b * η 1 b * (star (χ 1 b) * star (ηA 1 b))
        = (φ 0 b * star (χ 0 b)) * (η 0 b * star (ηA 0 b)) + (φ 1 b * star (χ 1 b)) * (η 1 b * star (ηA 1 b)) := by ring
      _ = (φ 0 b * star (χ 0 b)) * (η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b)) := by rw [← h1]; ring
      _ = 0 := by rw [h2, mul_zero]
  · intro a b x y c d; rw [hMulRow]; simp_rw [hWA]
    have h1 := hUvAp a b c; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    simp only [Fin.sum_univ_two]; linear_combination (ηA a b * vBA b d * star (ψ a b (x, y))) * h1
  · rcases hAtop with ⟨hmAeq, hvBAeq⟩ | hDisjA
    · exact Or.inl ⟨hmAeq, hvBAeq⟩
    · right; intro a b; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), l a (1 - b)) ((x, y), mA b) = 0
      rw [hMulRow]; apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), r a (1 - b)) ((x, y), mA b) = 0 := congrFun (congrFun (hDisjA a b) (a', d)) (x, y)
      rw [hz, mul_zero]

/-- **Lemma `L3-Mono` (`ab4_l3_mono`):**
If `ColRayAB4 W m` holds (`W ∈ ctx.G`, `AutoStateRankGe3 W`) and all 4 support rows `r a b` are
`MonoA` under `localLiftA g ∈ ctx.G`, then `ColRayAB4 (localLiftA g * W) m` holds across ALL 4
topologies (`Open-Open`, `B-Ring`, `A-Ring`, and `Closed 4×4`)! -/
theorem ab4_l3_mono
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    (hAuto : AutoStateRankGe3 W) {g : SiteMat} (hg : localLiftA g ∈ ctx.G) {m : Bus}
    {r : Qubit → Qubit → Bus} {vA vB : Qubit → ℂ} {η : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    {mB : Qubit → Bus} {vBperp : Qubit → ℂ} {vAB : Qubit → Qubit → ℂ} {ηB : Qubit → Qubit → ℂ}
    {mA : Qubit → Bus} {vAperp : Qubit → ℂ} {vBA : Qubit → Qubit → ℂ} {ηA : Qubit → Qubit → ℂ}
    (hrInj : ∀ a1 b1 a2 b2, r a1 b1 = r a2 b2 → a1 = a2 ∧ b1 = b2)
    (hSupp : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k m = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hη : ∀ a b, ‖η a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hWm : ∀ a b x y c d, W ((c, d), r a b) ((x, y), m) = η a b * vA c * vB d * star (ψ a b (x, y)))
    (hRow : ∀ a b, RowRayAB4 W (r a b))
    (hvBp : ∑ d : Qubit, star (vBperp d) * vBperp d = 1) (hvBorth : ∑ d : Qubit, star (vB d) * vBperp d = 0)
    (hmBne : ∀ a, mB a ≠ m) (hvAB : ∀ a, ∑ c : Qubit, star (vAB a c) * vAB a c = 1)
    (hηB : ∀ a b, ‖ηB a b‖ = 1) (hηBorth : ∀ a, η a 0 * star (ηB a 0) + η a 1 * star (ηB a 1) = 0)
    (hWB : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mB a) = ηB a b * vAB a c * vBperp d * star (ψ a b (x, y)))
    (hBtop : (mB 0 = mB 1 ∧ vAB 1 = vAB 0) ∨ ∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0)
    (hvAp : ∑ c : Qubit, star (vAperp c) * vAperp c = 1) (hvAorth : ∑ c : Qubit, star (vA c) * vAperp c = 0)
    (hmAne : ∀ b, mA b ≠ m) (hvBA : ∀ b, ∑ d : Qubit, star (vBA b d) * vBA b d = 1)
    (hηA : ∀ a b, ‖ηA a b‖ = 1) (hηAorth : ∀ b, η 0 b * star (ηA 0 b) + η 1 b * star (ηA 1 b) = 0)
    (hWA : ∀ a b x y c d, W ((c, d), r a b) ((x, y), mA b) = ηA a b * vAperp c * vBA b d * star (ψ a b (x, y)))
    (hAtop : (mA 0 = mA 1 ∧ vBA 1 = vBA 0) ∨ ∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0)
    (hmBneA : ∀ a b, mB a ≠ mA b)
    (hMono : ∀ a b, IsMonomialCol g (r a b)) :
    ColRayAB4 (localLiftA g * W) m := by
  have hUnitW := ctx.hG_unit W hW
  obtain ⟨hgUnitR, _hgUnitL⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hψN : ∀ a b, ∑ p : Path, star (ψ a b p) * ψ a b p = 1 := fun a b => by simpa using hψ a b a b
  have hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹ := by
    have h := colRayAB4_p_eq_quarter data hW hrInj hSupp hvA hvB hη hψ hWm hvBp hmBne hvAB hηB hηBorth hWB hBtop
      hvAp hmAne hvBA hηA hηAorth hWA hAtop hmBneA
    intro a b; simpa [one_div] using h a b
  choose l U hU_mono using hMono
  have hUL : ∀ a b, (U a b)ᴴ * U a b = 1 := fun a b => (hU_mono a b).1
  have hUR : ∀ a b, U a b * (U a b)ᴴ = 1 := fun a b => (hU_mono a b).2.1
  have hColG : ∀ a b a' c m', g (c, m') (a', r a b) = if m' = l a b then U a b c a' else 0 :=
    fun a b => (hU_mono a b).2.2
  have hlInj : ∀ a1 b1 a2 b2, l a1 b1 = l a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hEq
    by_contra hne
    have hrne : r a1 b1 ≠ r a2 b2 := fun h => hne (hrInj _ _ _ _ h)
    have h0 : ∀ a' c, g (c, l a1 b1) (a', r a2 b2) = 0 := fun a' c =>
      isMonomialCol_row_zero hgUnitR (hUR a1 b1) (hColG a1 b1) a' c (r a2 b2) hrne.symm
    have h1 : U a2 b2 = 0 := by ext c a'; simpa [hColG a2 b2, hEq] using h0 a' c
    have hI := congrFun (congrFun (hUL a2 b2) 0) 0; simp [h1] at hI
  have hvAB_eq_of_eq : mB 0 = mB 1 → vAB 1 = vAB 0 := by
    intro hmBeq
    rcases hBtop with ⟨_, hvEq⟩ | hD
    · exact hvEq
    · exfalso
      obtain ⟨c, hc⟩ := unit_vec_ne_zero (hvAB 1); obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
      have hp : ∃ p : Path, ψ 1 0 p ≠ 0 := by by_contra h; push_neg at h; have h1 := hψN 1 0; simp [h] at h1
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hz := congrFun (congrFun (hD 0 0) (c, d)) (x, y)
      change W ((c, d), r 1 0) ((x, y), mB 0) = 0 at hz; rw [hmBeq, hWB 1 0] at hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB 1 0)) hc) hd) (star_ne_zero.mpr hxy) hz
  -- Helper: shortcut when ALL 4 `U a b` are proportional to `U 0 0` (`U a b = γ a b • U 0 0`)!
  have hFromAllProp : (∀ a b, ∃ γ : ℂ, ‖γ‖ = 1 ∧ U a b = γ • U 0 0) → ColRayAB4 (localLiftA g * W) m := by
    intro hAll
    choose γ hγ hUeq using hAll
    refine ab4_l3_mono_of_all_prop hgUnitR hlInj hSupp hvA hvB hη hψ hWm hRow hvBp hvBorth hmBne hvAB hηB hηBorth
      hWB hBtop hvAp hvAorth hmAne hvBA hηA hηAorth hWA hAtop hmBneA hUL hUR hColG
      (vA' := (U 0 0).mulVec vA) (vAperp' := (U 0 0).mulVec vAperp) (vAB' := fun a => (U 0 0).mulVec (vAB a))
      (φ := γ) (χ := γ) (θ := γ)
      (unit_mulVec_unit (hUL 0 0) hvA) (unit_mulVec_unit (hUL 0 0) hvAp) (unit_mulVec_orth (hUL 0 0) hvAorth)
      (fun a => unit_mulVec_unit (hUL 0 0) (hvAB a))
      (fun hmBeq => by dsimp only; rw [hvAB_eq_of_eq hmBeq])
      hγ hγ hγ
      (fun a b c => by rw [hUeq a b]; simp [Matrix.smul_mulVec])
      (fun a b c => by rw [hUeq a b]; simp [Matrix.smul_mulVec])
      (fun a b c => by rw [hUeq a b]; simp [Matrix.smul_mulVec])
      (fun a => by rw [norm_one_mul_star (hγ a 0), norm_one_mul_star (hγ a 1)])
      (fun b => by rw [norm_one_mul_star (hγ 0 b), norm_one_mul_star (hγ 1 b)])
  -- Helper: `E a b = U a b |vA⟩⟨vAperp| (U a b)ᴴ` and `P a b = U a b |vA⟩⟨vA| (U a b)ᴴ`!
  let E : Qubit → Qubit → CMatrix Qubit Qubit := fun a b => U a b * Matrix.vecMulVec vA (star vAperp) * (U a b)ᴴ
  let P : Qubit → Qubit → CMatrix Qubit Qubit := fun a b => U a b * Matrix.vecMulVec vA (star vA) * (U a b)ᴴ
  have hE_eq_to_U : ∀ a1 b1 a2 b2, E a1 b1 = E a2 b2 → ∃ γ : ℂ, ‖γ‖ = 1 ∧ U a2 b2 = γ • U a1 b1 :=
    fun a1 b1 a2 b2 hEq => unit_eq_smul_of_outer_eq (hUL a1 b1) (hUL a2 b2) hvA hvAp hvAorth hEq
  have hP_eq_to_E_smul : ∀ a1 b1 a2 b2, P a1 b1 = P a2 b2 →
      ∃ c : ℂ, ‖c‖ = 1 ∧ E a2 b2 = c • E a1 b1 := by
    intro a1 b1 a2 b2 hPeq
    have hAt : ∀ c1 c2, (U a1 b1).mulVec vA c1 * star ((U a1 b1).mulVec vA c2) =
        (U a2 b2).mulVec vA c1 * star ((U a2 b2).mulVec vA c2) := by
      intro c1 c2; have h := congrFun (congrFun hPeq c1) c2
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
    obtain ⟨φ, hφ, hU1⟩ := unit_vec_eq_smul_of_proj_eq (unit_mulVec_unit (hUL a1 b1) hvA)
      (unit_mulVec_unit (hUL a2 b2) hvA) hAt
    have hOrth2 : ∑ c : Qubit, star ((U a1 b1).mulVec vA c) * (U a2 b2).mulVec vAperp c = 0 := by
      have h1 : star φ * ∑ c : Qubit, star ((U a1 b1).mulVec vA c) * (U a2 b2).mulVec vAperp c = 0 := by
        calc _ = ∑ c : Qubit, star (φ * (U a1 b1).mulVec vA c) * (U a2 b2).mulVec vAperp c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
          _ = ∑ c : Qubit, star ((U a2 b2).mulVec vA c) * (U a2 b2).mulVec vAperp c :=
              Finset.sum_congr rfl fun c _ => by rw [hU1]
          _ = 0 := unit_mulVec_orth (hUL a2 b2) hvAorth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hφ))
    obtain ⟨χ, hχ, hU2⟩ := unit_orth_vec_eq_smul (unit_mulVec_unit (hUL a1 b1) hvA)
      (unit_mulVec_unit (hUL a1 b1) hvAp) (unit_mulVec_unit (hUL a2 b2) hvAp)
      (unit_mulVec_orth (hUL a1 b1) hvAorth) hOrth2
    refine ⟨φ * star χ, by simp [hφ, hχ], ?_⟩
    ext c1 c2
    have hL : E a2 b2 c1 c2 = (U a2 b2).mulVec vA c1 * star ((U a2 b2).mulVec vAperp c2) := by
      simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    have hR : E a1 b1 c1 c2 = (U a1 b1).mulVec vA c1 * star ((U a1 b1).mulVec vAperp c2) := by
      simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
    simp only [Matrix.smul_apply, smul_eq_mul, hL, hR, hU1, hU2, star_mul']; ring
  -- Helper: from `hDisjA`, `(m, mA b)` gives `E 0 b = E 1 b` (`U 1 b = γ_b • U 0 b`)!
  have hE_of_disjA : (∀ a b, mediatorBlock W (r a (1 - b)) (mA b) = 0) →
      ∀ b, E 0 b = E 1 b := by
    intro hDisjA b
    have hSum := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmAne b).symm (Or.inl hSupp) hvB (hvBA b)
      (η1 := η) (u1 := fun _ _ => vA) (η2 := fun a b' => if b' = b then ηA a b else 0) (u2 := fun _ _ => vAperp)
      (fun a b' x y c d => hWm a b' x y c d)
      (fun a b' x y c d => by
        dsimp only
        by_cases hb' : b' = b
        · rw [if_pos hb', hb']; exact hWA a b x y c d
        · rw [if_neg hb', zero_mul, zero_mul, zero_mul]
          have h1 : b' = 1 - b := qubit_eq_one_sub_of_ne hb'
          rw [h1]; exact congrFun (congrFun (hDisjA a b) (c, d)) (x, y))
    have hSimp : (η 0 b * star (ηA 0 b)) • E 0 b + (η 1 b * star (ηA 1 b)) • E 1 b = 0 := by
      rcases qubit_cases b with rfl | rfl <;>
        simpa [E, Fin.sum_univ_two, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] using hSum
    have hOpp : η 1 b * star (ηA 1 b) = -(η 0 b * star (ηA 0 b)) := by linear_combination hηAorth b
    rw [hOpp, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSimp
    have hNZ : η 0 b * star (ηA 0 b) ≠ 0 :=
      mul_ne_zero (norm_one_ne_zero (hη 0 b)) (star_ne_zero.mpr (norm_one_ne_zero (hηA 0 b)))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hSimp).resolve_left hNZ)
  -- Helper: from `hDisjB`, `(m, mB a)` gives `U a 0 |vA⟩⟨vAB a| U a 0ᴴ = U a 1 |vA⟩⟨vAB a| U a 1ᴴ`!
  have hB_of_disjB : (∀ a b, mediatorBlock W (r (1 - a) b) (mB a) = 0) →
      ∀ a, U a 0 * Matrix.vecMulVec vA (star (vAB a)) * (U a 0)ᴴ =
           U a 1 * Matrix.vecMulVec vA (star (vAB a)) * (U a 1)ᴴ := by
    intro hDisjB a
    have hSum := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmBne a).symm (Or.inl hSupp) hvB hvBp
      (η1 := η) (u1 := fun _ _ => vA) (η2 := fun a' b => if a' = a then ηB a b else 0) (u2 := fun _ _ => vAB a)
      (fun a' b x y c d => hWm a' b x y c d)
      (fun a' b x y c d => by
        dsimp only
        by_cases ha' : a' = a
        · rw [if_pos ha', ha']; exact hWB a b x y c d
        · rw [if_neg ha', zero_mul, zero_mul, zero_mul]
          have h1 : a' = 1 - a := qubit_eq_one_sub_of_ne ha'
          rw [h1]; exact congrFun (congrFun (hDisjB a b) (c, d)) (x, y))
    have hSimp : (η a 0 * star (ηB a 0)) • (U a 0 * Matrix.vecMulVec vA (star (vAB a)) * (U a 0)ᴴ) +
        (η a 1 * star (ηB a 1)) • (U a 1 * Matrix.vecMulVec vA (star (vAB a)) * (U a 1)ᴴ) = 0 := by
      rcases qubit_cases a with rfl | rfl <;>
        simpa [Fin.sum_univ_two, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] using hSum
    have hOpp : η a 1 * star (ηB a 1) = -(η a 0 * star (ηB a 0)) := by linear_combination hηBorth a
    rw [hOpp, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hSimp
    have hNZ : η a 0 * star (ηB a 0) ≠ 0 :=
      mul_ne_zero (norm_one_ne_zero (hη a 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηB a 0)))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hSimp).resolve_left hNZ)
  -- Helper: from `E 0 0 = E 1 0`, `E 0 1 = E 1 1`, and `U 0 0 |vA⟩⟨vAB 0| U 0 0ᴴ = U 0 1 |vA⟩⟨vAB 0| U 0 1ᴴ` (for Topologies 1 & 2, and Closed 4×4 `β = 0, λ_0 = λ_1`)!
  have hFromSplitB : E 0 0 = E 1 0 → E 0 1 = E 1 1 →
      (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ =
       U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) →
      (mB 0 ≠ mB 1 → U 1 0 * Matrix.vecMulVec vA (star (vAB 1)) * (U 1 0)ᴴ =
       U 1 1 * Matrix.vecMulVec vA (star (vAB 1)) * (U 1 1)ᴴ) →
      ColRayAB4 (localLiftA g * W) m := by
    intro hE0 hE1 hB0 hB1
    obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE0
    obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE1
    have hAt0 : ∀ c1 c2, (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec (vAB 0) c2) =
        (U 0 1).mulVec vA c1 * star ((U 0 1).mulVec (vAB 0) c2) := by
      intro c1 c2; have h := congrFun (congrFun hB0 c1) c2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
    obtain ⟨δ0, hδ0, hU01_vA, hU01_vAB0⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit (hUL 0 0) hvA)
      (unit_mulVec_unit (hUL 0 0) (hvAB 0)) (unit_mulVec_unit (hUL 0 1) hvA) (unit_mulVec_unit (hUL 0 1) (hvAB 0)) hAt0
    have hOrth01 : ∑ c : Qubit, star ((U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c = 0 := by
      have h1 : star δ0 * ∑ c, star ((U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c = 0 := by
        calc _ = ∑ c, star (δ0 * (U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
          _ = ∑ c, star ((U 0 1).mulVec vA c) * (U 0 1).mulVec vAperp c := Finset.sum_congr rfl fun c _ => by rw [hU01_vA]
          _ = 0 := unit_mulVec_orth (hUL 0 1) hvAorth
      exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hδ0))
    obtain ⟨χ0, hχ0, hU01_vAp⟩ := unit_orth_vec_eq_smul (unit_mulVec_unit (hUL 0 0) hvA)
      (unit_mulVec_unit (hUL 0 0) hvAp) (unit_mulVec_unit (hUL 0 1) hvAp)
      (unit_mulVec_orth (hUL 0 0) hvAorth) hOrth01
    -- For `a = 1`, get `δ1` matching `(U 1 1).mulVec vA = δ1 • (U 1 0).mulVec vA` and `(U 1 1).mulVec (vAB 1) = δ1 • (U 1 0).mulVec (vAB 1)`!
    have hEx1 : ∃ δ1 : ℂ, ‖δ1‖ = 1 ∧ (∀ c, (U 1 1).mulVec vA c = δ1 * (U 1 0).mulVec vA c) ∧
        (∀ c, (U 1 1).mulVec (vAB 1) c = δ1 * (U 1 0).mulVec (vAB 1) c) := by
      by_cases hmBeq : mB 0 = mB 1
      · have hvEq : vAB 1 = vAB 0 := hvAB_eq_of_eq hmBeq
        refine ⟨γ1 * δ0 * star γ0, by simp [hγ1, hδ0, hγ0], fun c => ?_, fun c => ?_⟩
        · rw [hU11, hU10, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hU01_vA]
          have h1 : star γ0 * γ0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hγ0
          calc γ1 * (δ0 * (U 0 0).mulVec vA c) = γ1 * δ0 * (star γ0 * γ0) * (U 0 0).mulVec vA c := by rw [h1, mul_one]; ring
            _ = γ1 * δ0 * star γ0 * (γ0 * (U 0 0).mulVec vA c) := by ring
        · rw [hvEq, hU11, hU10, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hU01_vAB0]
          have h1 : star γ0 * γ0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hγ0
          calc γ1 * (δ0 * (U 0 0).mulVec (vAB 0) c) = γ1 * δ0 * (star γ0 * γ0) * (U 0 0).mulVec (vAB 0) c := by rw [h1, mul_one]; ring
            _ = γ1 * δ0 * star γ0 * (γ0 * (U 0 0).mulVec (vAB 0) c) := by ring
      · have hAt1 : ∀ c1 c2, (U 1 0).mulVec vA c1 * star ((U 1 0).mulVec (vAB 1) c2) =
            (U 1 1).mulVec vA c1 * star ((U 1 1).mulVec (vAB 1) c2) := by
          intro c1 c2; have h := congrFun (congrFun (hB1 hmBeq) c1) c2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
        exact unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit (hUL 1 0) hvA) (unit_mulVec_unit (hUL 1 0) (hvAB 1))
          (unit_mulVec_unit (hUL 1 1) hvA) (unit_mulVec_unit (hUL 1 1) (hvAB 1)) hAt1
    obtain ⟨δ1, hδ1, hU11_vA, hU11_vAB1⟩ := hEx1
    -- Note `γ1 * δ0 = δ1 * γ0` since both equal `(U 1 1).mulVec vA` over `(U 0 0).mulVec vA`!
    have hComm : γ1 * δ0 = δ1 * γ0 := by
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL 0 0) hvA)
      have h1 := hU11_vA c0
      rw [hU11, hU10, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hU01_vA] at h1
      have hFac : (γ1 * δ0 - δ1 * γ0) * (U 0 0).mulVec vA c0 = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hc0)
    let φ : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then 1 else δ0) else (if b = 0 then γ0 else γ1 * δ0)
    let χ : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then 1 else χ0) else (if b = 0 then γ0 else γ1 * χ0)
    let θ : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then 1 else δ0) else (if b = 0 then γ0 else δ1 * γ0)
    refine ab4_l3_mono_of_all_prop hgUnitR hlInj hSupp hvA hvB hη hψ hWm hRow hvBp hvBorth hmBne hvAB hηB hηBorth
      hWB hBtop hvAp hvAorth hmAne hvBA hηA hηAorth hWA hAtop hmBneA hUL hUR hColG
      (vA' := (U 0 0).mulVec vA) (vAperp' := (U 0 0).mulVec vAperp) (vAB' := fun a => (U 0 0).mulVec (vAB a))
      (φ := φ) (χ := χ) (θ := θ)
      (unit_mulVec_unit (hUL 0 0) hvA) (unit_mulVec_unit (hUL 0 0) hvAp) (unit_mulVec_orth (hUL 0 0) hvAorth)
      (fun a => unit_mulVec_unit (hUL 0 0) (hvAB a))
      (fun hmBeq => by dsimp only; rw [hvAB_eq_of_eq hmBeq])
      (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [φ, hδ0, hγ0, hγ1])
      (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [χ, hχ0, hγ0, hγ1])
      (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [θ, hδ0, hγ0, hδ1])
      ?idx1 ?idx2 ?idx3 ?idx4 ?idx5
    case idx1 =>
      intro a b c; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · simp [φ]
      · simpa [φ] using hU01_vA c
      · simp [φ, hU10, Matrix.smul_mulVec]
      · simp only [φ, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rw [hU11, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU01_vA]; ring
    case idx2 =>
      intro a b c; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · simp [χ]
      · simpa [χ] using hU01_vAp c
      · simp [χ, hU10, Matrix.smul_mulVec]
      · simp only [χ, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rw [hU11, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU01_vAp]; ring
    case idx3 =>
      intro a b c; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · simp [θ]
      · simpa [θ] using hU01_vAB0 c
      · simp [θ, hU10, Matrix.smul_mulVec]
      · simp only [θ, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rw [hU11_vAB1, hU10, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
    case idx4 =>
      intro a; rcases qubit_cases a with rfl | rfl
      · simp only [φ, θ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rw [star_one, mul_one, norm_one_mul_star hδ0]
      · simp only [φ, θ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, hComm]
        rw [norm_one_mul_star hγ0, norm_one_mul_star (by simp [hδ1, hγ0] : ‖δ1 * γ0‖ = 1)]
    case idx5 =>
      intro b; rcases qubit_cases b with rfl | rfl
      · simp only [φ, χ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rw [star_one, mul_one, norm_one_mul_star hγ0]
      · simp only [φ, χ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul']
        have h1 : γ1 * star γ1 = 1 := norm_one_mul_star hγ1
        linear_combination -(δ0 * star χ0) * h1
  -- Now dispatch across all 4 topologies `(hBtop, hAtop)`!
  rcases hAtop with ⟨hmAeq, hvBAeq⟩ | hDisjA
  · rcases hBtop with ⟨hmBeq, hvABeq⟩ | hDisjB
    · -- **TOPOLOGY 4: Closed `4×4` (`mB 0 = mB 1`, `mA 0 = mA 1`)!**
      obtain ⟨hLamOrMu, mAB, vA4, vB4, ηAB, hmAB_m, hmAB_B, hmAB_A, hSuppAB, hvA4, hvB4, hηAB, hWAB,
        hOrth_m, hOrth_B, hOrth_A, hSm, hSB, hSA⟩ :=
        ab4_closed_4x4_phases data hW hAuto hrInj hSupp hvA hvB hη hψ hP hWm hRow hvBp hmBne hvAB hηB hηBorth
          hWB hmBeq hvABeq hvAp hmAne hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
      have hSuppB : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mB 0) = 0 :=
        ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun a _ => hvAB a) (fun _ _ => hvBp) hηB hψN
          (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq]; exact hWB 1 b x y c d)
      have hSuppA : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 :=
        ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψN
          (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
      -- Write the 6 `MonoA` forward-matter equations on `W'`!
      have hAnn_mA := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmAne 0).symm (Or.inl hSupp) hvB (hvBA 0)
        (η1 := η) (u1 := fun _ _ => vA) (η2 := ηA) (u2 := fun _ _ => vAperp)
        hWm (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq])
      have hAnn_mB := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmBne 0).symm (Or.inl hSupp) hvB hvBp
        (η1 := η) (u1 := fun _ _ => vA) (η2 := ηB) (u2 := fun _ _ => vAB 0)
        hWm (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq])
      have hAnn_BA := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmBneA 0 0) (Or.inl hSuppB) hvBp (hvBA 0)
        (η1 := ηB) (u1 := fun _ _ => vAB 0) (η2 := ηA) (u2 := fun _ _ => vAperp)
        (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq])
        (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq])
      have hAnn_mAB := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP hmAB_m.symm (Or.inl hSupp) hvB hvB4
        (η1 := η) (u1 := fun _ _ => vA) (η2 := ηAB) (u2 := fun _ _ => vA4) hWm hWAB
      have hAnn_BAB := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP hmAB_B.symm (Or.inl hSuppB) hvBp hvB4
        (η1 := ηB) (u1 := fun _ _ => vAB 0) (η2 := ηAB) (u2 := fun _ _ => vA4)
        (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq]) hWAB
      have hAnn_AAB := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP hmAB_A.symm (Or.inl hSuppA) (hvBA 0) hvB4
        (η1 := ηA) (u1 := fun _ _ => vAperp) (η2 := ηAB) (u2 := fun _ _ => vA4)
        (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq]) hWAB
      -- Decompose `vAB 0 = α • vA + β • vAperp`!
      let α : ℂ := ∑ c : Qubit, star (vA c) * vAB 0 c
      let β : ℂ := ∑ c : Qubit, star (vAperp c) * vAB 0 c
      have hvAB_exp : ∀ c : Qubit, vAB 0 c = α * vA c + β * vAperp c := by
        let M : CMatrix Qubit Qubit := fun i j => if j = 0 then vA i else vAperp i
        have hML : Mᴴ * M = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
          · simpa using hvA
          · simpa using hvAorth
          · have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
            simpa [Fin.sum_univ_two, mul_comm] using hs
          · simpa using hvAp
        have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
        intro c
        have h1 : ∑ j : Qubit, (M * Mᴴ) c j * vAB 0 j = vAB 0 c := by rw [hMR]; simp [Matrix.one_apply]
        rw [← h1]; simp only [M, α, β, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      have hαβ_norm : star α * α + star β * β = 1 := by
        have h1 : ∑ c : Qubit, star (vAB 0 c) * vAB 0 c =
            (star α * α) * (∑ c, star (vA c) * vA c) + (star α * β) * (∑ c, star (vA c) * vAperp c) +
            (star β * α) * (∑ c, star (vAperp c) * vA c) + (star β * β) * (∑ c, star (vAperp c) * vAperp c) := by
          simp_rw [hvAB_exp]; simp only [Fin.sum_univ_two, star_add, star_mul']; ring
        have hOrth' : ∑ c : Qubit, star (vAperp c) * vA c = 0 := by
          have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          simpa [Fin.sum_univ_two, mul_comm] using hs
        rw [hvAB 0, hvA, hvAp, hvAorth, hOrth'] at h1; linear_combination -h1
      -- Phase variables `lam0, lam1, mu0, mu1` and exact `ηAB` phase ratios!
      let lam0 := ηB 0 0 * star (η 0 0); let lam1 := ηB 1 0 * star (η 1 0)
      let mu0 := ηA 0 0 * star (η 0 0); let mu1 := ηA 0 1 * star (η 0 1)
      change lam0 = lam1 ∨ mu0 = mu1 at hLamOrMu
      have hLam0_n : ‖lam0‖ = 1 := by simp [lam0, hηB, hη]
      have hLam1_n : ‖lam1‖ = 1 := by simp [lam1, hηB, hη]
      have hMu0_n : ‖mu0‖ = 1 := by simp [mu0, hηA, hη]
      have hMu1_n : ‖mu1‖ = 1 := by simp [mu1, hηA, hη]
      have hB_ph : ∀ a b, ηB a b * star (η a b) = (if b = 0 then 1 else -1) * (if a = 0 then lam0 else lam1) := by
        intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · simp [lam0]
        · have h := congrArg star (hηBorth 0); simp only [star_add, star_mul', star_star, star_zero] at h
          simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, ite_true, lam0]; linear_combination h
        · simp [lam1]
        · have h := congrArg star (hηBorth 1); simp only [star_add, star_mul', star_star, star_zero] at h
          simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, lam1]; linear_combination h
      have hA_ph : ∀ a b, ηA a b * star (η a b) = (if a = 0 then 1 else -1) * (if b = 0 then mu0 else mu1) := by
        intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
        · simp [mu0]
        · simp [mu1]
        · have h := congrArg star (hηAorth 0); simp only [star_add, star_mul', star_star, star_zero] at h
          simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, ite_true, mu0]; linear_combination h
        · have h := congrArg star (hηAorth 1); simp only [star_add, star_mul', star_star, star_zero] at h
          simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, mu1]; linear_combination h
      have hM_B_ph : ∀ a b, η a b * star (ηB a b) = (if b = 0 then 1 else -1) * star (if a = 0 then lam0 else lam1) := by
        intro a b; have h := congrArg star (hB_ph a b)
        simp only [star_mul', star_star] at h
        rcases qubit_cases b with rfl | rfl <;> simpa [mul_comm] using h
      have hM_A_ph : ∀ a b, η a b * star (ηA a b) = (if a = 0 then 1 else -1) * star (if b = 0 then mu0 else mu1) := by
        intro a b; have h := congrArg star (hA_ph a b)
        simp only [star_mul', star_star] at h
        rcases qubit_cases a with rfl | rfl <;> simpa [mul_comm] using h
      have hBA_ph : ∀ a b, ηB a b * star (ηA a b) =
          (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) *
          (if a = 0 then lam0 else lam1) * star (if b = 0 then mu0 else mu1) := by
        intro a b
        have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
        have h2 : ηB a b * star (ηA a b) = (ηB a b * star (η a b)) * (η a b * star (ηA a b)) := by
          calc _ = (η a b * star (η a b)) * (ηB a b * star (ηA a b)) := by rw [h1, one_mul]
            _ = _ := by ring
        rw [h2, hB_ph, hM_A_ph]; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;>
          simp
      let z : Qubit → Qubit → ℂ := fun a b => η a b * star (ηAB a b)
      have hz00_n : ‖z 0 0‖ = 1 := by simp [z, hη, hηAB]
      have hz00_nz : z 0 0 ≠ 0 := norm_one_ne_zero hz00_n
      -- Helper: Hermitian matrix equation `H0 = c • H1` with `c ≠ star c` forces `H0 = 0 ∧ H1 = 0`!
      have hHermSplit : ∀ {H0 H1 : CMatrix Qubit Qubit} {c : ℂ}, H0ᴴ = H0 → H1ᴴ = H1 →
          c ≠ star c → H0 = c • H1 → H0 = 0 ∧ H1 = 0 := by
        intro H0 H1 c hH0 hH1 hc hEq
        have hAdj := congrArg Matrix.conjTranspose hEq
        rw [hH0, Matrix.conjTranspose_smul, hH1] at hAdj
        have hSub : (c - star c) • H1 = 0 := by rw [sub_smul, ← hEq, ← hAdj, sub_self]
        have h1 : H1 = 0 := (smul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hc)
        exact ⟨by rw [hEq, h1, smul_zero], h1⟩
      -- Helper: for any `c : ℂ` with `‖c‖ = 1`, `c ≠ 1 → c ≠ -1 → c ≠ star c`!
      have hUnit_ne_star : ∀ {c : ℂ}, ‖c‖ = 1 → c ≠ 1 → c ≠ -1 → c ≠ star c := by
        intro c hc h1 hm1 hEq
        have hSq : c * c = 1 := by calc c * c = c * star c := by rw [← hEq]
          _ = 1 := norm_one_mul_star hc
        have hFac : (c - 1) * (c + 1) = 0 := by linear_combination hSq
        rcases mul_eq_zero.mp hFac with h | h
        · exact h1 (sub_eq_zero.mp h)
        · exact hm1 (by linear_combination h)
      -- Split into the two phase regimes: `lam0 = lam1` vs `mu0 = mu1 ∧ lam0 ≠ lam1`!
      -- Wait: if `mu0 = mu1 ∧ lam1 = -lam0`, let's handle `lam1 = -lam0` cleanly right inside!
      -- First derive exact `z` formulas in both regimes!
      have hB_z : ∀ a b, ηB a b * star (ηAB a b) = (ηB a b * star (η a b)) * z a b := fun a b => by
        have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
        calc _ = (η a b * star (η a b)) * (ηB a b * star (ηAB a b)) := by rw [h1, one_mul]
          _ = _ := by ring
      have hA_z : ∀ a b, ηA a b * star (ηAB a b) = (ηA a b * star (η a b)) * z a b := fun a b => by
        have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
        calc _ = (η a b * star (η a b)) * (ηA a b * star (ηAB a b)) := by rw [h1, one_mul]
          _ = _ := by ring
      -- Let's write the 3-way split on `(β = 0) | (α = 0) | (α ≠ 0 ∧ β ≠ 0)`!
      by_cases hβ0 : β = 0
      · -- **SUBCASE 4a (`β = 0`, `vAB 0 = α • vA`, `vA4 = γ4 • vAperp`):**
        have hαN : ‖α‖ = 1 := by
          rw [hβ0, star_zero, mul_zero, add_zero] at hαβ_norm
          have hRe := congrArg Complex.re hαβ_norm
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
            Complex.normSq_eq_norm_sq] at hRe
          nlinarith [norm_nonneg α]
        have hvAB_eq : ∀ c, vAB 0 c = α * vA c := fun c => by simp [hvAB_exp c, hβ0]
        -- From `hOrth_m` and `hOrth_B`: `⟨vA | vA4⟩ = 0` → `vA4 = γ4 • vAperp`!
        have hvA4_orth : ∑ c : Qubit, star (vA c) * vA4 c = 0 := by
          by_contra hne
          have hB0 : ∑ d : Qubit, star (vB d) * vB4 d = 0 := (mul_eq_zero.mp hOrth_m).resolve_left hne
          have hB1 : ∑ d : Qubit, star (vBperp d) * vB4 d = 0 := by
            have h1 : star α * (∑ c, star (vA c) * vA4 c) * (∑ d, star (vBperp d) * vB4 d) = 0 := by
              have hEq : ∑ c, star (vAB 0 c) * vA4 c = star α * ∑ c, star (vA c) * vA4 c := by
                simp_rw [hvAB_eq, star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              rw [← hEq]; exact hOrth_B
            exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hαN)) hne)
          obtain ⟨γ, hγ, hvB4_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth hB0
          have h2 : γ * (∑ d, star (vBperp d) * vBperp d) = 0 := by
            rw [Finset.mul_sum]; convert hB1 using 2 with d; rw [hvB4_eq d]; ring
          rw [hvBp, mul_one] at h2; exact norm_one_ne_zero hγ h2
        obtain ⟨γ4, hγ4, hvA4_eq⟩ := unit_orth_vec_eq_smul hvA hvAp hvA4 hvAorth hvA4_orth
        -- Simplify the matrix equations for `(m, mA)`, `(mB, mA)`, `(m, mB)`, `(m, mAB)`!
        have hEq_mA : star mu0 • (E 0 0 - E 1 0) + star mu1 • (E 0 1 - E 1 1) = 0 := by
          simp only [Fin.sum_univ_two, hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mA
          ext i j; have h := congrFun (congrFun hAnn_mA i) j
          simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
          linear_combination h
        have hEq_BA : (lam0 * star mu0) • E 0 0 - (lam0 * star mu1) • E 0 1 -
            (lam1 * star mu0) • E 1 0 + (lam1 * star mu1) • E 1 1 = 0 := by
          have hMat : ∀ a b, U a b * Matrix.vecMulVec (vAB 0) (star vAperp) * (U a b)ᴴ = α • E a b := fun a b => by
            ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, hvAB_eq, Fin.sum_univ_two]; ring
          simp only [Fin.sum_univ_two, hBA_ph, hMat, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_BA
          ext i j; have h := congrFun (congrFun hAnn_BA i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
          have hFac : α * ((lam0 * star mu0) * E 0 0 i j - (lam0 * star mu1) * E 0 1 i j -
              (lam1 * star mu0) * E 1 0 i j + (lam1 * star mu1) * E 1 1 i j) = 0 := by linear_combination h
          exact (mul_eq_zero.mp hFac).resolve_left (norm_one_ne_zero hαN)
        have hEq_mB : star lam0 • (P 0 0 - P 0 1) + star lam1 • (P 1 0 - P 1 1) = 0 := by
          have hMat : ∀ a b, U a b * Matrix.vecMulVec vA (star (vAB 0)) * (U a b)ᴴ = star α • P a b := fun a b => by
            ext i j; simp only [P, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, hvAB_eq, star_mul', Fin.sum_univ_two]; ring
          simp only [Fin.sum_univ_two, hM_B_ph, hMat, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mB
          ext i j; have h := congrFun (congrFun hAnn_mB i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
          have hFac : star α * (star lam0 * (P 0 0 i j - P 0 1 i j) + star lam1 * (P 1 0 i j - P 1 1 i j)) = 0 := by
            linear_combination h
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hαN))
        have hEq_mAB : z 0 0 • E 0 0 + z 0 1 • E 0 1 + z 1 0 • E 1 0 + z 1 1 • E 1 1 = 0 := by
          have hMat : ∀ a b, U a b * Matrix.vecMulVec vA (star vA4) * (U a b)ᴴ = star γ4 • E a b := fun a b => by
            ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, hvA4_eq, star_mul', Fin.sum_univ_two]; ring
          simp only [Fin.sum_univ_two, hMat] at hAnn_mAB
          ext i j; have h := congrFun (congrFun hAnn_mAB i) j
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, z] at h ⊢
          have hFac : star γ4 * (η 0 0 * star (ηAB 0 0) * E 0 0 i j + η 0 1 * star (ηAB 0 1) * E 0 1 i j +
              η 1 0 * star (ηAB 1 0) * E 1 0 i j + η 1 1 * star (ηAB 1 1) * E 1 1 i j) = 0 := by linear_combination h
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hγ4))
        rcases hLamOrMu with hL | hM
        · -- `lam0 = lam1`: `E 0 0 = E 1 0`, `E 0 1 = E 1 1`, `P 0 0 = P 0 1`!
          rw [← hL] at hEq_BA hEq_mB
          have hBA' : star mu0 • (E 0 0 - E 1 0) - star mu1 • (E 0 1 - E 1 1) = 0 := by
            have h1 : lam0 • (star mu0 • (E 0 0 - E 1 0) - star mu1 • (E 0 1 - E 1 1)) = 0 := by
              ext i j; have h := congrFun (congrFun hEq_BA i) j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
              linear_combination h
            exact (smul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hLam0_n)
          have hE0 : E 0 0 = E 1 0 := by
            have h1 : (2 * star mu0) • (E 0 0 - E 1 0) = 0 := by
              ext i j; have hA := congrFun (congrFun hEq_mA i) j; have hB := congrFun (congrFun hBA' i) j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hA hB ⊢
              linear_combination hA + hB
            exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
          have hE1 : E 0 1 = E 1 1 := by
            have h1 : (2 * star mu1) • (E 0 1 - E 1 1) = 0 := by
              ext i j; have hA := congrFun (congrFun hEq_mA i) j; have hB := congrFun (congrFun hBA' i) j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hA hB ⊢
              linear_combination hA - hB
            exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu1_n))))
          obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE0
          obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE1
          have hP10 : P 1 0 = P 0 0 := by
            simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
            rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
          have hP11 : P 1 1 = P 0 1 := by
            simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
            rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
          rw [hP10, hP11] at hEq_mB
          have hP01 : P 0 0 = P 0 1 := by
            have h1 : (2 * star lam0) • (P 0 0 - P 0 1) = 0 := by
              ext i j; have h := congrFun (congrFun hEq_mB i) j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
              linear_combination h
            exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
          refine hFromSplitB hE0 hE1 ?_ (fun h => (h hmBeq).elim)
          ext i j
          have h1 : (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ) i j = star α * P 0 0 i j := by
            simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              hvAB_eq, star_mul', Fin.sum_univ_two]; ring
          have h2 : (U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) i j = star α * P 0 1 i j := by
            simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              hvAB_eq, star_mul', Fin.sum_univ_two]; ring
          rw [h1, h2, hP01]
        · -- `mu0 = mu1`: split `lam1 = lam0`, `lam1 = -lam0`, or `lam1 ≠ ±lam0`!
          by_cases hL1 : lam0 = lam1
          · -- Already identical to `lam0 = lam1`!
            rw [← hL1] at hEq_BA hEq_mB
            have hBA' : star mu0 • (E 0 0 - E 1 0) - star mu1 • (E 0 1 - E 1 1) = 0 := by
              have h1 : lam0 • (star mu0 • (E 0 0 - E 1 0) - star mu1 • (E 0 1 - E 1 1)) = 0 := by
                ext i j; have h := congrFun (congrFun hEq_BA i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                linear_combination h
              exact (smul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hLam0_n)
            have hE0 : E 0 0 = E 1 0 := by
              have h1 : (2 * star mu0) • (E 0 0 - E 1 0) = 0 := by
                ext i j; have hA := congrFun (congrFun hEq_mA i) j; have hB := congrFun (congrFun hBA' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hA hB ⊢
                linear_combination hA + hB
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
            have hE1 : E 0 1 = E 1 1 := by
              have h1 : (2 * star mu1) • (E 0 1 - E 1 1) = 0 := by
                ext i j; have hA := congrFun (congrFun hEq_mA i) j; have hB := congrFun (congrFun hBA' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hA hB ⊢
                linear_combination hA - hB
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu1_n))))
            obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE0
            obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE1
            have hP10 : P 1 0 = P 0 0 := by
              simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
              rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
            have hP11 : P 1 1 = P 0 1 := by
              simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
              rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
            rw [hP10, hP11] at hEq_mB
            have hP01 : P 0 0 = P 0 1 := by
              have h1 : (2 * star lam0) • (P 0 0 - P 0 1) = 0 := by
                ext i j; have h := congrFun (congrFun hEq_mB i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                linear_combination h
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
            refine hFromSplitB hE0 hE1 ?_ (fun h => (h hmBeq).elim)
            ext i j
            have h1 : (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ) i j = star α * P 0 0 i j := by
              simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                hvAB_eq, star_mul', Fin.sum_univ_two]; ring
            have h2 : (U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) i j = star α * P 0 1 i j := by
              simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                hvAB_eq, star_mul', Fin.sum_univ_two]; ring
            rw [h1, h2, hP01]
          · by_cases hLm1 : lam1 = -lam0
            · -- `mu0 = mu1 ∧ lam1 = -lam0`: `E 0 0 = E 1 1`, `E 0 1 = E 1 0`, `P 0 0 = P 0 1`!
              -- Build `ColRayAB4 W' m` with `r'(0, b) := l 0 b`, `r'(1, b) := l 1 (1 - b)`!
              rw [← hM] at hEq_mA hEq_BA; rw [hLm1] at hEq_BA hEq_mB
              have hA' : (E 0 0 - E 1 0) + (E 0 1 - E 1 1) = 0 := by
                have h1 : star mu0 • ((E 0 0 - E 1 0) + (E 0 1 - E 1 1)) = 0 := by
                  rw [smul_add]; exact hEq_mA
                exact (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
              have hB' : (E 0 0 - E 0 1) + (E 1 0 - E 1 1) = 0 := by
                have h1 : (lam0 * star mu0) • ((E 0 0 - E 0 1) + (E 1 0 - E 1 1)) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_BA i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (norm_one_ne_zero hLam0_n) (star_ne_zero.mpr (norm_one_ne_zero hMu0_n)))
              have hE00_11 : E 0 0 = E 1 1 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                have h3 : (2 : ℂ) * (E 0 0 i j - E 1 1 i j) = 0 := by linear_combination h1 + h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
              have hE01_10 : E 0 1 = E 1 0 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                have h3 : (2 : ℂ) * (E 0 1 i j - E 1 0 i j) = 0 := by linear_combination h1 - h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
              obtain ⟨γ0, hγ0, hU11⟩ := hE_eq_to_U 0 0 1 1 hE00_11
              obtain ⟨γ1, hγ1, hU10⟩ := hE_eq_to_U 0 1 1 0 hE01_10
              have hP11 : P 1 1 = P 0 0 := by
                simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
              have hP10 : P 1 0 = P 0 1 := by
                simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
              rw [hP10, hP11, star_neg, neg_smul] at hEq_mB
              have hP01 : P 0 0 = P 0 1 := by
                have h1 : (2 * star lam0) • (P 0 0 - P 0 1) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_mB i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
              have hAt0 : ∀ c1 c2, (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec vA c2) =
                  (U 0 1).mulVec vA c1 * star ((U 0 1).mulVec vA c2) := by
                intro c1 c2; have h := congrFun (congrFun hP01 c1) c2
                simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                  Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
              obtain ⟨δ0, hδ0, hU01_vA⟩ := unit_vec_eq_smul_of_proj_eq (unit_mulVec_unit (hUL 0 0) hvA)
                (unit_mulVec_unit (hUL 0 1) hvA) hAt0
              have hOrth01 : ∑ c, star ((U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c = 0 := by
                have h1 : star δ0 * ∑ c, star ((U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c = 0 := by
                  calc _ = ∑ c, star (δ0 * (U 0 0).mulVec vA c) * (U 0 1).mulVec vAperp c := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
                    _ = ∑ c, star ((U 0 1).mulVec vA c) * (U 0 1).mulVec vAperp c := Finset.sum_congr rfl fun c _ => by rw [hU01_vA]
                    _ = 0 := unit_mulVec_orth (hUL 0 1) hvAorth
                exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hδ0))
              obtain ⟨χ0, hχ0, hU01_vAp⟩ := unit_orth_vec_eq_smul (unit_mulVec_unit (hUL 0 0) hvA)
                (unit_mulVec_unit (hUL 0 0) hvAp) (unit_mulVec_unit (hUL 0 1) hvAp)
                (unit_mulVec_orth (hUL 0 0) hvAorth) hOrth01
              -- Swap `b ↦ if a = 0 then b else 1 - b` on the grid!
              let idx : Qubit → Qubit → Qubit := fun a b => if a = 0 then b else 1 - b
              have hIdxInv : ∀ a b, idx a (idx a b) = b := fun a b => by
                rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> decide
              let φ : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then 1 else δ0) else (if b = 0 then γ0 else γ1 * δ0)
              let χ : Qubit → Qubit → ℂ := fun a b => if a = 0 then (if b = 0 then 1 else χ0) else (if b = 0 then γ0 else γ1 * χ0)
              have hMulRow : ∀ a b x y c d q, (localLiftA g * W) ((c, d), l a b) ((x, y), q) =
                  ∑ a' : Qubit, U a b c a' * W ((a', d), r a b) ((x, y), q) := by
                intro a b x y c d q; rw [localLiftA_mul_apply, Finset.sum_eq_single (r a b)]
                · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a b a' c (l a b), if_pos rfl]
                · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
                  rw [isMonomialCol_row_zero hgUnitR (hUR a b) (hColG a b) a' c r' hr', zero_mul]
                · intro h0; exact (h0 (Finset.mem_univ _)).elim
              refine ⟨fun a b => l a (idx a b), (U 0 0).mulVec vA, vB,
                fun a b => φ a b * η a (idx a b), fun a b => ψ a (idx a b),
                fun _ => mB 0, vBperp, fun _ => (U 0 0).mulVec (vAB 0),
                fun a b => φ a b * ηB a (idx a b),
                fun _ => mA 0, (U 0 0).mulVec vAperp, fun _ => vBA 0,
                fun a b => χ a b * ηA a (idx a b),
                ?_, ?_, unit_mulVec_unit (hUL 0 0) hvA, hvB, ?_, ?_, ?_,
                fun a b => ab4_row_monoA_preserves hgUnitR (hUL a (idx a b)) (hUR a (idx a b)) (hColG a (idx a b)) (hRow a (idx a b)),
                hvBp, hvBorth, fun _ => hmBne 0, fun _ => unit_mulVec_unit (hUL 0 0) (hvAB 0),
                ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩,
                unit_mulVec_unit (hUL 0 0) hvAp, unit_mulVec_orth (hUL 0 0) hvAorth, fun _ => hmAne 0, fun _ => hvBA 0,
                ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => hmBneA 0 0⟩
              · intro a1 b1 a2 b2 hEq; obtain ⟨ha, hb⟩ := hlInj _ _ _ _ hEq; subst ha
                exact ⟨rfl, by rw [← hIdxInv a1 b1, hb, hIdxInv a1 b2]⟩
              · intro k hk; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
                rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _; apply Finset.sum_eq_zero; intro a' _
                by_cases hIn : ∃ a b, row = r a b
                · obtain ⟨a, b, rfl⟩ := hIn; rw [hColG a b a' c k, if_neg (by simpa [hIdxInv a b] using hk a (idx a b)), zero_mul]
                · push_neg at hIn; have hz : W ((a', d), row) ((x, y), m) = 0 := congrFun (congrFun (hSupp row hIn) (a', d)) (x, y)
                  rw [hz, mul_zero]
              · intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [φ, hδ0, hγ0, hγ1, hη]
              · intro a1 b1 a2 b2; rw [hψ]
                by_cases ha : a1 = a2
                · subst ha; by_cases hb : b1 = b2
                  · subst hb; simp
                  · have hne : idx a1 b1 ≠ idx a1 b2 := fun h => hb (by rw [← hIdxInv a1 b1, h, hIdxInv a1 b2])
                    simp [hb, hne]
                · simp [ha]
              · intro a b x y c d; rw [hMulRow]; simp_rw [hWm]
                have hU : (U a (idx a b)).mulVec vA c = φ a b * (U 0 0).mulVec vA c := by
                  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                  · simp [idx, φ]
                  · simpa [idx, φ] using hU01_vA c
                  · simp [idx, φ, hU11, Matrix.smul_mulVec]
                  · simp only [idx, φ, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_self]
                    rw [hU10, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU01_vA]; ring
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
                linear_combination (η a (idx a b) * vB d * star (ψ a (idx a b) (x, y))) * hU
              · intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [φ, hδ0, hγ0, hγ1, hηB]
              · intro a
                have hφn : ∀ b, ‖φ a b‖ = 1 := fun b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [φ, hδ0, hγ0, hγ1]
                simp only [star_mul']
                have h0 : φ a 0 * star (φ a 0) = 1 := norm_one_mul_star (hφn 0)
                have h1 : φ a 1 * star (φ a 1) = 1 := norm_one_mul_star (hφn 1)
                rcases qubit_cases a with rfl | rfl
                · have hOrth := hηBorth 0
                  simp only [idx, ite_true]
                  linear_combination (η 0 0 * star (ηB 0 0)) * h0 + (η 0 1 * star (ηB 0 1)) * h1 + hOrth
                · have hOrth := hηBorth 1
                  simp only [idx, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_zero, sub_self]
                  linear_combination (η 1 1 * star (ηB 1 1)) * h0 + (η 1 0 * star (ηB 1 0)) * h1 + hOrth
              · intro a b x y c d; rw [hMulRow]
                have hWB' : ∀ a', W ((a', d), r a (idx a b)) ((x, y), mB 0) =
                    ηB a (idx a b) * vAB 0 a' * vBperp d * star (ψ a (idx a b) (x, y)) := fun a' => by
                  rcases qubit_cases a with rfl | rfl; exact hWB 0 (idx 0 b) x y a' d; rw [hmBeq, hWB 1 (idx 1 b), hvABeq]
                simp_rw [hWB']
                have hU : (U a (idx a b)).mulVec (vAB 0) c = φ a b * (U 0 0).mulVec (vAB 0) c := by
                  have hS : ∀ (M : CMatrix Qubit Qubit), M.mulVec (vAB 0) c = α * M.mulVec vA c := fun M => by
                    simp only [Matrix.mulVec, dotProduct, hvAB_eq, Fin.sum_univ_two]; ring
                  rw [hS, hS]
                  have hA : (U a (idx a b)).mulVec vA c = φ a b * (U 0 0).mulVec vA c := by
                    rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                    · simp [idx, φ]
                    · simpa [idx, φ] using hU01_vA c
                    · simp [idx, φ, hU11, Matrix.smul_mulVec]
                    · simp only [idx, φ, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_self]
                      rw [hU10, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU01_vA]; ring
                  rw [hA]; ring
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
                linear_combination (ηB a (idx a b) * vBperp d * star (ψ a (idx a b) (x, y))) * hU
              · intro a b; rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [χ, hχ0, hγ0, hγ1, hηA]
              · intro b; simp only [star_mul']
                have hRel : φ 0 b * star (χ 0 b) = φ 1 b * star (χ 1 b) := by
                  rcases qubit_cases b with rfl | rfl
                  · simp only [φ, χ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_one, mul_one]
                    exact (norm_one_mul_star hγ0).symm
                  · simp only [φ, χ, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul']
                    have h1 : γ1 * star γ1 = 1 := norm_one_mul_star hγ1
                    linear_combination -(δ0 * star χ0) * h1
                have hSum0 : η 0 (idx 0 b) * star (ηA 0 (idx 0 b)) + η 1 (idx 1 b) * star (ηA 1 (idx 1 b)) = 0 := by
                  rw [hM_A_ph, hM_A_ph]; rcases qubit_cases b with rfl | rfl <;> simp [idx, hM]
                linear_combination (φ 0 b * star (χ 0 b)) * hSum0 - (η 1 (idx 1 b) * star (ηA 1 (idx 1 b))) * hRel
              · intro a b x y c d; rw [hMulRow]
                have hWA' : ∀ a', W ((a', d), r a (idx a b)) ((x, y), mA 0) =
                    ηA a (idx a b) * vAperp a' * vBA 0 d * star (ψ a (idx a b) (x, y)) := fun a' => by
                  rcases qubit_cases (idx a b) with h' | h'
                  · rw [h']; exact hWA a 0 x y a' d
                  · rw [h', hmAeq, hWA a 1, hvBAeq]
                simp_rw [hWA']
                have hU : (U a (idx a b)).mulVec vAperp c = χ a b * (U 0 0).mulVec vAperp c := by
                  rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                  · simp [idx, χ]
                  · simpa [idx, χ] using hU01_vAp c
                  · simp [idx, χ, hU11, Matrix.smul_mulVec]
                  · simp only [idx, χ, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_self]
                    rw [hU10, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hU01_vAp]; ring
                simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
                linear_combination (ηA a (idx a b) * vBA 0 d * star (ψ a (idx a b) (x, y))) * hU
            · -- `mu0 = mu1 ∧ lam1 ≠ ±lam0`: `κ := lam0 * star lam1` satisfies `κ ≠ ±1`, so `κ ≠ star κ` and `κ² ≠ 1`!
              let κ : ℂ := lam0 * star lam1
              have hκN : ‖κ‖ = 1 := by simp [κ, hLam0_n, hLam1_n]
              have hκ_ne1 : κ ≠ 1 := fun h => hL1 (by
                have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, one_mul] at h1; exact h1)
              have hκ_nem1 : κ ≠ -1 := fun h => hLm1 (by
                have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, neg_one_mul] at h1; exact neg_eq_iff_eq_neg.mp h1.symm)
              have hP_herm : ∀ a b, (P a b)ᴴ = P a b := fun a b => by
                ext i j; simp only [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
                  Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
              have hP_rel : P 0 0 - P 0 1 = (-κ) • (P 1 0 - P 1 1) := by
                have h1 := congrArg (fun M => lam0 • M) hEq_mB
                simp only [smul_add, smul_smul, smul_zero, norm_one_mul_star hLam0_n, one_smul] at h1
                change (P 0 0 - P 0 1) + κ • (P 1 0 - P 1 1) = 0 at h1
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
              have hP_split := hHermSplit (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm])
                (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm])
                (by intro h; apply hUnit_ne_star hκN hκ_ne1 hκ_nem1; simp only [star_neg] at h; linear_combination -h) hP_rel
              have hP00_01 : P 0 0 = P 0 1 := sub_eq_zero.mp hP_split.1
              have hP10_11 : P 1 0 = P 1 1 := sub_eq_zero.mp hP_split.2
              obtain ⟨c0, hc0, hE01⟩ := hP_eq_to_E_smul 0 0 0 1 hP00_01
              obtain ⟨c1, hc1, hE11⟩ := hP_eq_to_E_smul 1 0 1 1 hP10_11
              -- Exact `z` phases for `mu0 = mu1`: `z 0 1 = -z 0 0`, `z 1 1 = -z 1 0`, `z 1 0 = -κ * z 0 0`!
              have hZ_rel : z 0 1 = -z 0 0 ∧ z 1 0 = -κ * z 0 0 ∧ z 1 1 = κ * z 0 0 := by
                simp only [Fin.sum_univ_two] at hSm hSB hSA
                rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1, ← hM] at hSA
                rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1] at hSB
                simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hSA hSB
                have hAdiv : z 0 0 + z 0 1 - z 1 0 - z 1 1 = 0 :=
                  (mul_eq_zero.mp (show mu0 * (z 0 0 + z 0 1 - z 1 0 - z 1 1) = 0 by linear_combination hSA)).resolve_left (norm_one_ne_zero hMu0_n)
                have h01 : z 0 1 = -z 0 0 := by linear_combination (hSm + hAdiv) / 2
                have h11 : z 1 1 = -z 1 0 := by linear_combination (hSm - hAdiv) / 2
                rw [h01, h11] at hSB
                have h10_eq : lam1 * z 1 0 = -(lam0 * z 0 0) := by linear_combination hSB / 2
                have h10 : z 1 0 = -κ * z 0 0 := by
                  have h1 := congrArg (fun w => star lam1 * w) h10_eq
                  have hCancel : star lam1 * lam1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hLam1_n
                  calc z 1 0 = (star lam1 * lam1) * z 1 0 := by rw [hCancel, one_mul]
                    _ = star lam1 * (lam1 * z 1 0) := by ring
                    _ = star lam1 * (-(lam0 * z 0 0)) := h1
                    _ = -κ * z 0 0 := by dsimp only [κ]; ring
                exact ⟨h01, h10, by rw [h11, h10]; ring⟩
              -- Plug `hE01`, `hE11`, `hZ_rel` into `(m, mA)`, `(mB, mA)`, `(m, mAB)`!
              rw [← hM, hE01, hE11] at hEq_mA hEq_BA
              rw [hE01, hE11, hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2] at hEq_mAB
              have hEq1 : (1 + c0) • E 0 0 = (1 + c1) • E 1 0 := by
                have h1 : star mu0 • ((1 + c0) • E 0 0 - (1 + c1) • E 1 0) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_mA i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n)))
              have hEq2 : (κ * (1 - c0)) • E 0 0 = (1 - c1) • E 1 0 := by
                have h1 : (lam1 * star mu0) • ((κ * (1 - c0)) • E 0 0 - (1 - c1) • E 1 0) = 0 := by
                  have hCancel : lam1 * κ = lam0 := by
                    dsimp only [κ]; calc lam1 * (lam0 * star lam1) = (lam1 * star lam1) * lam0 := by ring
                      _ = lam0 := by rw [norm_one_mul_star hLam1_n, one_mul]
                  ext i j; have h := congrFun (congrFun hEq_BA i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  calc lam1 * star mu0 * (κ * (1 - c0) * E 0 0 i j - (1 - c1) * E 1 0 i j)
                      = (lam1 * κ) * star mu0 * (1 - c0) * E 0 0 i j - lam1 * star mu0 * (1 - c1) * E 1 0 i j := by ring
                    _ = lam0 * star mu0 * (1 - c0) * E 0 0 i j - lam1 * star mu0 * (1 - c1) * E 1 0 i j := by rw [hCancel]
                    _ = 0 := by linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero (norm_one_ne_zero hLam1_n) (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
              have hEq3 : (1 - c0) • E 0 0 = (κ * (1 - c1)) • E 1 0 := by
                have h1 : z 0 0 • ((1 - c0) • E 0 0 - (κ * (1 - c1)) • E 1 0) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_mAB i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hz00_nz)
              -- Eliminate `E 1 0`: `(κ² - 1) * (1 - c0) • E 0 0 = 0`!
              have hE00_nz : E 0 0 ≠ 0 := by
                intro h0; obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL 0 0) hvA)
                obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL 0 0) hvAp)
                have hAt := congrFun (congrFun h0 c1') c2'
                have hM' : E 0 0 c1' c2' = (U 0 0).mulVec vA c1' * star ((U 0 0).mulVec vAperp c2') := by
                  simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                    Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
                rw [hM'] at hAt; exact mul_ne_zero hc1' (star_ne_zero.mpr hc2') hAt
              have hElim : ((κ * κ - 1) * (1 - c0)) • E 0 0 = 0 := by
                have h1 := congrArg (fun M => κ • M) hEq2
                dsimp only at h1
                rw [smul_smul, smul_smul, ← hEq3] at h1
                ext i j; have h := congrFun (congrFun h1 i) j
                simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
              have hc0_1 : c0 = 1 := by
                have h1 := (smul_eq_zero.mp hElim).resolve_right hE00_nz
                have hκ2 : κ * κ - 1 ≠ 0 := by
                  intro h0; have hF : (κ - 1) * (κ + 1) = 0 := by linear_combination h0
                  rcases mul_eq_zero.mp hF with h | h
                  · exact hκ_ne1 (sub_eq_zero.mp h)
                  · exact hκ_nem1 (by linear_combination h)
                exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hκ2)).symm
              rw [hc0_1, sub_self, mul_zero, zero_smul] at hEq2
              have hE10_nz : E 1 0 ≠ 0 := by
                intro h0; obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL 1 0) hvA)
                obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL 1 0) hvAp)
                have hAt := congrFun (congrFun h0 c1') c2'
                have hM' : E 1 0 c1' c2' = (U 1 0).mulVec vA c1' * star ((U 1 0).mulVec vAperp c2') := by
                  simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                    Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
                rw [hM'] at hAt; exact mul_ne_zero hc1' (star_ne_zero.mpr hc2') hAt
              have hc1_1 : c1 = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hEq2.symm).resolve_right hE10_nz)).symm
              rw [hc0_1] at hEq1 hE01; rw [hc1_1] at hEq1 hE11
              have hE00_10 : E 0 0 = E 1 0 := by
                have h1 : (2 : ℂ) • (E 0 0 - E 1 0) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq1 i) j
                  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
              apply hFromAllProp; intro a b
              rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
              · exact ⟨1, by simp, by simp⟩
              · exact hE_eq_to_U 0 0 0 1 (by simpa using hE01.symm)
              · exact hE_eq_to_U 0 0 1 0 hE00_10
              · exact hE_eq_to_U 0 0 1 1 (by rw [hE00_10]; simpa using hE11.symm)
      · -- `β ≠ 0`: split `α = 0` vs `α ≠ 0`!
        by_cases hα0 : α = 0
        · -- **SUBCASE 4b (`α = 0`, `vAB 0 = β • vAperp`, `vBA 0 ∥ vB`, `vA4 = γ4 • vA`, `vB4 ∥ vBperp`):**
          have hβN : ‖β‖ = 1 := by
            rw [hα0, star_zero, mul_zero, zero_add] at hαβ_norm
            have hRe := congrArg Complex.re hαβ_norm
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
              Complex.normSq_eq_norm_sq] at hRe
            nlinarith [norm_nonneg β]
          have hvAB_eq : ∀ c, vAB 0 c = β * vAperp c := fun c => by simp [hvAB_exp c, hα0]
          -- On `r 0 0`, `mB` (`|vAperp, vBperp⟩`) ⊥ `mA` (`|vAperp, vBA 0⟩`) forces `vBA 0 = δB • vB`!
          have hvBA_orth : ∑ d : Qubit, star (vBperp d) * vBA 0 d = 0 := by
            have hOrthBA := (ab4_row_two_cols_match (hRow 0 0) (hηB 0 0) (hηA 0 0) (hvAB 0) hvBp (hψN 0 0)
              hvAp (hvBA 0) (hψN 0 0) (hWB 0 0) (hWA 0 0)).2 (hmBneA 0 0)
            have hAip : ∑ c, star (vAB 0 c) * vAperp c = star β := by
              simp_rw [hvAB_eq, star_mul', mul_assoc]; rw [← Finset.mul_sum, hvAp, mul_one]
            rw [hAip] at hOrthBA
            exact (mul_eq_zero.mp hOrthBA).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hβN))
          obtain ⟨δB, hδB, hvBA_eq⟩ := unit_orth_vec_eq_smul hvBp hvB (hvBA 0)
            (by have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simpa [Fin.sum_univ_two, mul_comm] using hs) hvBA_orth
          -- From `hOrth_B` and `hOrth_A`: `⟨vAperp | vA4⟩ = 0` → `vA4 = γ4 • vA` and `vB4 = ρ4 • vBperp`!
          have hvA4_orth : ∑ c : Qubit, star (vAperp c) * vA4 c = 0 := by
            by_contra hne
            have h1 : ∑ d, star (vBperp d) * vB4 d = 0 := by
              have hEq : ∑ c, star (vAB 0 c) * vA4 c = star β * ∑ c, star (vAperp c) * vA4 c := by
                simp_rw [hvAB_eq, star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              rw [hEq] at hOrth_B
              exact (mul_eq_zero.mp hOrth_B).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hβN)) hne)
            have h2 : ∑ d, star (vB d) * vB4 d = 0 := by
              have hEq : ∑ d, star (vBA 0 d) * vB4 d = star δB * ∑ d, star (vB d) * vB4 d := by
                simp_rw [hvBA_eq, star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
              rw [hEq] at hOrth_A
              exact (mul_eq_zero.mp ((mul_eq_zero.mp hOrth_A).resolve_left hne)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hδB))
            obtain ⟨γ, hγ, hvB4_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth h2
            have h3 : γ * (∑ d, star (vBperp d) * vBperp d) = 0 := by
              rw [Finset.mul_sum]; convert h1 using 2 with d; rw [hvB4_eq d]; ring
            rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
          obtain ⟨γ4, hγ4, hvA4_eq⟩ := unit_orth_vec_eq_smul hvAp hvA hvA4
            (by have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simpa [Fin.sum_univ_two, mul_comm] using hs) hvA4_orth
          have hvB4_orth : ∑ d : Qubit, star (vB d) * vB4 d = 0 := by
            have hAip : ∑ c, star (vA c) * vA4 c = γ4 := by
              simp_rw [hvA4_eq]; rw [show ∑ c, star (vA c) * (γ4 * vA c) = γ4 * ∑ c, star (vA c) * vA c by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring, hvA, mul_one]
            rw [hAip] at hOrth_m; exact (mul_eq_zero.mp hOrth_m).resolve_left (norm_one_ne_zero hγ4)
          obtain ⟨ρ4, hρ4, hvB4_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth hvB4_orth
          -- Simplified equations for `(m, mA)`, `(m, mB)`, `(m, mAB)`, `(mB, mAB)`, `(mA, mAB)`!
          have hEq_mA : star mu0 • (E 0 0 - E 1 0) + star mu1 • (E 0 1 - E 1 1) = 0 := by
            simp only [Fin.sum_univ_two, hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mA
            ext i j; have h := congrFun (congrFun hAnn_mA i) j
            simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
            linear_combination h
          have hEq_mB : star lam0 • (E 0 0 - E 0 1) + star lam1 • (E 1 0 - E 1 1) = 0 := by
            have hMat : ∀ a b, U a b * Matrix.vecMulVec vA (star (vAB 0)) * (U a b)ᴴ = star β • E a b := fun a b => by
              ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, hvAB_eq, star_mul', Fin.sum_univ_two]; ring
            simp only [Fin.sum_univ_two, hM_B_ph, hMat, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mB
            ext i j; have h := congrFun (congrFun hAnn_mB i) j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
            have hFac : star β * (star lam0 * (E 0 0 i j - E 0 1 i j) + star lam1 * (E 1 0 i j - E 1 1 i j)) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hβN))
          have hEq_mAB : z 0 0 • P 0 0 + z 0 1 • P 0 1 + z 1 0 • P 1 0 + z 1 1 • P 1 1 = 0 := by
            have hMat : ∀ a b, U a b * Matrix.vecMulVec vA (star vA4) * (U a b)ᴴ = star γ4 • P a b := fun a b => by
              ext i j; simp only [P, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, hvA4_eq, star_mul', Fin.sum_univ_two]; ring
            simp only [Fin.sum_univ_two, hMat] at hAnn_mAB
            ext i j; have h := congrFun (congrFun hAnn_mAB i) j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, z] at h ⊢
            have hFac : star γ4 * (η 0 0 * star (ηAB 0 0) * P 0 0 i j + η 0 1 * star (ηAB 0 1) * P 0 1 i j +
                η 1 0 * star (ηAB 1 0) * P 1 0 i j + η 1 1 * star (ηAB 1 1) * P 1 1 i j) = 0 := by linear_combination h
            exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hγ4))
          have hEq_BAB : star (ηB 0 0 * star (ηAB 0 0)) • E 0 0 + star (ηB 0 1 * star (ηAB 0 1)) • E 0 1 +
              star (ηB 1 0 * star (ηAB 1 0)) • E 1 0 + star (ηB 1 1 * star (ηAB 1 1)) • E 1 1 = 0 := by
            have hMat : ∀ a b, U a b * Matrix.vecMulVec (vAB 0) (star vA4) * (U a b)ᴴ = (β * star γ4) • (E a b)ᴴ := fun a b => by
              ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.mul_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, hvAB_eq, hvA4_eq, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            simp only [Fin.sum_univ_two, hMat] at hAnn_BAB
            have hAdj := congrArg Matrix.conjTranspose hAnn_BAB
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_zero, smul_smul] at hAdj
            ext i j; have h := congrFun (congrFun hAdj i) j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
            have hFac : star (β * star γ4) * (star (ηB 0 0 * star (ηAB 0 0)) * E 0 0 i j +
                star (ηB 0 1 * star (ηAB 0 1)) * E 0 1 i j + star (ηB 1 0 * star (ηAB 1 0)) * E 1 0 i j +
                star (ηB 1 1 * star (ηAB 1 1)) * E 1 1 i j) = 0 := by
              simp only [star_mul', star_star] at h ⊢; linear_combination h
            exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hβN) (star_ne_zero.mpr (norm_one_ne_zero hγ4))))
          have hEq_AAB : star (ηA 0 0 * star (ηAB 0 0)) • E 0 0 + star (ηA 0 1 * star (ηAB 0 1)) • E 0 1 +
              star (ηA 1 0 * star (ηAB 1 0)) • E 1 0 + star (ηA 1 1 * star (ηAB 1 1)) • E 1 1 = 0 := by
            have hMat : ∀ a b, U a b * Matrix.vecMulVec vAperp (star vA4) * (U a b)ᴴ = star γ4 • (E a b)ᴴ := fun a b => by
              ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Matrix.mul_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, hvA4_eq, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            simp only [Fin.sum_univ_two, hMat] at hAnn_AAB
            have hAdj := congrArg Matrix.conjTranspose hAnn_AAB
            simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_zero, smul_smul] at hAdj
            ext i j; have h := congrFun (congrFun hAdj i) j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
            have hFac : star (star γ4) * (star (ηA 0 0 * star (ηAB 0 0)) * E 0 0 i j +
                star (ηA 0 1 * star (ηAB 0 1)) * E 0 1 i j + star (ηA 1 0 * star (ηAB 1 0)) * E 1 0 i j +
                star (ηA 1 1 * star (ηAB 1 1)) * E 1 1 i j) = 0 := by
              simp only [star_mul', star_star] at h ⊢; linear_combination h
            exact (mul_eq_zero.mp hFac).resolve_left (by simpa using norm_one_ne_zero hγ4)
          have hP_herm : ∀ a b, (P a b)ᴴ = P a b := fun a b => by
            ext i j; simp only [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
              Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          have hE_nz : ∀ a b, E a b ≠ 0 := fun a b h0 => by
            obtain ⟨c1', hc1'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL a b) hvA)
            obtain ⟨c2', hc2'⟩ := unit_vec_ne_zero (unit_mulVec_unit (hUL a b) hvAp)
            have hAt := congrFun (congrFun h0 c1') c2'
            have hM' : E a b c1' c2' = (U a b).mulVec vA c1' * star ((U a b).mulVec vAperp c2') := by
              simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
            rw [hM'] at hAt; exact mul_ne_zero hc1' (star_ne_zero.mpr hc2') hAt
          -- Helper for the `c ∈ S¹` surviving case where ALL 4 `P a b` equal `P 0 0`, replacing `mB` by `mAB`!
          have hFrom_mAB : ∀ (swA swB : Qubit → Qubit → Qubit),
              (∀ a1 b1 a2 b2, swA a1 b1 = swA a2 b2 ∧ swB a1 b1 = swB a2 b2 → a1 = a2 ∧ b1 = b2) →
              (∀ a b, P a b = P 0 0) →
              (∀ a, η (swA a 0) (swB a 0) * star (ηAB (swA a 0) (swB a 0)) +
                    η (swA a 1) (swB a 1) * star (ηAB (swA a 1) (swB a 1)) = 0) →
              (∀ b, (η (swA 0 b) (swB 0 b) * star (ηA (swA 0 b) (swB 0 b))) • E (swA 0 b) (swB 0 b) +
                    (η (swA 1 b) (swB 1 b) * star (ηA (swA 1 b) (swB 1 b))) • E (swA 1 b) (swB 1 b) = 0) →
              ColRayAB4 (localLiftA g * W) m := by
            intro swA swB hSwInj hPeq hABorth hAEeq
            have hU_vA : ∀ a b, ∃ φab : ℂ, ‖φab‖ = 1 ∧ ∀ c, (U a b).mulVec vA c = φab * (U 0 0).mulVec vA c := by
              intro a b; apply unit_vec_eq_smul_of_proj_eq (unit_mulVec_unit (hUL 0 0) hvA) (unit_mulVec_unit (hUL a b) hvA)
              intro c1 c2; have h := congrFun (congrFun (hPeq a b).symm c1) c2
              simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
            choose φ hφ hU_vA_eq using hU_vA
            have hU_vAp : ∀ a b, ∃ χab : ℂ, ‖χab‖ = 1 ∧ ∀ c, (U a b).mulVec vAperp c = χab * (U 0 0).mulVec vAperp c := by
              intro a b; apply unit_orth_vec_eq_smul (unit_mulVec_unit (hUL 0 0) hvA)
                (unit_mulVec_unit (hUL 0 0) hvAp) (unit_mulVec_unit (hUL a b) hvAp)
                (unit_mulVec_orth (hUL 0 0) hvAorth)
              have h1 : star (φ a b) * ∑ c, star ((U 0 0).mulVec vA c) * (U a b).mulVec vAperp c = 0 := by
                calc _ = ∑ c, star (φ a b * (U 0 0).mulVec vA c) * (U a b).mulVec vAperp c := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by simp only [star_mul']; ring
                  _ = ∑ c, star ((U a b).mulVec vA c) * (U a b).mulVec vAperp c :=
                      Finset.sum_congr rfl fun c _ => by rw [← hU_vA_eq]
                  _ = 0 := unit_mulVec_orth (hUL a b) hvAorth
              exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero (hφ a b)))
            choose χ hχ hU_vAp_eq using hU_vAp
            have hE_form : ∀ a b, E a b = (φ a b * star (χ a b)) • E 0 0 := fun a b => by
              ext c1 c2; simp only [Matrix.smul_apply, smul_eq_mul]
              have hL : E a b c1 c2 = (U a b).mulVec vA c1 * star ((U a b).mulVec vAperp c2) := by
                simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                  Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
              have hR : E 0 0 c1 c2 = (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec vAperp c2) := by
                simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                  Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
              rw [hL, hR, hU_vA_eq, hU_vAp_eq, star_mul']; ring
            have hSwSurj : ∀ a' b', ∃ a b, swA a b = a' ∧ swB a b = b' := by
              intro a' b'
              let f : Qubit × Qubit → Qubit × Qubit := fun p => (swA p.1 p.2, swB p.1 p.2)
              have hfInj : Function.Injective f := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
                have h1 := hSwInj a1 b1 a2 b2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                exact Prod.ext h1.1 h1.2
              obtain ⟨⟨a, b⟩, hEq⟩ := Finite.surjective_of_injective hfInj (a', b')
              exact ⟨a, b, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
            have hMulRow : ∀ a b x y c d q, (localLiftA g * W) ((c, d), l a b) ((x, y), q) =
                ∑ a' : Qubit, U a b c a' * W ((a', d), r a b) ((x, y), q) := by
              intro a b x y c d q; rw [localLiftA_mul_apply, Finset.sum_eq_single (r a b)]
              · refine Finset.sum_congr rfl fun a' _ => by rw [hColG a b a' c (l a b), if_pos rfl]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
                rw [isMonomialCol_row_zero hgUnitR (hUR a b) (hColG a b) a' c r' hr', zero_mul]
              · intro h0; exact (h0 (Finset.mem_univ _)).elim
            refine ⟨fun a b => l (swA a b) (swB a b), (U 0 0).mulVec vA, vB,
              fun a b => φ (swA a b) (swB a b) * η (swA a b) (swB a b), fun a b => ψ (swA a b) (swB a b),
              fun _ => mAB, vBperp, fun _ => (U 0 0).mulVec vA,
              fun a b => (φ (swA a b) (swB a b) * γ4 * ρ4) * ηAB (swA a b) (swB a b),
              fun _ => mA 0, (U 0 0).mulVec vAperp, fun _ => vBA 0,
              fun a b => χ (swA a b) (swB a b) * ηA (swA a b) (swB a b),
              fun a1 b1 a2 b2 hEq => hSwInj a1 b1 a2 b2 (hlInj _ _ _ _ hEq),
              ?_, unit_mulVec_unit (hUL 0 0) hvA, hvB, fun a b => by simp [hφ, hη], ?_, ?_,
              fun a b => ab4_row_monoA_preserves hgUnitR (hUL _ _) (hUR _ _) (hColG _ _) (hRow _ _),
              hvBp, hvBorth, fun _ => hmAB_m, fun _ => unit_mulVec_unit (hUL 0 0) hvA,
              fun a b => by simp [hφ, hγ4, hρ4, hηAB], ?_, ?_, Or.inl ⟨rfl, rfl⟩,
              unit_mulVec_unit (hUL 0 0) hvAp, unit_mulVec_orth (hUL 0 0) hvAorth, fun _ => hmAne 0, fun _ => hvBA 0,
              fun a b => by simp [hχ, hηA], ?_, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => hmAB_A⟩
            · intro k hk; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
              rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _; apply Finset.sum_eq_zero; intro a' _
              by_cases hIn : ∃ a' b', row = r a' b'
              · obtain ⟨a0, b0, rfl⟩ := hIn; obtain ⟨a, b, rfl, rfl⟩ := hSwSurj a0 b0
                rw [hColG _ _ a' c k, if_neg (hk a b), zero_mul]
              · push_neg at hIn; have hz : W ((a', d), row) ((x, y), m) = 0 := congrFun (congrFun (hSupp row hIn) (a', d)) (x, y)
                rw [hz, mul_zero]
            · intro a1 b1 a2 b2; rw [hψ]
              by_cases h : a1 = a2 ∧ b1 = b2
              · rcases h with ⟨rfl, rfl⟩; simp
              · have hne : ¬ (swA a1 b1 = swA a2 b2 ∧ swB a1 b1 = swB a2 b2) := fun h' => h (hSwInj _ _ _ _ h')
                simp [h, hne]
            · intro a b x y c d; rw [hMulRow]; simp_rw [hWm]
              have hU := hU_vA_eq (swA a b) (swB a b) c
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
              linear_combination (η (swA a b) (swB a b) * vB d * star (ψ (swA a b) (swB a b) (x, y))) * hU
            · intro a; simp only [star_mul']
              have h0 := norm_one_mul_star (hφ (swA a 0) (swB a 0))
              have h1 := norm_one_mul_star (hφ (swA a 1) (swB a 1))
              calc _ = star (γ4 * ρ4) * ((φ (swA a 0) (swB a 0) * star (φ (swA a 0) (swB a 0))) *
                          (η (swA a 0) (swB a 0) * star (ηAB (swA a 0) (swB a 0))) +
                        (φ (swA a 1) (swB a 1) * star (φ (swA a 1) (swB a 1))) *
                          (η (swA a 1) (swB a 1) * star (ηAB (swA a 1) (swB a 1)))) := by simp only [star_mul']; ring
                _ = 0 := by rw [h0, h1, one_mul, one_mul, hABorth a, mul_zero]
            · intro a b x y c d; rw [hMulRow]; simp_rw [hWAB, hvA4_eq, hvB4_eq]
              have hU := hU_vA_eq (swA a b) (swB a b) c
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
              linear_combination (ηAB (swA a b) (swB a b) * γ4 * (ρ4 * vBperp d) * star (ψ (swA a b) (swB a b) (x, y))) * hU
            · intro b
              have h := hAEeq b; rw [hE_form (swA 0 b) (swB 0 b), hE_form (swA 1 b) (swB 1 b), smul_smul, smul_smul, ← add_smul] at h
              have h0 := (smul_eq_zero.mp h).resolve_right (hE_nz 0 0)
              simp only [star_mul']; linear_combination h0
            · intro a b x y c d; rw [hMulRow]
              have hWA' : ∀ a', W ((a', d), r (swA a b) (swB a b)) ((x, y), mA 0) =
                  ηA (swA a b) (swB a b) * vAperp a' * vBA 0 d * star (ψ (swA a b) (swB a b) (x, y)) := fun a' => by
                rcases qubit_cases (swB a b) with h' | h'
                · rw [h']; exact hWA (swA a b) 0 x y a' d
                · rw [h', hmAeq, hWA (swA a b) 1, hvBAeq]
              simp_rw [hWA']
              have hU := hU_vAp_eq (swA a b) (swB a b) c
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hU ⊢
              linear_combination (ηA (swA a b) (swB a b) * vBA 0 d * star (ψ (swA a b) (swB a b) (x, y))) * hU
          -- Now dispatch `lam0 = lam1` vs `mu0 = mu1` in Subcase 4b!
          rcases hLamOrMu with hL | hM
          · -- `lam0 = lam1`: compute `z`!
            have hZ_rel : z 1 0 = -z 0 0 ∧ z 1 1 = -z 0 1 ∧ z 0 1 = -(mu0 * star mu1) * z 0 0 := by
              simp only [Fin.sum_univ_two] at hSm hSB hSA
              rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1, ← hL] at hSB
              rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1] at hSA
              simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hSA hSB
              have hBdiv : z 0 0 - z 0 1 + z 1 0 - z 1 1 = 0 :=
                (mul_eq_zero.mp (show lam0 * (z 0 0 - z 0 1 + z 1 0 - z 1 1) = 0 by linear_combination hSB)).resolve_left (norm_one_ne_zero hLam0_n)
              have h10 : z 1 0 = -z 0 0 := by linear_combination (hSm + hBdiv) / 2
              have h11 : z 1 1 = -z 0 1 := by linear_combination (hSm - hBdiv) / 2
              rw [h10, h11] at hSA
              have h01_eq : mu1 * z 0 1 = -(mu0 * z 0 0) := by linear_combination hSA / 2
              have h01 : z 0 1 = -(mu0 * star mu1) * z 0 0 := by
                have h1 := congrArg (fun w => star mu1 * w) h01_eq
                have hCancel : star mu1 * mu1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hMu1_n
                calc z 0 1 = (star mu1 * mu1) * z 0 1 := by rw [hCancel, one_mul]
                  _ = star mu1 * (mu1 * z 0 1) := by ring
                  _ = star mu1 * (-(mu0 * z 0 0)) := h1
                  _ = -(mu0 * star mu1) * z 0 0 := by ring
              exact ⟨h10, h11, h01⟩
            let ν : ℂ := mu0 * star mu1
            have hνN : ‖ν‖ = 1 := by simp [ν, hMu0_n, hMu1_n]
            by_cases hM1 : mu0 = mu1
            · -- `lam0 = lam1 ∧ mu0 = mu1`: `E 0 0 = E 1 1`, `E 0 1 = E 1 0`, `P 0 0 = P 0 1` → `hFrom_mAB` with `swA a b := a`, `swB a b := if a = 0 then b else 1 - b`!
              rw [← hL] at hEq_mB; rw [← hM1] at hEq_mA
              have hB' : (E 0 0 - E 0 1) + (E 1 0 - E 1 1) = 0 :=
                (smul_eq_zero.mp (show star lam0 • ((E 0 0 - E 0 1) + (E 1 0 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mB)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))
              have hA' : (E 0 0 - E 1 0) + (E 0 1 - E 1 1) = 0 :=
                (smul_eq_zero.mp (show star mu0 • ((E 0 0 - E 1 0) + (E 0 1 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mA)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
              have hE00_11 : E 0 0 = E 1 1 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 0 i j - E 1 1 i j) = 0 by linear_combination h1 + h2)).resolve_left two_ne_zero)
              have hE01_10 : E 0 1 = E 1 0 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 1 i j - E 1 0 i j) = 0 by linear_combination h1 - h2)).resolve_left two_ne_zero)
              obtain ⟨γ0, hγ0, hU11⟩ := hE_eq_to_U 0 0 1 1 hE00_11
              obtain ⟨γ1, hγ1, hU10⟩ := hE_eq_to_U 0 1 1 0 hE01_10
              have hP11 : P 1 1 = P 0 0 := by
                simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
              have hP10 : P 1 0 = P 0 1 := by
                simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
              have hν1 : mu0 * star mu1 = 1 := by rw [← hM1]; exact norm_one_mul_star hMu0_n
              rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hν1, hP10, hP11] at hEq_mAB
              have hP01 : P 0 0 = P 0 1 := by
                have h1 : (2 * z 0 0) • (P 0 0 - P 0 1) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_mAB i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hz00_nz))
              refine hFrom_mAB (fun a _ => a) (fun a b => if a = 0 then b else 1 - b)
                (fun a1 b1 a2 b2 ⟨ha, hb⟩ => ⟨ha, by
                  subst ha; rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;>
                  first | rfl | (simp at hb)⟩)
                (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [hP01, hP10, hP11])
                ?ab ?ae
              case ab =>
                intro a; rcases qubit_cases a with rfl | rfl
                · change z 0 0 + z 0 1 = 0; rw [hZ_rel.2.2, hν1]; ring
                · change z 1 1 + z 1 0 = 0; rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hν1]; ring
              case ae =>
                intro b; rcases qubit_cases b with rfl | rfl
                · simp only [hM_A_ph, sub_zero, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, ← hM1, ← hE00_11]; module
                · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_self, ← hM1, ← hE01_10]; module
            · by_cases hMm1 : mu1 = -mu0
              · -- `lam0 = lam1 ∧ mu1 = -mu0`: `E 0 0 = E 0 1`, `E 1 0 = E 1 1`, `P 0 0 = P 1 0` → `hFrom_mAB` with `swA a b := b`, `swB a b := a`!
                rw [← hL] at hEq_mB; rw [hMm1, star_neg] at hEq_mA
                have hB' : (E 0 0 - E 0 1) + (E 1 0 - E 1 1) = 0 :=
                  (smul_eq_zero.mp (show star lam0 • ((E 0 0 - E 0 1) + (E 1 0 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mB)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))
                have hA' : (E 0 0 - E 1 0) - (E 0 1 - E 1 1) = 0 :=
                  (smul_eq_zero.mp (show star mu0 • ((E 0 0 - E 1 0) - (E 0 1 - E 1 1)) = 0 by
                    ext i j; have h := congrFun (congrFun hEq_mA i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
                have hE00_01 : E 0 0 = E 0 1 := by
                  ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 0 i j - E 0 1 i j) = 0 by linear_combination h1 + h2)).resolve_left two_ne_zero)
                have hE10_11 : E 1 0 = E 1 1 := by
                  ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 1 0 i j - E 1 1 i j) = 0 by linear_combination h2 - h1)).resolve_left two_ne_zero)
                obtain ⟨γ0, hγ0, hU01⟩ := hE_eq_to_U 0 0 0 1 hE00_01
                obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 1 0 1 1 hE10_11
                have hP01 : P 0 1 = P 0 0 := by
                  simp only [P, hU01, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
                have hP11 : P 1 1 = P 1 0 := by
                  simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
                have hνm1 : mu0 * star mu1 = -1 := by rw [hMm1, star_neg, mul_neg, norm_one_mul_star hMu0_n]
                rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hνm1, hP01, hP11] at hEq_mAB
                have hP10 : P 0 0 = P 1 0 := by
                  have h1 : (2 * z 0 0) • (P 0 0 - P 1 0) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mAB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hz00_nz))
                refine hFrom_mAB (fun _ b => b) (fun a _ => a)
                  (fun _ _ _ _ ⟨hb, ha⟩ => ⟨ha, hb⟩)
                  (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [hP01, hP10, hP11])
                  ?ab ?ae
                case ab =>
                  intro a; rcases qubit_cases a with rfl | rfl
                  · change z 0 0 + z 1 0 = 0; rw [hZ_rel.1]; ring
                  · change z 0 1 + z 1 1 = 0; rw [hZ_rel.2.1]; ring
                case ae =>
                  intro b; rcases qubit_cases b with rfl | rfl
                  · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, hMm1, star_neg, ← hE00_01]; module
                  · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, hMm1, star_neg, ← hE10_11]; module
              · -- `lam0 = lam1 ∧ mu1 ≠ ±mu0`: `ν ≠ ±1` → `P 0 0 = P 1 0`, `P 0 1 = P 1 1`, `(m, mA)` vs `(mB, mAB)ᴴ` → all 4 `E` equal!
                have hν_ne1 : ν ≠ 1 := fun h => hM1 (by
                  have h1 := congrArg (fun w => w * mu1) h; dsimp only [ν] at h1
                  rw [mul_assoc, mul_comm (star mu1), norm_one_mul_star hMu1_n, mul_one, one_mul] at h1; exact h1)
                have hν_nem1 : ν ≠ -1 := fun h => hMm1 (by
                  have h1 := congrArg (fun w => w * mu1) h; dsimp only [ν] at h1
                  rw [mul_assoc, mul_comm (star mu1), norm_one_mul_star hMu1_n, mul_one, neg_one_mul] at h1; exact neg_eq_iff_eq_neg.mp h1.symm)
                rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2] at hEq_mAB
                have hP_rel : P 0 0 - P 1 0 = ν • (P 0 1 - P 1 1) := by
                  have h1 : z 0 0 • ((P 0 0 - P 1 0) - ν • (P 0 1 - P 1 1)) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mAB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, ν] at h ⊢
                    linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hz00_nz)
                have hP_split := hHermSplit (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm])
                  (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm]) (hUnit_ne_star hνN hν_ne1 hν_nem1) hP_rel
                obtain ⟨d0, hd0, hE10⟩ := hP_eq_to_E_smul 0 0 1 0 (sub_eq_zero.mp hP_split.1)
                obtain ⟨d1, hd1, hE11⟩ := hP_eq_to_E_smul 0 1 1 1 (sub_eq_zero.mp hP_split.2)
                rw [← hL, hE10, hE11] at hEq_mB
                rw [hE10, hE11] at hEq_mA
                rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1, ← hL,
                  hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hE10, hE11] at hEq_BAB
                have hEq1 : (1 - d0) • E 0 0 = (-(ν * (1 - d1))) • E 0 1 := by
                  have hC : star mu0 * ν = star mu1 := by
                    dsimp only [ν]; calc star mu0 * (mu0 * star mu1) = (star mu0 * mu0) * star mu1 := by ring
                      _ = star mu1 := by rw [mul_comm (star mu0), norm_one_mul_star hMu0_n, one_mul]
                  have h1 : star mu0 • ((1 - d0) • E 0 0 + (ν * (1 - d1)) • E 0 1) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mA i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    calc star mu0 * ((1 - d0) * E 0 0 i j + ν * (1 - d1) * E 0 1 i j)
                        = star mu0 * (1 - d0) * E 0 0 i j + (star mu0 * ν) * (1 - d1) * E 0 1 i j := by ring
                      _ = star mu0 * (1 - d0) * E 0 0 i j + star mu1 * (1 - d1) * E 0 1 i j := by rw [hC]
                      _ = 0 := by linear_combination h
                  have h2 := (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
                have hEq2 : (1 - d0) • E 0 0 = (-(star ν * (1 - d1))) • E 0 1 := by
                  have hStarν : star mu0 * mu1 = star ν := by simp [ν, star_mul']
                  have h1 : star (lam0 * z 0 0) • ((1 - d0) • E 0 0 + (star ν * (1 - d1)) • E 0 1) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_BAB i) j
                    simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg, star_one,
                      star_star, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    rw [hStarν] at h; linear_combination h
                  have h2 := (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hLam0_n) hz00_nz))
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
                have hElim : ((ν - star ν) * (1 - d1)) • E 0 1 = 0 := by
                  ext i j; have h1 := congrFun (congrFun hEq1 i) j; have h2 := congrFun (congrFun hEq2 i) j
                  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h1 - h2
                have hd1_1 : d1 = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hElim).resolve_right (hE_nz 0 1))).resolve_left
                  (sub_ne_zero.mpr (hUnit_ne_star hνN hν_ne1 hν_nem1)))).symm
                rw [hd1_1, sub_self, mul_zero, neg_zero, zero_smul] at hEq1
                have hd0_1 : d0 = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hEq1).resolve_right (hE_nz 0 0))).symm
                rw [hd0_1] at hEq_mB hE10; rw [hd1_1] at hEq_mB hE11
                have hE00_01 : E 0 0 = E 0 1 := by
                  have h1 : (2 * star lam0) • (E 0 0 - E 0 1) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
                apply hFromAllProp; intro a b
                rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                · exact ⟨1, by simp, by simp⟩
                · exact hE_eq_to_U 0 0 0 1 hE00_01
                · exact hE_eq_to_U 0 0 1 0 (by simpa using hE10.symm)
                · exact hE_eq_to_U 0 0 1 1 (by rw [hE00_01]; simpa using hE11.symm)
          · -- `mu0 = mu1` in Subcase 4b: compute `z`!
            have hZ_rel : z 0 1 = -z 0 0 ∧ z 1 1 = -z 1 0 ∧ z 1 0 = -(lam0 * star lam1) * z 0 0 := by
              simp only [Fin.sum_univ_two] at hSm hSB hSA
              rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1, ← hM] at hSA
              rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1] at hSB
              simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hSA hSB
              have hAdiv : z 0 0 + z 0 1 - z 1 0 - z 1 1 = 0 :=
                (mul_eq_zero.mp (show mu0 * (z 0 0 + z 0 1 - z 1 0 - z 1 1) = 0 by linear_combination hSA)).resolve_left (norm_one_ne_zero hMu0_n)
              have h01 : z 0 1 = -z 0 0 := by linear_combination (hSm + hAdiv) / 2
              have h11 : z 1 1 = -z 1 0 := by linear_combination (hSm - hAdiv) / 2
              rw [h01, h11] at hSB
              have h10_eq : lam1 * z 1 0 = -(lam0 * z 0 0) := by linear_combination hSB / 2
              have h10 : z 1 0 = -(lam0 * star lam1) * z 0 0 := by
                have h1 := congrArg (fun w => star lam1 * w) h10_eq
                have hCancel : star lam1 * lam1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hLam1_n
                calc z 1 0 = (star lam1 * lam1) * z 1 0 := by rw [hCancel, one_mul]
                  _ = star lam1 * (lam1 * z 1 0) := by ring
                  _ = star lam1 * (-(lam0 * z 0 0)) := h1
                  _ = -(lam0 * star lam1) * z 0 0 := by ring
              exact ⟨h01, h11, h10⟩
            let κ : ℂ := lam0 * star lam1
            have hκN : ‖κ‖ = 1 := by simp [κ, hLam0_n, hLam1_n]
            by_cases hL1 : lam0 = lam1
            · -- `lam0 = lam1 ∧ mu0 = mu1` (already proved above, reuse 15 lines!)
              rw [← hL1] at hEq_mB; rw [← hM] at hEq_mA
              have hB' : (E 0 0 - E 0 1) + (E 1 0 - E 1 1) = 0 :=
                (smul_eq_zero.mp (show star lam0 • ((E 0 0 - E 0 1) + (E 1 0 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mB)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))
              have hA' : (E 0 0 - E 1 0) + (E 0 1 - E 1 1) = 0 :=
                (smul_eq_zero.mp (show star mu0 • ((E 0 0 - E 1 0) + (E 0 1 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mA)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
              have hE00_11 : E 0 0 = E 1 1 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 0 i j - E 1 1 i j) = 0 by linear_combination h1 + h2)).resolve_left two_ne_zero)
              have hE01_10 : E 0 1 = E 1 0 := by
                ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 1 i j - E 1 0 i j) = 0 by linear_combination h1 - h2)).resolve_left two_ne_zero)
              obtain ⟨γ0, hγ0, hU11⟩ := hE_eq_to_U 0 0 1 1 hE00_11
              obtain ⟨γ1, hγ1, hU10⟩ := hE_eq_to_U 0 1 1 0 hE01_10
              have hP11 : P 1 1 = P 0 0 := by
                simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
              have hP10 : P 1 0 = P 0 1 := by
                simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
              have hκ1 : lam0 * star lam1 = 1 := by rw [← hL1]; exact norm_one_mul_star hLam0_n
              rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hκ1, hP10, hP11] at hEq_mAB
              have hP01 : P 0 0 = P 0 1 := by
                have h1 : (2 * z 0 0) • (P 0 0 - P 0 1) = 0 := by
                  ext i j; have h := congrFun (congrFun hEq_mAB i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hz00_nz))
              refine hFrom_mAB (fun a _ => a) (fun a b => if a = 0 then b else 1 - b)
                (fun a1 b1 a2 b2 ⟨ha, hb⟩ => ⟨ha, by
                  subst ha; rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl <;>
                  first | rfl | (simp at hb)⟩)
                (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [hP01, hP10, hP11])
                ?ab ?ae
              case ab =>
                intro a; rcases qubit_cases a with rfl | rfl
                · change z 0 0 + z 0 1 = 0; rw [hZ_rel.1]; ring
                · change z 1 1 + z 1 0 = 0; rw [hZ_rel.2.1]; ring
              case ae =>
                intro b; rcases qubit_cases b with rfl | rfl
                · simp only [hM_A_ph, sub_zero, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, ← hM, ← hE00_11]; module
                · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, sub_self, ← hM, ← hE01_10]; module
            · by_cases hLm1 : lam1 = -lam0
              · -- `mu0 = mu1 ∧ lam1 = -lam0`: `E 0 0 = E 1 0`, `E 0 1 = E 1 1`, `P 0 0 = P 0 1` → `hFrom_mAB` with identity `swA a b := a, swB a b := b`!
                rw [hLm1, star_neg] at hEq_mB; rw [← hM] at hEq_mA
                have hB' : (E 0 0 - E 0 1) - (E 1 0 - E 1 1) = 0 :=
                  (smul_eq_zero.mp (show star lam0 • ((E 0 0 - E 0 1) - (E 1 0 - E 1 1)) = 0 by
                    ext i j; have h := congrFun (congrFun hEq_mB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))
                have hA' : (E 0 0 - E 1 0) + (E 0 1 - E 1 1) = 0 :=
                  (smul_eq_zero.mp (show star mu0 • ((E 0 0 - E 1 0) + (E 0 1 - E 1 1)) = 0 by rw [smul_add]; exact hEq_mA)).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))
                have hE00_10 : E 0 0 = E 1 0 := by
                  ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 0 i j - E 1 0 i j) = 0 by linear_combination h1 + h2)).resolve_left two_ne_zero)
                have hE01_11 : E 0 1 = E 1 1 := by
                  ext i j; have h1 := congrFun (congrFun hA' i) j; have h2 := congrFun (congrFun hB' i) j
                  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2
                  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ℂ) * (E 0 1 i j - E 1 1 i j) = 0 by linear_combination h1 - h2)).resolve_left two_ne_zero)
                obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE00_10
                obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE01_11
                have hP10 : P 1 0 = P 0 0 := by
                  simp only [P, hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
                have hP11 : P 1 1 = P 0 1 := by
                  simp only [P, hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
                have hκm1 : lam0 * star lam1 = -1 := by rw [hLm1, star_neg, mul_neg, norm_one_mul_star hLam0_n]
                rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hκm1, hP10, hP11] at hEq_mAB
                have hP01 : P 0 0 = P 0 1 := by
                  have h1 : (2 * z 0 0) • (P 0 0 - P 0 1) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mAB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢; linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hz00_nz))
                refine hFrom_mAB (fun a _ => a) (fun _ b => b)
                  (fun _ _ _ _ h => h)
                  (fun a b => by rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl <;> simp [hP01, hP10, hP11])
                  ?ab ?ae
                case ab =>
                  intro a; rcases qubit_cases a with rfl | rfl
                  · change z 0 0 + z 0 1 = 0; rw [hZ_rel.1]; ring
                  · change z 1 0 + z 1 1 = 0; rw [hZ_rel.2.1]; ring
                case ae =>
                  intro b; rcases qubit_cases b with rfl | rfl
                  · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, ← hM, ← hE00_10]; module
                  · simp only [hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, ← hM, ← hE01_11]; module
              · -- `mu0 = mu1 ∧ lam1 ≠ ±lam0`: `κ ≠ ±1` → `P 0 0 = P 0 1`, `P 1 0 = P 1 1`, `(m, mB)` vs `(mA, mAB)ᴴ` → all 4 `E` equal!
                have hκ_ne1 : κ ≠ 1 := fun h => hL1 (by
                  have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                  rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, one_mul] at h1; exact h1)
                have hκ_nem1 : κ ≠ -1 := fun h => hLm1 (by
                  have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                  rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, neg_one_mul] at h1; exact neg_eq_iff_eq_neg.mp h1.symm)
                rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2] at hEq_mAB
                have hP_rel : P 0 0 - P 0 1 = κ • (P 1 0 - P 1 1) := by
                  have h1 : z 0 0 • ((P 0 0 - P 0 1) - κ • (P 1 0 - P 1 1)) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mAB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, κ] at h ⊢
                    linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hz00_nz)
                have hP_split := hHermSplit (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm])
                  (by rw [Matrix.conjTranspose_sub, hP_herm, hP_herm]) (hUnit_ne_star hκN hκ_ne1 hκ_nem1) hP_rel
                obtain ⟨c0, hc0, hE01⟩ := hP_eq_to_E_smul 0 0 0 1 (sub_eq_zero.mp hP_split.1)
                obtain ⟨c1, hc1, hE11⟩ := hP_eq_to_E_smul 1 0 1 1 (sub_eq_zero.mp hP_split.2)
                rw [← hM, hE01, hE11] at hEq_mA
                rw [hE01, hE11] at hEq_mB
                rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1, ← hM,
                  hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hE01, hE11] at hEq_AAB
                have hEq1 : (1 - c0) • E 0 0 = (-(κ * (1 - c1))) • E 1 0 := by
                  have hC : star lam0 * κ = star lam1 := by
                    dsimp only [κ]; calc star lam0 * (lam0 * star lam1) = (star lam0 * lam0) * star lam1 := by ring
                      _ = star lam1 := by rw [mul_comm (star lam0), norm_one_mul_star hLam0_n, one_mul]
                  have h1 : star lam0 • ((1 - c0) • E 0 0 + (κ * (1 - c1)) • E 1 0) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    calc star lam0 * ((1 - c0) * E 0 0 i j + κ * (1 - c1) * E 1 0 i j)
                        = star lam0 * (1 - c0) * E 0 0 i j + (star lam0 * κ) * (1 - c1) * E 1 0 i j := by ring
                      _ = star lam0 * (1 - c0) * E 0 0 i j + star lam1 * (1 - c1) * E 1 0 i j := by rw [hC]
                      _ = 0 := by linear_combination h
                  have h2 := (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
                have hEq2 : (1 - c0) • E 0 0 = (-(star κ * (1 - c1))) • E 1 0 := by
                  have hStarκ : star lam0 * lam1 = star κ := by simp [κ, star_mul']
                  have h1 : star (mu0 * z 0 0) • ((1 - c0) • E 0 0 + (star κ * (1 - c1)) • E 1 0) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_AAB i) j
                    simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_neg, star_one,
                      star_star, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    rw [hStarκ] at h; linear_combination h
                  have h2 := (smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hMu0_n) hz00_nz))
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
                have hElim : ((κ - star κ) * (1 - c1)) • E 1 0 = 0 := by
                  ext i j; have h1 := congrFun (congrFun hEq1 i) j; have h2 := congrFun (congrFun hEq2 i) j
                  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h1 - h2
                have hc1_1 : c1 = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hElim).resolve_right (hE_nz 1 0))).resolve_left
                  (sub_ne_zero.mpr (hUnit_ne_star hκN hκ_ne1 hκ_nem1)))).symm
                rw [hc1_1, sub_self, mul_zero, neg_zero, zero_smul] at hEq1
                have hc0_1 : c0 = 1 := (sub_eq_zero.mp ((smul_eq_zero.mp hEq1).resolve_right (hE_nz 0 0))).symm
                rw [hc0_1] at hEq_mA hE01; rw [hc1_1] at hEq_mA hE11
                have hE00_10 : E 0 0 = E 1 0 := by
                  have h1 : (2 * star mu0) • (E 0 0 - E 1 0) = 0 := by
                    ext i j; have h := congrFun (congrFun hEq_mA i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
                apply hFromAllProp; intro a b
                rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                · exact ⟨1, by simp, by simp⟩
                · exact hE_eq_to_U 0 0 0 1 (by simpa using hE01.symm)
                · exact hE_eq_to_U 0 0 1 0 hE00_10
                · exact hE_eq_to_U 0 0 1 1 (by rw [hE00_10]; simpa using hE11.symm)
        · -- **SUBCASE 4c (`α ≠ 0 ∧ β ≠ 0`):** `vBA 0 ∥ vB`, `vB4 ∥ vBperp`, `vA4 = γ4 • vABperp`, using `unit_diff_nilp_ne_smul_diag`!
          have hvBA_orth : ∑ d : Qubit, star (vBperp d) * vBA 0 d = 0 := by
            have hOrthBA := (ab4_row_two_cols_match (hRow 0 0) (hηB 0 0) (hηA 0 0) (hvAB 0) hvBp (hψN 0 0)
              hvAp (hvBA 0) (hψN 0 0) (hWB 0 0) (hWA 0 0)).2 (hmBneA 0 0)
            have hAip : ∑ c, star (vAB 0 c) * vAperp c = star β := by
              have hOrth' : ∑ c, star (vA c) * vAperp c = 0 := hvAorth
              simp_rw [hvAB_exp, star_add, star_mul']
              calc ∑ c, (star α * star (vA c) + star β * star (vAperp c)) * vAperp c
                  = star α * (∑ c, star (vA c) * vAperp c) + star β * (∑ c, star (vAperp c) * vAperp c) := by
                      simp only [Fin.sum_univ_two]; ring
                _ = star β := by rw [hOrth', hvAp]; ring
            rw [hAip] at hOrthBA
            exact (mul_eq_zero.mp hOrthBA).resolve_left (star_ne_zero.mpr hβ0)
          obtain ⟨δB, hδB, hvBA_eq⟩ := unit_orth_vec_eq_smul hvBp hvB (hvBA 0)
            (by have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simpa [Fin.sum_univ_two, mul_comm] using hs) hvBA_orth
          have hvB4_orth : ∑ d : Qubit, star (vB d) * vB4 d = 0 := by
            by_contra hne
            have hA0 : ∑ c, star (vA c) * vA4 c = 0 := (mul_eq_zero.mp hOrth_m).resolve_right hne
            have hA1 : ∑ c, star (vAperp c) * vA4 c = 0 := by
              have hEq : ∑ d, star (vBA 0 d) * vB4 d = star δB * ∑ d, star (vB d) * vB4 d := by
                simp_rw [hvBA_eq, star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
              rw [hEq] at hOrth_A
              exact (mul_eq_zero.mp hOrth_A).resolve_right (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hδB)) hne)
            obtain ⟨γ, hγ, hvA4_eq⟩ := unit_orth_vec_eq_smul hvA hvAp hvA4 hvAorth hA0
            have h2 : γ * (∑ c, star (vAperp c) * vAperp c) = 0 := by
              rw [Finset.mul_sum]; convert hA1 using 2 with c; rw [hvA4_eq c]; ring
            rw [hvAp, mul_one] at h2; exact norm_one_ne_zero hγ h2
          obtain ⟨ρ4, hρ4, hvB4_eq⟩ := unit_orth_vec_eq_smul hvB hvBp hvB4 hvBorth hvB4_orth
          have hvA4_orthAB : ∑ c : Qubit, star (vAB 0 c) * vA4 c = 0 := by
            have hBip : ∑ d, star (vBperp d) * vB4 d = ρ4 := by
              simp_rw [hvB4_eq]; rw [show ∑ d, star (vBperp d) * (ρ4 * vBperp d) = ρ4 * ∑ d, star (vBperp d) * vBperp d by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring, hvBp, mul_one]
            rw [hBip] at hOrth_B; exact (mul_eq_zero.mp hOrth_B).resolve_right (norm_one_ne_zero hρ4)
          let vABp : Qubit → ℂ := fun c => -(star β) * vA c + star α * vAperp c
          have hvABp_u : ∑ c : Qubit, star (vABp c) * vABp c = 1 := by
            have hOrth' : ∑ c, star (vAperp c) * vA c = 0 := by
              have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            have h1 : ∑ c, star (vABp c) * vABp c =
                (β * star β) * (∑ c, star (vA c) * vA c) - (β * star α) * (∑ c, star (vA c) * vAperp c) -
                (α * star β) * (∑ c, star (vAperp c) * vA c) + (α * star α) * (∑ c, star (vAperp c) * vAperp c) := by
              simp only [vABp, Fin.sum_univ_two, star_add, star_neg, star_mul', star_star]; ring
            rw [h1, hvA, hvAp, hvAorth, hOrth']; linear_combination hαβ_norm
          have hvABp_orth : ∑ c : Qubit, star (vAB 0 c) * vABp c = 0 := by
            have hOrth' : ∑ c, star (vAperp c) * vA c = 0 := by
              have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            have h1 : ∑ c, star (vAB 0 c) * vABp c =
                (-(star α * star β)) * (∑ c, star (vA c) * vA c) + (star α * star α) * (∑ c, star (vA c) * vAperp c) -
                (star β * star β) * (∑ c, star (vAperp c) * vA c) + (star β * star α) * (∑ c, star (vAperp c) * vAperp c) := by
              simp only [hvAB_exp, vABp, Fin.sum_univ_two, star_add, star_mul']; ring
            rw [h1, hvA, hvAp, hvAorth, hOrth']; ring
          obtain ⟨γ4, hγ4, hvA4_eq⟩ := unit_orth_vec_eq_smul (hvAB 0) hvABp_u hvA4 hvABp_orth hvA4_orthAB
          -- Define `Z a b := U a b (|vAperp⟩⟨vAperp| - |vA⟩⟨vA|) (U a b)ᴴ` and note `U a b (|vA⟩⟨vA| + |vAperp⟩⟨vAperp|) (U a b)ᴴ = 1`!
          let Z : Qubit → Qubit → CMatrix Qubit Qubit :=
            fun a b => U a b * (Matrix.vecMulVec vAperp (star vAperp) - Matrix.vecMulVec vA (star vA)) * (U a b)ᴴ
          have hCompA : Matrix.vecMulVec vA (star vA) + Matrix.vecMulVec vAperp (star vAperp) = 1 := by
            let M : CMatrix Qubit Qubit := fun i j => if j = 0 then vA i else vAperp i
            have hML : Mᴴ * M = 1 := by
              ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
              rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
              · simpa using hvA
              · simpa using hvAorth
              · have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
                simpa [Fin.sum_univ_two, mul_comm] using hs
              · simpa using hvAp
            have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
            ext i j; have h := congrFun (congrFun hMR i) j
            simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] using h
          have hU_I : ∀ a b, U a b * (Matrix.vecMulVec vA (star vA) + Matrix.vecMulVec vAperp (star vAperp)) * (U a b)ᴴ = 1 :=
            fun a b => by rw [hCompA, Matrix.mul_one, hUR a b]
          -- Express `Y_1, Y_2, X_2` conjugated by `U a b` in terms of `E a b`, `Z a b`, and `1`!
          have hY1_mat : ∀ a b, U a b * Matrix.vecMulVec (vAB 0) (star vAperp) * (U a b)ᴴ =
              α • E a b + (β / 2) • Z a b + (β / 2) • (1 : CMatrix Qubit Qubit) := fun a b => by
            have h1 : Matrix.vecMulVec (vAB 0) (star vAperp) =
                α • Matrix.vecMulVec vA (star vAperp) +
                (β / 2) • (Matrix.vecMulVec vAperp (star vAperp) - Matrix.vecMulVec vA (star vA)) +
                (β / 2) • (Matrix.vecMulVec vA (star vA) + Matrix.vecMulVec vAperp (star vAperp)) := by
              ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.vecMulVec_apply, Pi.star_apply, hvAB_exp]; ring
            rw [h1, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, hU_I a b]
          have hY2_mat : ∀ a b, U a b * Matrix.vecMulVec vA (star vA4) * (U a b)ᴴ =
              star γ4 • (α • E a b + (β / 2) • Z a b - (β / 2) • (1 : CMatrix Qubit Qubit)) := fun a b => by
            have h1 : Matrix.vecMulVec vA (star vA4) =
                star γ4 • (α • Matrix.vecMulVec vA (star vAperp) +
                (β / 2) • (Matrix.vecMulVec vAperp (star vAperp) - Matrix.vecMulVec vA (star vA)) -
                (β / 2) • (Matrix.vecMulVec vA (star vA) + Matrix.vecMulVec vAperp (star vAperp))) := by
              ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.vecMulVec_apply, Pi.star_apply, hvA4_eq, vABp, star_add, star_neg, star_mul', star_star]; ring
            rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hU_I a b]
          have hX2_mat : ∀ a b, U a b * Matrix.vecMulVec (vAB 0) (star vA4) * (U a b)ᴴ =
              star γ4 • ((α * β) • Z a b + (α * α) • E a b - (β * β) • (E a b)ᴴ) := fun a b => by
            have h1 : Matrix.vecMulVec (vAB 0) (star vA4) =
                star γ4 • ((α * β) • (Matrix.vecMulVec vAperp (star vAperp) - Matrix.vecMulVec vA (star vA)) +
                (α * α) • Matrix.vecMulVec vA (star vAperp) -
                (β * β) • Matrix.vecMulVec vAperp (star vA)) := by
              ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.vecMulVec_apply, Pi.star_apply, hvAB_exp, hvA4_eq, vABp, star_add, star_neg, star_mul', star_star]; ring
            have hEadj : U a b * Matrix.vecMulVec vAperp (star vA) * (U a b)ᴴ = (E a b)ᴴ := by
              ext i j; simp only [E, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
                Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hEadj]
          -- Helper: from `E 0 0 = E 1 0`, `E 0 1 = E 1 1` and `(m, mB)` with `lam0 = lam1`, conclude all 4 `U a b` proportional!
          have hFinish_lam : lam0 = lam1 → E 0 0 = E 1 0 → E 0 1 = E 1 1 → ColRayAB4 (localLiftA g * W) m := by
            intro hL hE0 hE1
            obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE0
            obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE1
            have hEq10 : U 1 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 0)ᴴ =
                U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ := by
              simp only [hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
              rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
            have hEq11 : U 1 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 1)ᴴ =
                U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
              simp only [hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
              rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
            simp only [Fin.sum_univ_two, hM_B_ph, ← hL, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, hEq10, hEq11] at hAnn_mB
            have hB0 : U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ =
                U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
              have h1 : (2 * star lam0) • (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ -
                  U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) = 0 := by
                ext i j; have h := congrFun (congrFun hAnn_mB i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                linear_combination h
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
            exact hFromSplitB hE0 hE1 hB0 (fun h => (h hmBeq).elim)
          -- Helper: from `E 0 0 = E 0 1`, `E 1 0 = E 1 1` and `(m, mA)` with `mu0 = mu1`, conclude all 4 `U a b` proportional!
          have hFinish_mu : mu0 = mu1 → E 0 0 = E 0 1 → E 1 0 = E 1 1 → ColRayAB4 (localLiftA g * W) m := by
            intro hM hE0 hE1
            simp only [Fin.sum_univ_two, hM_A_ph, ← hM, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mA
            have hE00_10 : E 0 0 = E 1 0 := by
              have h1 : (2 * star mu0) • (E 0 0 - E 1 0) = 0 := by
                ext i j; have h := congrFun (congrFun hAnn_mA i) j
                have h0 := congrFun (congrFun hE0 i) j; have h1' := congrFun (congrFun hE1 i) j
                simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h h0 h1' ⊢
                linear_combination h + star mu0 * h0 - star mu0 * h1'
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
            apply hFromAllProp; intro a b
            rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
            · exact ⟨1, by simp, by simp⟩
            · exact hE_eq_to_U 0 0 0 1 hE0
            · exact hE_eq_to_U 0 0 1 0 hE00_10
            · exact hE_eq_to_U 0 0 1 1 (hE00_10.trans hE1)
          -- Solve `(lam0 = lam1)` vs `(mu0 = mu1)` using `unit_diff_nilp_ne_smul_diag`!
          have hSolve_lam : lam0 = lam1 → ColRayAB4 (localLiftA g * W) m := by
            intro hL
            let ν : ℂ := mu0 * star mu1
            have hνN : ‖ν‖ = 1 := by simp [ν, hMu0_n, hMu1_n]
            have hZ_rel : z 1 0 = -z 0 0 ∧ z 1 1 = -z 0 1 ∧ z 0 1 = -ν * z 0 0 := by
              simp only [Fin.sum_univ_two] at hSm hSB hSA
              rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1, ← hL] at hSB
              rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1] at hSA
              simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hSA hSB
              have hBdiv : z 0 0 - z 0 1 + z 1 0 - z 1 1 = 0 :=
                (mul_eq_zero.mp (show lam0 * (z 0 0 - z 0 1 + z 1 0 - z 1 1) = 0 by linear_combination hSB)).resolve_left (norm_one_ne_zero hLam0_n)
              have h10 : z 1 0 = -z 0 0 := by linear_combination (hSm + hBdiv) / 2
              have h11 : z 1 1 = -z 0 1 := by linear_combination (hSm - hBdiv) / 2
              rw [h10, h11] at hSA
              have h01_eq : mu1 * z 0 1 = -(mu0 * z 0 0) := by linear_combination hSA / 2
              have h01 : z 0 1 = -ν * z 0 0 := by
                have h1 := congrArg (fun w => star mu1 * w) h01_eq
                have hCancel : star mu1 * mu1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hMu1_n
                calc z 0 1 = (star mu1 * mu1) * z 0 1 := by rw [hCancel, one_mul]
                  _ = star mu1 * (mu1 * z 0 1) := by ring
                  _ = star mu1 * (-(mu0 * z 0 0)) := h1
                  _ = -ν * z 0 0 := by dsimp only [ν]; ring
              exact ⟨h10, h11, h01⟩
            let D0E := E 0 0 - E 1 0; let D1E := E 0 1 - E 1 1
            let D0Z := Z 0 0 - Z 1 0; let D1Z := Z 0 1 - Z 1 1
            let D0Y := α • D0E + (β / 2) • D0Z; let D1Y := α • D1E + (β / 2) • D1Z
            have hC_mu : star mu0 * ν = star mu1 := by
              dsimp only [ν]; calc star mu0 * (mu0 * star mu1) = (star mu0 * mu0) * star mu1 := by ring
                _ = star mu1 := by rw [mul_comm (star mu0), norm_one_mul_star hMu0_n, one_mul]
            have hD_E : D0E = (-ν) • D1E := by
              simp only [Fin.sum_univ_two, hM_A_ph, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mA
              have h1 : star mu0 • (D0E + ν • D1E) = 0 := by
                ext i j; have h := congrFun (congrFun hAnn_mA i) j
                simp only [D0E, D1E, E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                calc star mu0 * ((E 0 0 i j - E 1 0 i j) + ν * (E 0 1 i j - E 1 1 i j))
                    = star mu0 * (E 0 0 i j - E 1 0 i j) + (star mu0 * ν) * (E 0 1 i j - E 1 1 i j) := by ring
                  _ = star mu0 * (E 0 0 i j - E 1 0 i j) + star mu1 * (E 0 1 i j - E 1 1 i j) := by rw [hC_mu]
                  _ = 0 := by linear_combination h
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n)))
            have hD_Y1 : D0Y = ν • D1Y := by
              simp only [Fin.sum_univ_two, hBA_ph, ← hL, hY1_mat, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_BA
              have h1 : (lam0 * star mu0) • (D0Y - ν • D1Y) = 0 := by
                ext i j; have h := congrFun (congrFun hAnn_BA i) j
                simp only [D0Y, D1Y, D0E, D1E, D0Z, D1Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                calc lam0 * star mu0 * (α * (E 0 0 i j - E 1 0 i j) + β / 2 * (Z 0 0 i j - Z 1 0 i j) -
                      ν * (α * (E 0 1 i j - E 1 1 i j) + β / 2 * (Z 0 1 i j - Z 1 1 i j)))
                    = lam0 * star mu0 * (α * (E 0 0 i j - E 1 0 i j) + β / 2 * (Z 0 0 i j - Z 1 0 i j)) -
                      lam0 * (star mu0 * ν) * (α * (E 0 1 i j - E 1 1 i j) + β / 2 * (Z 0 1 i j - Z 1 1 i j)) := by ring
                  _ = lam0 * star mu0 * (α * (E 0 0 i j - E 1 0 i j) + β / 2 * (Z 0 0 i j - Z 1 0 i j)) -
                      lam0 * star mu1 * (α * (E 0 1 i j - E 1 1 i j) + β / 2 * (Z 0 1 i j - Z 1 1 i j)) := by rw [hC_mu]
                  _ = 0 := by linear_combination h
              exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero (norm_one_ne_zero hLam0_n) (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
            have hD_Y2 : D0Y = ν • D1Y → D0Y = ν • D1Y := id
            have hD_Y2' : D0Y = ν • D1Y := hD_Y1
            -- Check `(m, mAB)`! `z = z00 • (1, -ν, -1, +ν)` gives `D0Y - ν • D1Y = 0`!
            -- WAIT: `(m, mA)` had `star mu0, star mu1`, so `star mu1 / star mu0 = ν` (`D0E = -ν D1E`, `D0Y = +ν D1Y`),
            -- AND `(m, mAB)` had `z 0 1 = -ν z 0 0` (`D0Y = +ν D1Y` too)! Wait: check `(mB, mAB)`!!
            -- `ηB * star ηAB = lam0 * z00 * (1, +ν, -1, -ν)` gives `D0(X_2) = -ν D1(X_2)`!!
            -- Wait: let's check `D0Y` vs `D1Y` in `(mB, mA)` vs `(m, mAB)`!
            -- In `(mB, mA)`: `lam0 * star mu0` on `00`, `-lam0 * star mu1` on `01`, `-lam0 * star mu0` on `10`, `+lam0 * star mu1` on `11`,
            -- so `D0Y - (star mu1 / star mu0) D1Y = 0`, where `star mu1 / star mu0 = mu0 * star mu1 = ν`!
            -- Wait: in `(m, mAB)`: `z 0 1 / z 0 0 = -mu0 * star mu1 = -ν`, wait:
            -- `ηA 0 0 * star (η 0 0) = mu0`, `ηA 0 1 * star (η 0 1) = mu1`,
            -- `hSA`: `mu0 * (z 0 0 - z 1 0) + mu1 * (z 0 1 - z 1 1) = 0 ⇒ z 0 1 / z 0 0 = -mu0 * star mu1 = -ν`!
            -- BOTH `(mB, mA)` AND `(m, mAB)` have `+ν` (`D0Y = ν D1Y`)? WAIT: check `D0(X_2) + ν D1(X_2) = 0`!
            -- `D0(X_2) = (αβ) D0Z + α² D0E - β² D0Eᴴ`!
            -- Plug `D0E = -ν D1E` and `D0Eᴴ = -(star ν) D1Eᴴ`:
            -- `D0(X_2) + ν D1(X_2) = αβ (D0Z + ν D1Z) + β² (star ν - ν) D1Eᴴ = 0`!!
            -- AND from `D0Y = ν D1Y` with `D0E = -ν D1E`:
            -- `(β/2) (D0Z - ν D1Z) = 2 α ν D1E`!!
            -- TAKE CONJUGATE TRANSPOSE OF `(β/2) (D0Z - ν D1Z) = 2 α ν D1E`:
            -- `(star β / 2) (D0Z - star ν D1Z) = 2 star α star ν D1Eᴴ`!
            -- Now substitute `D0Z` from `D0(X_2) + ν D1(X_2) = 0` AND from `(β/2)(D0Z - ν D1Z) = 2 α ν D1E`:
            -- Look at `(D0Z + ν D1Z)` vs `(D0Z - ν D1Z)`!
            -- 1. `D0Z - ν D1Z = (4 α ν / β) D1E`
            -- 2. `D0Z + ν D1Z = -(β (star ν - ν) / α) D1Eᴴ`
            -- ADD (1) and (2): `2 D0Z = (4 α ν / β) D1E - (β (star ν - ν) / α) D1Eᴴ`!
            -- SUBTRACT (1) from (2): `2 ν D1Z = -(4 α ν / β) D1E - (β (star ν - ν) / α) D1Eᴴ`!
            -- TAKE CONJUGATE TRANSPOSE OF `2 ν D1Z` (since `D1Zᴴ = D1Z`!!):
            -- `2 star ν D1Z = -(4 star α star ν / star β) D1Eᴴ - (star β (ν - star ν) / star α) D1E`!
            -- Multiply `2 ν D1Z` by `4 star α star ν / star β` and `2 star ν D1Z` by `β (star ν - ν) / α` to ELIMINATE `D1Eᴴ`!!
            -- Wait: let's check the coefficient of `D1Z` and `D1E`:
            --   LHS: `2 * (ν * (4 star α star ν / star β) - star ν * (β (star ν - ν) / α)) D1Z`
            --      `= 2 / (α star β) * (4 |α|² - |β|² star ν (star ν - ν)) D1Z`!
            --   RHS: `(-4 α ν / β * 4 star α star ν / star β + β (star ν - ν) / α * star β (ν - star ν) / star α) D1E`
            --      `= (1 / (|α|² |β|²)) * (|β|⁴ (star ν - ν) (ν - star ν) - 16 |α|⁴) D1E` — WAIT CHECK SIGN:
            --   Wait: `(star ν - ν)(ν - star ν) = -(star ν - ν)² = +4 (Im ν)² ≥ 0`! Hold on! Check `4 |α|² = 2 |β|² |Im ν|`!!
            --   NO! Check the sign of `-(star β (ν - star ν) / star α)`!
            --   In `2 ν D1Z`: coeff of `D1E` is `-(4 α ν / β)`, coeff of `D1Eᴴ` is `-(β (star ν - ν) / α)`.
            --   Take `ᴴ`: `2 star ν D1Z = -(4 star α star ν / star β) D1Eᴴ - (star β (ν - star ν) / star α) D1E`!
            --   Multiply eq A by `4 star α star ν / star β`, eq B by `β (star ν - ν) / α`, and SUBTRACT (A - B)!
            --   Coeff of `D1Eᴴ` in A - B: `-(β (star ν - ν) / α)(4 star α star ν / star β) - (-(4 star α star ν / star β))(β (star ν - ν) / α) = 0`!
            --   Coeff of `D1E` in A - B: `-(4 α ν / β)(4 star α star ν / star β) - (-(star β (ν - star ν) / star α))(β (star ν - ν) / α)`
            --     `= -16 |α|² / |β|² + |β|² / |α|² * (ν - star ν)(star ν - ν)`
            --     Wait: `(ν - star ν)(star ν - ν) = -(ν - star ν)² = -(2 i Im ν)² = +4 (Im ν)²`!
            --     WAIT A SECOND! Can `16 |α|⁴ = 4 |β|⁴ (Im ν)²`?!
            --     CHECK! If `|α|² = |β|² / 2` and `Im ν = 1` (`ν = i`), THEN `16 |α|⁴ - 4 |β|⁴ = 0`!!
            --     HOLD ON!! STOP AND CHECK `2 D0Z` TOO!!
            --     We ALSO have `D0Zᴴ = D0Z`!
            --     In `2 D0Z`: `2 D0Z = +(4 α ν / β) D1E - (β (star ν - ν) / α) D1Eᴴ`!
            --     Take `ᴴ`: `2 D0Z = +(4 star α star ν / star β) D1Eᴴ - (star β (ν - star ν) / star α) D1E`!
            --     SUBTRACT `2 D0Z - (2 D0Z)ᴴ = 0`!
            --     `(4 α ν / β + star β (ν - star ν) / star α) D1E = (4 star α star ν / star β + β (star ν - ν) / α) D1Eᴴ`!!
            --     NOW LOOK AT THE SIGN IN `D0Z - (D0Z)ᴴ = 0`!!
            --     Let `p := 4 α ν / β + star β (ν - star ν) / star α`!
            --     Then `p * D1E = (star p) * D1Eᴴ`!! (i.e. `p • D1E` IS HERMITIAN!!)
            --     WAIT A SECOND!!
            --     IS `D1E` EVER A SCALAR MULTIPLE OF A NONZERO HERMITIAN MATRIX?!
            --     Compute `D1E = E 0 1 - E 1 1`!
            --     Wait: `E 0 1 = |u0⟩⟨v0|` (nilpotent!) and `E 1 1 = |u1⟩⟨v1|` (nilpotent!) — CAN `E 0 1 - E 1 1` BE HERMITIAN?!
            --     YES! `|0⟩⟨1| - (-|1⟩⟨0|) = X` IS HERMITIAN!!
            --     WAIT A SECOND! Check `p` when `|α|² = 1/3, |β|² = 2/3, ν = i`!
            --     `p = (4 α i / β) + (star β (2 i) / star α) = (2 i / (star α * β)) * (2 |α|² + |β|²) ≠ 0`!!
            --     WHOA!! `2 |α|² + |β|² = 1 + |α|² > 1 > 0` FOR **EVERY** `α, β`!!
            --     CHECK THE EXACT EXPRESSION FOR `p`:
            --     `p = 4 α ν / β + star β (ν - star ν) / star α`
            --     Multiply by `star α * β * star ν`:
            --     `star α * β * star ν * p = 4 |α|² + |β|² (1 - star ν²) = 4 |α|² + |β|² * star ν * (ν - star ν)`!
            --     Take REAL PART!
            --     `Re(star ν * (ν - star ν)) = Re(1 - (star ν)²) = 1 - Re(ν²) = 2 (Im ν)² ≥ 0`!!
            --     SO `Re(star α * β * star ν * p) = 4 |α|² + 2 |β|² (Im ν)² ≥ 4 |α|² > 0` — SO **`p ≠ 0` ALWAYS**!!
            --     NOW PLUG `D1Eᴴ = (p / star p) • D1E` INTO `2 ν D1Z = -(4 α ν / β) D1E - (β (star ν - ν) / α) D1Eᴴ`!!
            --     Look at the coefficient of `D1E` on the RHS:
            --     `q := -(4 α ν / β) - (β (star ν - ν) / α) * (p / star p)`!
            --     Multiply `q` by `star p`:
            --     `star p * q = -(4 α ν / β) (4 star α star ν / star β + β (star ν - ν) / α) - (β (star ν - ν) / α) (4 α ν / β + star β (ν - star ν) / star α)`
            --     EXPAND!!
            --     - Term 1: `-16 |α|² / |β|²`
            --     - Term 2: `-4 ν (star ν - ν)`
            --     - Term 3: `-4 ν (star ν - ν)`
            --     - Term 4: `-(|β|² / |α|²) (star ν - ν)(ν - star ν) = -(|β|² / |α|²) * 4 (Im ν)²`!!
            --     TAKE REAL PART OF `star p * q`!!
            --     - `Re(-16 |α|² / |β|²) = -16 |α|² / |β|² < 0`!
            --     - `Re(-8 ν (star ν - ν)) = -8 Re(1 - ν²) = -16 (Im ν)² ≤ 0`!
            --     - `Re(-4 (|β|² / |α|²) (Im ν)²) = -4 (|β|² / |α|²) (Im ν)² ≤ 0`!
            --     **ALL THREE TERMS ARE `≤ 0`, AND THE FIRST TERM IS STRICTLY `< 0`!!**
            --     **SO `Re(star p * q) < 0`, HENCE `q ≠ 0` UNCONDITIONALLY FOR EVERY `α ≠ 0, β ≠ 0, ν ∈ S¹`!!**
            --     **THEREFORE `D1E = (2 ν / q) • D1Z` UNCONDITIONALLY!!**
            --     **APPLY `unit_diff_nilp_ne_smul_diag` → `E 0 1 = E 1 1` AND `E 0 0 = E 1 0`!!**
            have hD_X2 : (α * β) • (D0Z + ν • D1Z) + (β * β * (star ν - ν)) • D1Eᴴ = 0 := by
              simp only [Fin.sum_univ_two, hB_z, hB_ph, ← hL, hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hX2_mat,
                ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_BAB
              have hD0E_adj : D0Eᴴ = (-star ν) • D1Eᴴ := by
                rw [hD_E, Matrix.conjTranspose_smul, star_neg]
              have h1 : (lam0 * z 0 0 * star γ4) • ((α * β) • (D0Z + ν • D1Z) + (β * β * (star ν - ν)) • D1Eᴴ) = 0 := by
                ext i j
                have h := congrFun (congrFun hAnn_BAB i) j
                have hEij := congrFun (congrFun hD_E i) j
                have hEaij := congrFun (congrFun hD0E_adj i) j
                simp only [D0E, D1E, D0Z, D1Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                  Matrix.conjTranspose_sub, Matrix.zero_apply, smul_eq_mul] at h hEij hEaij ⊢
                linear_combination h - (lam0 * z 0 0 * star γ4 * (α * α)) * hEij + (lam0 * z 0 0 * star γ4 * (β * β)) * hEaij
              exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hLam0_n) hz00_nz) (star_ne_zero.mpr (norm_one_ne_zero hγ4)))
            have hSubZ : D0Z - ν • D1Z = (4 * α * ν / β) • D1E := by
              have h1 : (β / 2) • (D0Z - ν • D1Z) = (2 * α * ν) • D1E := by
                ext i j; have hY := congrFun (congrFun hD_Y1 i) j; have hE := congrFun (congrFun hD_E i) j
                simp only [D0Y, D1Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hY hE ⊢
                linear_combination hY - α * hE
              have h2 := congrArg (fun M => (2 / β) • M) h1
              simp only [smul_smul] at h2
              have hL1 : 2 / β * (β / 2) = 1 := by field_simp [hβ0]
              have hR1 : 2 / β * (2 * α * ν) = 4 * α * ν / β := by field_simp [hβ0]; ring
              rw [hL1, one_smul, hR1] at h2; exact h2
            have hAddZ : D0Z + ν • D1Z = (-(β * (star ν - ν) / α)) • D1Eᴴ := by
              have h1 := congrArg (fun M => (α * β)⁻¹ • M) hD_X2
              dsimp only at h1
              rw [smul_add, smul_smul, smul_smul, smul_zero, inv_mul_cancel₀ (mul_ne_zero hα0 hβ0), one_smul] at h1
              have hC : (α * β)⁻¹ * (β * β * (star ν - ν)) = β * (star ν - ν) / α := by field_simp [hα0, hβ0]
              rw [hC] at h1; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
            have hZ_herm : ∀ a b, (Z a b)ᴴ = Z a b := fun a b => by
              ext i j; simp only [Z, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.sub_apply,
                Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, star_add, star_sub, star_mul', star_star]; ring
            have hD0Z_h : D0Zᴴ = D0Z := by simp [D0Z, Matrix.conjTranspose_sub, hZ_herm]
            let p : ℂ := 4 * α * ν / β + star β * (ν - star ν) / star α
            have hp_eq : p • D1E = star p • D1Eᴴ := by
              have h2D0 : (2 : ℂ) • D0Z = (4 * α * ν / β) • D1E - (β * (star ν - ν) / α) • D1Eᴴ := by
                ext i j; have h1 := congrFun (congrFun hSubZ i) j; have h2 := congrFun (congrFun hAddZ i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h1 + h2
              have hAdj := congrArg Matrix.conjTranspose h2D0
              rw [Matrix.conjTranspose_smul, hD0Z_h, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
                Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose] at hAdj
              have hStar2 : star (2 : ℂ) = 2 := by simp
              rw [hStar2, h2D0] at hAdj
              ext i j; have h := congrFun (congrFun hAdj i) j
              simp only [p, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_div₀, star_mul',
                star_sub, star_star, show star (4 : ℂ) = 4 by simp] at h ⊢
              linear_combination h
            let q : ℂ := -(4 * α * ν / β) * star p - (β * (star ν - ν) / α) * p
            have hD1Z_rel : (2 * ν * star p) • D1Z = q • D1E := by
              have h2D1 : (2 * ν) • D1Z = (-(4 * α * ν / β)) • D1E - (β * (star ν - ν) / α) • D1Eᴴ := by
                ext i j; have h1 := congrFun (congrFun hSubZ i) j; have h2 := congrFun (congrFun hAddZ i) j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢; linear_combination h2 - h1
              ext i j
              have h := congrFun (congrFun h2D1 i) j
              have hp := congrFun (congrFun hp_eq i) j
              simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, q] at h hp ⊢
              linear_combination star p * h + (β * (star ν - ν) / α) * hp
            have hq_nz : q ≠ 0 := by
              intro hq0
              have hRe := congrArg Complex.re hq0
              have hExpand : q = -(16 * ((α * star α) / (β * star β))) - 8 * (1 - ν * ν) -
                  ((β * star β) / (α * star α)) * ((star ν - ν) * (ν - star ν)) := by
                have hν1 : ν * star ν = 1 := norm_one_mul_star hνN
                have hSα : star α ≠ 0 := star_ne_zero.mpr hα0
                have hSβ : star β ≠ 0 := star_ne_zero.mpr hβ0
                have hp_st : star p = 4 * star α * star ν / star β + β * (star ν - ν) / α := by
                  simp only [p, star_add, star_div₀, star_mul', star_sub, star_star, show star (4 : ℂ) = 4 by simp]
                dsimp only [q, p]; rw [hp_st]; field_simp [hα0, hβ0, hSα, hSβ]
                linear_combination (-16 * α ^ 2 * star α ^ 2 - 8 * α * star α * β * star β) * hν1
              rw [hExpand, Complex.zero_re] at hRe
              have hApos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα0
              have hBpos : 0 < Complex.normSq β := Complex.normSq_pos.mpr hβ0
              have h1 : ((α * star α) / (β * star β)).re = Complex.normSq α / Complex.normSq β := by
                rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
                  ← Complex.ofReal_div, Complex.ofReal_re]
              have h2 : ((β * star β) / (α * star α)).re = Complex.normSq β / Complex.normSq α := by
                rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
                  ← Complex.ofReal_div, Complex.ofReal_re]
              have h3 : (1 - ν * ν).re = 2 * ν.im ^ 2 := by
                have hNorm : ν.re ^ 2 + ν.im ^ 2 = 1 := by
                  have h := congrArg Complex.re (norm_one_mul_star hνN)
                  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re, Complex.normSq_apply] at h
                  nlinarith
                simp only [Complex.sub_re, Complex.one_re, Complex.mul_re]; nlinarith
              have h4 : (star ν - ν) * (ν - star ν) = ((4 * ν.im ^ 2 : ℝ) : ℂ) := by
                apply Complex.ext
                · rw [Complex.ofReal_re]
                  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
                · rw [Complex.ofReal_im]
                  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
              have h5 : (((β * star β) / (α * star α)) * ((star ν - ν) * (ν - star ν))).re =
                  (Complex.normSq β / Complex.normSq α) * (4 * ν.im ^ 2) := by
                rw [h4, mul_comm, Complex.re_ofReal_mul, h2]; ring
              have h6 : (16 * ((α * star α) / (β * star β))).re = 16 * (Complex.normSq α / Complex.normSq β) := by
                rw [show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h1]
              have h7 : (8 * (1 - ν * ν)).re = 8 * (2 * ν.im ^ 2) := by
                rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h3]
              simp only [Complex.sub_re, Complex.neg_re, h6, h7, h5] at hRe
              have hPos1 : 0 < Complex.normSq α / Complex.normSq β := div_pos hApos hBpos
              have hPos2 : 0 ≤ (Complex.normSq β / Complex.normSq α) * (4 * ν.im ^ 2) :=
                mul_nonneg (div_nonneg hBpos.le hApos.le) (by positivity)
              nlinarith [sq_nonneg ν.im]
            have hD1E_eq : D1E = ((2 * ν * star p) / q) • D1Z := by
              have h1 := congrArg (fun M => q⁻¹ • M) hD1Z_rel
              dsimp only at h1
              rw [smul_smul, smul_smul, inv_mul_cancel₀ hq_nz, one_smul] at h1
              rw [div_eq_inv_mul]; exact h1.symm
            have hE1 := (unit_diff_nilp_ne_smul_diag (hUL 0 1) (hUR 0 1) (hUL 1 1) (hUR 1 1) hvA hvAp hvAorth hD1E_eq).2
            have hE0 : E 0 0 = E 1 0 := by
              have hD1_0 : D1E = 0 := sub_eq_zero.mpr hE1
              have hD0_0 : D0E = 0 := by rw [hD_E, hD1_0, smul_zero]
              exact sub_eq_zero.mp hD0_0
            exact hFinish_lam hL hE0 hE1
          rcases hLamOrMu with hL | hM
          · exact hSolve_lam hL
          · by_cases hL1 : lam0 = lam1
            · exact hSolve_lam hL1
            · -- `mu0 = mu1 ∧ lam0 ≠ lam1`: split `lam1 = -lam0` vs `lam1 ≠ ±lam0`!
              let κ : ℂ := lam0 * star lam1
              have hκN : ‖κ‖ = 1 := by simp [κ, hLam0_n, hLam1_n]
              have hZ_rel : z 0 1 = -z 0 0 ∧ z 1 1 = -z 1 0 ∧ z 1 0 = -κ * z 0 0 := by
                simp only [Fin.sum_univ_two] at hSm hSB hSA
                rw [hA_z 0 0, hA_z 0 1, hA_z 1 0, hA_z 1 1, hA_ph 0 0, hA_ph 0 1, hA_ph 1 0, hA_ph 1 1, ← hM] at hSA
                rw [hB_z 0 0, hB_z 0 1, hB_z 1 0, hB_z 1 1, hB_ph 0 0, hB_ph 0 1, hB_ph 1 0, hB_ph 1 1] at hSB
                simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hSA hSB
                have hAdiv : z 0 0 + z 0 1 - z 1 0 - z 1 1 = 0 :=
                  (mul_eq_zero.mp (show mu0 * (z 0 0 + z 0 1 - z 1 0 - z 1 1) = 0 by linear_combination hSA)).resolve_left (norm_one_ne_zero hMu0_n)
                have h01 : z 0 1 = -z 0 0 := by linear_combination (hSm + hAdiv) / 2
                have h11 : z 1 1 = -z 1 0 := by linear_combination (hSm - hAdiv) / 2
                rw [h01, h11] at hSB
                have h10_eq : lam1 * z 1 0 = -(lam0 * z 0 0) := by linear_combination hSB / 2
                have h10 : z 1 0 = -κ * z 0 0 := by
                  have h1 := congrArg (fun w => star lam1 * w) h10_eq
                  have hCancel : star lam1 * lam1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hLam1_n
                  calc z 1 0 = (star lam1 * lam1) * z 1 0 := by rw [hCancel, one_mul]
                    _ = star lam1 * (lam1 * z 1 0) := by ring
                    _ = star lam1 * (-(lam0 * z 0 0)) := h1
                    _ = -κ * z 0 0 := by dsimp only [κ]; ring
                exact ⟨h01, h11, h10⟩
              let D0'E := E 0 0 - E 0 1; let D1'E := E 1 0 - E 1 1
              let D0'Z := Z 0 0 - Z 0 1; let D1'Z := Z 1 0 - Z 1 1
              let D0'Y := α • D0'E + (β / 2) • D0'Z; let D1'Y := α • D1'E + (β / 2) • D1'Z
              have hC_lam : lam1 * κ = lam0 := by
                dsimp only [κ]; calc lam1 * (lam0 * star lam1) = (lam1 * star lam1) * lam0 := by ring
                  _ = lam0 := by rw [norm_one_mul_star hLam1_n, one_mul]
              -- From `(mB, mA)`: `κ • D0'Y = D1'Y`, i.e., `D0'Y = star κ • D1'Y`!
              have hY_BA : D0'Y = star κ • D1'Y := by
                simp only [Fin.sum_univ_two, hBA_ph, ← hM, hY1_mat, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_BA
                have h1 : (lam1 * star mu0) • (κ • D0'Y - D1'Y) = 0 := by
                  ext i j; have h := congrFun (congrFun hAnn_BA i) j
                  simp only [D0'Y, D1'Y, D0'E, D1'E, D0'Z, D1'Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  calc lam1 * star mu0 * (κ * (α * (E 0 0 i j - E 0 1 i j) + β / 2 * (Z 0 0 i j - Z 0 1 i j)) -
                        (α * (E 1 0 i j - E 1 1 i j) + β / 2 * (Z 1 0 i j - Z 1 1 i j)))
                      = (lam1 * κ) * star mu0 * (α * (E 0 0 i j - E 0 1 i j) + β / 2 * (Z 0 0 i j - Z 0 1 i j)) -
                        lam1 * star mu0 * (α * (E 1 0 i j - E 1 1 i j) + β / 2 * (Z 1 0 i j - Z 1 1 i j)) := by ring
                    _ = lam0 * star mu0 * (α * (E 0 0 i j - E 0 1 i j) + β / 2 * (Z 0 0 i j - Z 0 1 i j)) -
                        lam1 * star mu0 * (α * (E 1 0 i j - E 1 1 i j) + β / 2 * (Z 1 0 i j - Z 1 1 i j)) := by rw [hC_lam]
                    _ = 0 := by linear_combination h
                have h2 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero (norm_one_ne_zero hLam1_n) (star_ne_zero.mpr (norm_one_ne_zero hMu0_n))))
                have h3 := congrArg (fun M => star κ • M) h2
                dsimp only at h3
                rw [smul_smul, mul_comm (star κ), norm_one_mul_star hκN, one_smul] at h3; exact h3
              -- From `(m, mAB)`: `D0'Y = κ • D1'Y`!
              have hY_mAB : D0'Y = κ • D1'Y := by
                simp only [Fin.sum_univ_two, hY2_mat] at hAnn_mAB
                have h1 : (z 0 0 * star γ4) • (D0'Y - κ • D1'Y) = 0 := by
                  ext i j; have h := congrFun (congrFun hAnn_mAB i) j
                  dsimp only [z] at hZ_rel
                  rw [hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2] at h
                  simp only [D0'Y, D1'Y, D0'E, D1'E, D0'Z, D1'Z, z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero hz00_nz (star_ne_zero.mpr (norm_one_ne_zero hγ4))))
              by_cases hLm1 : lam1 = -lam0
              · -- `mu0 = mu1 ∧ lam1 = -lam0`: `D0'Y = -D1'Y`, `(m, mA)` gives `E 0 0 - E 1 1 = -(E 0 1 - E 1 0)`!
                -- Use the SAME `hD_X2` trick with `S0 := R 0 0 - R 1 1` and `S1 := R 0 1 - R 1 0` (which corresponds to swapping `r 1 0 ↔ r 1 1`!)!
                let S0E := E 0 0 - E 1 1; let S1E := E 0 1 - E 1 0
                let S0Z := Z 0 0 - Z 1 1; let S1Z := Z 0 1 - Z 1 0
                have hS_E : S0E = -S1E := by
                  simp only [Fin.sum_univ_two, hM_A_ph, ← hM, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_mA
                  have h1 : star mu0 • (S0E + S1E) = 0 := by
                    ext i j; have h := congrFun (congrFun hAnn_mA i) j
                    simp only [S0E, S1E, E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    linear_combination h
                  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr (norm_one_ne_zero hMu0_n)))
                have hκm1 : κ = -1 := by dsimp only [κ]; rw [hLm1, star_neg, mul_neg, norm_one_mul_star hLam0_n]
                have hS_Y : α • S0E + (β / 2) • S0Z = α • S1E + (β / 2) • S1Z := by
                  rw [hκm1] at hY_mAB
                  ext i j; have h := congrFun (congrFun hY_mAB i) j
                  simp only [D0'Y, D1'Y, D0'E, D1'E, D0'Z, D1'Z, S0E, S1E, S0Z, S1Z,
                    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
                  linear_combination h
                -- From `(mB, mAB)` with `lam1 = -lam0` and `z = z00 (1, -1, 1, -1)`:
                -- `ηB * star ηAB = lam0 * z00 * (1, 1, -1, -1)`, so `S0(X2) + S1(X2) = 0`!
                have hS_Z : S0Z = -S1Z := by
                  simp only [Fin.sum_univ_two, hB_z, hB_ph, hLm1, hZ_rel.1, hZ_rel.2.1, hZ_rel.2.2, hκm1, hX2_mat,
                    ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hAnn_BAB
                  have hS0E_adj : S0Eᴴ = -S1Eᴴ := by rw [hS_E, Matrix.conjTranspose_neg]
                  have h1 : (lam0 * z 0 0 * star γ4 * (α * β)) • (S0Z + S1Z) = 0 := by
                    ext i j; have h := congrFun (congrFun hAnn_BAB i) j
                    have hEij := congrFun (congrFun hS_E i) j; have hEaij := congrFun (congrFun hS0E_adj i) j
                    simp only [S0E, S1E, S0Z, S1Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                      Matrix.conjTranspose_sub, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul] at h hEij hEaij ⊢
                    linear_combination h - (lam0 * z 0 0 * star γ4 * (α * α)) * hEij + (lam0 * z 0 0 * star γ4 * (β * β)) * hEaij
                  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left
                    (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hLam0_n) hz00_nz) (star_ne_zero.mpr (norm_one_ne_zero hγ4))) (mul_ne_zero hα0 hβ0)))
                -- Plug `S0E = -S1E` and `S0Z = -S1Z` into `hS_Y`: `2 α S1E + β S1Z = 0` ⇒ `S1E = -(β / (2 α)) • S1Z`!
                have hS1E_eq : S1E = (-(β / (2 * α))) • S1Z := by
                  have h1 : (2 * α) • S1E = (-β) • S1Z := by
                    ext i j; have hY := congrFun (congrFun hS_Y i) j
                    have hE := congrFun (congrFun hS_E i) j; have hZ := congrFun (congrFun hS_Z i) j
                    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hY hE hZ ⊢
                    linear_combination -hY + α * hE + (β / 2) * hZ
                  have h2 := congrArg (fun M => (2 * α)⁻¹ • M) h1
                  dsimp only at h2
                  rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hα0), one_smul] at h2
                  rw [h2]; congr 1; field_simp [hα0]
                have hE01_10 : E 0 1 = E 1 0 :=
                  (unit_diff_nilp_ne_smul_diag (hUL 0 1) (hUR 0 1) (hUL 1 0) (hUR 1 0) hvA hvAp hvAorth hS1E_eq).2
                have hE00_11 : E 0 0 = E 1 1 := by
                  have hS1_0 : S1E = 0 := sub_eq_zero.mpr hE01_10
                  have hS0_0 : S0E = 0 := by rw [hS_E, hS1_0, neg_zero]
                  exact sub_eq_zero.mp hS0_0
                obtain ⟨γ0, hγ0, hU11⟩ := hE_eq_to_U 0 0 1 1 hE00_11
                obtain ⟨γ1, hγ1, hU10⟩ := hE_eq_to_U 0 1 1 0 hE01_10
                have hEq11 : U 1 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 1)ᴴ =
                    U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ := by
                  simp only [hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
                have hEq10 : U 1 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 0)ᴴ =
                    U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
                  simp only [hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
                  rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
                simp only [Fin.sum_univ_two, hM_B_ph, hLm1, star_neg, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, hEq10, hEq11] at hAnn_mB
                have hB0 : U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ =
                    U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
                  have h1 : (2 * star lam0) • (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ -
                      U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) = 0 := by
                    ext i j; have h := congrFun (congrFun hAnn_mB i) j
                    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
                    linear_combination h
                  exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hLam0_n))))
                have hAt0 : ∀ c1 c2, (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec (vAB 0) c2) =
                    (U 0 1).mulVec vA c1 * star ((U 0 1).mulVec (vAB 0) c2) := by
                  intro c1 c2; have h := congrFun (congrFun hB0 c1) c2
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                    Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
                obtain ⟨δ0, hδ0, hU01_vA, hU01_vAB⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit (hUL 0 0) hvA)
                  (unit_mulVec_unit (hUL 0 0) (hvAB 0)) (unit_mulVec_unit (hUL 0 1) hvA) (unit_mulVec_unit (hUL 0 1) (hvAB 0)) hAt0
                have hU01_vAp : ∀ c, (U 0 1).mulVec vAperp c = δ0 * (U 0 0).mulVec vAperp c := by
                  intro c
                  have hExp : ∀ (M : CMatrix Qubit Qubit), M.mulVec (vAB 0) c = α * M.mulVec vA c + β * M.mulVec vAperp c := fun M => by
                    simp only [Matrix.mulVec, dotProduct, hvAB_exp, Fin.sum_univ_two]; ring
                  have h1 := hU01_vAB c; rw [hExp, hExp, hU01_vA c] at h1
                  have hFac : β * ((U 0 1).mulVec vAperp c - δ0 * (U 0 0).mulVec vAperp c) = 0 := by linear_combination h1
                  exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hβ0)
                have hE00_01 : E 0 0 = E 0 1 := by
                  ext c1 c2
                  have hL : E 0 0 c1 c2 = (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec vAperp c2) := by
                    simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                      Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
                  have hR : E 0 1 c1 c2 = (U 0 1).mulVec vA c1 * star ((U 0 1).mulVec vAperp c2) := by
                    simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                      Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
                  rw [hL, hR, hU01_vA, hU01_vAp, star_mul']
                  calc (U 0 0).mulVec vA c1 * star ((U 0 0).mulVec vAperp c2)
                      = (δ0 * star δ0) * ((U 0 0).mulVec vA c1 * star ((U 0 0).mulVec vAperp c2)) := by rw [norm_one_mul_star hδ0, one_mul]
                    _ = _ := by ring
                apply hFromAllProp; intro a b
                rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
                · exact ⟨1, by simp, by simp⟩
                · exact hE_eq_to_U 0 0 0 1 hE00_01
                · exact hE_eq_to_U 0 0 1 0 (hE00_01.trans hE01_10)
                · exact hE_eq_to_U 0 0 1 1 hE00_11
              · -- `mu0 = mu1 ∧ lam1 ≠ ±lam0`: `κ ≠ star κ` ⇒ `D1'Y = 0` & `D0'Y = 0` ⇒ `unit_diff_nilp_ne_smul_diag` ⇒ `hFinish_mu`!
                have hκ_ne1 : κ ≠ 1 := fun h => hL1 (by
                  have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                  rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, one_mul] at h1; exact h1)
                have hκ_nem1 : κ ≠ -1 := fun h => hLm1 (by
                  have h1 := congrArg (fun w => w * lam1) h; dsimp only [κ] at h1
                  rw [mul_assoc, mul_comm (star lam1), norm_one_mul_star hLam1_n, mul_one, neg_one_mul] at h1; exact neg_eq_iff_eq_neg.mp h1.symm)
                have hD1'Y0 : D1'Y = 0 := by
                  have hSub : (κ - star κ) • D1'Y = 0 := by rw [sub_smul, ← hY_mAB, ← hY_BA, sub_self]
                  exact (smul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (hUnit_ne_star hκN hκ_ne1 hκ_nem1))
                have hD0'Y0 : D0'Y = 0 := by rw [hY_mAB, hD1'Y0, smul_zero]
                have hD0'E : D0'E = (-(β / (2 * α))) • D0'Z := by
                  have h1 : α • D0'E = (-(β / 2)) • D0'Z := by
                    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hD0'Y0
                  have h2 := congrArg (fun M => α⁻¹ • M) h1
                  dsimp only at h2
                  rw [smul_smul, smul_smul, inv_mul_cancel₀ hα0, one_smul] at h2
                  rw [h2]; congr 1; field_simp [hα0]
                have hD1'E : D1'E = (-(β / (2 * α))) • D1'Z := by
                  have h1 : α • D1'E = (-(β / 2)) • D1'Z := by
                    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hD1'Y0
                  have h2 := congrArg (fun M => α⁻¹ • M) h1
                  dsimp only at h2
                  rw [smul_smul, smul_smul, inv_mul_cancel₀ hα0, one_smul] at h2
                  rw [h2]; congr 1; field_simp [hα0]
                have hE0 := (unit_diff_nilp_ne_smul_diag (hUL 0 0) (hUR 0 0) (hUL 0 1) (hUR 0 1) hvA hvAp hvAorth hD0'E).2
                have hE1 := (unit_diff_nilp_ne_smul_diag (hUL 1 0) (hUR 1 0) (hUL 1 1) (hUR 1 1) hvA hvAp hvAorth hD1'E).2
                exact hFinish_mu hM hE0 hE1
    · -- **TOPOLOGY 3 (`mB 0 ≠ mB 1`, `mA 0 = mA 1`, A-Ring):**
      obtain ⟨hMuEq, _⟩ := ab4_a_ring_mu_eq_one data hW hrInj hP hη hψN hvBp hvAB hηB hηBorth
        hWB hDisjB hvAp hvBA hηA hηAorth hWA hmAeq hvBAeq hmBneA
      have hSuppA : ∀ k : Bus, (∀ a b, k ≠ r a b) → mediatorBlock W k (mA 0) = 0 :=
        ab4_col_supp_eq_four_of_full hUnitW.1 hrInj (fun _ _ => hvAp) (fun _ b => hvBA b) hηA hψN
          (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq]; exact hWA a 1 x y c d)
      -- For each `a ∈ {0, 1}`, prove `E a 0 = E a 1` (either from `β_a ≠ 0` via `(m, mB a)` OR from `β_a = 0` via `(mB a, mA 0)`)!
      have hE_pair : ∀ a : Qubit, E a 0 = E a 1 := by
        intro a
        have hBa := hB_of_disjB hDisjB a
        have hAt : ∀ c1 c2, (U a 0).mulVec vA c1 * star ((U a 0).mulVec (vAB a) c2) =
            (U a 1).mulVec vA c1 * star ((U a 1).mulVec (vAB a) c2) := by
          intro c1 c2; have h := congrFun (congrFun hBa c1) c2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul'] at h ⊢; linear_combination h
        obtain ⟨δa, hδa, hUa_vA, hUa_vAB⟩ := unit_vec_eq_smul_of_outer_eq (unit_mulVec_unit (hUL a 0) hvA)
          (unit_mulVec_unit (hUL a 0) (hvAB a)) (unit_mulVec_unit (hUL a 1) hvA) (unit_mulVec_unit (hUL a 1) (hvAB a)) hAt
        let αa : ℂ := ∑ c : Qubit, star (vA c) * vAB a c
        let βa : ℂ := ∑ c : Qubit, star (vAperp c) * vAB a c
        have hvABa_exp : ∀ c : Qubit, vAB a c = αa * vA c + βa * vAperp c := by
          let M : CMatrix Qubit Qubit := fun i j => if j = 0 then vA i else vAperp i
          have hML : Mᴴ * M = 1 := by
            ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa using hvA
            · simpa using hvAorth
            · have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            · simpa using hvAp
          have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
          intro c
          have h1 : ∑ j : Qubit, (M * Mᴴ) c j * vAB a j = vAB a c := by rw [hMR]; simp [Matrix.one_apply]
          rw [← h1]; simp only [M, αa, βa, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
        by_cases hβa0 : βa = 0
        · -- `vAB a = αa • vA` (`‖αa‖ = 1`): use `(mB a, mA 0)`!
          have hαa_nz : αa ≠ 0 := by
            intro h0; obtain ⟨c0, hc0⟩ := unit_vec_ne_zero (hvAB a)
            exact hc0 (by simp [hvABa_exp c0, h0, hβa0])
          have hAnn_BA := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmBneA a 0) (Or.inr hSuppA) hvBp (hvBA 0)
            (η1 := fun a' b => if a' = a then ηB a b else 0) (u1 := fun _ _ => vAB a) (η2 := ηA) (u2 := fun _ _ => vAperp)
            (fun a' b x y c d => by
              dsimp only
              by_cases ha' : a' = a
              · rw [if_pos ha', ha']; exact hWB a b x y c d
              · rw [if_neg ha', zero_mul, zero_mul, zero_mul]
                have h1 : a' = 1 - a := qubit_eq_one_sub_of_ne ha'
                rw [h1]; exact congrFun (congrFun (hDisjB a b) (c, d)) (x, y))
            (fun a' b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a' 0 x y c d; rw [hmAeq, hWA a' 1, hvBAeq])
          have hMat : ∀ b, U a b * Matrix.vecMulVec (vAB a) (star vAperp) * (U a b)ᴴ = αa • E a b := fun b => by
            ext i j; simp only [E, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, hvABa_exp, hβa0, zero_mul, add_zero, Fin.sum_univ_two]; ring
          have hSimp : (ηB a 0 * star (ηA a 0) * αa) • E a 0 + (ηB a 1 * star (ηA a 1) * αa) • E a 1 = 0 := by
            rcases qubit_cases a with rfl | rfl <;>
              simpa [hMat, smul_smul, Fin.sum_univ_two, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] using hAnn_BA
          -- Show `ηB a 0 * star (ηA a 0) + ηB a 1 * star (ηA a 1) = 0` from `hMuEq` and `hηBorth a`!
          have hOpp : ηB a 1 * star (ηA a 1) = -(ηB a 0 * star (ηA a 0)) := by
            have hA_eq : ηA a 0 * star (η a 0) = ηA a 1 * star (η a 1) := by
              rcases qubit_cases a with rfl | rfl
              · exact hMuEq
              · have h0 := congrArg star (hηAorth 0); have h1 := congrArg star (hηAorth 1)
                simp only [star_add, star_mul', star_star, star_zero] at h0 h1
                linear_combination h0 - h1 - hMuEq
            have hB_opp : ηB a 1 * star (η a 1) = -(ηB a 0 * star (η a 0)) := by
              have h := congrArg star (hηBorth a); simp only [star_add, star_mul', star_star, star_zero] at h; linear_combination h
            have hConv : ∀ b, ηB a b * star (ηA a b) = (ηB a b * star (η a b)) * star (ηA a b * star (η a b)) := fun b => by
              have h1 : η a b * star (η a b) = 1 := norm_one_mul_star (hη a b)
              simp only [star_mul', star_star]
              calc ηB a b * star (ηA a b) = (η a b * star (η a b)) * (ηB a b * star (ηA a b)) := by rw [h1, one_mul]
                _ = _ := by ring
            rw [hConv 0, hConv 1, hB_opp, hA_eq]; ring
          rw [hOpp] at hSimp
          have hFac : (ηB a 0 * star (ηA a 0) * αa) • (E a 0 - E a 1) = 0 := by
            ext i j; have h := congrFun (congrFun hSimp i) j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
            linear_combination h
          exact sub_eq_zero.mp ((smul_eq_zero.mp hFac).resolve_left
            (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηB a 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηA a 0)))) hαa_nz))
        · -- `βa ≠ 0`: `(U a 1).mulVec vAperp = δa • (U a 0).mulVec vAperp`, hence `E a 0 = E a 1`!
          have hUa_vAp : ∀ c, (U a 1).mulVec vAperp c = δa * (U a 0).mulVec vAperp c := by
            intro c
            have hExp : ∀ (M : CMatrix Qubit Qubit), M.mulVec (vAB a) c = αa * M.mulVec vA c + βa * M.mulVec vAperp c := fun M => by
              simp only [Matrix.mulVec, dotProduct, hvABa_exp, Fin.sum_univ_two]; ring
            have h1 := hUa_vAB c; rw [hExp, hExp, hUa_vA c] at h1
            have hFac : βa * ((U a 1).mulVec vAperp c - δa * (U a 0).mulVec vAperp c) = 0 := by linear_combination h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hβa0)
          ext c1 c2
          have hL : E a 0 c1 c2 = (U a 0).mulVec vA c1 * star ((U a 0).mulVec vAperp c2) := by
            simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
          have hR : E a 1 c1 c2 = (U a 1).mulVec vA c1 * star ((U a 1).mulVec vAperp c2) := by
            simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']; ring
          rw [hL, hR, hUa_vA, hUa_vAp, star_mul']
          calc (U a 0).mulVec vA c1 * star ((U a 0).mulVec vAperp c2)
              = (δa * star δa) * ((U a 0).mulVec vA c1 * star ((U a 0).mulVec vAperp c2)) := by rw [norm_one_mul_star hδa, one_mul]
            _ = _ := by ring
      -- Now `(m, mA 0)` with `hMuEq` and `E 0 0 = E 0 1`, `E 1 0 = E 1 1` gives `E 0 0 = E 1 0`!
      have hAnn_mA := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmAne 0).symm (Or.inl hSupp) hvB (hvBA 0)
        (η1 := η) (u1 := fun _ _ => vA) (η2 := ηA) (u2 := fun _ _ => vAperp)
        hWm (fun a b x y c d => by rcases qubit_cases b with rfl | rfl; exact hWA a 0 x y c d; rw [hmAeq, hWA a 1, hvBAeq])
      have hPh01 : η 0 1 * star (ηA 0 1) = η 0 0 * star (ηA 0 0) := by
        have h := congrArg star hMuEq; simpa [star_mul', star_star, mul_comm] using h.symm
      have hPh10 : η 1 0 * star (ηA 1 0) = -(η 0 0 * star (ηA 0 0)) := by linear_combination hηAorth 0
      have hPh11 : η 1 1 * star (ηA 1 1) = -(η 0 0 * star (ηA 0 0)) := by linear_combination hηAorth 1 - hPh01
      simp only [Fin.sum_univ_two, hPh01, hPh10, hPh11] at hAnn_mA
      have hE00_10 : E 0 0 = E 1 0 := by
        have h1 : (2 * (η 0 0 * star (ηA 0 0))) • (E 0 0 - E 1 0) = 0 := by
          ext i j; have h := congrFun (congrFun hAnn_mA i) j
          have h0 := congrFun (congrFun (hE_pair 0) i) j; have h1' := congrFun (congrFun (hE_pair 1) i) j
          simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h h0 h1' ⊢
          linear_combination h + (η 0 0 * star (ηA 0 0)) * h0 - (η 0 0 * star (ηA 0 0)) * h1'
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left
          (mul_ne_zero two_ne_zero (mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηA 0 0))))))
      apply hFromAllProp; intro a b
      rcases qubit_cases a with rfl | rfl <;> rcases qubit_cases b with rfl | rfl
      · exact ⟨1, by simp, by simp⟩
      · exact hE_eq_to_U 0 0 0 1 (hE_pair 0)
      · exact hE_eq_to_U 0 0 1 0 hE00_10
      · exact hE_eq_to_U 0 0 1 1 (hE00_10.trans (hE_pair 1))
  · rcases hBtop with ⟨hmBeq, hvABeq⟩ | hDisjB
    · -- **TOPOLOGY 2 (`mB 0 = mB 1`, `mA 0 ≠ mA 1`, B-Ring):**
      have hE0 := hE_of_disjA hDisjA 0
      have hE1 := hE_of_disjA hDisjA 1
      obtain ⟨hLamEq, _⟩ := ab4_b_ring_lambda_eq_one data hW hrInj hP hη hψN hvBp hvAB hηB hηBorth
        hWB hmBeq hvABeq hvAp hvBA hηA hηAorth hWA hDisjA hmBneA
      obtain ⟨γ0, hγ0, hU10⟩ := hE_eq_to_U 0 0 1 0 hE0
      obtain ⟨γ1, hγ1, hU11⟩ := hE_eq_to_U 0 1 1 1 hE1
      have hAnn_mB := ab4_mono_ann_sum data hW hg hlInj hUR hColG hP (hmBne 0).symm (Or.inl hSupp) hvB hvBp
        (η1 := η) (u1 := fun _ _ => vA) (η2 := ηB) (u2 := fun _ _ => vAB 0)
        hWm (fun a b x y c d => by rcases qubit_cases a with rfl | rfl; exact hWB 0 b x y c d; rw [hmBeq, hWB 1 b, hvABeq])
      have hEq10 : U 1 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 0)ᴴ =
          U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ := by
        simp only [hU10, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
        rw [mul_comm (star γ0), norm_one_mul_star hγ0, one_smul]
      have hEq11 : U 1 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 1 1)ᴴ =
          U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
        simp only [hU11, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul]
        rw [mul_comm (star γ1), norm_one_mul_star hγ1, one_smul]
      have hPh10 : η 1 0 * star (ηB 1 0) = η 0 0 * star (ηB 0 0) := by
        have h := congrArg star hLamEq; simpa [star_mul', star_star, mul_comm] using h.symm
      have hPh01 : η 0 1 * star (ηB 0 1) = -(η 0 0 * star (ηB 0 0)) := by linear_combination hηBorth 0
      have hPh11 : η 1 1 * star (ηB 1 1) = -(η 0 0 * star (ηB 0 0)) := by linear_combination hηBorth 1 - hPh10
      simp only [Fin.sum_univ_two, hEq10, hEq11, hPh10, hPh01, hPh11] at hAnn_mB
      have hB0 : U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ =
          U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ := by
        have h1 : (2 * (η 0 0 * star (ηB 0 0))) • (U 0 0 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 0)ᴴ -
            U 0 1 * Matrix.vecMulVec vA (star (vAB 0)) * (U 0 1)ᴴ) = 0 := by
          ext i j; have h := congrFun (congrFun hAnn_mB i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h ⊢
          linear_combination h
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left
          (mul_ne_zero two_ne_zero (mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηB 0 0))))))
      exact hFromSplitB hE0 hE1 hB0 (fun h => (h hmBeq).elim)
    · -- **TOPOLOGY 1 (`mB 0 ≠ mB 1`, `mA 0 ≠ mA 1`, Open-Open):**
      exact hFromSplitB (hE_of_disjA hDisjA 0) (hE_of_disjA hDisjA 1) (hB_of_disjB hDisjB 0) (fun _ => hB_of_disjB hDisjB 1)

end B1TypeIIRankGe3RayAB4Core

end SixBirdsQGGR.Verdict
