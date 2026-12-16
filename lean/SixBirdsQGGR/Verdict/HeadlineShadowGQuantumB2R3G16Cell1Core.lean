import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base

/-!
# Algebraic Engine for Whole-Cell `G16_C1_TILTED_B_V2` Closure (Section 1 Dev Module)

Self-contained algebraic lemmas for both Branch 1 and Branch 2 of `G16Cell3_TiltedB`:
1. `embedB K R`: Site-A × Site-B block embedding + exact forward/reverse population & matter readouts.
2. `r3_g16_bloch_ker_Adiag`: Universal Bloch-sphere `ker(A_diag)` identity `‖M‖_F² = 2 * ‖M.det‖`
   valid on EVERY connected 4-vertex component `compSet c` (`H_c² = P_c`, both `K_{2,2}` and `K_4`).
3. `r3_g16_rank1_sum_frob_det_gap`: 10-line trig-free proof of `‖N‖_F² > 2 * ‖N.det‖` for
   `N = w₁ |u₁⟩⟨v₁| + w₂ |u₂⟩⟨v₂|` (`w₁ > w₂ > 0`, `u_k ⊥ v_k` unit vectors in `ℂ²`).
4. `r3_g16_rank1_vplus_vminus_bound`: For `u ∈ V_+` unit, `v ∈ V_+`, `w ∈ V_-` on a 4-vertex
   connected component with `u i * star (v i + w i) = 0` for all `i ∈ compSet c`, `‖v‖ ≤ ‖w‖`.
5. `r3_g16_slice_psd_offdiag_bound`: `‖sliceA_r3 ctx.ω.matrix sp.P₁ 1 0‖ ≤ sp.μ₂ / 2`.
6. `r3_g16_matching_lower_weight_a_isolation`: Exact `a`-isolation `aᴴ * Qproj U₁ * a = Qproj E₁`
   (or `Qproj E₂`) for any 2-vertex component `U₁ = {u, v} ⊆ U` with `d_u = (B₀) u u ≠ 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell1Dev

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
open HeadlineShadowGQuantumB2R3G16UncondClose HeadlineShadowGQuantumB2R3G16FinitePartition
open HeadlineShadowGQuantumB2R3G16TiltedStruct HeadlineShadowGQuantumB2R3G16ThreeCellPartition
open HeadlineShadowGQuantumB2R3G16Cell1Close

open private diag_comm_H_const_on_compSet inL_comm_H_eq_linear Hnorm_isHermitian Hnorm_diag_zero
  Hnorm_mul_proj_right proj_mul_Hnorm_left r3_g16_comp_eigenvector_support_ge_three
  r3_g16_tiltedB_slice_decomp r3_g16_matching_P0_P1_scalar_compression
  g16_matching_pullback_B0_eq_B1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base
open private EdgePair Matching g16_image_shape g16_mul_classD from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Stabilizer
open private largeWeight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16MixedEqB
open private exists_two_neighbors_in_large_component compSet_map_edge_permutation from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
open private coordinate_support_injective whole_siteA_transport component_projection_eq from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Master
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private e1Vec e3Vec pauliVec_e3 herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private wproj_eq_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16W3OrbitClose
open private phasePermMat phasePermMat_unitary graphAdj_elim compressedEffect_of_localLiftA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16UncondClose
open private tiltedB_P2_mul_P1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ### Part 1: `embedB` Algebra & Compressed Readout Formulas -/

/-- Embeds a Site-A gate `K : Gate` tensored with a Site-B `2×2` operator `R : QMat` into `WMat`. -/
def embedB (K : Gate) (R : QMat) : WMat :=
  fun ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩ => K (a₁, m₁) (a₂, m₂) * R b₁ b₂

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma embedB_apply (K : Gate) (R : QMat) (a₁ b₁ a₂ b₂ : Qubit) (m₁ m₂ : M) :
    embedB K R ((a₁, b₁), m₁) ((a₂, b₂), m₂) = K (a₁, m₁) (a₂, m₂) * R b₁ b₂ := rfl

omit [DecidableEq B] [Nonempty B] in
lemma embedB_mul (K₁ K₂ : Gate) (R₁ R₂ : QMat) :
    embedB K₁ R₁ * embedB K₂ R₂ = embedB (K₁ * K₂) (R₁ * R₂) := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [embedB]
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  calc
    ∑ a : Qubit, ∑ b : Qubit, ∑ m : M, (K₁ (a₁, m₁) (a, m) * R₁ b₁ b) * (K₂ (a, m) (a₂, m₂) * R₂ b b₂)
        = ∑ a : Qubit, ∑ m : M, ∑ b : Qubit, (K₁ (a₁, m₁) (a, m) * K₂ (a, m) (a₂, m₂)) * (R₁ b₁ b * R₂ b b₂) := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro b _; ring
    _ = (∑ a : Qubit, ∑ m : M, K₁ (a₁, m₁) (a, m) * K₂ (a, m) (a₂, m₂)) * (∑ b : Qubit, R₁ b₁ b * R₂ b b₂) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.mul_sum]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma embedB_conjTranspose (K : Gate) (R : QMat) :
    (embedB K R)ᴴ = embedB Kᴴ Rᴴ := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp [embedB, Matrix.conjTranspose_apply, star_mul']

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma embedB_add_right (K : Gate) (R₁ R₂ : QMat) :
    embedB K (R₁ + R₂) = embedB K R₁ + embedB K R₂ := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp [embedB, mul_add]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma embedB_zero_right (K : Gate) : embedB K 0 = 0 := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp [embedB]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma localLiftA_eq_embedB (a : Gate) : localLiftA a = embedB a 1 := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, embedB, Matrix.one_apply]
  by_cases hb : b₁ = b₂ <;> simp [hb]

omit [Fintype B] [Nonempty B] in
lemma wproj_eq_embedB (S : Finset M) : Wproj S = embedB (Qproj S) 1 := by
  rw [wproj_eq_localLiftA, localLiftA_eq_embedB]

omit [Fintype B] [Nonempty B] in
lemma single_eq_embedB (u : M) :
    ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) = embedB ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) 1 := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [embedB, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

omit [Fintype B] [Nonempty B] in
lemma observable_eq_embedB (O_A O_B : QMat) :
    ((O_A ⊗ₖ O_B) ⊗ₖ (1 : CMatrix M M)) = embedB (O_A ⊗ₖ (1 : CMatrix M M)) O_B := by
  ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
  simp only [embedB, Matrix.kroneckerMap_apply]
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Contracting `embedB X R` against `ω : PMat` yields `∑ a₁ a₂, sliceA_r3 ω R a₁ a₂ * X (a₂, i) (a₁, j)`. -/
lemma contract_embedB (ω : PMat) (X : Gate) (R : QMat) (i j : M) :
    (∑ p : Path, ∑ q : Path, ω p q * embedB X R (q, i) (p, j)) =
      ∑ a₁ : Qubit, ∑ a₂ : Qubit, sliceA_r3 ω R a₁ a₂ * X (a₂, i) (a₁, j) := by
  simp only [Fintype.sum_prod_type, embedB, sliceA_r3]
  calc
    ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit,
        ω (a₁, b₁) (a₂, b₂) * (X (a₂, i) (a₁, j) * R b₂ b₁)
        = ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit,
            (ω (a₁, b₁) (a₂, b₂) * R b₂ b₁) * X (a₂, i) (a₁, j) := by
            apply Finset.sum_congr rfl; intro a₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a₂ _
            apply Finset.sum_congr rfl; intro b₁ _
            apply Finset.sum_congr rfl; intro b₂ _; ring
    _ = ∑ a₁ : Qubit, ∑ a₂ : Qubit,
            (∑ b₁ : Qubit, ∑ b₂ : Qubit, ω (a₁, b₁) (a₂, b₂) * R b₂ b₁) * X (a₂, i) (a₁, j) := by
            apply Finset.sum_congr rfl; intro a₁ _
            apply Finset.sum_congr rfl; intro a₂ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b₁ _
            rw [Finset.sum_mul]

/-! ### Part 2: Trig-Free Rank-1-Sum Frobenius-Determinant Gap (`‖N‖_F² > 2 ‖det N‖`) -/

/-- Exact Frobenius norm squared of a `2×2` complex matrix. -/
def frobSq2 (A : QMat) : ℝ :=
  Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
  Complex.normSq (A 1 0) + Complex.normSq (A 1 1)

/-- Rank-1 outer product `|u⟩⟨v|` on `Qubit = Fin 2`. -/
def outer2 (u v : Qubit → ℂ) : QMat :=
  fun i j => u i * star (v j)

lemma frobSq2_unitary_conj (U : QMat) (hUL : Uᴴ * U = 1) (A : QMat) :
    frobSq2 (Uᴴ * A * U) = frobSq2 A := by
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hTr (X : QMat) : ((frobSq2 X : ℝ) : ℂ) = (Xᴴ * X).trace := by
    simp only [frobSq2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.ofReal_add]
    have hc (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp only [hc]; ring
  have hEq : ((frobSq2 (Uᴴ * A * U) : ℝ) : ℂ) = ((frobSq2 A : ℝ) : ℂ) := by
    rw [hTr, hTr]
    calc ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace
        = (Uᴴ * Aᴴ * (U * Uᴴ) * A * U).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Uᴴ * (Aᴴ * A) * U).trace := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ * (Aᴴ * A)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hUR, Matrix.one_mul]
  exact_mod_cast hEq

lemma det_unitary_conj (U : QMat) (hUL : Uᴴ * U = 1) (A : QMat) :
    (Uᴴ * A * U).det = A.det := by
  have hDet1 : Uᴴ.det * U.det = 1 := by
    rw [← Matrix.det_mul, hUL, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  calc Uᴴ.det * A.det * U.det = (Uᴴ.det * U.det) * A.det := by ring
    _ = A.det := by rw [hDet1, one_mul]

/-- **10-Line Trig-Free Rank-1-Sum Gap Lemma (`Theorem A` quantitative engine):**
For `w₁ > w₂ > 0` and unit orthogonal pairs `u₁ ⊥ v₁` and `u₂ ⊥ v₂` in `ℂ²`, the matrix
`N := w₁ • |u₁⟩⟨v₁| + w₂ • |u₂⟩⟨v₂|` satisfies `frobSq2 N ≥ 2 * ‖N.det‖ + (w₁ - w₂)^2 > 2 * ‖N.det‖`. -/
lemma r3_g16_rank1_sum_frob_det_gap
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (hw : w₂ < w₁)
    (u₁ v₁ u₂ v₂ : Qubit → ℂ)
    (hu₁ : Complex.normSq (u₁ 0) + Complex.normSq (u₁ 1) = 1)
    (hv₁ : Complex.normSq (v₁ 0) + Complex.normSq (v₁ 1) = 1)
    (huv₁ : star (u₁ 0) * v₁ 0 + star (u₁ 1) * v₁ 1 = 0)
    (hu₂ : Complex.normSq (u₂ 0) + Complex.normSq (u₂ 1) = 1)
    (hv₂ : Complex.normSq (v₂ 0) + Complex.normSq (v₂ 1) = 1)
    (huv₂ : star (u₂ 0) * v₂ 0 + star (u₂ 1) * v₂ 1 = 0) :
    let N : QMat := (w₁ : ℂ) • outer2 u₁ v₁ + (w₂ : ℂ) • outer2 u₂ v₂
    2 * ‖N.det‖ < frobSq2 N := by
  dsimp only
  set N : QMat := (w₁ : ℂ) • outer2 u₁ v₁ + (w₂ : ℂ) • outer2 u₂ v₂
  -- Change basis to the ONB `(u₁, v₁)` via unitary `U = [u₁ | v₁]`!
  let U : QMat := fun i j => if j = 0 then u₁ i else v₁ i
  have hUL : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two, U]
    have hvu₁ : star (v₁ 0) * u₁ 0 + star (v₁ 1) * u₁ 1 = 0 := by
      have h := congrArg star huv₁
      simp only [star_add, star_mul', star_star, star_zero] at h
      simpa only [mul_comm] using h
    have hc (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simp only [if_true, hc]; exact_mod_cast hu₁
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, if_false]; exact huv₁
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false]; exact hvu₁
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false, hc]; exact_mod_cast hv₁
  -- Express `u₂, v₂` in the `(u₁, v₁)` basis: `a = ⟨u₁, u₂⟩, b = ⟨v₁, u₂⟩, c = ⟨u₁, v₂⟩, d = ⟨v₁, v₂⟩`.
  let a : ℂ := star (u₁ 0) * u₂ 0 + star (u₁ 1) * u₂ 1
  let b : ℂ := star (v₁ 0) * u₂ 0 + star (v₁ 1) * u₂ 1
  let c : ℂ := star (u₁ 0) * v₂ 0 + star (u₁ 1) * v₂ 1
  let d : ℂ := star (v₁ 0) * v₂ 0 + star (v₁ 1) * v₂ 1
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  -- `W := Uᴴ * [u₂ | v₂]` is unitary (`Wᴴ * W = 1`)!
  let V : QMat := fun i j => if j = 0 then u₂ i else v₂ i
  have hVL : Vᴴ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two, V]
    have hvu₂ : star (v₂ 0) * u₂ 0 + star (v₂ 1) * u₂ 1 = 0 := by
      have h := congrArg star huv₂
      simp only [star_add, star_mul', star_star, star_zero] at h
      simpa only [mul_comm] using h
    have hc (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simp only [if_true, hc]; exact_mod_cast hu₂
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, if_false]; exact huv₂
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false]; exact hvu₂
    · simp only [if_true, show (1 : Qubit) ≠ 0 by decide, if_false, hc]; exact_mod_cast hv₂
  let W : QMat := Uᴴ * V
  have hWL : Wᴴ * W = 1 := by
    calc (Uᴴ * V)ᴴ * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hUR, Matrix.mul_one, hVL]
  have hWR : W * Wᴴ = 1 := mul_eq_one_comm.mp hWL
  have hW_entries : W 0 0 = a ∧ W 1 0 = b ∧ W 0 1 = c ∧ W 1 1 = d := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [W, U, V, a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hab : Complex.normSq a + Complex.normSq b = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hWL 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hW_entries,
      Matrix.one_apply_eq, Complex.one_re, Complex.add_re] at h
    have hc (z : ℂ) : (star z * z).re = Complex.normSq z := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simpa [hc] using h
  -- Let `ζ := W.det = a * d - b * c`. Since `Wᴴ * W = 1`, `|ζ| = 1`, `c = -ζ * star b`, `d = ζ * star a`!
  let ζ : ℂ := a * d - b * c
  have hζ_eq : W.det = ζ := by
    simp only [Matrix.det_fin_two, hW_entries.1, hW_entries.2.1, hW_entries.2.2.1, hW_entries.2.2.2, ζ]
    ring
  have hζ_unit : ζ * star ζ = 1 := by
    have h1 : W.det * star W.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hWR, Matrix.det_one]
    rwa [hζ_eq] at h1
  have hζ_normSq : Complex.normSq ζ = 1 := by
    have h := congrArg Complex.re hζ_unit
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h
    exact h
  have hW_orth : star a * c + star b * d = 0 := by
    have h := congrFun (congrFun hWL 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hW_entries] using h
  have hc_eq : c = -(ζ * star b) := by
    have h1 : star a * a + star b * b = 1 := by
      have h := congrFun (congrFun hWL 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hW_entries] using h
    calc c = (star a * a + star b * b) * c := by rw [h1, one_mul]
      _ = a * (star a * c + star b * d) - (a * d - b * c) * star b := by ring
      _ = -(ζ * star b) := by rw [hW_orth, mul_zero, zero_sub]
  have hd_eq : d = ζ * star a := by
    have h1 : star a * a + star b * b = 1 := by
      have h := congrFun (congrFun hWL 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hW_entries] using h
    calc d = (star a * a + star b * b) * d := by rw [h1, one_mul]
      _ = b * (star a * c + star b * d) + (a * d - b * c) * star a := by ring
      _ = ζ * star a := by rw [hW_orth, mul_zero, zero_add]
  -- Compute `N' := Uᴴ * N * U` explicitly!
  set N' : QMat := Uᴴ * N * U
  have hN'_eq :
      N' 0 0 = -((w₂ : ℂ) * star ζ * a * b) ∧
      N' 0 1 = (w₁ : ℂ) + (w₂ : ℂ) * star ζ * a ^ 2 ∧
      N' 1 0 = -((w₂ : ℂ) * star ζ * b ^ 2) ∧
      N' 1 1 = (w₂ : ℂ) * star ζ * a * b := by
    have hOuter (x y : Qubit → ℂ) (i j : Qubit) :
        (Uᴴ * outer2 x y * U) i j =
          (star (U 0 i) * x 0 + star (U 1 i) * x 1) * star (star (U 0 j) * y 0 + star (U 1 j) * y 1) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outer2, Fin.sum_univ_two,
        star_add, star_mul', star_star]
      ring
    have hN'_apply (i j : Qubit) :
        N' i j = (w₁ : ℂ) * (Uᴴ * outer2 u₁ v₁ * U) i j + (w₂ : ℂ) * (Uᴴ * outer2 u₂ v₂ * U) i j := by
      simp only [N', N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1_00 : star (u₁ 0) * u₁ 0 + star (u₁ 1) * u₁ 1 = 1 := by
      have hc' (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp only [hc']; exact_mod_cast hu₁
    have h1_11 : star (v₁ 0) * v₁ 0 + star (v₁ 1) * v₁ 1 = 1 := by
      have hc' (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp only [hc']; exact_mod_cast hv₁
    have hvu₁ : star (v₁ 0) * u₁ 0 + star (v₁ 1) * u₁ 1 = 0 := by
      have h := congrArg star huv₁
      simp only [star_add, star_mul', star_star, star_zero] at h; simpa only [mul_comm] using h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hN'_apply, hOuter, hOuter]
      simp only [U, if_true, h1_00, huv₁, star_zero, mul_zero, zero_add]
      change (w₂ : ℂ) * (a * star c) = -((w₂ : ℂ) * star ζ * a * b)
      rw [hc_eq, star_neg, star_mul', star_star]; ring
    · rw [hN'_apply, hOuter, hOuter]
      simp only [U, if_true, show (1 : Qubit) ≠ 0 by decide, if_false, h1_00, h1_11, star_one, mul_one]
      change (w₁ : ℂ) + (w₂ : ℂ) * (a * star d) = (w₁ : ℂ) + (w₂ : ℂ) * star ζ * a ^ 2
      rw [hd_eq, star_mul', star_star]; ring
    · rw [hN'_apply, hOuter, hOuter]
      simp only [U, if_true, show (1 : Qubit) ≠ 0 by decide, if_false, hvu₁, huv₁, star_zero, mul_zero, zero_add]
      change (w₂ : ℂ) * (b * star c) = -((w₂ : ℂ) * star ζ * b ^ 2)
      rw [hc_eq, star_neg, star_mul', star_star]; ring
    · rw [hN'_apply, hOuter, hOuter]
      simp only [U, show (1 : Qubit) ≠ 0 by decide, if_false, hvu₁, zero_mul, mul_zero, zero_add]
      change (w₂ : ℂ) * (b * star d) = (w₂ : ℂ) * star ζ * a * b
      rw [hd_eq, star_mul', star_star]; ring
  -- Now `frobSq2 N = frobSq2 N'` and `N.det = N'.det`!
  rw [← frobSq2_unitary_conj U hUL N, ← det_unitary_conj U hUL N]
  have hDetN' : N'.det = (w₁ : ℂ) * (w₂ : ℂ) * star ζ * b ^ 2 := by
    rw [Matrix.det_fin_two, hN'_eq.1, hN'_eq.2.1, hN'_eq.2.2.1, hN'_eq.2.2.2]; ring
  have hNormDet : ‖N'.det‖ = w₁ * w₂ * Complex.normSq b := by
    rw [hDetN', norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (lt_trans hw₂ hw)), Real.norm_of_nonneg (le_of_lt hw₂),
      norm_pow, Complex.sq_norm]
    have hζn : ‖star ζ‖ = 1 := by
      have h := congrArg Real.sqrt hζ_normSq
      rw [Real.sqrt_one, ← Complex.norm_def] at h
      simpa using h
    rw [hζn, mul_one]
  have hFrobN' : frobSq2 N' = w₁ ^ 2 + w₂ ^ 2 + 2 * w₁ * w₂ * (star ζ * a ^ 2).re := by
    simp only [frobSq2, hN'_eq.1, hN'_eq.2.1, hN'_eq.2.2.1, hN'_eq.2.2.2,
      Complex.normSq_neg, map_mul, map_pow, Complex.normSq_ofReal]
    have hSζ : Complex.normSq (star ζ) = 1 := by rw [Complex.star_def, Complex.normSq_conj, hζ_normSq]
    have hAddSq : Complex.normSq ((w₁ : ℂ) + (w₂ : ℂ) * star ζ * a ^ 2) =
        w₁ ^ 2 + w₂ ^ 2 * Complex.normSq a ^ 2 + 2 * w₁ * w₂ * (star ζ * a ^ 2).re := by
      rw [mul_assoc (w₂ : ℂ), Complex.normSq_add, Complex.normSq_ofReal, map_mul, map_mul,
        Complex.normSq_ofReal, hSζ, map_pow, one_mul]
      have hRe : ((w₁ : ℂ) * (starRingEnd ℂ) ((w₂ : ℂ) * (star ζ * a ^ 2))).re =
          w₁ * w₂ * (star ζ * a ^ 2).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          zero_mul, sub_zero, mul_assoc]
      rw [hRe]; ring
    rw [hAddSq, hSζ]
    have hSq : (Complex.normSq a + Complex.normSq b) ^ 2 = 1 := by rw [hab]; ring
    linear_combination w₂ ^ 2 * hSq
  have hReBound : -(Complex.normSq a) ≤ (star ζ * a ^ 2).re := by
    have h1 : -(‖star ζ * a ^ 2‖) ≤ (star ζ * a ^ 2).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
    have hNorm : ‖star ζ * a ^ 2‖ = Complex.normSq a := by
      rw [norm_mul, norm_pow, Complex.sq_norm]
      have hζn : ‖star ζ‖ = 1 := by
        have h := congrArg Real.sqrt hζ_normSq
        rw [Real.sqrt_one, ← Complex.norm_def] at h
        simpa using h
      rw [hζn, one_mul]
    rw [hNorm] at h1
    exact h1
  rw [hNormDet, hFrobN']
  have hPos : 0 < (w₁ - w₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr hw)
  nlinarith [hab, hReBound, hPos, mul_pos (lt_trans hw₂ hw) hw₂]

/-! ### Part 3: Universal Bloch-Sphere `ker(A_diag)` Lemma (Both `K_{2,2}` and `K_4`) -/

omit [Nonempty B] in
/-- **Universal Bloch-Sphere `ker(A_diag)` Lemma (Valid on EVERY 4-Vertex Connected Component `compSet c`):**
Let `compSet H hH c` be any connected 4-vertex component with `K := Hnorm H κ (compSet H hH c)`
(`κ ≠ 0`, `K * K = P_c`). Let `e₀, e₁ : M → ℂ` be an orthonormal basis of the `+1` (or `-1`)
eigenspace of `K` on `compSet c`. Then every `2×2` matrix `M : QMat` satisfying
`∀ i ∈ compSet H hH c, (e₀ i * M 0 0 + e₁ i * M 1 0) * star (e₀ i) + (e₀ i * M 0 1 + e₁ i * M 1 1) * star (e₁ i) = 0`
satisfies `frobSq2 M = 2 * ‖M.det‖`! -/
lemma r3_g16_bloch_ker_Adiag
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (hc4 : (compSet H hH c).card = 4)
    (κ : ℝ) (hκ : κ ≠ 0) (s_eig : ℝ) (hs_eig : s_eig = 1 ∨ s_eig = -1)
    (_hKsq : Hnorm H κ (compSet H hH c) * Hnorm H κ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (e₀ e₁ : M → ℂ)
    (hProj : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
      e₀ i * star (e₀ j) + e₁ i * star (e₁ j) =
        (1 / 2 : ℂ) * ((if i = j then 1 else 0) + (s_eig : ℂ) * Hnorm H κ (compSet H hH c) i j))
    (hON0 : ∑ i ∈ compSet H hH c, star (e₀ i) * e₀ i = 1)
    (hON1 : ∑ i ∈ compSet H hH c, star (e₁ i) * e₁ i = 1)
    (hON01 : ∑ i ∈ compSet H hH c, star (e₀ i) * e₁ i = 0)
    (A : QMat)
    (hZeroDiag : ∀ i ∈ compSet H hH c,
      A 0 0 * (e₀ i * star (e₀ i)) + A 0 1 * (e₀ i * star (e₁ i)) +
      A 1 0 * (e₁ i * star (e₀ i)) + A 1 1 * (e₁ i * star (e₁ i)) = 0) :
    frobSq2 A = 2 * ‖A.det‖ := by
  set D := compSet H hH c with hD_def
  set K := Hnorm H κ D with hK_def
  have hK_herm : K.IsHermitian := Hnorm_isHermitian H hH κ D
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hs_sq : s_eig * s_eig = 1 := by rcases hs_eig with rfl | rfl <;> ring
  -- Step 1: For every `i ∈ D`, define the real Bloch vector `n_i = (n1 i, n2 i, n3 i) ∈ ℝ³`:
  -- `|e₀ i|² + |e₁ i|² = (1/2) * (1 + 0) = 1/2`!
  have hNormHalf (i : M) (hi : i ∈ D) :
      Complex.normSq (e₀ i) + Complex.normSq (e₁ i) = 1 / 2 := by
    have h := congrArg Complex.re (hProj i hi i hi)
    have hKii : K i i = 0 := Hnorm_diag_zero H hDiag κ D i
    simp only [if_true, hKii, mul_zero, add_zero, mul_one,
      Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h
    simpa using h
  let n1 (i : M) : ℝ := 4 * (e₁ i * star (e₀ i)).re
  let n2 (i : M) : ℝ := 4 * (e₁ i * star (e₀ i)).im
  let n3 (i : M) : ℝ := 2 * (Complex.normSq (e₀ i) - Complex.normSq (e₁ i))
  have hn_unit (i : M) (hi : i ∈ D) : n1 i ^ 2 + n2 i ^ 2 + n3 i ^ 2 = 1 := by
    have h12 : (n1 i) ^ 2 + (n2 i) ^ 2 = 16 * Complex.normSq (e₁ i * star (e₀ i)) := by
      simp only [n1, n2, Complex.normSq_apply]; ring
    rw [h12, map_mul, Complex.star_def, Complex.normSq_conj]
    have hH' := hNormHalf i hi
    simp only [n3]
    nlinarith
  have hn_dot (i j : M) (hi : i ∈ D) (hj : j ∈ D) :
      1 + (n1 i * n1 j + n2 i * n2 j + n3 i * n3 j) = 2 * Complex.normSq (K i j) ∨ i = j := by
    by_cases hij : i = j
    · exact Or.inr hij
    · left
      have hP := hProj i hi j hj
      rw [if_neg hij, zero_add] at hP
      have hSq : Complex.normSq (e₀ i * star (e₀ j) + e₁ i * star (e₁ j)) =
          (1 / 4 : ℝ) * Complex.normSq (K i j) := by
        rw [hP, map_mul, map_mul, Complex.normSq_ofReal]
        have hHalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
          norm_num [Complex.normSq_apply]
        rw [hHalf, hs_sq, one_mul]
      have hExpand : 4 * Complex.normSq (e₀ i * star (e₀ j) + e₁ i * star (e₁ j)) =
          (1 + (n1 i * n1 j + n2 i * n2 j + n3 i * n3 j)) / 2 := by
        have hHi := hNormHalf i hi
        have hHj := hNormHalf j hj
        have hProd1 : (1 : ℝ) = 4 * (Complex.normSq (e₀ i) + Complex.normSq (e₁ i)) *
            (Complex.normSq (e₀ j) + Complex.normSq (e₁ j)) := by rw [hHi, hHj]; norm_num
        rw [hProd1]
        simp only [n1, n2, n3, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      linarith
  -- Sum of `n_i` over `i ∈ D` is `0`!
  have hn_sum : (∑ i ∈ D, n1 i) = 0 ∧ (∑ i ∈ D, n2 i) = 0 ∧ (∑ i ∈ D, n3 i) = 0 := by
    have h10 : ∑ i ∈ D, e₁ i * star (e₀ i) = 0 := by
      simpa only [mul_comm] using hON01
    have h00 : ∑ i ∈ D, Complex.normSq (e₀ i) = 1 := by
      have h := congrArg Complex.re hON0
      rw [Complex.re_sum, Complex.one_re] at h
      rw [← h]; apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have h11 : ∑ i ∈ D, Complex.normSq (e₁ i) = 1 := by
      have h := congrArg Complex.re hON1
      rw [Complex.re_sum, Complex.one_re] at h
      rw [← h]; apply Finset.sum_congr rfl; intro i _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    refine ⟨?_, ?_, ?_⟩
    · simp only [n1, ← Finset.mul_sum, ← Complex.re_sum, h10, Complex.zero_re, mul_zero]
    · simp only [n2, ← Finset.mul_sum, ← Complex.im_sum, h10, Complex.zero_im, mul_zero]
    · simp only [n3, ← Finset.mul_sum, Finset.sum_sub_distrib, h00, h11, sub_self, mul_zero]
  -- Pauli coordinates of `A`:
  let c0 : ℂ := (A 0 0 + A 1 1) / 2
  let c1 : ℂ := (A 0 1 + A 1 0) / 2
  let c2 : ℂ := Complex.I * (A 1 0 - A 0 1) / 2
  let c3 : ℂ := (A 0 0 - A 1 1) / 2
  have hPauli (i : M) (hi : i ∈ D) :
      c0 + (n1 i : ℂ) * c1 + (n2 i : ℂ) * c2 + (n3 i : ℂ) * c3 = 0 := by
    have hZ := hZeroDiag i hi
    have hH' := hNormHalf i hi
    -- Multiply `hZ` by 2 and simplify!
    have hEq : c0 + (n1 i : ℂ) * c1 + (n2 i : ℂ) * c2 + (n3 i : ℂ) * c3 =
        2 * (A 0 0 * (e₀ i * star (e₀ i)) + A 0 1 * (e₀ i * star (e₁ i)) +
          A 1 0 * (e₁ i * star (e₀ i)) + A 1 1 * (e₁ i * star (e₁ i))) := by
      have hC0 : e₀ i * star (e₀ i) = (Complex.normSq (e₀ i) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hC1 : e₁ i * star (e₁ i) = (Complex.normSq (e₁ i) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hC10 : e₁ i * star (e₀ i) = ((e₁ i * star (e₀ i)).re : ℂ) + ((e₁ i * star (e₀ i)).im : ℂ) * Complex.I :=
        (Complex.re_add_im _).symm
      have hC01 : e₀ i * star (e₁ i) = ((e₁ i * star (e₀ i)).re : ℂ) - ((e₁ i * star (e₀ i)).im : ℂ) * Complex.I := by
        have hConj : e₀ i * star (e₁ i) = star (e₁ i * star (e₀ i)) := by
          rw [star_mul', star_star, mul_comm]
        rw [hConj, hC10]; simp [sub_eq_add_neg]
      have hSumC : (Complex.normSq (e₀ i) : ℂ) + (Complex.normSq (e₁ i) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_add, hH']; norm_num
      rw [hC0, hC1, hC10, hC01]
      simp only [c0, c1, c2, c3, n1, n2, n3, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
      linear_combination -(A 0 0 + A 1 1) * hSumC
    rw [hEq, hZ, mul_zero]
  -- Summing `hPauli` over `i ∈ D` gives `4 * c0 = 0`, hence `c0 = 0`!
  have hc0 : c0 = 0 := by
    have hS : ∑ i ∈ D, (c0 + (n1 i : ℂ) * c1 + (n2 i : ℂ) * c2 + (n3 i : ℂ) * c3) = 0 :=
      Finset.sum_eq_zero (fun i hi => hPauli i hi)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc4, ← Finset.sum_mul] at hS
    have hs1 : (∑ i ∈ D, (n1 i : ℂ)) = 0 := by exact_mod_cast hn_sum.1
    have hs2 : (∑ i ∈ D, (n2 i : ℂ)) = 0 := by exact_mod_cast hn_sum.2.1
    have hs3 : (∑ i ∈ D, (n3 i : ℂ)) = 0 := by exact_mod_cast hn_sum.2.2
    rw [hs1, hs2, hs3] at hS
    norm_num at hS
    exact hS
  -- Split `c = a + i b` (`a, b ∈ ℝ³`). Both `a` and `b` are orthogonal to every `n_i` (`i ∈ D`)!
  let a1 : ℝ := c1.re; let a2 : ℝ := c2.re; let a3 : ℝ := c3.re
  let b1 : ℝ := c1.im; let b2 : ℝ := c2.im; let b3 : ℝ := c3.im
  have ha_orth (i : M) (hi : i ∈ D) : n1 i * a1 + n2 i * a2 + n3 i * a3 = 0 := by
    have h := congrArg Complex.re (hPauli i hi)
    rw [hc0, zero_add] at h
    simpa [a1, a2, a3] using h
  have hb_orth (i : M) (hi : i ∈ D) : n1 i * b1 + n2 i * b2 + n3 i * b3 = 0 := by
    have h := congrArg Complex.im (hPauli i hi)
    rw [hc0, zero_add] at h
    simpa [b1, b2, b3] using h
  -- Cross product `w := a × b ∈ ℝ³`! If `w ≠ 0`, then every `n_i` is parallel to `w`,
  -- so `n_i = ± u`, disconnecting `D` into `{n_i = +u}` and `{n_i = -u}`!
  let w1 : ℝ := a2 * b3 - a3 * b2
  let w2 : ℝ := a3 * b1 - a1 * b3
  let w3 : ℝ := a1 * b2 - a2 * b1
  have hw_zero : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 0 := by
    by_contra hNe0
    have hw_pos : 0 < w1 ^ 2 + w2 ^ 2 + w3 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hNe0)
    -- For every `i ∈ D`, since `n_i ⊥ a` and `n_i ⊥ b`, `n_i × w = 0`!
    -- Wait: Lagrange's identity in `ℝ³` gives `|n_i × w|² = |n_i|² |w|² - (n_i · w)²`,
    -- AND `n_i × (a × b) = (n_i · b) a - (n_i · a) b = 0`!!
    have hDotSq (i : M) (hi : i ∈ D) :
        (n1 i * w1 + n2 i * w2 + n3 i * w3) ^ 2 = w1 ^ 2 + w2 ^ 2 + w3 ^ 2 := by
      have ha := ha_orth i hi
      have hb := hb_orth i hi
      have hu := hn_unit i hi
      -- Vector triple product `n × (a × b) = (n · b) a - (n · a) b = 0`:
      have hc1 : n2 i * w3 - n3 i * w2 = 0 := by
        have : n2 i * w3 - n3 i * w2 = (n1 i * b1 + n2 i * b2 + n3 i * b3) * a1 -
            (n1 i * a1 + n2 i * a2 + n3 i * a3) * b1 := by simp only [w2, w3]; ring
        rw [this, ha, hb]; ring
      have hc2 : n3 i * w1 - n1 i * w3 = 0 := by
        have : n3 i * w1 - n1 i * w3 = (n1 i * b1 + n2 i * b2 + n3 i * b3) * a2 -
            (n1 i * a1 + n2 i * a2 + n3 i * a3) * b2 := by simp only [w1, w3]; ring
        rw [this, ha, hb]; ring
      have hc3 : n1 i * w2 - n2 i * w1 = 0 := by
        have : n1 i * w2 - n2 i * w1 = (n1 i * b1 + n2 i * b2 + n3 i * b3) * a3 -
            (n1 i * a1 + n2 i * a2 + n3 i * a3) * b3 := by simp only [w1, w2]; ring
        rw [this, ha, hb]; ring
      have hLag : (n1 i * w1 + n2 i * w2 + n3 i * w3) ^ 2 +
          (n2 i * w3 - n3 i * w2) ^ 2 + (n3 i * w1 - n1 i * w3) ^ 2 + (n1 i * w2 - n2 i * w1) ^ 2 =
          (n1 i ^ 2 + n2 i ^ 2 + n3 i ^ 2) * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by ring
      rw [hc1, hc2, hc3, hu] at hLag
      linarith
    -- Let `t i := n1 i * w1 + n2 i * w2 + n3 i * w3` (`t i = ± √(w²)`).
    -- If `t i` and `t j` have OPPOSITE signs (`t i = -t j`), then `n_i · n_j = -1`, so `K i j = 0`, hence `H i j = 0`!
    let t (i : M) : ℝ := n1 i * w1 + n2 i * w2 + n3 i * w3
    have hOppositeNoEdge (i j : M) (hi : i ∈ D) (hj : j ∈ D) (hOpp : t i = -t j) : H i j = 0 := by
      have hij : i ≠ j := by
        intro hEq; subst hEq
        have ht0 : t i = 0 := by linarith
        have := hDotSq i hi; simp only [t] at ht0; rw [ht0] at this; linarith
      have hNdot : n1 i * n1 j + n2 i * n2 j + n3 i * n3 j = -1 := by
        -- Since `n_i = (t i / w²) w` and `n_j = (t j / w²) w`, `(n_i · n_j) * w² = t i * t j = -(t j)² = -w²`!
        have hPar (k : M) (hk : k ∈ D) :
            (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n1 k = t k * w1 ∧
            (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n2 k = t k * w2 ∧
            (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n3 k = t k * w3 := by
          have ha := ha_orth k hk; have hb := hb_orth k hk
          have h1 : n2 k * w3 - n3 k * w2 = 0 := by
            have : n2 k * w3 - n3 k * w2 = (n1 k * b1 + n2 k * b2 + n3 k * b3) * a1 - (n1 k * a1 + n2 k * a2 + n3 k * a3) * b1 := by simp only [w2, w3]; ring
            rw [this, ha, hb]; ring
          have h2 : n3 k * w1 - n1 k * w3 = 0 := by
            have : n3 k * w1 - n1 k * w3 = (n1 k * b1 + n2 k * b2 + n3 k * b3) * a2 - (n1 k * a1 + n2 k * a2 + n3 k * a3) * b2 := by simp only [w1, w3]; ring
            rw [this, ha, hb]; ring
          have h3 : n1 k * w2 - n2 k * w1 = 0 := by
            have : n1 k * w2 - n2 k * w1 = (n1 k * b1 + n2 k * b2 + n3 k * b3) * a3 - (n1 k * a1 + n2 k * a2 + n3 k * a3) * b3 := by simp only [w1, w2]; ring
            rw [this, ha, hb]; ring
          refine ⟨by simp only [t]; linear_combination w2 * h3 - w3 * h2,
                  by simp only [t]; linear_combination w3 * h1 - w1 * h3,
                  by simp only [t]; linear_combination w1 * h2 - w2 * h1⟩
        have hPi := hPar i hi
        have hPj := hPar j hj
        have hMul : (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) ^ 2 * (n1 i * n1 j + n2 i * n2 j + n3 i * n3 j) =
            (t i * t j) * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by
          calc (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) ^ 2 * (n1 i * n1 j + n2 i * n2 j + n3 i * n3 j)
              = ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n1 i) * ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n1 j) +
                ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n2 i) * ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n2 j) +
                ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n3 i) * ((w1 ^ 2 + w2 ^ 2 + w3 ^ 2) * n3 j) := by ring
            _ = (t i * w1) * (t j * w1) + (t i * w2) * (t j * w2) + (t i * w3) * (t j * w3) := by
                  rw [hPi.1, hPi.2.1, hPi.2.2, hPj.1, hPj.2.1, hPj.2.2]
            _ = (t i * t j) * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by ring
        have hTj : t i * t j = -(w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by
          rw [hOpp, neg_mul, ← sq]; exact congrArg Neg.neg (hDotSq j hj)
        rw [hTj] at hMul
        exact mul_left_cancel₀ (sq_pos_of_pos hw_pos).ne' (by linarith [hMul])
      have hK0 : Complex.normSq (K i j) = 0 := by
        rcases hn_dot i j hi hj with h | h
        · linarith
        · exact absurd h hij
      have hKij0 : K i j = 0 := Complex.normSq_eq_zero.mp hK0
      simp only [K, Hnorm, hi, hj, and_self, if_true] at hKij0
      exact (mul_eq_zero.mp hKij0).resolve_left hκC
    -- Since `∑_{i ∈ D} t i = 0` and `t i ≠ 0` for every `i ∈ D`, there exist `p, q ∈ D` with `t p > 0` and `t q < 0`!
    have ht_sum : ∑ i ∈ D, t i = 0 := by
      simp only [t, Finset.sum_add_distrib, ← Finset.sum_mul, hn_sum.1, hn_sum.2.1, hn_sum.2.2,
        zero_mul, add_zero]
    have ht_ne (i : M) (hi : i ∈ D) : t i ≠ 0 := by
      intro h0; have := hDotSq i hi; simp only [t] at h0; rw [h0] at this; linarith
    obtain ⟨p, hpD⟩ := compSet_nonempty H hH c
    have hExistsOpp : ∃ q ∈ D, t q = -t p := by
      by_contra hAll; push_neg at hAll
      have hSame (q : M) (hq : q ∈ D) : t q = t p := by
        have hSq : t q ^ 2 = t p ^ 2 := (hDotSq q hq).trans (hDotSq p hpD).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with h | h
        · exact h
        · exact absurd h (hAll q hq)
      have hS := ht_sum
      rw [Finset.sum_congr rfl (fun q hq => hSame q hq), Finset.sum_const, hc4, nsmul_eq_mul] at hS
      norm_num at hS
      exact ht_ne p hpD hS
    obtain ⟨q, hqD, hOppPQ⟩ := hExistsOpp
    -- Walk along a path in `compSet c` from `p` to `q`: `t` is invariant along every edge of `D`, contradicting `t q = -t p`!
    have hPath := (compOf_eq_iff H hH p q).mp
      ((Finset.mem_filter.mp hpD).2.trans (Finset.mem_filter.mp hqD).2.symm)
    have hInv : ∀ {u : M}, Relation.ReflTransGen (graphAdj H) p u → u ∈ D ∧ t u = t p := by
      intro u hP
      induction hP with
      | refl => exact ⟨hpD, rfl⟩
      | @tail x y _ hxy ih =>
        have hyD : y ∈ D := by
          rw [hD_def]; show y ∈ Finset.univ.filter (fun z => compOf H hH z = c)
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH x y).mpr (Relation.ReflTransGen.single hxy)).symm.trans
            (Finset.mem_filter.mp ih.1).2⟩
        have hSq : t y ^ 2 = t x ^ 2 := (hDotSq y hyD).trans (hDotSq x ih.1).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hEq | hNeg
        · exact ⟨hyD, hEq.trans ih.2⟩
        · exact absurd (hOppositeNoEdge x y ih.1 hyD (by linarith)) (graphAdj_elim H hxy).2
    have hTq := (hInv hPath).2
    rw [hOppPQ] at hTq
    exact ht_ne p hpD (by linarith)
  -- Since `a × b = 0` (`w1 = w2 = w3 = 0`), we have `(a · b)² = ‖a‖² ‖b‖²` (Lagrange in `ℝ³`),
  -- AND `c0 = 0`, which gives `frobSq2 A = 2 * (‖a‖² + ‖b‖²)` and `‖A.det‖ = ‖a‖² + ‖b‖²`!
  have hLag3 : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) =
      (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    simp only [w1, w2, w3]; ring
  rw [hw_zero, add_zero] at hLag3
  -- Express `A` in terms of `c1, c2, c3` (using `c0 = 0`):
  have hA00 : A 0 0 = c3 := by simp only [c0, c3] at hc0 ⊢; linear_combination hc0
  have hA11 : A 1 1 = -c3 := by simp only [c0, c3] at hc0 ⊢; linear_combination hc0
  have hA01 : A 0 1 = c1 + Complex.I * c2 := by
    simp only [c1, c2]; linear_combination -((A 1 0 - A 0 1) / 2) * Complex.I_sq
  have hA10 : A 1 0 = c1 - Complex.I * c2 := by
    simp only [c1, c2]; linear_combination ((A 1 0 - A 0 1) / 2) * Complex.I_sq
  have hFrob : frobSq2 A = 2 * ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) := by
    simp only [frobSq2, hA00, hA11, hA01, hA10, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, a1, a2, a3, b1, b2, b3]
    ring
  have hDet : A.det = -(c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by
    rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]
    calc c3 * -c3 - (c1 + Complex.I * c2) * (c1 - Complex.I * c2)
        = -(c1 ^ 2 - Complex.I ^ 2 * c2 ^ 2 + c3 ^ 2) := by ring
      _ = -(c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by rw [Complex.I_sq]; ring
  have hDetNormSq : Complex.normSq A.det =
      ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) ^ 2 := by
    rw [hDet, Complex.normSq_neg, Complex.normSq_apply]
    have hRe : (c1 ^ 2 + c2 ^ 2 + c3 ^ 2).re = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
      simp only [sq, Complex.add_re, Complex.mul_re, a1, a2, a3, b1, b2, b3]; ring
    have hIm : (c1 ^ 2 + c2 ^ 2 + c3 ^ 2).im = 2 * (a1 * b1 + a2 * b2 + a3 * b3) := by
      simp only [sq, Complex.add_im, Complex.mul_im, a1, a2, a3, b1, b2, b3]; ring
    rw [hRe, hIm]
    linear_combination 4 * hLag3
  have hNormDet : ‖A.det‖ = (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    have hNonneg : 0 ≤ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by positivity
    rw [Complex.norm_def, hDetNormSq, Real.sqrt_sq hNonneg]
  rw [hFrob, hNormDet]

/-! ### Part 4: `V_+ / V_-` Rank-1 Contradiction Bound & Slice PSD Off-Diagonal Bound -/

omit [Nonempty B] in
/-- On any 4-vertex connected component `compSet c` with `K = Hnorm H κ (compSet c)` (`K² = P_c`),
every eigenvector `v` of `K` (`K *ᵥ v = s • v`, `s ∈ {±1}`) supported on `compSet c` satisfies
`Complex.normSq (v k) ≤ (1 / 2) * ∑ j ∈ compSet c, Complex.normSq (v j)`. -/
lemma r3_g16_eigenvector_entry_sq_le_half
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (κ : ℝ)
    (hKsq : Hnorm H κ (compSet H hH c) * Hnorm H κ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (v : M → ℂ) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hEig : ∀ i ∈ compSet H hH c, (∑ j ∈ compSet H hH c, Hnorm H κ (compSet H hH c) i j * v j) = s * v i)
    (k : M) (hk : k ∈ compSet H hH c) :
    2 * Complex.normSq (v k) ≤ ∑ j ∈ compSet H hH c, Complex.normSq (v j) := by
  set D := compSet H hH c
  set K := Hnorm H κ D
  have hK_herm : K.IsHermitian := Hnorm_isHermitian H hH κ D
  have hRowNorm : ∑ j ∈ D.erase k, Complex.normSq (K k j) = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hKsq k) k)
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hk, Complex.one_re,
      Complex.re_sum] at h1
    have h2 : ∑ j ∈ D, Complex.normSq (K k j) = 1 := by
      rw [← h1, ← Finset.sum_subset (Finset.subset_univ D)]
      · apply Finset.sum_congr rfl; intro j _
        have hSym : K j k = star (K k j) := (congrFun (congrFun hK_herm.eq j) k).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      · intro j _ hj; simp [K, Hnorm, hj]
    have hAdd := Finset.add_sum_erase D (fun j => Complex.normSq (K k j)) hk
    dsimp only at hAdd
    rw [show K k k = 0 from Hnorm_diag_zero H hDiag κ D k, map_zero, zero_add] at hAdd
    linarith
  have hSumK : ∑ j ∈ D.erase k, K k j * v j = s * v k := by
    have hAdd := Finset.add_sum_erase D (fun j => K k j * v j) hk
    dsimp only at hAdd
    rw [show K k k = 0 from Hnorm_diag_zero H hDiag κ D k, zero_mul, zero_add] at hAdd
    exact hAdd.trans (hEig k hk)
  -- Cauchy-Schwarz on `D.erase k`: `‖∑ f j * g j‖² ≤ (∑ ‖f j‖²) * (∑ ‖g j‖²)`!
  have hCS : Complex.normSq (∑ j ∈ D.erase k, K k j * v j) ≤
      (∑ j ∈ D.erase k, Complex.normSq (K k j)) * (∑ j ∈ D.erase k, Complex.normSq (v j)) := by
    have h1 : ‖∑ j ∈ D.erase k, K k j * v j‖ ≤ ∑ j ∈ D.erase k, ‖K k j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
    have h2 : (∑ j ∈ D.erase k, ‖K k j‖ * ‖v j‖) ^ 2 ≤
        (∑ j ∈ D.erase k, ‖K k j‖ ^ 2) * (∑ j ∈ D.erase k, ‖v j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (D.erase k) (fun j => ‖K k j‖) (fun j => ‖v j‖)
    have h3 : ‖∑ j ∈ D.erase k, K k j * v j‖ ^ 2 ≤ (∑ j ∈ D.erase k, ‖K k j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [Complex.sq_norm] using h3.trans h2
  rw [hSumK, hRowNorm, one_mul, map_mul] at hCS
  have hsN : Complex.normSq s = 1 := by rcases hs with rfl | rfl <;> simp
  rw [hsN, one_mul] at hCS
  have hSplit := Finset.add_sum_erase D (fun j => Complex.normSq (v j)) hk
  linarith

omit [Nonempty B] in
/-- If `u ∈ V_+` is nonzero, `v ∈ V_+`, `w ∈ V_-` on a connected 4-vertex component `compSet c`,
and `∀ i ∈ compSet c, u i * star (v i + w i) = 0`, then `‖v‖² ≤ ‖w‖²`! -/
lemma r3_g16_rank1_vplus_vminus_bound
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (hc4 : (compSet H hH c).card = 4)
    (κ : ℝ) (hκ : κ ≠ 0)
    (hKsq : Hnorm H κ (compSet H hH c) * Hnorm H κ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (u v w : M → ℂ)
    (huNe : ∃ i ∈ compSet H hH c, u i ≠ 0)
    (huEig : ∀ i ∈ compSet H hH c, (∑ j ∈ compSet H hH c, Hnorm H κ (compSet H hH c) i j * u j) = s * u i)
    (hvEig : ∀ i ∈ compSet H hH c, (∑ j ∈ compSet H hH c, Hnorm H κ (compSet H hH c) i j * v j) = s * v i)
    (hwEig : ∀ i ∈ compSet H hH c, (∑ j ∈ compSet H hH c, Hnorm H κ (compSet H hH c) i j * w j) = (-s) * w i)
    (hZero : ∀ i ∈ compSet H hH c, u i * star (v i + w i) = 0) :
    (∑ i ∈ compSet H hH c, Complex.normSq (v i)) ≤ ∑ i ∈ compSet H hH c, Complex.normSq (w i) := by
  set D := compSet H hH c
  set K := Hnorm H κ D
  have hK_herm : K.IsHermitian := Hnorm_isHermitian H hH κ D
  -- First, `v ⊥ w` on `D` (opposite eigenvalues `s` and `-s` of Hermitian `K`)!
  have hvw_orth : ∑ i ∈ D, star (v i) * w i = 0 := by
    have hL : ∑ i ∈ D, star (v i) * (∑ j ∈ D, K i j * w j) = (-s) * ∑ i ∈ D, star (v i) * w i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [hwEig i hi]; ring
    have hR : ∑ i ∈ D, star (v i) * (∑ j ∈ D, K i j * w j) = s * ∑ i ∈ D, star (v i) * w i := by
      have hsReal : star s = s := by rcases hs with rfl | rfl <;> simp
      calc ∑ i ∈ D, star (v i) * (∑ j ∈ D, K i j * w j)
          = ∑ j ∈ D, (∑ i ∈ D, star (v i) * K i j) * w j := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ j ∈ D, star (∑ i ∈ D, K j i * v i) * w j := by
              apply Finset.sum_congr rfl; intro j _; congr 1
              rw [star_sum]; apply Finset.sum_congr rfl; intro i _
              rw [star_mul', show star (K j i) = K i j from congrFun (congrFun hK_herm.eq i) j, mul_comm]
        _ = ∑ j ∈ D, star (s * v j) * w j := by
              apply Finset.sum_congr rfl; intro j hj; rw [hvEig j hj]
        _ = s * ∑ j ∈ D, star (v j) * w j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              rw [star_mul', hsReal, mul_assoc]
    have hsNe : (2 : ℂ) * s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h2 : (2 : ℂ) * s * (∑ i ∈ D, star (v i) * w i) = 0 := by
      have hEq := hR.symm.trans hL
      linear_combination hEq
    exact (mul_eq_zero.mp h2).resolve_left hsNe
  -- Define `z := v + w`. By `r3_g16_comp_eigenvector_support_ge_three`, `u` has ≥ 3 nonzero entries,
  -- so `z` has AT MOST 1 nonzero entry on `D`!
  have huSupp : 3 ≤ (D.filter (fun i => u i ≠ 0)).card :=
    r3_g16_comp_eigenvector_support_ge_three H hH hDiag c hc4 κ hκ hKsq u huNe s hs huEig
  have hzSub : D.filter (fun i => v i + w i ≠ 0) ⊆ D.filter (fun i => u i = 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    rcases mul_eq_zero.mp (hZero i hi.1) with hu0 | hz0
    · exact hu0
    · exact absurd (star_eq_zero.mp hz0) hi.2
  have hzCard : (D.filter (fun i => v i + w i ≠ 0)).card ≤ 1 := by
    have h1 := Finset.card_le_card hzSub
    have hSplit := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => u i = 0)
    have hEq : (D.filter (fun i => ¬ u i = 0)).card = (D.filter (fun i => u i ≠ 0)).card := rfl
    omega
  -- Compute `‖v + w‖² = ‖v‖² + ‖w‖²` and `⟨v + w, v⟩ = ‖v‖²`!
  have hzNorm : ∑ i ∈ D, Complex.normSq (v i + w i) =
      (∑ i ∈ D, Complex.normSq (v i)) + (∑ i ∈ D, Complex.normSq (w i)) := by
    have hRe : ∑ i ∈ D, (star (v i) * w i).re = 0 := by
      rw [← Complex.re_sum, hvw_orth, Complex.zero_re]
    calc ∑ i ∈ D, Complex.normSq (v i + w i)
        = ∑ i ∈ D, (Complex.normSq (v i) + Complex.normSq (w i) + 2 * (star (v i) * w i).re) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Complex.normSq_add]; simp [Complex.mul_re]
      _ = (∑ i ∈ D, Complex.normSq (v i)) + (∑ i ∈ D, Complex.normSq (w i)) +
          2 * ∑ i ∈ D, (star (v i) * w i).re := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ D, Complex.normSq (v i)) + (∑ i ∈ D, Complex.normSq (w i)) := by
            rw [hRe, mul_zero, add_zero]
  have hzInner : ∑ i ∈ D, star (v i + w i) * v i = ((∑ i ∈ D, Complex.normSq (v i) : ℝ) : ℂ) := by
    have hwv : ∑ i ∈ D, star (w i) * v i = 0 := by
      have h := congrArg star hvw_orth
      simp only [star_sum, star_mul', star_star, star_zero] at h
      simpa only [mul_comm] using h
    calc ∑ i ∈ D, star (v i + w i) * v i
        = (∑ i ∈ D, star (v i) * v i) + (∑ i ∈ D, star (w i) * v i) := by
            simp only [star_add, add_mul, Finset.sum_add_distrib]
      _ = ∑ i ∈ D, (Complex.normSq (v i) : ℂ) := by
            rw [hwv, add_zero]; apply Finset.sum_congr rfl; intro i _
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
      _ = ((∑ i ∈ D, Complex.normSq (v i) : ℝ) : ℂ) := by push_cast; rfl
  -- Now split by whether `z` is identically 0 or has a unique nonzero entry `k ∈ D`!
  by_cases hEmpty : (D.filter (fun i => v i + w i ≠ 0)).card = 0
  · have hz0 : ∀ i ∈ D, v i + w i = 0 := by
      intro i hi; by_contra hne
      have : i ∈ D.filter (fun j => v j + w j ≠ 0) := Finset.mem_filter.mpr ⟨hi, hne⟩
      rw [Finset.card_eq_zero.mp hEmpty] at this; exact Finset.notMem_empty i this
    have hv0 : ∑ i ∈ D, Complex.normSq (v i) = 0 := by
      have h := hzInner
      rw [Finset.sum_eq_zero (fun i hi => by rw [hz0 i hi, star_zero, zero_mul])] at h
      exact_mod_cast h.symm
    rw [hv0]; exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  · have hCard1 : (D.filter (fun i => v i + w i ≠ 0)).card = 1 := by omega
    obtain ⟨k, hkEq⟩ := Finset.card_eq_one.mp hCard1
    have hkMem : k ∈ D.filter (fun i => v i + w i ≠ 0) := by rw [hkEq]; simp
    have hkD : k ∈ D := (Finset.mem_filter.mp hkMem).1
    have hOther0 : ∀ i ∈ D, i ≠ k → v i + w i = 0 := by
      intro i hi hik; by_contra hne
      have : i ∈ D.filter (fun j => v j + w j ≠ 0) := Finset.mem_filter.mpr ⟨hi, hne⟩
      rw [hkEq, Finset.mem_singleton] at this; exact hik this
    have hInnerK : star (v k + w k) * v k = ((∑ i ∈ D, Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [← hzInner, Finset.sum_eq_single k]
      · intro i hi hik; rw [hOther0 i hi hik, star_zero, zero_mul]
      · intro hnk; exact absurd hkD hnk
    have hNormK : Complex.normSq (v k + w k) =
        (∑ i ∈ D, Complex.normSq (v i)) + (∑ i ∈ D, Complex.normSq (w i)) := by
      rw [← hzNorm, Finset.sum_eq_single k]
      · intro i hi hik; rw [hOther0 i hi hik, map_zero]
      · intro hnk; exact absurd hkD hnk
    have hSqEq : (∑ i ∈ D, Complex.normSq (v i)) ^ 2 =
        Complex.normSq (v k + w k) * Complex.normSq (v k) := by
      have h := congrArg Complex.normSq hInnerK
      rw [map_mul, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal] at h
      simpa only [sq] using h.symm
    have hHalf := r3_g16_eigenvector_entry_sq_le_half H hH hDiag c κ hKsq v s hs hvEig k hkD
    have hvNN : 0 ≤ ∑ i ∈ D, Complex.normSq (v i) := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    have hwNN : 0 ≤ ∑ i ∈ D, Complex.normSq (w i) := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    rw [hNormK] at hSqEq
    by_cases hv0 : ∑ i ∈ D, Complex.normSq (v i) = 0
    · linarith
    · have hvPos : 0 < ∑ i ∈ D, Complex.normSq (v i) := lt_of_le_of_ne hvNN (Ne.symm hv0)
      nlinarith

/-! ### Part 5: Slice PSD Off-Diagonal Bound (`‖Y₁ 1 0‖ ≤ μ₂ / 2`) -/

/-- From PSD of `ctx.ω` and `sp.P₂`, `Y₂ = sliceA_r3 ctx.ω.matrix sp.P₂` is PSD with diagonal
`(μ₂/2, μ₂/2)`, hence `‖Y₁ 1 0‖ = ‖Y₂ 1 0‖ ≤ μ₂ / 2`! -/
lemma r3_g16_slice_psd_offdiag_bound
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix)) :
    Complex.normSq (sliceA_r3 ctx.ω.matrix sp.P₁ 1 0) ≤ (sp.μ₂ / 2) ^ 2 := by
  have hDec := r3_g16_tiltedB_slice_decomp ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG sp
  dsimp only at hDec
  set Y₁ := sliceA_r3 ctx.ω.matrix sp.P₁
  set Y₂ := sliceA_r3 ctx.ω.matrix sp.P₂
  -- `Y₂` is PSD: for any `x : Qubit → ℂ`, `xᴴ Y₂ x = ∑_k ⟨v_k, ω v_k⟩ ≥ 0` where `v_k (a, b) = x a * star (P₂ b k)`!
  have hY2_quad (x : Qubit → ℂ) :
      0 ≤ (∑ i : Qubit, ∑ j : Qubit, star (x i) * Y₂ i j * x j).re := by
    have hP2_entry (b₁ b₂ : Qubit) :
        sp.P₂ b₂ b₁ = ∑ k : Qubit, sp.P₂ b₂ k * star (sp.P₂ b₁ k) := by
      have hSq : sp.P₂ * sp.P₂ᴴ = sp.P₂ := by rw [sp.hP₂_herm.eq, sp.hP₂_sq]
      have h := congrFun (congrFun hSq b₂) b₁
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h.symm
    have hEq : (∑ i : Qubit, ∑ j : Qubit, star (x i) * Y₂ i j * x j) =
        ∑ k : Qubit, ∑ p : Path, ∑ q : Path,
          star (x p.1 * sp.P₂ p.2 k) * ctx.ω.matrix p q * (x q.1 * sp.P₂ q.2 k) := by
      simp only [Fintype.sum_prod_type, Y₂, sliceA_r3]
      calc ∑ a₁ : Qubit, ∑ a₂ : Qubit, star (x a₁) *
              (∑ b₁ : Qubit, ∑ b₂ : Qubit, ctx.ω.matrix (a₁, b₁) (a₂, b₂) * sp.P₂ b₂ b₁) * x a₂
          = ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit, ∑ k : Qubit,
              star (x a₁ * sp.P₂ b₁ k) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) * (x a₂ * sp.P₂ b₂ k) := by
              apply Finset.sum_congr rfl; intro a₁ _
              apply Finset.sum_congr rfl; intro a₂ _
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₁ _
              rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro b₂ _
              rw [hP2_entry b₁ b₂, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro k _
              rw [star_mul']; ring
        _ = ∑ k : Qubit, ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ a₂ : Qubit, ∑ b₂ : Qubit,
              star (x a₁ * sp.P₂ b₁ k) * ctx.ω.matrix (a₁, b₁) (a₂, b₂) * (x a₂ * sp.P₂ b₂ k) := by
              simp only [Fin.sum_univ_two]; ring
    rw [hEq, Complex.re_sum]
    apply Finset.sum_nonneg; intro k _
    let v : Path →₀ ℂ := Finsupp.onFinset Finset.univ (fun p => x p.1 * sp.P₂ p.2 k) (fun _ _ => Finset.mem_univ _)
    have hPos := ctx.ω.positive.2 v
    have hSum : (v.sum fun i xi => v.sum fun j xj => star xi * ctx.ω.matrix i j * xj) =
        ∑ p : Path, ∑ q : Path, star (x p.1 * sp.P₂ p.2 k) * ctx.ω.matrix p q * (x q.1 * sp.P₂ q.2 k) := by
      rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
      apply Finset.sum_congr rfl; intro p _
      rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
      apply Finset.sum_congr rfl; intro q _
      simp [v, Finsupp.onFinset_apply]
    rw [← hSum]
    simpa using (Complex.le_def.mp hPos).1
  -- Evaluate `hY2_quad` at `x = ![(μ₂/2 : ℂ), -(Y₂ 1 0)]`!
  -- `xᴴ Y₂ x = (μ₂/2) * ((μ₂/2)^2 - |Y₂ 1 0|^2) ≥ 0`!
  let x : Qubit → ℂ := ![((sp.μ₂ / 2 : ℝ) : ℂ), -(Y₂ 1 0)]
  have hQ := hY2_quad x
  have hY2_01 : Y₂ 0 1 = star (Y₂ 1 0) := (congrFun (congrFun hDec.2.1.eq 0) 1).symm
  have hEval : (∑ i : Qubit, ∑ j : Qubit, star (x i) * Y₂ i j * x j) =
      (((sp.μ₂ / 2) * ((sp.μ₂ / 2) ^ 2 - Complex.normSq (Y₂ 1 0)) : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, hDec.2.2.2.2.2.1,
      hDec.2.2.2.2.2.2.1, hY2_01]
    have hSr : star ((sp.μ₂ / 2 : ℝ) : ℂ) = ((sp.μ₂ / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hN : star (Y₂ 1 0) * Y₂ 1 0 = (Complex.normSq (Y₂ 1 0) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hSr, star_neg]
    push_cast
    linear_combination -((sp.μ₂ : ℂ) / 2) * hN
  rw [hEval, Complex.ofReal_re] at hQ
  have hEqY : Complex.normSq (Y₂ 1 0) = Complex.normSq (Y₁ 1 0) := by
    rw [hDec.2.2.2.2.2.2.2.2, Complex.normSq_neg]
  rw [← hEqY]
  have hPos2 : 0 < sp.μ₂ / 2 := by linarith [sp.hμ₂_pos]
  nlinarith

/-! ### Part 7: Elementary Trace-2 Projector ONB & Good4 / `Hnorm` / `B₀` Helpers -/

omit [DecidableEq B] [Nonempty B] in
/-- Elementary 1-vector extraction from any nonzero Hermitian projector `P : CMatrix M M`:
if `Pᴴ = P`, `P * P = P`, `P.trace = n` (`n = 1 ∨ n = 2`), there exists a unit vector `e : M → ℂ`
with `P *ᵥ e = e` (and if `n = 1`, `P i j = e i * star (e j)`). -/
lemma herm_proj_extract_unit_vec (P : CMatrix M M) (hH : P.IsHermitian) (hSq : P * P = P)
    (hNe : P ≠ 0) :
    ∃ e : M → ℂ, (∑ i : M, Complex.normSq (e i) = 1) ∧ P.mulVec e = e ∧
      (P.trace = 1 → ∀ i j, P i j = e i * star (e j)) := by
  have hExDiag : ∃ k : M, 0 < (P k k).re := by
    by_contra hAll; push_neg at hAll
    apply hNe; ext i j
    have hSum0 : ∑ m : M, Complex.normSq (P m j) = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hSq j) j)
      rw [Matrix.mul_apply, Complex.re_sum] at h
      have hNN : 0 ≤ ∑ m : M, Complex.normSq (P m j) := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
      have hEq : ∑ m : M, Complex.normSq (P m j) = (P j j).re := by
        rw [← h]; apply Finset.sum_congr rfl; intro m _
        have hSym : P j m = star (P m j) := (congrFun (congrFun hH.eq j) m).symm
        rw [hSym, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      linarith [hAll j]
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hSum0 i (Finset.mem_univ i))
  obtain ⟨k, hkPos⟩ := hExDiag
  let r : ℝ := Real.sqrt (P k k).re
  have hrPos : 0 < r := Real.sqrt_pos.mpr hkPos
  have hrSq : r ^ 2 = (P k k).re := Real.sq_sqrt hkPos.le
  let e : M → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * P i k
  have hColSq : ∑ i : M, Complex.normSq (P i k) = (P k k).re := by
    have h := congrArg Complex.re (congrFun (congrFun hSq k) k)
    rw [Matrix.mul_apply, Complex.re_sum] at h
    rw [← h]; apply Finset.sum_congr rfl; intro i _
    have hSym : P k i = star (P i k) := (congrFun (congrFun hH.eq k) i).symm
    rw [hSym, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have heNorm : ∑ i : M, Complex.normSq (e i) = 1 := by
    simp only [e, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, hColSq, ← hrSq]
    field_simp [ne_of_gt hrPos]
  have heEig : P.mulVec e = e := by
    ext i; simp only [Matrix.mulVec, dotProduct, e]
    calc ∑ j : M, P i j * (((r⁻¹ : ℝ) : ℂ) * P j k)
        = ((r⁻¹ : ℝ) : ℂ) * ∑ j : M, P i j * P j k := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = ((r⁻¹ : ℝ) : ℂ) * (P * P) i k := rfl
      _ = ((r⁻¹ : ℝ) : ℂ) * P i k := by rw [hSq]
  refine ⟨e, heNorm, heEig, fun hTr1 => ?_⟩
  let E : CMatrix M M := fun i j => e i * star (e j)
  let Q : CMatrix M M := P - E
  have hEH : E.IsHermitian := by
    ext i j; simp only [E, Matrix.conjTranspose_apply, star_mul', star_star, mul_comm]
  have hQH : Q.IsHermitian := hH.sub hEH
  have hPE : E * P = E := by
    ext i j; simp only [Matrix.mul_apply, E]
    calc ∑ m : M, e i * star (e m) * P m j
        = e i * star (∑ m : M, P j m * e m) := by
            rw [star_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
            have hPm : star (P j m) = P m j := congrFun (congrFun hH.eq m) j
            calc e i * star (e m) * P m j = e i * (star (e m) * star (P j m)) := by rw [hPm]; ring
              _ = e i * star (P j m * e m) := by rw [← star_mul', mul_comm (e m)]
      _ = e i * star (P.mulVec e j) := rfl
      _ = e i * star (e j) := by rw [heEig]
  have hEP : P * E = E := by
    ext i j; simp only [Matrix.mul_apply, E]
    calc ∑ m : M, P i m * (e m * star (e j))
        = (∑ m : M, P i m * e m) * star (e j) := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
      _ = P.mulVec e i * star (e j) := rfl
      _ = e i * star (e j) := by rw [heEig]
  have hEsq : E * E = E := by
    ext i j; simp only [Matrix.mul_apply, E]
    calc ∑ m : M, e i * star (e m) * (e m * star (e j))
        = e i * (∑ m : M, (Complex.normSq (e m) : ℂ)) * star (e j) := by
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _
            have hc : e m * star (e m) = (Complex.normSq (e m) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
            rw [← hc]; ring
      _ = e i * star (e j) := by
            have h1 : (∑ m : M, (Complex.normSq (e m) : ℂ)) = 1 := by exact_mod_cast heNorm
            rw [h1, mul_one]
  have hQsq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hSq, hPE, hEP, hEsq]; abel
  have hQtr : Q.trace = 0 := by
    have hEtr : E.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, E]
      have h1 : (∑ m : M, e m * star (e m)) = ∑ m : M, (Complex.normSq (e m) : ℂ) := by
        apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, Complex.mul_conj]
      rw [h1]; exact_mod_cast heNorm
    simp only [Q, Matrix.trace_sub, hTr1, hEtr, sub_self]
  have hQ0 : Q = 0 := by
    have hSum0 : ∑ i : M, ∑ j : M, Complex.normSq (Q i j) = 0 := by
      have h := congrArg Complex.re hQtr
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.zero_re] at h
      rw [← h]; apply Finset.sum_congr rfl; intro i _
      have hSqI := congrArg Complex.re (congrFun (congrFun hQsq i) i)
      rw [Matrix.mul_apply, Complex.re_sum] at hSqI
      rw [← hSqI]; apply Finset.sum_congr rfl; intro j _
      have hSym : Q j i = star (Q i j) := (congrFun (congrFun hQH.eq j) i).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp
      hSum0 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j))
  intro i j
  have h := congrFun (congrFun hQ0 i) j
  simp only [Q, E, Matrix.sub_apply, Matrix.zero_apply] at h
  exact sub_eq_zero.mp h

omit [DecidableEq B] [Nonempty B] in
/-- Elementary ONB extraction from any trace-2 Hermitian projector `P : CMatrix M M`. -/
lemma herm_proj_trace2_ONB (P : CMatrix M M) (hH : P.IsHermitian) (hSq : P * P = P)
    (hTr : P.trace = 2) :
    ∃ e₀ e₁ : M → ℂ,
      (∑ i : M, Complex.normSq (e₀ i) = 1) ∧
      (∑ i : M, Complex.normSq (e₁ i) = 1) ∧
      (∑ i : M, star (e₀ i) * e₁ i = 0) ∧
      P.mulVec e₀ = e₀ ∧ P.mulVec e₁ = e₁ ∧
      ∀ i j : M, P i j = e₀ i * star (e₀ j) + e₁ i * star (e₁ j) := by
  have hNe : P ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at hTr; norm_num at hTr
  obtain ⟨e₀, he0N, he0E, _⟩ := herm_proj_extract_unit_vec P hH hSq hNe
  let E₀ : CMatrix M M := fun i j => e₀ i * star (e₀ j)
  let Q : CMatrix M M := P - E₀
  have hE0_H : E₀.IsHermitian := by
    ext i j; simp only [E₀, Matrix.conjTranspose_apply, star_mul', star_star, mul_comm]
  have hPE0 : P * E₀ = E₀ := by
    ext i j; simp only [Matrix.mul_apply, E₀]
    calc ∑ m : M, P i m * (e₀ m * star (e₀ j))
        = (P.mulVec e₀ i) * star (e₀ j) := by simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; ring
      _ = e₀ i * star (e₀ j) := by rw [he0E]
  have hE0P : E₀ * P = E₀ := by
    have h := congrArg Matrix.conjTranspose hPE0
    rwa [Matrix.conjTranspose_mul, hH.eq, hE0_H.eq] at h
  have hE0sq : E₀ * E₀ = E₀ := by
    ext i j; simp only [Matrix.mul_apply, E₀]
    calc ∑ m : M, e₀ i * star (e₀ m) * (e₀ m * star (e₀ j))
        = e₀ i * (∑ m : M, (Complex.normSq (e₀ m) : ℂ)) * star (e₀ j) := by
            rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _
            have hc : e₀ m * star (e₀ m) = (Complex.normSq (e₀ m) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
            rw [← hc]; ring
      _ = e₀ i * star (e₀ j) := by
            have h1 : (∑ m : M, (Complex.normSq (e₀ m) : ℂ)) = 1 := by exact_mod_cast he0N
            rw [h1, mul_one]
  have hE0tr : E₀.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, E₀]
    have h1 : (∑ m : M, e₀ m * star (e₀ m)) = ∑ m : M, (Complex.normSq (e₀ m) : ℂ) := by
      apply Finset.sum_congr rfl; intro m _; rw [Complex.star_def, Complex.mul_conj]
    rw [h1]; exact_mod_cast he0N
  have hQH : Q.IsHermitian := hH.sub hE0_H
  have hQsq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hSq, hPE0, hE0P, hE0sq]; abel
  have hQtr : Q.trace = 1 := by simp only [Q, Matrix.trace_sub, hTr, hE0tr]; norm_num
  have hQne : Q ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at hQtr; norm_num at hQtr
  obtain ⟨e₁, he1N, he1E, hQouter⟩ := herm_proj_extract_unit_vec Q hQH hQsq hQne
  have hQeq := hQouter hQtr
  have hE0Q : E₀ * Q = 0 := by simp only [Q, Matrix.mul_sub, hE0P, hE0sq, sub_self]
  have hOrth : ∑ i : M, star (e₀ i) * e₁ i = 0 := by
    have h0 : E₀.mulVec e₁ = 0 := by rw [← he1E, Matrix.mulVec_mulVec, hE0Q, Matrix.zero_mulVec]
    have hEx : ∃ k : M, e₀ k ≠ 0 := by
      by_contra hAll; push_neg at hAll
      have hZ : ∑ i : M, Complex.normSq (e₀ i) = 0 := Finset.sum_eq_zero (fun i _ => by rw [hAll i, map_zero])
      linarith
    obtain ⟨k, hk⟩ := hEx
    have hk0 := congrFun h0 k
    simp only [Matrix.mulVec, dotProduct, E₀, Pi.zero_apply] at hk0
    have hFac : e₀ k * (∑ i : M, star (e₀ i) * e₁ i) = 0 := by
      rw [Finset.mul_sum]; convert hk0 using 2; ring
    exact (mul_eq_zero.mp hFac).resolve_left hk
  have he1P : P.mulVec e₁ = e₁ := by
    have hPQ : P * Q = Q := by simp only [Q, Matrix.mul_sub, hSq, hPE0]
    rw [← he1E, Matrix.mulVec_mulVec, hPQ]
  refine ⟨e₀, e₁, he0N, he1N, hOrth, he0E, he1P, fun i j => ?_⟩
  have h := hQeq i j
  simp only [Q, E₀, Matrix.sub_apply] at h
  linear_combination h

/-- `Good4` preservation of `(Hnorm H κ₀ S)² = P_S` across all large components and weight-`w` matchings. -/
lemma r3_g16_Hnorm_sq_good4
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (S : Finset M) (hS : Good4 H hH (largeWeight H hH c r0) S) :
    Hnorm H κ₀ S * Hnorm H κ₀ S = mediatorSupportProj S := by
  have hκ₀_ne : κ₀ ≠ 0 := by intro h0; rw [h0] at hκ₀_sq; norm_num at hκ₀_sq
  rcases hS with ⟨d, hd, rfl⟩ | ⟨x₁, y₁, x₂, y₂, hE1, hE2, hNeComp, rfl⟩
  · -- Large component `d`: use `r3_g16_comp_structure` on `g`!
    obtain ⟨_, _, θ, _, _, _, _, _, hθ, _, _, _, _, _, _, _, hSrc, _, _, _, _, _, _, _, _, _, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG
    rw [component_projection_eq H hH d] at hSrc
    have hKc_eq : (fun i j => if compOf H hH i = d ∧ compOf H hH j = d then ((θ / 2 : ℝ) : ℂ) * H i j else 0) =
        Hnorm H (θ / 2) (compSet H hH d) := by
      ext i j; simp [Hnorm, compSet]
    rw [hKc_eq] at hSrc
    -- Also `((θ / 2 : ℂ) ^ 2) = (κ₀ : ℂ) ^ 2`! Wait: check `((θ / 2)^2) * largeWeight d r_d = 1`
    -- and `(F_g.cK e3Vec / 2)^2 * largeWeight d r_d = 1` AND `(F_g.cK e3Vec / 2)^2 * largeWeight c r0 = 1`!
    obtain ⟨r_d, hrd⟩ := compSet_nonempty H hH d
    have hSq_d := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r_d hrd g hg hG
    have hSq_c := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
    dsimp only at hSq_d hSq_c
    have hW_eq : largeWeight H hH d r_d = largeWeight H hH c r0 := by
      have hcK_ne : (((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK e3Vec / 2 : ℝ) : ℂ) ^ 2 ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hSq_c; exact zero_ne_one hSq_c
      exact mul_left_cancel₀ hcK_ne (hSq_d.trans hSq_c.symm)
    have hθ_sq : (((θ / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH d r_d = 1 := by
      have h := congrFun (congrFun hSrc r_d) r_d
      rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hrd] at h
      have hLHS : ∑ k : M, Hnorm H (θ / 2) (compSet H hH d) r_d k * Hnorm H (θ / 2) (compSet H hH d) k r_d =
          (((θ / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH d r_d := by
        rw [largeWeight, sq, sq, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        have hM1 : (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) r_d k =
            if k ∈ compSet H hH d then H r_d k else 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · rw [Matrix.mul_apply, Finset.sum_eq_single r_d]
            · simp [mediatorSupportProj, hrd]
            · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm ht)]
            · simp
          · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ ht]
          · simp
        have hM2 : (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) k r_d =
            if k ∈ compSet H hH d then H k r_d else 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r_d]
          · rw [Matrix.mul_apply, Finset.sum_eq_single k]
            · simp [mediatorSupportProj, hrd]
            · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm ht)]
            · simp
          · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ ht]
          · simp
        rw [hM1, hM2]
        by_cases hk : k ∈ compSet H hH d <;> simp [Hnorm, hrd, hk]; ring
      rw [← hLHS]; exact h
    rw [hW_eq] at hθ_sq
    have hW_ne : largeWeight H hH c r0 ≠ 0 := by intro hz; rw [hz, mul_zero] at hκ₀_sq; exact zero_ne_one hκ₀_sq
    have hSqEq : ((κ₀ : ℂ) ^ 2) = ((θ / 2 : ℝ) : ℂ) ^ 2 := mul_right_cancel₀ hW_ne (hκ₀_sq.trans hθ_sq.symm)
    have hRatio : (κ₀ : ℂ) = ((θ / 2 : ℝ) : ℂ) ∨ (κ₀ : ℂ) = -((θ / 2 : ℝ) : ℂ) := sq_eq_sq_iff_eq_or_eq_neg.mp hSqEq
    have hScale : Hnorm H κ₀ (compSet H hH d) = (if (κ₀ : ℂ) = ((θ / 2 : ℝ) : ℂ) then (1 : ℂ) else -1) •
        Hnorm H (θ / 2) (compSet H hH d) := by
      ext i j; simp only [Hnorm, Matrix.smul_apply, smul_eq_mul]
      rcases hRatio with h | h
      · rw [if_pos h, h]; split_ifs <;> ring
      · by_cases hEq : (κ₀ : ℂ) = ((θ / 2 : ℝ) : ℂ)
        · rw [if_pos hEq, hEq]; split_ifs <;> ring
        · rw [if_neg hEq, h]; split_ifs <;> ring
    rw [hScale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSrc]
    split_ifs <;> simp
  · -- Matching `T = {x₁, y₁} ∪ {x₂, y₂}`!
    set E₁ : Finset M := {x₁, y₁}; set E₂ : Finset M := {x₂, y₂}; set T : Finset M := E₁ ∪ E₂
    have hxy1 : x₁ ≠ y₁ := fun h => hE1.1 (h ▸ hDiag x₁)
    have hxy2 : x₂ ≠ y₂ := fun h => hE2.1 (h ▸ hDiag x₂)
    have hDisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hz1' : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
      have hz2' : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
      exact hNeComp ((Finset.mem_filter.mp hz1').2.symm.trans (Finset.mem_filter.mp hz2').2)
    have hNoCross (a b : M) (ha : a ∈ E₁) (hb : b ∈ E₂) : H a b = 0 ∧ H b a = 0 := by
      have ha' : a ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact ha
      have hb' : b ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hb
      have hNe : compOf H hH a ≠ compOf H hH b := by
        rw [(Finset.mem_filter.mp ha').2, (Finset.mem_filter.mp hb').2]; exact hNeComp
      exact ⟨H_eq_zero_across_comp H hH hNe, H_eq_zero_across_comp H hH hNe.symm⟩
    ext i j
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply]
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [Finset.sum_union hDisjE, Finset.sum_pair hxy1, Finset.sum_pair hxy2]
          rcases Finset.mem_union.mp hi with hi1 | hi2 <;> rcases Finset.mem_union.mp hj with hj1 | hj2
          · have hi1' : i = x₁ ∨ i = y₁ := by simpa [E₁] using hi1
            have hj1' : j = x₁ ∨ j = y₁ := by simpa [E₁] using hj1
            rcases hi1' with hi_eq | hi_eq <;> rcases hj1' with hj_eq | hj_eq <;> rw [hi_eq, hj_eq]
            · simp [Hnorm, T, E₁, hDiag, (hNoCross x₁ x₂ (by simp [E₁]) (by simp [E₂])).1,
                (hNoCross x₁ y₂ (by simp [E₁]) (by simp [E₂])).1]
              calc (κ₀ : ℂ) * H x₁ y₁ * ((κ₀ : ℂ) * H y₁ x₁) = ((κ₀ : ℂ) ^ 2) * (H x₁ y₁ * H y₁ x₁) := by ring
                _ = 1 := by rw [hE1.2.2, hκ₀_sq]
            · simp [Hnorm, hxy1, hDiag, (hNoCross x₁ x₂ (by simp [E₁]) (by simp [E₂])).1,
                (hNoCross x₁ y₂ (by simp [E₁]) (by simp [E₂])).1]
            · simp [Hnorm, hxy1.symm, hDiag, (hNoCross y₁ x₂ (by simp [E₁]) (by simp [E₂])).1,
                (hNoCross y₁ y₂ (by simp [E₁]) (by simp [E₂])).1]
            · simp [Hnorm, T, E₁, hDiag, (hNoCross y₁ x₂ (by simp [E₁]) (by simp [E₂])).1,
                (hNoCross y₁ y₂ (by simp [E₁]) (by simp [E₂])).1]
              calc (κ₀ : ℂ) * H y₁ x₁ * ((κ₀ : ℂ) * H x₁ y₁) = ((κ₀ : ℂ) ^ 2) * (H x₁ y₁ * H y₁ x₁) := by ring
                _ = 1 := by rw [hE1.2.2, hκ₀_sq]
          · have hij : i ≠ j := fun h => Finset.disjoint_left.mp hDisjE hi1 (h ▸ hj2)
            rw [if_neg hij]
            have hCross : ∀ k ∈ T, Hnorm H κ₀ T i k * Hnorm H κ₀ T k j = 0 := fun k hk => by
              rcases Finset.mem_union.mp hk with hk1 | hk2
              · simp [Hnorm, (hNoCross k j hk1 hj2).1]
              · simp [Hnorm, (hNoCross i k hi1 hk2).1]
            simp only [hCross x₁ (by simp [T, E₁]), hCross y₁ (by simp [T, E₁]), hCross x₂ (by simp [T, E₂]),
              hCross y₂ (by simp [T, E₂]), add_zero]
          · have hij : i ≠ j := fun h => Finset.disjoint_left.mp hDisjE hj1 (h ▸ hi2)
            rw [if_neg hij]
            have hCross : ∀ k ∈ T, Hnorm H κ₀ T i k * Hnorm H κ₀ T k j = 0 := fun k hk => by
              rcases Finset.mem_union.mp hk with hk1 | hk2
              · simp [Hnorm, (hNoCross k i hk1 hi2).2]
              · simp [Hnorm, (hNoCross j k hj1 hk2).2]
            simp only [hCross x₁ (by simp [T, E₁]), hCross y₁ (by simp [T, E₁]), hCross x₂ (by simp [T, E₂]),
              hCross y₂ (by simp [T, E₂]), add_zero]
          · have hi2' : i = x₂ ∨ i = y₂ := by simpa [E₂] using hi2
            have hj2' : j = x₂ ∨ j = y₂ := by simpa [E₂] using hj2
            rcases hi2' with hi_eq | hi_eq <;> rcases hj2' with hj_eq | hj_eq <;> rw [hi_eq, hj_eq]
            · simp [Hnorm, T, E₂, hDiag, (hNoCross x₁ x₂ (by simp [E₁]) (by simp [E₂])).2,
                (hNoCross y₁ x₂ (by simp [E₁]) (by simp [E₂])).2]
              calc (κ₀ : ℂ) * H x₂ y₂ * ((κ₀ : ℂ) * H y₂ x₂) = ((κ₀ : ℂ) ^ 2) * (H x₂ y₂ * H y₂ x₂) := by ring
                _ = 1 := by rw [hE2.2.2, hκ₀_sq]
            · simp [Hnorm, hxy2, hDiag, (hNoCross x₁ x₂ (by simp [E₁]) (by simp [E₂])).2,
                (hNoCross y₁ x₂ (by simp [E₁]) (by simp [E₂])).2]
            · simp [Hnorm, hxy2.symm, hDiag, (hNoCross x₁ y₂ (by simp [E₁]) (by simp [E₂])).2,
                (hNoCross y₁ y₂ (by simp [E₁]) (by simp [E₂])).2]
            · simp [Hnorm, T, E₂, hDiag, (hNoCross x₁ y₂ (by simp [E₁]) (by simp [E₂])).2,
                (hNoCross y₁ y₂ (by simp [E₁]) (by simp [E₂])).2]
              calc (κ₀ : ℂ) * H y₂ x₂ * ((κ₀ : ℂ) * H x₂ y₂) = ((κ₀ : ℂ) ^ 2) * (H x₂ y₂ * H y₂ x₂) := by ring
                _ = 1 := by rw [hE2.2.2, hκ₀_sq]
        · intro k _ hk; simp [Hnorm, hk]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [if_neg hij]; exact Finset.sum_eq_zero (fun k _ => by simp [Hnorm, hj])
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_neg hi]; exact Finset.sum_eq_zero (fun k _ => by simp [Hnorm, hi])
      · rw [if_neg hij]; exact Finset.sum_eq_zero (fun k _ => by simp [Hnorm, hi])

/-- If `U` is a 4-vertex `H`-closed set, `B₀ = (1/2) P_U (diag(DK') + cK' H) P_U` satisfies
`B₀ * B₀ = P_U`, `(cK'/2)^2 * w = 1`, AND `∀ u ∈ U, B₀ u u = 0`, then `Good4 H hH w U`
and `B₀ = s_B • Hnorm H κ₀ U` with `s_B ∈ {1, -1}`! -/
lemma r3_g16_matching_good4_of_B0_diag_zero
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (_hc : 3 ≤ (compSet H hH c).card) (r0 : M) (_hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (U : Finset M) (hUcard : U.card = 4)
    (hUclosed : ∀ m ∈ U, ∀ n ∉ U, H m n = 0)
    (DK : M → ℝ) (cK : ℝ) (hcK_sq : (((cK / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (hB0_sq :
      let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
        (Matrix.diagonal (fun i => (DK i : ℂ)) + (cK : ℂ) • H) * mediatorSupportProj U)
      B₀ * B₀ = mediatorSupportProj U)
    (hB0_diag0 : ∀ u ∈ U, DK u = 0) :
    let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
      (Matrix.diagonal (fun i => (DK i : ℂ)) + (cK : ℂ) • H) * mediatorSupportProj U)
    Good4 H hH (largeWeight H hH c r0) U ∧ ∃ s_B : ℂ, (s_B = 1 ∨ s_B = -1) ∧ B₀ = s_B • Hnorm H κ₀ U := by
  dsimp only
  set w := largeWeight H hH c r0
  set B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (DK i : ℂ)) + (cK : ℂ) • H) * mediatorSupportProj U)
  have hw_ne : w ≠ 0 := by intro hz; rw [hz, mul_zero] at hκ₀_sq; exact zero_ne_one hκ₀_sq
  have hSqEq : ((cK / 2 : ℝ) : ℂ) ^ 2 = (κ₀ : ℂ) ^ 2 := mul_right_cancel₀ hw_ne (hcK_sq.trans hκ₀_sq.symm)
  have hSign : ((cK / 2 : ℝ) : ℂ) = (κ₀ : ℂ) ∨ ((cK / 2 : ℝ) : ℂ) = -(κ₀ : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hSqEq
  let s_B : ℂ := if ((cK / 2 : ℝ) : ℂ) = (κ₀ : ℂ) then 1 else -1
  have hsB_sign : s_B = 1 ∨ s_B = -1 := by dsimp only [s_B]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hB0_eq : B₀ = s_B • Hnorm H κ₀ U := by
    ext i j
    simp only [B₀, Matrix.smul_apply, smul_eq_mul, Hnorm]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ U
        · by_cases hj : j ∈ U
          · simp only [hi, hj, and_self, if_true, one_mul, mul_one, hB0_diag0 i hi, Complex.ofReal_zero,
              ite_self, zero_add]
            dsimp only [s_B]
            rcases hSign with h | h
            · rw [if_pos h]; push_cast at h; linear_combination H i j * h
            · by_cases hEq : ((cK / 2 : ℝ) : ℂ) = (κ₀ : ℂ)
              · rw [if_pos hEq]; push_cast at hEq; linear_combination H i j * hEq
              · rw [if_neg hEq]; push_cast at h; linear_combination H i j * h
          · simp [hj]
        · simp [hi]
      · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
    · simp
  have hHnorm_sq : Hnorm H κ₀ U * Hnorm H κ₀ U = mediatorSupportProj U := by
    have hs2 : s_B * s_B = 1 := by rcases hsB_sign with h | h <;> rw [h] <;> ring
    dsimp only at hB0_sq
    change B₀ * B₀ = mediatorSupportProj U at hB0_sq
    rw [hB0_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_smul] at hB0_sq
    exact hB0_sq
  have hSubComp (u : M) (hu : u ∈ U) : compSet H hH (compOf H hH u) ⊆ U := by
    intro v hv
    have hPath := (compOf_eq_iff H hH u v).mp (Finset.mem_filter.mp hv).2.symm
    have hStay : ∀ {k : M}, Relation.ReflTransGen (graphAdj H) u k → k ∈ U := by
      intro k hP; induction hP with
      | refl => exact hu
      | @tail x y _ hxy ih => by_contra hy; exact (graphAdj_elim H hxy).2 (hUclosed x ih y hy)
    exact hStay hPath
  have hHasNbr (u : M) (hu : u ∈ U) : ∃ v ∈ U, H u v ≠ 0 := by
    by_contra hNo; push_neg at hNo
    have h := congrFun (congrFun hHnorm_sq u) u
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hu] at h
    have h0 : ∑ k : M, Hnorm H κ₀ U u k * Hnorm H κ₀ U k u = 0 :=
      Finset.sum_eq_zero (fun k _ => by by_cases hk : k ∈ U <;> simp [Hnorm, hk, hNo])
    rw [h0] at h; exact zero_ne_one h
  refine ⟨?_, s_B, hsB_sign, hB0_eq⟩
  by_cases hLarge : ∃ u ∈ U, 3 ≤ (compSet H hH (compOf H hH u)).card
  · obtain ⟨u, hu, huGe3⟩ := hLarge
    have hFour := (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice (compOf H hH u) huGe3 g hg hG).1
    exact Or.inl ⟨compOf H hH u, huGe3, (Finset.eq_of_subset_of_card_le (hSubComp u hu) (by omega)).symm⟩
  · push_neg at hLarge
    have hPair (u : M) (hu : u ∈ U) : ∃ v ∈ U, EdgePair H hH w u v := by
      obtain ⟨v, hv, huv⟩ := hHasNbr u hu
      have hne : u ≠ v := fun h => huv (h ▸ hDiag u)
      have hSame : compOf H hH u = compOf H hH v :=
        (compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨hne, huv⟩)
      have hSub2 : ({u, v} : Finset M) ⊆ compSet H hH (compOf H hH u) := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [compSet]
        · rw [Finset.mem_singleton.mp hz']; simp [compSet, hSame.symm]
      have hEq2 : compSet H hH (compOf H hH u) = {u, v} :=
        (Finset.eq_of_subset_of_card_le hSub2 (by rw [Finset.card_pair hne]; have := hLarge u hu; omega)).symm
      have hSqU := congrFun (congrFun hHnorm_sq u) u
      rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hu, Finset.sum_eq_single v] at hSqU
      · simp only [Hnorm, hu, hv, and_self, if_true] at hSqU
        have hProd : ((κ₀ : ℂ) ^ 2) * (H u v * H v u) = 1 := by linear_combination hSqU
        have hκ2_ne : (κ₀ : ℂ) ^ 2 ≠ 0 := by intro hz; rw [hz, zero_mul] at hκ₀_sq; exact zero_ne_one hκ₀_sq
        exact ⟨v, hv, huv, hEq2, mul_left_cancel₀ hκ2_ne (hProd.trans hκ₀_sq.symm)⟩
      · intro k _ hkv
        have hHuk : H u k = 0 := by
          by_cases hku : k = u
          · rw [hku]; exact hDiag u
          · apply H_eq_zero_across_comp H hH
            intro hEq
            have hkC : k ∈ compSet H hH (compOf H hH u) := by simp [compSet, hEq.symm]
            rw [hEq2] at hkC; simp [hku, hkv] at hkC
        simp [Hnorm, hHuk]
      · simp
    obtain ⟨x₁, hx1⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨y₁, hy1, hE1⟩ := hPair x₁ hx1
    have hxy1 : x₁ ≠ y₁ := fun h => hE1.1 (h ▸ hDiag x₁)
    have hNotSub : ¬ U ⊆ compSet H hH (compOf H hH x₁) := fun hSub => by
      have hLe := Finset.card_le_card hSub; rw [hE1.2.1, Finset.card_pair hxy1, hUcard] at hLe; omega
    obtain ⟨x₂, hx2, hx2Not⟩ := Finset.not_subset.mp hNotSub
    have hNeComp : compOf H hH x₁ ≠ compOf H hH x₂ := fun hEq => hx2Not (by simp [compSet, hEq.symm])
    obtain ⟨y₂, hy2, hE2⟩ := hPair x₂ hx2
    have hxy2 : x₂ ≠ y₂ := fun h => hE2.1 (h ▸ hDiag x₂)
    have hDisj : Disjoint (compSet H hH (compOf H hH x₁)) (compSet H hH (compOf H hH x₂)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact hNeComp ((Finset.mem_filter.mp hz1).2.symm.trans (Finset.mem_filter.mp hz2).2)
    have hUeq : compSet H hH (compOf H hH x₁) ∪ compSet H hH (compOf H hH x₂) = U :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset (hSubComp x₁ hx1) (hSubComp x₂ hx2))
        (by rw [Finset.card_union_of_disjoint hDisj, hE1.2.1, hE2.2.1, Finset.card_pair hxy1,
          Finset.card_pair hxy2, hUcard])
    exact Or.inr ⟨x₁, y₁, x₂, y₂, hE1, hE2, hNeComp, by rw [← hE1.2.1, ← hE2.2.1, hUeq]⟩

/-- G16 Alice gate transport on any large component `d` (`3 ≤ (compSet d).card`):
returns `T` with `Good4 H hH w T`, `a * Qproj (compSet d) * aᴴ = Qproj T`,
and exact signed `Z_A ↔ Hnorm` swap with signs `s₁, s₂ ∈ {1, -1}`! -/
lemma r3_g16_large_gate_transport
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1) :
    ∃ (T : Finset M) (s₁ s₂ : ℂ),
      Good4 H hH (largeWeight H hH c r0) T ∧
      (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
      a * Qproj (compSet H hH d) * aᴴ = Qproj T ∧
      a * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) * aᴴ = s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ T) ∧
      a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH d)) * aᴴ = s₂ • (pauliZ ⊗ₖ mediatorSupportProj T) := by
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  obtain ⟨r_d, hrd⟩ := compSet_nonempty H hH d
  -- First show `largeWeight H hH d r_d = largeWeight H hH c r0`!
  have hSq_d := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr d hd r_d hrd g hg hG
  have hSq_c := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 g hg hG
  dsimp only at hSq_d hSq_c
  have hW_eq : largeWeight H hH d r_d = largeWeight H hH c r0 := by
    have hcK_ne : (((r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1.cK e3Vec / 2 : ℝ) : ℂ) ^ 2 ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hSq_c; exact zero_ne_one hSq_c
    exact mul_left_cancel₀ hcK_ne (hSq_d.trans hSq_c.symm)
  obtain ⟨T_img, hMove_img, hShape_img⟩ := g16_image_shape ctx H hH hDiag hNe hKern hSlice hr d hd r_d hrd a ha hA
  have hGood_img : Good4 H hH (largeWeight H hH c r0) T_img := by
    rcases hShape_img with hL | hM
    · exact Or.inl hL
    · have hM' : Matching H hH (largeWeight H hH d r_d) T_img := hM
      rw [hW_eq] at hM'
      exact Or.inr hM'
  obtain ⟨_, _, θ, φ, ε_fwd, ε_inv, T, _, hθ, hφ, hAbs, hεf, hεi, _, _, _, hSrc, _, hMove, hFwdL, _, hInvL, _, _, _, _, _, _, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd a ha hA
  have hPT_def : (Matrix.diagonal fun k => if k ∈ T then (1 : ℂ) else 0) = mediatorSupportProj T := rfl
  rw [component_projection_eq H hH d] at hMove hSrc hFwdL
  rw [hPT_def] at hMove hInvL
  have hTeq : T = T_img := by
    have h1 : Qproj T = Qproj T_img := hMove.symm.trans hMove_img
    ext m; have hm := congrFun (congrFun h1 (0, m)) (0, m)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mediatorSupportProj, Matrix.diagonal_apply_eq] at hm
    by_cases h1m : m ∈ T <;> by_cases h2m : m ∈ T_img <;> simp [h1m, h2m] at hm ⊢
  subst hTeq
  -- Match `θ/2` and `φ/2` to `± κ₀`!
  have hKc_eq : (fun i j => if compOf H hH i = d ∧ compOf H hH j = d then ((θ / 2 : ℝ) : ℂ) * H i j else 0) =
      Hnorm H (θ / 2) (compSet H hH d) := by ext i j; simp [Hnorm, compSet]
  have hJ3_eq : (Matrix.of fun m n => if m ∈ T ∧ n ∈ T then ((φ / 2 : ℝ) : ℂ) * H m n else 0) =
      Hnorm H (φ / 2) T := by ext i j; simp [Hnorm]
  rw [hKc_eq] at hSrc hFwdL
  rw [hJ3_eq] at hInvL
  have hθ_sq : (((θ / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := by
    rw [← hW_eq]
    have h := congrFun (congrFun hSrc r_d) r_d
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hrd] at h
    have hLHS : ∑ k : M, Hnorm H (θ / 2) (compSet H hH d) r_d k * Hnorm H (θ / 2) (compSet H hH d) k r_d =
        (((θ / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH d r_d := by
      rw [largeWeight, sq, sq, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hM1 : (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) r_d k =
          if k ∈ compSet H hH d then H r_d k else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · rw [Matrix.mul_apply, Finset.sum_eq_single r_d]
          · simp [mediatorSupportProj, hrd]
          · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm ht)]
          · simp
        · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ ht]
        · simp
      have hM2 : (mediatorSupportProj (compSet H hH d) * H * mediatorSupportProj (compSet H hH d)) k r_d =
          if k ∈ compSet H hH d then H k r_d else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single r_d]
        · rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [mediatorSupportProj, hrd]
          · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm ht)]
          · simp
        · intro t _ ht; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ ht]
        · simp
      rw [hM1, hM2]
      by_cases hk : k ∈ compSet H hH d <;> simp [Hnorm, hrd, hk]; ring
    rw [← hLHS]; exact h
  have hφ_sq : (((φ / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := by
    have hEq2 : ((φ / 2 : ℝ) : ℂ) ^ 2 = ((θ / 2 : ℝ) : ℂ) ^ 2 := by
      rcases abs_eq_abs.mp hAbs with heq | heq
      · simp [heq]
      · rw [heq]; push_cast; ring
    rw [hEq2]; exact hθ_sq
  have hw_ne : largeWeight H hH c r0 ≠ 0 := by intro hz; rw [hz, mul_zero] at hκ₀_sq; exact zero_ne_one hκ₀_sq
  have hRatio_θ : ((θ / 2 : ℝ) : ℂ) = (κ₀ : ℂ) ∨ ((θ / 2 : ℝ) : ℂ) = -(κ₀ : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hw_ne (hθ_sq.trans hκ₀_sq.symm))
  have hRatio_φ : ((φ / 2 : ℝ) : ℂ) = (κ₀ : ℂ) ∨ ((φ / 2 : ℝ) : ℂ) = -(κ₀ : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hw_ne (hφ_sq.trans hκ₀_sq.symm))
  let s_θ : ℂ := if ((θ / 2 : ℝ) : ℂ) = (κ₀ : ℂ) then 1 else -1
  let s_φ : ℂ := if ((φ / 2 : ℝ) : ℂ) = (κ₀ : ℂ) then 1 else -1
  have hsθ : s_θ = 1 ∨ s_θ = -1 := by dsimp only [s_θ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsφ : s_φ = 1 ∨ s_φ = -1 := by dsimp only [s_φ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hH_θ : Hnorm H (θ / 2) (compSet H hH d) = s_θ • Hnorm H κ₀ (compSet H hH d) := by
    ext i j; simp only [Hnorm, Matrix.smul_apply, smul_eq_mul]; dsimp only [s_θ]
    rcases hRatio_θ with h | h
    · rw [if_pos h, h]; split_ifs <;> ring
    · by_cases hEq : ((θ / 2 : ℝ) : ℂ) = (κ₀ : ℂ)
      · rw [if_pos hEq, hEq]; split_ifs <;> ring
      · rw [if_neg hEq, h]; split_ifs <;> ring
  have hH_φ : Hnorm H (φ / 2) T = s_φ • Hnorm H κ₀ T := by
    ext i j; simp only [Hnorm, Matrix.smul_apply, smul_eq_mul]; dsimp only [s_φ]
    rcases hRatio_φ with h | h
    · rw [if_pos h, h]; split_ifs <;> ring
    · by_cases hEq : ((φ / 2 : ℝ) : ℂ) = (κ₀ : ℂ)
      · rw [if_pos hEq, hEq]; split_ifs <;> ring
      · rw [if_neg hEq, h]; split_ifs <;> ring
  -- Now derive the two conjugation identities!
  have hZ_to_H : a * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) * aᴴ =
      ((ε_inv : ℂ) * s_φ) • ((1 : QMat) ⊗ₖ Hnorm H κ₀ T) := by
    have h1 : Qproj T * (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) =
        a * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH d)) * aᴴ := by
      rw [← hMove]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
      rw [← Matrix.mul_assoc (Qproj (compSet H hH d)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hInvL, hH_φ, Matrix.kronecker_smul, smul_smul]
  have hH_to_Z : a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH d)) * aᴴ =
      ((ε_fwd : ℂ) * s_θ) • (pauliZ ⊗ₖ mediatorSupportProj T) := by
    have h2 : a * (Qproj (compSet H hH d) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ =
        pauliZ ⊗ₖ mediatorSupportProj T := by
      have hL : a * (Qproj (compSet H hH d) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) * aᴴ =
          Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
        rw [← hMove]; simp only [Matrix.mul_assoc, haR, Matrix.mul_one]
      rw [hL, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hFwdL, hH_θ, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul, Matrix.smul_mul] at h2
    have hSignSq : ((ε_fwd : ℂ) * s_θ) * ((ε_fwd : ℂ) * s_θ) = 1 := by
      rcases hεf with h1 | h1 <;> rcases hsθ with h2 | h2 <;> simp [h1, h2]
    calc a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH d)) * aᴴ
        = ((ε_fwd : ℂ) * s_θ) • (((ε_fwd : ℂ) * s_θ) • (a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH d)) * aᴴ)) := by
            rw [smul_smul, hSignSq, one_smul]
      _ = ((ε_fwd : ℂ) * s_θ) • (pauliZ ⊗ₖ mediatorSupportProj T) := by rw [h2]
  refine ⟨T, (ε_inv : ℂ) * s_φ, (ε_fwd : ℂ) * s_θ, hGood_img, ?_, ?_, hMove, hZ_to_H, hH_to_Z⟩
  · rcases hεi with h1 | h1 <;> rcases hsφ with h2 | h2 <;> simp [h1, h2]
  · rcases hεf with h1 | h1 <;> rcases hsθ with h2 | h2 <;> simp [h1, h2]

omit [Nonempty B] in
/-- Explicit unit `+1`-eigenvector `e_plus` of `Hnorm H c' {x, y}` on any weight-`w` edge pair `{x, y}`
with `(c' : ℂ)^2 * w = 1`: `e_plus x = 1/√2`, `e_plus y = ((c' : ℂ) * H y x) / √2`, `0` elsewhere! -/
lemma r3_g16_edge_ket_extract
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (w : ℂ) (x y : M) (hE : EdgePair H hH w x y)
    (c' : ℝ) (hc'_sq : ((c' : ℂ) ^ 2) * w = 1) :
    ∃ e : M → ℂ,
      (∀ m, m ≠ x → m ≠ y → e m = 0) ∧
      (∑ m : M, Complex.normSq (e m) = 1) ∧
      (Hnorm H c' ({x, y} : Finset M)).mulVec e = e := by
  have hxy : x ≠ y := fun h => hE.1 (by rw [h]; exact hDiag y)
  have hHyx : H y x = star (H x y) := (congrFun (congrFun hH.eq y) x).symm
  have hNormSq : Complex.normSq ((c' : ℂ) * H y x) = 1 := by
    have hProd : ((c' : ℂ) * H y x) * star ((c' : ℂ) * H y x) = 1 := by
      rw [star_mul', hHyx, star_star, Complex.star_def, Complex.conj_ofReal]
      calc (c' : ℂ) * (starRingEnd ℂ) (H x y) * ((c' : ℂ) * H x y)
          = ((c' : ℂ) ^ 2) * (H x y * H y x) := by rw [hHyx, Complex.star_def]; ring
        _ = 1 := by rw [hE.2.2, hc'_sq]
    have hRe := congrArg Complex.re hProd
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hRe
    exact hRe
  let invS2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hS2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hInvSq : Complex.normSq invS2 = 1 / 2 := by
    simp only [invS2, map_inv₀, Complex.normSq_ofReal]
    rw [show (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 from Real.mul_self_sqrt (by norm_num)]
    norm_num
  let e : M → ℂ := fun m => if m = x then invS2 else if m = y then invS2 * ((c' : ℂ) * H y x) else 0
  refine ⟨e, fun m hmx hmy => by simp [e, hmx, hmy], ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset M))]
    · rw [Finset.sum_pair hxy]
      simp only [e, if_true, hxy.symm, if_false, map_mul, hInvSq, hNormSq]; norm_num
    · intro m _ hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [e, hm.1, hm.2]
  · ext m
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset M))]
    · rw [Finset.sum_pair hxy]
      by_cases hmx : m = x
      · subst hmx
        simp only [Hnorm, e, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true,
          hDiag, mul_zero, zero_mul, zero_add, hxy.symm, if_false]
        calc (c' : ℂ) * H m y * (invS2 * ((c' : ℂ) * H y m))
            = invS2 * (((c' : ℂ) ^ 2) * (H m y * H y m)) := by ring
          _ = invS2 := by rw [hE.2.2, hc'_sq, mul_one]
      · by_cases hmy : m = y
        · subst hmy
          simp only [Hnorm, e, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true,
            hDiag, mul_zero, zero_mul, add_zero, hxy.symm, if_false]
          ring
        · simp [Hnorm, e, hmx, hmy]
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [e, hk.1, hk.2]

/-- Bundled `B₀` pushforward for any G16 Alice gate `a` on a weight-`w` matching `T = E₁ ∪ E₂`
with `a * Qproj T * aᴴ = Qproj U`: returns `U.card = 4`, `U` `H`-closed, `s' ∈ {±1}` with
`a * (1_A ⊗ Hnorm H κ₀ T) * aᴴ = s' • (pauliZ ⊗ P_U)`, and `a * (pauliZ ⊗ P_T) * aᴴ = 1_A ⊗ B₀`
with `B₀ * B₀ = P_U`, `B₀.IsHermitian`, and `((cK'/2)^2) * w = 1`! -/
lemma r3_g16_matching_B0_push
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (κ₀ : ℝ) (hκ₀_sq : ((κ₀ : ℂ) ^ 2) * largeWeight H hH c r0 = 1)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂)
    (U : Finset M)
    (hPushU : a * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * aᴴ = Qproj U) :
    let T : Finset M := ({x₁, y₁} : Finset M) ∪ {x₂, y₂}
    let ha' : localLiftA aᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
    let F' := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1
    let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
      (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) + (F'.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
    U.card = 4 ∧
    (∀ m ∈ U, ∀ n ∉ U, H m n = 0) ∧
    B₀.IsHermitian ∧ B₀ * B₀ = mediatorSupportProj U ∧
    (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH c r0 = 1 ∧
    a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ = (1 : QMat) ⊗ₖ B₀ ∧
    ∃ s' : ℂ, (s' = 1 ∨ s' = -1) ∧
      a * ((1 : QMat) ⊗ₖ Hnorm H κ₀ T) * aᴴ = s' • (pauliZ ⊗ₖ mediatorSupportProj U) := by
  dsimp only
  set E₁ : Finset M := {x₁, y₁}; set E₂ : Finset M := {x₂, y₂}; set T : Finset M := E₁ ∪ E₂
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha'
  let F' := Fpkg'.1
  let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) + (F'.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
  have hPullU : aᴴᴴ * Qproj T * aᴴ = Qproj U := by simpa only [Matrix.conjTranspose_conjTranspose] using hPushU
  have hB0_res := g16_matching_pullback_B0_eq_B1 ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
    aᴴ ha' hA' x₁ y₁ x₂ y₂ hE1 hE2 U hPullU
  dsimp only at hB0_res
  simp only [Matrix.conjTranspose_conjTranspose] at hB0_res
  have hZ_B0 : a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ = (1 : QMat) ⊗ₖ B₀ := hB0_res.1
  have hSqW : (((F'.cK e3Vec / 2 : ℝ) : ℂ) ^ 2) * largeWeight H hH c r0 = 1 :=
    r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 aᴴ ha' hA'
  have hcK'_ne : F'.cK e3Vec ≠ 0 := by intro hz; rw [hz] at hSqW; norm_num at hSqW
  have hDisjE : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hz1' : z ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hz1
    have hz2' : z ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hz2
    exact hNeComp ((Finset.mem_filter.mp hz1').2.symm.trans (Finset.mem_filter.mp hz2').2)
  have hUcard : U.card = 4 := by
    have hTcard : T.card = 4 := by
      rw [Finset.card_union_of_disjoint hDisjE,
        Finset.card_pair (fun h => hE1.1 (by rw [h]; exact hDiag y₁)),
        Finset.card_pair (fun h => hE2.1 (by rw [h]; exact hDiag y₂))]
    have hTr : (Qproj U).trace = (Qproj T).trace := by
      rw [← hPushU, Matrix.trace_mul_cycle, haL, Matrix.one_mul]
    have hTrProj (S : Finset M) : (Qproj S).trace = 2 * (S.card : ℂ) := by
      rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
      simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq,
        Finset.sum_boole, Nat.cast_ofNat]
      have hFilt : (Finset.univ.filter (fun x : M => x ∈ S)).card = S.card := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hFilt]
    rw [hTrProj U, hTrProj T] at hTr
    have hCast : (U.card : ℂ) = (T.card : ℂ) := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hTr
    have hNat : U.card = T.card := by exact_mod_cast hCast
    omega
  have hB0_herm : B₀.IsHermitian := by
    have hPU_h : (mediatorSupportProj U)ᴴ = mediatorSupportProj U := by
      ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U <;> simp [hi]
      · simp [hij, Ne.symm hij]
    rw [Matrix.IsHermitian]
    simp only [B₀, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      hPU_h, hH.eq, Matrix.mul_assoc]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    have hcK_h : star (F'.cK e3Vec : ℂ) = (F'.cK e3Vec : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hD_h : (Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)))ᴴ = Matrix.diagonal (fun i => (F'.DK e3Vec i : ℂ)) := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h12, hcK_h, hD_h]
  have hB0_sq : B₀ * B₀ = mediatorSupportProj U := by
    have hPT_sq : mediatorSupportProj T * mediatorSupportProj T = mediatorSupportProj T := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [hi]
      · simp [hij]
    have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    have hSq : ((1 : QMat) ⊗ₖ B₀) * ((1 : QMat) ⊗ₖ B₀) = Qproj U := by
      calc ((1 : QMat) ⊗ₖ B₀) * ((1 : QMat) ⊗ₖ B₀)
          = (a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ) * (a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ) := by rw [hZ_B0]
        _ = a * ((pauliZ ⊗ₖ mediatorSupportProj T) * (pauliZ ⊗ₖ mediatorSupportProj T)) * aᴴ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
        _ = a * Qproj T * aᴴ := by rw [← Matrix.mul_kronecker_mul, hZsq, hPT_sq]
        _ = Qproj U := hPushU
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul] at hSq
    ext i j; have h := congrFun (congrFun hSq (0, i)) (0, j); simpa [Matrix.kroneckerMap_apply] using h
  have hU_closed : ∀ m ∈ U, ∀ n ∉ U, H m n = 0 := by
    intro m hm n hn
    have hInter : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U = (1 : QMat) ⊗ₖ B₀ := by
      calc (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U
          = a * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T) * aᴴ := by
              rw [← hPushU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
        _ = a * (pauliZ ⊗ₖ mediatorSupportProj T) * aᴴ := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (1 : QMat) ⊗ₖ B₀ := hZ_B0
    have hEntry0 := congrFun (congrFun hInter (0, n)) (0, m)
    have hEntry1 := congrFun (congrFun hInter (1, n)) (1, m)
    have hEvalL (r : Qubit) : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj U) (r, n) (r, m) =
        (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, n) (r, m) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single m]
        · simp [mediatorSupportProj, hm, Matrix.kroneckerMap_apply]
        · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm]
        · simp
      · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
      · simp
    have hEvalR (r : Qubit) : ((1 : QMat) ⊗ₖ B₀) (r, n) (r, m) = 0 := by
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, B₀, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply, Finset.sum_eq_single m]
      · rw [Matrix.mul_apply, Finset.sum_eq_single n]
        · simp [mediatorSupportProj, hn]
        · intro k _ hkn; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkn)]
        · simp
      · intro k _ hkm; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkm]
      · simp
    rw [hEvalL 0, hEvalR 0] at hEntry0; rw [hEvalL 1, hEvalR 1] at hEntry1
    have hnm : n ≠ m := fun h => hn (h ▸ hm)
    have hA0 : Fpkg'.1.A e3Vec n m = 0 := by rw [Fpkg'.2.1 e3Vec n m, Matrix.conjTranspose_conjTranspose, pauliVec_e3]; exact hEntry0
    have hE0 : Fpkg'.1.E e3Vec n m = 0 := by rw [Fpkg'.2.2.2 e3Vec n m, Matrix.conjTranspose_conjTranspose, pauliVec_e3]; exact hEntry1
    have hK3 := congrFun (congrFun (Fpkg'.1.hK e3Vec) n) m
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE0, hA0,
      Matrix.diagonal_apply_ne _ hnm, zero_add, sub_zero, mul_zero] at hK3
    have hHnm0 : H n m = 0 := (mul_eq_zero.mp hK3.symm).resolve_left (Complex.ofReal_ne_zero.mpr hcK'_ne)
    have hSym := congrFun (congrFun hH.eq m) n; rw [Matrix.conjTranspose_apply, hHnm0, star_zero] at hSym
    exact hSym.symm
  -- Also `a * (1_A ⊗ Hnorm H κ₀ T) * aᴴ = s' • (pauliZ ⊗ P_U)` via `r3_g16_matching_P0_P1_scalar_compression` on `aᴴ`!
  obtain ⟨dec⟩ := r3_g16_matching_P0_P1_scalar_compression ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0
    aᴴ ha' hA' x₁ y₁ x₂ y₂ hE1 hE2 hNeComp
  have hP0_P1_eq_PU : dec.P₀₁ + dec.P₀₂ = mediatorSupportProj U ∧ dec.P₁₁ + dec.P₁₂ = mediatorSupportProj U := by
    constructor <;> (ext i j; have h := congrFun (congrFun hPullU (0, i)) (0, j); have h1 := congrFun (congrFun hPullU (1, i)) (1, j))
    · have hm := dec.hMatch_block 0 0 i j; rw [h] at hm; simpa [Matrix.kroneckerMap_apply] using hm.symm
    · have hm := dec.hMatch_block 1 1 i j; rw [h1] at hm; simpa [Matrix.kroneckerMap_apply] using hm.symm
  have hH_add : Hnorm H dec.c' E₁ + Hnorm H dec.c' E₂ = Hnorm H dec.c' T := by
    ext i j; simp only [Matrix.add_apply, Hnorm, T, Finset.mem_union]
    by_cases hi1 : i ∈ E₁ <;> by_cases hj1 : j ∈ E₁ <;> by_cases hi2 : i ∈ E₂ <;> by_cases hj2 : j ∈ E₂ <;>
      simp [hi1, hj1, hi2, hj2]
    all_goals try exact absurd hi2 (Finset.disjoint_left.mp hDisjE hi1)
    all_goals
      have hH0 : H i j = 0 := by
        apply H_eq_zero_across_comp H hH
        intro hEq
        first
        | (have hi' : i ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hi1
           have hj' : j ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hj2
           exact hNeComp ((Finset.mem_filter.mp hi').2.symm.trans (hEq.trans (Finset.mem_filter.mp hj').2)))
        | (have hi' : i ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hi2
           have hj' : j ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hj1
           exact hNeComp ((Finset.mem_filter.mp hj').2.symm.trans (hEq.symm.trans (Finset.mem_filter.mp hi').2)))
      simp [hH0]
  have hH_T_push : a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ = pauliZ ⊗ₖ mediatorSupportProj U := by
    have h1 := dec.hH_E1; have h2 := dec.hH_E2; simp only [Matrix.conjTranspose_conjTranspose] at h1 h2
    calc a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ
        = a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' E₁) * aᴴ + a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' E₂) * aᴴ := by
            rw [← hH_add, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      _ = (Matrix.diagonal ![1, 0] ⊗ₖ (dec.P₀₁ + dec.P₀₂)) - (Matrix.diagonal ![0, 1] ⊗ₖ (dec.P₁₁ + dec.P₁₂)) := by
            rw [h1, h2, Matrix.kronecker_add, Matrix.kronecker_add]; abel
      _ = pauliZ ⊗ₖ mediatorSupportProj U := by
            rw [hP0_P1_eq_PU.1, hP0_P1_eq_PU.2]
            ext ⟨r, i⟩ ⟨s, j⟩
            rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
              simp [pauliZ, Matrix.kroneckerMap_apply]
  -- Match `dec.c'` to `± κ₀` (using `(Hnorm H dec.c' T)² = P_T` vs `(Hnorm H κ₀ T)² = P_T`)!
  have hSq_dec : ((dec.c' : ℂ) ^ 2) * largeWeight H hH c r0 = 1 := by
    have hSqT : Hnorm H dec.c' T * Hnorm H dec.c' T = mediatorSupportProj T := by
      have hZsq : (pauliZ : QMat) * pauliZ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      have hPUsq : mediatorSupportProj U * mediatorSupportProj U = mediatorSupportProj U := by
        ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ U <;> simp [hi]
        · simp [hij]
      have h1 : a * ((1 : QMat) ⊗ₖ (Hnorm H dec.c' T * Hnorm H dec.c' T)) * aᴴ = Qproj U := by
        calc a * ((1 : QMat) ⊗ₖ (Hnorm H dec.c' T * Hnorm H dec.c' T)) * aᴴ
            = (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ) * (a * ((1 : QMat) ⊗ₖ Hnorm H dec.c' T) * aᴴ) := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul]
                rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Hnorm H dec.c' T), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          _ = (pauliZ ⊗ₖ mediatorSupportProj U) * (pauliZ ⊗ₖ mediatorSupportProj U) := by rw [hH_T_push]
          _ = Qproj U := by rw [← Matrix.mul_kronecker_mul, hZsq, hPUsq]
      have h2 : (1 : QMat) ⊗ₖ (Hnorm H dec.c' T * Hnorm H dec.c' T) = Qproj T := by
        calc _ = aᴴ * (a * ((1 : QMat) ⊗ₖ (Hnorm H dec.c' T * Hnorm H dec.c' T)) * aᴴ) * a := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
          _ = aᴴ * Qproj U * a := by rw [h1]
          _ = Qproj T := by rw [← hPushU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a, haL, Matrix.one_mul, Matrix.mul_one]
      ext i j; have h := congrFun (congrFun h2 (0, i)) (0, j); simpa [Matrix.kroneckerMap_apply] using h
    have hAt := congrFun (congrFun hSqT x₁) x₁
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos (by simp [T, E₁]),
      Finset.sum_eq_single y₁] at hAt
    · simp only [Hnorm, show x₁ ∈ T by simp [T, E₁], show y₁ ∈ T by simp [T, E₁], and_self, if_true] at hAt
      rw [← hE1.2.2]; linear_combination hAt
    · intro k _ hky
      have hHk : H x₁ k = 0 := by
        by_cases hkx : k = x₁
        · rw [hkx]; exact hDiag x₁
        · apply H_eq_zero_across_comp H hH; intro hEq
          have hkC : k ∈ compSet H hH (compOf H hH x₁) := by simp [compSet, hEq.symm]
          rw [hE1.2.1] at hkC; simp [hkx, hky] at hkC
      simp [Hnorm, hHk]
    · simp
  have hw_ne : largeWeight H hH c r0 ≠ 0 := by intro hz; rw [hz, mul_zero] at hκ₀_sq; exact zero_ne_one hκ₀_sq
  have hRatio : (κ₀ : ℂ) = (dec.c' : ℂ) ∨ (κ₀ : ℂ) = -(dec.c' : ℂ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hw_ne (hκ₀_sq.trans hSq_dec.symm))
  let s' : ℂ := if (κ₀ : ℂ) = (dec.c' : ℂ) then 1 else -1
  have hs' : s' = 1 ∨ s' = -1 := by dsimp only [s']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hH_eq : Hnorm H κ₀ T = s' • Hnorm H dec.c' T := by
    ext i j; simp only [Hnorm, Matrix.smul_apply, smul_eq_mul]; dsimp only [s']
    rcases hRatio with h | h
    · rw [if_pos h, h]; split_ifs <;> ring
    · by_cases hEq : (κ₀ : ℂ) = (dec.c' : ℂ)
      · rw [if_pos hEq, hEq]; split_ifs <;> ring
      · rw [if_neg hEq, h]; split_ifs <;> ring
  refine ⟨hUcard, hU_closed, hB0_herm, hB0_sq, hSqW, hZ_B0, s', hs', ?_⟩
  rw [hH_eq, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, hH_T_push]

end SixBirdsQGGR.Verdict.G16Cell1Dev

