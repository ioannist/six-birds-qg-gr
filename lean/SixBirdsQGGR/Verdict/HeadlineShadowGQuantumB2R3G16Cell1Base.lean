import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16TiltedStruct
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ThreeCellPartition

/-!
# Whole-Cell `G16_C1_TILTED_B` Closure for `V2.V.ROWS.Q.3.G16` (`FINITE_PARTITION_SHRUNK`: 2 → 1)

This strictly additive child module imports frozen
`HeadlineShadowGQuantumB2R3G16TiltedStruct` (Module #218) with ZERO edits to any frozen
upstream Lean file and ZERO extra axioms, discharging 100% of whole cell `G16_C1_TILTED_B`
(`hC1_TiltedB` callback of `SixBirdsQGGR.Verdict.g16_2cell_partition`) across arbitrary finite
bus `B`, arbitrary literal word `word` (`localCircuit word = ctx.T`), and arbitrary isolated-vertex
and 2-vertex-component configurations:

- **Section 0 (Shared Algebraic & Spectral Core):**
  - Connected-component scalar rigidity (`diag_comm_H_const_on_compSet`, `inL_comm_H_eq_linear`),
  - Large-component eigenvector support bound (`r3_g16_comp_eigenvector_support_ge_three`, `≥ 3` of `4`),
  - 4-line Quadratic Rigidity (`r3_g16_quad_rigidity`),
  - Normalized phase restriction `Hnorm` and `Good4` involution properties,
  - 5-line Scalar-Compression Lemma (`r3_g16_matching_P0_P1_scalar_compression`) for G16 gates on matchings,
  - Tilted-B `sliceA_r3` decomposition (`Y₁, Y₂` with `Y₁ + Y₂ = (1/2) • 1`).
- **Section 1 (Branch 1 — `Active H`-Phase-Uniform Bob, Arbitrary `iso`):**
  Closes Branch 1 of `r3_g16_tiltedB_word_bob_eigenbasis_dichotomy` with ZERO `iso` hypothesis
  via `W₃ * Wproj (compSet d) = (((1 ⊗ U_B) ⊗ 1) * localLiftA K_unif) * Wproj (compSet d)`,
  Scalar-Compression + support-size `3 + 3 > 4` (`P₀ = P₁`), `r3_g16_w3_no_disconnected_siteAB_trivial_split_uncond`,
  and `r3_g16_terminal_false_of_alice_orbit_transport`.
- **Section 2 (Branch 2 — Eigenbasis-Permuting Bob `U_b` on `Active H`):**
  Closes Branch 2 via strong induction invariant `Branch2State W S` (`Good4`, `Wproj`, Site-B
  eigenbasis transport `s_B ∈ {±1}`, and signed `{Z_A, Hnorm}` Type J / Type Z transport),
  Lemma B2-0 (`Type J` on matching forces `Y₁ 0 1 = 0`), and the Unified `W_Z`-Lift
  (`W_Z := W` for Type Z, `W_Z := W_J * localLiftA g ∈ ctx.G` for Type J) discharging both G16
  matching Step 3 (`A_U(m, m) = 0`) and all Class-D matching split subcases simultaneously,
  returning `False` through `r3_ge3_g16A_terminal_no_four_label_transport`.
- **Section 3 (Top-Level Whole-Cell Exports):**
  - `SixBirdsQGGR.Verdict.g16_cell1_close`: exact `hC1_TiltedB` callback of `g16_2cell_partition`
    with ZERO unpaid callbacks.
  - `SixBirdsQGGR.Verdict.g16_1cell_remaining`: direct wiring into `g16_2cell_partition`,
    shrinking open cells of `G16_BOB_SLICE_2CELL_V1` from `2` to `1`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Close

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

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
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

/-! ## Section 0: Shared Algebraic & Spectral Core -/

section CoreHelpers

omit [DecidableEq B] [Nonempty B] in
/-- A diagonal function `f : M → ℂ` satisfying `f i * H i j = H i j * f j` on a connected
component `compSet H hH d` is constant on `compSet H hH d`. -/
private lemma diag_comm_H_const_on_compSet
    (H : CMatrix M M) (hH : H.IsHermitian) (d : GraphComp H hH) (f : M → ℂ)
    (hComm : ∀ i ∈ compSet H hH d, ∀ j ∈ compSet H hH d, f i * H i j = H i j * f j)
    {x y : M} (hx : x ∈ compSet H hH d) (hy : y ∈ compSet H hH d) :
    f x = f y := by
  have hPath := (compOf_eq_iff H hH x y).mp
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hAux : ∀ {z : M}, Relation.ReflTransGen (graphAdj H) x z → z ∈ compSet H hH d ∧ f x = f z := by
    intro z hP
    induction hP with
    | refl => exact ⟨hx, rfl⟩
    | @tail p q _ hpq ih =>
      have hHpq : H p q ≠ 0 := (graphAdj_elim H hpq).2
      have hq : q ∈ compSet H hH d := by
        show q ∈ Finset.univ.filter (fun i => compOf H hH i = d)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH p q).mpr (Relation.ReflTransGen.single hpq)).symm.trans
          (Finset.mem_filter.mp ih.1).2⟩
      have hEq := hComm p ih.1 q hq
      have hfpq : f p = f q := mul_right_cancel₀ hHpq (by rw [hEq, mul_comm])
      exact ⟨hq, ih.2.trans hfpq⟩
  exact (hAux hPath).2

omit [Nonempty B] in
/-- Any matrix `A` on `M` whose restriction to `compSet H hH d` lies in `InStrictB2L H` (i.e.,
`∀ i j ∈ compSet d, i ≠ j → A i j = lam * H i j`) and commutes with `H_d` on `compSet d` has
constant diagonal `d₀` on `compSet d`, hence equals `d₀ • P_d + lam • H_d` on `compSet d`. -/
private lemma inL_comm_H_eq_linear
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (d : GraphComp H hH) (A : CMatrix M M) (lam : ℂ)
    (hOff : ∀ i ∈ compSet H hH d, ∀ j ∈ compSet H hH d, i ≠ j → A i j = lam * H i j)
    (hComm : ∀ i ∈ compSet H hH d, ∀ j ∈ compSet H hH d,
      (∑ k ∈ compSet H hH d, A i k * H k j) = ∑ k ∈ compSet H hH d, H i k * A k j) :
    ∃ d₀ : ℂ, ∀ i ∈ compSet H hH d, ∀ j ∈ compSet H hH d,
      A i j = (if i = j then d₀ else 0) + lam * H i j := by
  obtain ⟨r0, hr0⟩ := compSet_nonempty H hH d
  refine ⟨A r0 r0, ?_⟩
  have hDiagConst : ∀ x ∈ compSet H hH d, A r0 r0 = A x x := by
    intro x hx
    apply diag_comm_H_const_on_compSet H hH d (fun i => A i i) _ hr0 hx
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [hDiag i, mul_zero, zero_mul]
    · have hC := hComm i hi j hj
      have hL : (∑ k ∈ compSet H hH d, A i k * H k j) =
          A i i * H i j + lam * ∑ k ∈ compSet H hH d, H i k * H k j := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ compSet H hH d, A i k * H k j
            = ∑ k ∈ compSet H hH d, ((if k = i then A i i else 0) * H k j + lam * (H i k * H k j)) := by
                apply Finset.sum_congr rfl; intro k hk
                by_cases hki : k = i
                · subst hki; simp [hDiag k]
                · simp [hki, hOff i hi k hk (Ne.symm hki), mul_assoc]
          _ = (∑ k ∈ compSet H hH d, (if k = i then A i i else 0) * H k j) +
              ∑ k ∈ compSet H hH d, lam * (H i k * H k j) := Finset.sum_add_distrib
          _ = A i i * H i j + ∑ k ∈ compSet H hH d, lam * (H i k * H k j) := by
                congr 1; rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki; simp [hki]
                · intro hni; exact absurd hi hni
      have hR : (∑ k ∈ compSet H hH d, H i k * A k j) =
          H i j * A j j + lam * ∑ k ∈ compSet H hH d, H i k * H k j := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ compSet H hH d, H i k * A k j
            = ∑ k ∈ compSet H hH d, (H i k * (if k = j then A j j else 0) + lam * (H i k * H k j)) := by
                apply Finset.sum_congr rfl; intro k hk
                by_cases hkj : k = j
                · subst hkj; simp [hDiag k]
                · simp [hkj, hOff k hk j hj hkj]; ring
          _ = (∑ k ∈ compSet H hH d, H i k * (if k = j then A j j else 0)) +
              ∑ k ∈ compSet H hH d, lam * (H i k * H k j) := Finset.sum_add_distrib
          _ = H i j * A j j + ∑ k ∈ compSet H hH d, lam * (H i k * H k j) := by
                congr 1; rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hkj; simp [hkj]
                · intro hnj; exact absurd hj hnj
      rw [hL, hR] at hC
      exact add_right_cancel hC
  intro i hi j hj
  by_cases hij : i = j
  · subst hij; simp [hDiag i, hDiagConst i hi]
  · simp [hij, hOff i hi j hj hij]

/-- **4-Line Quadratic Rigidity (`Lemma B2-QR`):**
If `μ₁ > μ₂ > 0`, unit pairs `(z₁, w₁)` and `(z₂, w₂)` in `ℂ²` cannot satisfy both
`μ₁ * (z₁ * w₁) + μ₂ * (z₂ * w₂) = 0` and `μ₁ * (z₁ ^ 2 - w₁ ^ 2) + μ₂ * (z₂ ^ 2 - w₂ ^ 2) = 0`. -/
private lemma r3_g16_quad_rigidity
    {μ₁ μ₂ : ℝ} (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁)
    {z₁ w₁ z₂ w₂ : ℂ}
    (hn1 : Complex.normSq z₁ + Complex.normSq w₁ = 1)
    (hn2 : Complex.normSq z₂ + Complex.normSq w₂ = 1)
    (h1 : (μ₁ : ℂ) * (z₁ * w₁) + (μ₂ : ℂ) * (z₂ * w₂) = 0)
    (h2 : (μ₁ : ℂ) * (z₁ ^ 2 - w₁ ^ 2) + (μ₂ : ℂ) * (z₂ ^ 2 - w₂ ^ 2) = 0) : False := by
  have hμ₂C : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ₂)
  let lam : ℂ := -((μ₁ : ℂ) / (μ₂ : ℂ))
  have hProd : z₂ * w₂ = lam * (z₁ * w₁) := by
    apply mul_left_cancel₀ hμ₂C
    dsimp only [lam]
    field_simp [hμ₂C]
    linear_combination h1
  have hDiff : z₂ ^ 2 - w₂ ^ 2 = lam * (z₁ ^ 2 - w₁ ^ 2) := by
    apply mul_left_cancel₀ hμ₂C
    dsimp only [lam]
    field_simp [hμ₂C]
    linear_combination h2
  have hSumSq : (z₂ ^ 2 + w₂ ^ 2) ^ 2 = (lam * (z₁ ^ 2 + w₁ ^ 2)) ^ 2 := by
    calc (z₂ ^ 2 + w₂ ^ 2) ^ 2
        = (z₂ ^ 2 - w₂ ^ 2) ^ 2 + 4 * (z₂ * w₂) ^ 2 := by ring
      _ = (lam * (z₁ ^ 2 - w₁ ^ 2)) ^ 2 + 4 * (lam * (z₁ * w₁)) ^ 2 := by rw [hDiff, hProd]
      _ = (lam * (z₁ ^ 2 + w₁ ^ 2)) ^ 2 := by ring
  have hFactor : (z₂ ^ 2 + w₂ ^ 2 - lam * (z₁ ^ 2 + w₁ ^ 2)) *
      (z₂ ^ 2 + w₂ ^ 2 + lam * (z₁ ^ 2 + w₁ ^ 2)) = 0 := by
    linear_combination hSumSq
  have hAbsLam : ‖lam‖ = μ₁ / μ₂ := by
    dsimp only [lam]
    rw [norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (lt_trans hμ₂ hμ)), Real.norm_of_nonneg (le_of_lt hμ₂)]
  rcases mul_eq_zero.mp hFactor with hPos | hNeg
  · have hz2 : z₂ ^ 2 = lam * z₁ ^ 2 := by
      have : 2 * z₂ ^ 2 = 2 * (lam * z₁ ^ 2) := by linear_combination hPos + hDiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
    have hw2 : w₂ ^ 2 = lam * w₁ ^ 2 := by
      have : 2 * w₂ ^ 2 = 2 * (lam * w₁ ^ 2) := by linear_combination hPos - hDiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
    have hzN : Complex.normSq z₂ = (μ₁ / μ₂) * Complex.normSq z₁ := by
      have h := congrArg norm hz2
      simp only [norm_pow, norm_mul, hAbsLam, Complex.sq_norm] at h
      exact h
    have hwN : Complex.normSq w₂ = (μ₁ / μ₂) * Complex.normSq w₁ := by
      have h := congrArg norm hw2
      simp only [norm_pow, norm_mul, hAbsLam, Complex.sq_norm] at h
      exact h
    have hEq : (1 : ℝ) = μ₁ / μ₂ := by
      calc (1 : ℝ) = Complex.normSq z₂ + Complex.normSq w₂ := hn2.symm
        _ = (μ₁ / μ₂) * (Complex.normSq z₁ + Complex.normSq w₁) := by rw [hzN, hwN]; ring
        _ = μ₁ / μ₂ := by rw [hn1, mul_one]
    have hGt : 1 < μ₁ / μ₂ := (one_lt_div hμ₂).mpr hμ
    linarith
  · have hz2 : z₂ ^ 2 = (-lam) * w₁ ^ 2 := by
      have : 2 * z₂ ^ 2 = 2 * ((-lam) * w₁ ^ 2) := by linear_combination hNeg + hDiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
    have hw2 : w₂ ^ 2 = (-lam) * z₁ ^ 2 := by
      have : 2 * w₂ ^ 2 = 2 * ((-lam) * z₁ ^ 2) := by linear_combination hNeg - hDiff
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
    have hzN : Complex.normSq z₂ = (μ₁ / μ₂) * Complex.normSq w₁ := by
      have h := congrArg norm hz2
      simp only [norm_pow, norm_mul, norm_neg, hAbsLam, Complex.sq_norm] at h
      exact h
    have hwN : Complex.normSq w₂ = (μ₁ / μ₂) * Complex.normSq z₁ := by
      have h := congrArg norm hw2
      simp only [norm_pow, norm_mul, norm_neg, hAbsLam, Complex.sq_norm] at h
      exact h
    have hEq : (1 : ℝ) = μ₁ / μ₂ := by
      calc (1 : ℝ) = Complex.normSq z₂ + Complex.normSq w₂ := hn2.symm
        _ = (μ₁ / μ₂) * (Complex.normSq z₁ + Complex.normSq w₁) := by rw [hzN, hwN]; ring
        _ = μ₁ / μ₂ := by rw [hn1, mul_one]
    have hGt : 1 < μ₁ / μ₂ := (one_lt_div hμ₂).mpr hμ
    linarith

omit [Nonempty B] in
/-- **Normalized Phase Restriction `Hnorm`:**
For scale `κ : ℝ`, restricts `(κ : ℂ) * H` to `S × S`. -/
def Hnorm (H : CMatrix M M) (κ : ℝ) (S : Finset M) : CMatrix M M :=
  fun i j => if i ∈ S ∧ j ∈ S then (κ : ℂ) * H i j else 0

omit [Fintype B] [Nonempty B] in
private lemma Hnorm_isHermitian (H : CMatrix M M) (hH : H.IsHermitian) (κ : ℝ) (S : Finset M) :
    (Hnorm H κ S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Hnorm]
  by_cases h : i ∈ S ∧ j ∈ S
  · have h' : j ∈ S ∧ i ∈ S := ⟨h.2, h.1⟩
    rw [if_pos h', if_pos h, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (H j i) = H i j from congrFun (congrFun hH.eq i) j]
  · have h' : ¬ (j ∈ S ∧ i ∈ S) := fun ⟨hj, hi⟩ => h ⟨hi, hj⟩
    rw [if_neg h', if_neg h, star_zero]

omit [Fintype B] [Nonempty B] in
private lemma Hnorm_diag_zero (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (κ : ℝ) (S : Finset M)
    (i : M) : Hnorm H κ S i i = 0 := by
  simp [Hnorm, hDiag i]

omit [Nonempty B] in
private lemma Hnorm_mul_proj_right (H : CMatrix M M) (κ : ℝ) (S : Finset M) :
    Hnorm H κ S * mediatorSupportProj S = Hnorm H κ S := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Hnorm]
    by_cases hj : j ∈ S <;> simp [hj]
  · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
  · simp

omit [Nonempty B] in
private lemma proj_mul_Hnorm_left (H : CMatrix M M) (κ : ℝ) (S : Finset M) :
    mediatorSupportProj S * Hnorm H κ S = Hnorm H κ S := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Hnorm]
    by_cases hi : i ∈ S <;> simp [hi]
  · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
  · simp

omit [Nonempty B] in
/-- **Large-Component Eigenvector Support Lower Bound (`≥ 3` of `4`):**
On any 4-vertex large component `compSet H hH d` where `K := Hnorm H κ (compSet H hH d)`
satisfies `K * K = mediatorSupportProj (compSet H hH d)`, every nonzero vector `v` supported
on `compSet H hH d` with `K *ᵥ v = s • v` (`s ∈ {1, -1}`) has at least 3 nonzero coordinates. -/
private lemma r3_g16_comp_eigenvector_support_ge_three
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (d : GraphComp H hH) (hd4 : (compSet H hH d).card = 4)
    (κ : ℝ) (hκ : κ ≠ 0)
    (hKsq : Hnorm H κ (compSet H hH d) * Hnorm H κ (compSet H hH d) =
      mediatorSupportProj (compSet H hH d))
    (v : M → ℂ) (hvNe : ∃ i ∈ compSet H hH d, v i ≠ 0)
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hEig : ∀ i ∈ compSet H hH d, (∑ j ∈ compSet H hH d, Hnorm H κ (compSet H hH d) i j * v j) = s * v i) :
    3 ≤ ((compSet H hH d).filter (fun i => v i ≠ 0)).card := by
  have hsNe : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  set D := compSet H hH d with hD_def
  set K := Hnorm H κ D with hK_def
  -- Every vertex in `D` has degree ≥ 2 in `H|_D` (Wait: even simpler — prove `‖supp‖ ≤ 2 → v = 0` directly!)
  -- Suppose `supp = D.filter (v i ≠ 0)` has card ≤ 2. Then there are ≥ 2 zero vertices `x ≠ y` in `D`!
  by_contra hLt
  push_neg at hLt
  have hZeroCard : 2 ≤ (D.filter (fun i => v i = 0)).card := by
    have hSplit := Finset.card_filter_add_card_filter_not (s := D) (p := fun i => v i = 0)
    have hEq : (D.filter (fun i => ¬ v i = 0)).card = (D.filter (fun i => v i ≠ 0)).card := rfl
    omega
  obtain ⟨x, hxZ, y, hyZ, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.filter (fun i => v i = 0)).card)
  have hxD : x ∈ D := (Finset.mem_filter.mp hxZ).1
  have hyD : y ∈ D := (Finset.mem_filter.mp hyZ).1
  have hvx : v x = 0 := (Finset.mem_filter.mp hxZ).2
  have hvy : v y = 0 := (Finset.mem_filter.mp hyZ).2
  -- Extract the remaining two distinct vertices `z, t` of `D \ {x, y}`:
  have hRemCard : (D \ {x, y}).card = 2 := by
    have hSub : ({x, y} : Finset M) ⊆ D := by intro u hu; rcases Finset.mem_insert.mp hu with rfl | h' <;> [exact hxD; exact (Finset.mem_singleton.mp h') ▸ hyD]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub, Finset.card_pair hxy, hd4]
  obtain ⟨z, hzR, t, htR, hzt⟩ := Finset.one_lt_card.mp (by omega : 1 < (D \ {x, y}).card)
  have hzD : z ∈ D := (Finset.mem_sdiff.mp hzR).1
  have htD : t ∈ D := (Finset.mem_sdiff.mp htR).1
  have hzx : z ≠ x := fun h => (Finset.mem_sdiff.mp hzR).2 (by simp [h])
  have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hzR).2 (by simp [h])
  have htx : t ≠ x := fun h => (Finset.mem_sdiff.mp htR).2 (by simp [h])
  have hty : t ≠ y := fun h => (Finset.mem_sdiff.mp htR).2 (by simp [h])
  have hDeq : D = {x, y, z, t} := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      by_cases hux : u = x
      · simp [hux]
      · by_cases huy : u = y
        · simp [huy]
        · have huR : u ∈ D \ {x, y} := Finset.mem_sdiff.mpr ⟨hu, by simp [hux, huy]⟩
          have hSub2 : ({z, t} : Finset M) ⊆ D \ {x, y} := by
            intro a ha; rcases Finset.mem_insert.mp ha with rfl | h' <;> [exact hzR; exact (Finset.mem_singleton.mp h') ▸ htR]
          have hEq2 : ({z, t} : Finset M) = D \ {x, y} :=
            Finset.eq_of_subset_of_card_le hSub2 (by rw [Finset.card_pair hzt, hRemCard])
          rw [← hEq2] at huR
          rcases Finset.mem_insert.mp huR with rfl | h'
          · simp
          · rw [Finset.mem_singleton.mp h']; simp
    · have hCard4 : ({x, y, z, t} : Finset M).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm, htx.symm]),
            Finset.card_insert_of_notMem (by simp [hzy.symm, hty.symm]),
            Finset.card_pair hzt]
      omega
  have hSum4 (f : M → ℂ) : (∑ j ∈ D, f j) = f x + f y + f z + f t := by
    rw [hDeq, Finset.sum_insert (by simp [hxy, hzx.symm, htx.symm]),
        Finset.sum_insert (by simp [hzy.symm, hty.symm]),
        Finset.sum_pair hzt]; ring
  have hSum4R (f : M → ℝ) : (∑ j ∈ D, f j) = f x + f y + f z + f t := by
    rw [hDeq, Finset.sum_insert (by simp [hxy, hzx.symm, htx.symm]),
        Finset.sum_insert (by simp [hzy.symm, hty.symm]),
        Finset.sum_pair hzt]; ring
  have hKdiag0 (u : M) : K u u = 0 := Hnorm_diag_zero H hDiag κ D u
  have hEqZ : K z t * v t = s * v z := by
    have h := hEig z hzD
    rw [hSum4, hvx, hvy, mul_zero, mul_zero, zero_add, zero_add, hKdiag0 z, zero_mul, zero_add] at h
    exact h
  have hEqT : K t z * v z = s * v t := by
    have h := hEig t htD
    rw [hSum4, hvx, hvy, mul_zero, mul_zero, zero_add, zero_add, hKdiag0 t, zero_mul, add_zero] at h
    exact h
  -- Multiply: `(K z t * K t z) * v z = s^2 * v z = v z`, so if `v z ≠ 0` (or `v t ≠ 0`), then `|K z t|^2 = 1`!
  have hKzt_unit : Complex.normSq (K z t) = 1 := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    have hKtz : K t z = star (K z t) := (congrFun (congrFun (Hnorm_isHermitian H hH κ D).eq t) z).symm
    have hMulZ : (K z t * star (K z t)) * v z = v z := by
      calc (K z t * star (K z t)) * v z
          = K z t * (K t z * v z) := by rw [hKtz]; ring
        _ = K z t * (s * v t) := by rw [hEqT]
        _ = s * (K z t * v t) := by ring
        _ = s * (s * v z) := by rw [hEqZ]
        _ = (s * s) * v z := by ring
        _ = v z := by rw [hs2, one_mul]
    have hMulT : (K z t * star (K z t)) * v t = v t := by
      calc (K z t * star (K z t)) * v t
          = star (K z t) * (K z t * v t) := by ring
        _ = K t z * (s * v z) := by rw [hKtz, hEqZ]
        _ = s * (K t z * v z) := by ring
        _ = s * (s * v t) := by rw [hEqT]
        _ = (s * s) * v t := by ring
        _ = v t := by rw [hs2, one_mul]
    have hEither : v z ≠ 0 ∨ v t ≠ 0 := by
      obtain ⟨i, hiD, hvi⟩ := hvNe
      rw [hDeq] at hiD
      rcases Finset.mem_insert.mp hiD with rfl | hi1
      · exact absurd hvx hvi
      · rcases Finset.mem_insert.mp hi1 with rfl | hi2
        · exact absurd hvy hvi
        · rcases Finset.mem_insert.mp hi2 with rfl | hi3
          · exact Or.inl hvi
          · rw [Finset.mem_singleton.mp hi3] at hvi; exact Or.inr hvi
    have hEq1 : K z t * star (K z t) = 1 := by
      rcases hEither with hne | hne
      · exact mul_right_cancel₀ hne (by rw [one_mul]; exact hMulZ)
      · exact mul_right_cancel₀ hne (by rw [one_mul]; exact hMulT)
    have hRe := congrArg Complex.re hEq1
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hRe
    exact hRe
  -- Look! `(K * K) z z = 1` gives `|K z x|² + |K z y|² + |K z t|² = 1`, so `|K z x|² + |K z y|² = 0`!
  -- Thus `H z x = 0` AND `H z y = 0`, and similarly `H t x = 0` AND `H t y = 0` — disconnecting `{z, t}` from `{x, y}` in `compSet d`!
  have hKdiag (u : M) (hu : u ∈ D) : ∑ k ∈ D, Complex.normSq (K u k) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hKsq u) u)
    rw [Matrix.mul_apply, mediatorSupportProj, Matrix.diagonal_apply_eq, if_pos hu, Complex.one_re, Complex.re_sum] at h
    rw [← h]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ D)]
    · apply Finset.sum_congr rfl; intro k _
      have hSym : K k u = star (K u k) := (congrFun (congrFun (Hnorm_isHermitian H hH κ D).eq k) u).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    · intro k _ hk; simp [K, Hnorm, hk]
  have hZnoXY : K z x = 0 ∧ K z y = 0 := by
    have h := hKdiag z hzD
    rw [hSum4R, hKdiag0 z, map_zero, add_zero, hKzt_unit] at h
    have hnx : Complex.normSq (K z x) = 0 := by
      nlinarith [Complex.normSq_nonneg (K z x), Complex.normSq_nonneg (K z y)]
    have hny : Complex.normSq (K z y) = 0 := by
      nlinarith [Complex.normSq_nonneg (K z x), Complex.normSq_nonneg (K z y)]
    exact ⟨Complex.normSq_eq_zero.mp hnx, Complex.normSq_eq_zero.mp hny⟩
  have hTnoXY : K t x = 0 ∧ K t y = 0 := by
    have h := hKdiag t htD
    have hKtz_unit : Complex.normSq (K t z) = 1 := by
      have hSym : K t z = star (K z t) := (congrFun (congrFun (Hnorm_isHermitian H hH κ D).eq t) z).symm
      rw [hSym, Complex.star_def, Complex.normSq_conj]; exact hKzt_unit
    rw [hSum4R, hKdiag0 t, map_zero, add_zero, hKtz_unit] at h
    have hnx : Complex.normSq (K t x) = 0 := by
      nlinarith [Complex.normSq_nonneg (K t x), Complex.normSq_nonneg (K t y)]
    have hny : Complex.normSq (K t y) = 0 := by
      nlinarith [Complex.normSq_nonneg (K t x), Complex.normSq_nonneg (K t y)]
    exact ⟨Complex.normSq_eq_zero.mp hnx, Complex.normSq_eq_zero.mp hny⟩
  -- Now `{z, t}` has NO edges to `M \ {z, t}`, contradicting `x ∈ compSet d = compOf z`!
  have hNoExit (a : M) (ha : a ∈ ({z, t} : Finset M)) (b : M) (hb : b ∉ ({z, t} : Finset M)) :
      H a b = 0 := by
    have haD : a ∈ D := by
      rcases Finset.mem_insert.mp ha with rfl | h' <;> [exact hzD; exact (Finset.mem_singleton.mp h') ▸ htD]
    by_cases hbD : b ∈ D
    · have hbXY : b = x ∨ b = y := by
        rw [hDeq] at hbD
        rcases Finset.mem_insert.mp hbD with rfl | h1
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inr rfl
          · exfalso; exact hb h2
      have hKab : K a b = 0 := by
        rcases Finset.mem_insert.mp ha with rfl | h'
        · rcases hbXY with rfl | rfl <;> [exact hZnoXY.1; exact hZnoXY.2]
        · rw [Finset.mem_singleton.mp h']
          rcases hbXY with rfl | rfl <;> [exact hTnoXY.1; exact hTnoXY.2]
      simp only [K, Hnorm, haD, hbD, and_self, if_true] at hKab
      exact (mul_eq_zero.mp hKab).resolve_left hκC
    · by_contra hHab
      have hba : b ∈ D := by
        rw [hD_def]
        show b ∈ Finset.univ.filter (fun i => compOf H hH i = d)
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH a b).mpr
          (Relation.ReflTransGen.single ⟨fun h => hHab (h ▸ hDiag a), hHab⟩)).symm.trans
          (Finset.mem_filter.mp haD).2⟩
      exact hbD hba
  have hPathZX := (compOf_eq_iff H hH z x).mp
    ((Finset.mem_filter.mp hzD).2.trans (Finset.mem_filter.mp hxD).2.symm)
  have hStay : ∀ {u : M}, Relation.ReflTransGen (graphAdj H) z u → u ∈ ({z, t} : Finset M) := by
    intro u hP
    induction hP with
    | refl => simp
    | @tail p q _ hpq ih =>
      by_contra hq
      exact (graphAdj_elim H hpq).2 (hNoExit p ih q hq)
  have hxIn := hStay hPathZX
  simp [hzx.symm, htx.symm] at hxIn

/-- **Tilted-B `sliceA_r3` Decomposition (`Y₁, Y₂`):**
For `sp : TiltedBSpectral (reducedA_r3 ctx.swap.ω.matrix)` under `r3_g16_comp_structure`
(`reducedA_r3 ctx.ω.matrix = (1/2) • 1`), the two Site-B eigenprojector slices
`Y₁ := sliceA_r3 ctx.ω.matrix sp.P₁` and `Y₂ := sliceA_r3 ctx.ω.matrix sp.P₂` are Hermitian,
satisfy `Y₁ + Y₂ = (1/2) • 1`, `Y₁ 0 0 = Y₁ 1 1 = μ₁/2`, `Y₂ 0 0 = Y₂ 1 1 = μ₂/2`,
and `Y₂ 0 1 = -Y₁ 0 1`. -/
private lemma r3_g16_tiltedB_slice_decomp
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
    let Y₁ := sliceA_r3 ctx.ω.matrix sp.P₁
    let Y₂ := sliceA_r3 ctx.ω.matrix sp.P₂
    Y₁.IsHermitian ∧ Y₂.IsHermitian ∧
    Y₁ + Y₂ = (1 / 2 : ℂ) • (1 : QMat) ∧
    Y₁ 0 0 = ((sp.μ₁ / 2 : ℝ) : ℂ) ∧ Y₁ 1 1 = ((sp.μ₁ / 2 : ℝ) : ℂ) ∧
    Y₂ 0 0 = ((sp.μ₂ / 2 : ℝ) : ℂ) ∧ Y₂ 1 1 = ((sp.μ₂ / 2 : ℝ) : ℂ) ∧
    Y₂ 0 1 = -Y₁ 0 1 ∧ Y₂ 1 0 = -Y₁ 1 0 := by
  dsimp only
  have hRedA : reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG).2.1
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hSliceHerm (P : QMat) (hP : P.IsHermitian) : (sliceA_r3 ctx.ω.matrix P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, sliceA_r3, star_sum, star_mul']
    have hωH := ctx.ω.positive.isHermitian
    calc ∑ b1 : Qubit, ∑ b2 : Qubit, star (ctx.ω.matrix (j, b1) (i, b2)) * star (P b2 b1)
        = ∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (i, b2) (j, b1) * P b1 b2 := by
            apply Finset.sum_congr rfl; intro b1 _
            apply Finset.sum_congr rfl; intro b2 _
            rw [show star (P b2 b1) = P b1 b2 from congrFun (congrFun hP.eq b1) b2,
                show star (ctx.ω.matrix (j, b1) (i, b2)) = ctx.ω.matrix (i, b2) (j, b1) from
                  congrFun (congrFun hωH.eq (i, b2)) (j, b1)]
      _ = ∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (i, b1) (j, b2) * P b2 b1 := by
            rw [Finset.sum_comm]
  have hSum : sliceA_r3 ctx.ω.matrix sp.P₁ + sliceA_r3 ctx.ω.matrix sp.P₂ =
      (1 / 2 : ℂ) • (1 : QMat) := by
    have hAdd : sliceA_r3 ctx.ω.matrix sp.P₁ + sliceA_r3 ctx.ω.matrix sp.P₂ =
        sliceA_r3 ctx.ω.matrix (sp.P₁ + sp.P₂) := by
      ext i j; simp only [Matrix.add_apply, sliceA_r3, mul_add, Finset.sum_add_distrib]
    rw [hAdd, sp.hP_sum, ← reducedA_r3_eq_sliceA_one, hRedA]
  have hTrSlice (P : QMat) : (sliceA_r3 ctx.ω.matrix P).trace =
      (reducedA_r3 ctx.swap.ω.matrix * P).trace := by
    change (sliceA_r3 ctx.ω.matrix P).trace = (reducedA_r3 (swapPathMatrix ctx.ω.matrix) * P).trace
    simp only [reducedA_r3, sliceA_r3, swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hEqDiag (P : QMat) : sliceA_r3 ctx.ω.matrix P 0 0 = sliceA_r3 ctx.ω.matrix P 1 1 := by
    have hMem : sliceA_r3 ctx.ω.matrix P ∈ sliceSubspaceA_r3 ctx.ω.matrix := ⟨P, rfl⟩
    have h0 := (hSlice _).mp hMem
    push_cast at h0
    linear_combination h0
  have hTr1 : (sliceA_r3 ctx.ω.matrix sp.P₁).trace = (sp.μ₁ : ℂ) := by
    rw [hTrSlice]
    calc (reducedA_r3 ctx.swap.ω.matrix * sp.P₁).trace
        = (((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) * sp.P₁).trace :=
            congrArg (fun X => (X * sp.P₁).trace) sp.hσ_eq
      _ = (sp.μ₁ : ℂ) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, sp.hP₁_sq, hP21, smul_zero,
              add_zero, Matrix.trace_smul, sp.hP₁_tr, smul_eq_mul, mul_one]
  have hTr2 : (sliceA_r3 ctx.ω.matrix sp.P₂).trace = (sp.μ₂ : ℂ) := by
    rw [hTrSlice]
    calc (reducedA_r3 ctx.swap.ω.matrix * sp.P₂).trace
        = (((sp.μ₁ : ℂ) • sp.P₁ + (sp.μ₂ : ℂ) • sp.P₂) * sp.P₂).trace :=
            congrArg (fun X => (X * sp.P₂).trace) sp.hσ_eq
      _ = (sp.μ₂ : ℂ) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, sp.hP_orth, sp.hP₂_sq, smul_zero,
              zero_add, Matrix.trace_smul, sp.hP₂_tr, smul_eq_mul, mul_one]
  have h1_00 : sliceA_r3 ctx.ω.matrix sp.P₁ 0 0 = ((sp.μ₁ / 2 : ℝ) : ℂ) := by
    have h := hTr1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, ← hEqDiag sp.P₁] at h
    push_cast; linear_combination h / 2
  have h2_00 : sliceA_r3 ctx.ω.matrix sp.P₂ 0 0 = ((sp.μ₂ / 2 : ℝ) : ℂ) := by
    have h := hTr2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, ← hEqDiag sp.P₂] at h
    push_cast; linear_combination h / 2
  have h01 : sliceA_r3 ctx.ω.matrix sp.P₂ 0 1 = -sliceA_r3 ctx.ω.matrix sp.P₁ 0 1 := by
    have h := congrFun (congrFun hSum 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1),
      smul_zero] at h
    linear_combination h
  have h10 : sliceA_r3 ctx.ω.matrix sp.P₂ 1 0 = -sliceA_r3 ctx.ω.matrix sp.P₁ 1 0 := by
    have h := congrFun (congrFun hSum 1) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0),
      smul_zero] at h
    linear_combination h
  exact ⟨hSliceHerm sp.P₁ sp.hP₁_herm, hSliceHerm sp.P₂ sp.hP₂_herm, hSum,
    h1_00, (hEqDiag sp.P₁).symm.trans h1_00, h2_00, (hEqDiag sp.P₂).symm.trans h2_00, h01, h10⟩

omit [Nonempty B] in
/-- **Rank-1 2-Vertex Edge Projector Compression:**
For `x ≠ y` and `lam : ℂ` with `lam * star lam = 1`, the rank-1 Hermitian projector
`Q i j := if i = x ∧ j = x then 1/2 else if i = y ∧ j = y then 1/2 else if i = x ∧ j = y then lam/2 else if i = y ∧ j = x then star lam/2 else 0`
satisfies `Q * C * Q = (Q * C).trace • Q` for every matrix `C : CMatrix M M`. -/
private lemma edge_rank1_proj_sandwich
    (x y : M) (hxy : x ≠ y) (lam : ℂ) (hLam : lam * star lam = 1) (C : CMatrix M M) :
    let Q : CMatrix M M := fun i j =>
      if i = x ∧ j = x then (1 / 2 : ℂ)
      else if i = y ∧ j = y then (1 / 2 : ℂ)
      else if i = x ∧ j = y then lam / 2
      else if i = y ∧ j = x then star lam / 2
      else 0
    Q * C * Q = (Q * C).trace • Q := by
  dsimp only
  set Q : CMatrix M M := fun i j =>
    if i = x ∧ j = x then (1 / 2 : ℂ)
    else if i = y ∧ j = y then (1 / 2 : ℂ)
    else if i = x ∧ j = y then lam / 2
    else if i = y ∧ j = x then star lam / 2
    else 0
  have hQ_supp (i j : M) (hi : i ≠ x ∧ i ≠ y) : Q i j = 0 := by simp [Q, hi.1, hi.2]
  have hQ_suppR (i j : M) (hj : j ≠ x ∧ j ≠ y) : Q i j = 0 := by simp [Q, hj.1, hj.2]
  have hQ_xx : Q x x = 1 / 2 := by simp [Q]
  have hQ_yy : Q y y = 1 / 2 := by simp [Q, hxy.symm]
  have hQ_xy : Q x y = lam / 2 := by simp [Q, hxy, hxy.symm]
  have hQ_yx : Q y x = star lam / 2 := by simp [Q, hxy, hxy.symm]
  have hSum2 (f : M → ℂ) (hf : ∀ k, k ≠ x → k ≠ y → f k = 0) : ∑ k : M, f k = f x + f y := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset M))]
    · exact Finset.sum_pair hxy
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hf k hk.1 hk.2
  have hTr : (Q * C).trace = (1 / 2 : ℂ) * C x x + (lam / 2) * C y x +
      (star lam / 2) * C x y + (1 / 2 : ℂ) * C y y := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    rw [hSum2 (fun k => (Q * C) k k) (fun k hkx hky => by
      dsimp only; rw [Matrix.mul_apply]; exact Finset.sum_eq_zero (fun m _ => by rw [hQ_supp k m ⟨hkx, hky⟩, zero_mul]))]
    simp only [Matrix.mul_apply]
    rw [hSum2 (fun m => Q x m * C m x) (fun m hmx hmy => by dsimp only; rw [hQ_suppR x m ⟨hmx, hmy⟩, zero_mul]),
        hSum2 (fun m => Q y m * C m y) (fun m hmx hmy => by dsimp only; rw [hQ_suppR y m ⟨hmx, hmy⟩, zero_mul]),
        hQ_xx, hQ_xy, hQ_yx, hQ_yy]
    ring
  have hEntry (a b : M) : (Q * C * Q) a b = (Q * C).trace * Q a b := by
    rw [Matrix.mul_apply]
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rw [hSum2 (fun k => (Q * C) a k * Q k b) (fun k hkx hky => by dsimp only; rw [hQ_supp k b ⟨hkx, hky⟩, mul_zero])]
        simp only [Matrix.mul_apply]
        rw [hSum2 (fun m => Q a m * C m x) (fun m hmx hmy => by dsimp only; rw [hQ_suppR a m ⟨hmx, hmy⟩, zero_mul]),
            hSum2 (fun m => Q a m * C m y) (fun m hmx hmy => by dsimp only; rw [hQ_suppR a m ⟨hmx, hmy⟩, zero_mul]), hTr]
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          simp only [ha, hb, hQ_xx, hQ_yy, hQ_xy, hQ_yx]
        · linear_combination (C y y / 4) * hLam
        · linear_combination -(C x y / 4) * hLam
        · linear_combination -(C y x / 4) * hLam
        · linear_combination (C x x / 4) * hLam
      · push_neg at hb
        rw [hQ_suppR a b hb, mul_zero]
        exact Finset.sum_eq_zero (fun k _ => by rw [hQ_suppR k b hb, mul_zero])
    · push_neg at ha
      rw [hQ_supp a b ha, mul_zero]
      exact Finset.sum_eq_zero (fun k _ => by
        rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ => by rw [hQ_supp a m ha, zero_mul]), zero_mul])
  ext i j; exact hEntry i j

/-- **Bundled G16 Matching Pullback Decomposition & 5-Line Scalar-Compression Dichotomy:**
For ANY G16 Alice gate `a` (`localLiftA a ∈ ctx.G`, `hA : IsR3G16Gate a`) and ANY weight-`w`
matching `T = {x₁, y₁} ∪ {x₂, y₂}` (`w = largeWeight H hH c r0`), the pullback
`aᴴ * Qproj T * a = |0⟩⟨0| ⊗ P₀ + |1⟩⟨1| ⊗ P₁` decomposes over `E₁ = {x₁, y₁}` and `E₂ = {x₂, y₂}`
into rank-2 Hermitian projectors `P₀₁, P₁₁, P₀₂, P₁₂` (`P₀ = P₀₁ + P₀₂`, `P₁ = P₁₁ + P₁₂`) with:
- Exact rank-1 edge pullbacks `a * (|0⟩⟨0| ⊗ P₀_k) * aᴴ = 1_A ⊗ Q_k` (`Q_k = (P_{E_k} + c' H_{E_k})/2`),
- Exact scalar compression `P₀₁ * P₁ * P₀₁ = c₁ • P₀₁` and `P₀₂ * P₁ * P₀₂ = c₂ • P₀₂`,
- Diagonal sums `P₀₁ + P₁₁ = diag(d₁)` and `P₀₂ + P₁₂ = diag(d₂)` (`d_k m ∈ ℝ≥0`),
- **Exact Dichotomy:** EITHER `P₀ = P₁` (so `aᴴ * Qproj T * a = (1 : QMat) ⊗ₖ P₀`),
  OR `∀ m, d₁ m = 0 ∨ d₂ m = 0` (`S₀ = ∅`, disjoint edge pullback supports!). -/
structure G16MatchingPullbackDecomp
    (H : CMatrix M M) (a : Gate) (x₁ y₁ x₂ y₂ : M) where
  c' : ℝ
  hc'_ne : c' ≠ 0
  P₀₁ : CMatrix M M
  P₁₁ : CMatrix M M
  P₀₂ : CMatrix M M
  P₁₂ : CMatrix M M
  c₁ : ℂ
  c₂ : ℂ
  d₁ : M → ℝ
  d₂ : M → ℝ
  hP₀₁_herm : P₀₁.IsHermitian
  hP₁₁_herm : P₁₁.IsHermitian
  hP₀₂_herm : P₀₂.IsHermitian
  hP₁₂_herm : P₁₂.IsHermitian
  hP₀₁_sq : P₀₁ * P₀₁ = P₀₁
  hP₁₁_sq : P₁₁ * P₁₁ = P₁₁
  hP₀₂_sq : P₀₂ * P₀₂ = P₀₂
  hP₁₂_sq : P₁₂ * P₁₂ = P₁₂
  hP₀_orth : P₀₁ * P₀₂ = 0
  hP₁_orth : P₁₁ * P₁₂ = 0
  hP₀₁_tr : P₀₁.trace = 2
  hP₁₁_tr : P₁₁.trace = 2
  hP₀₂_tr : P₀₂.trace = 2
  hP₁₂_tr : P₁₂.trace = 2
  hEdge1_block : ∀ r s i j,
    (aᴴ * Qproj ({x₁, y₁} : Finset M) * a) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then P₀₁ i j else if r = 1 ∧ s = 1 then P₁₁ i j else 0
  hEdge2_block : ∀ r s i j,
    (aᴴ * Qproj ({x₂, y₂} : Finset M) * a) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then P₀₂ i j else if r = 1 ∧ s = 1 then P₁₂ i j else 0
  hMatch_block : ∀ r s i j,
    (aᴴ * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * a) (r, i) (s, j) =
      if r = 0 ∧ s = 0 then (P₀₁ + P₀₂) i j else if r = 1 ∧ s = 1 then (P₁₁ + P₁₂) i j else 0
  hH_E1 : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({x₁, y₁} : Finset M)) * a =
    (Matrix.diagonal ![1, 0] ⊗ₖ P₀₁) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁₁)
  hH_E2 : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({x₂, y₂} : Finset M)) * a =
    (Matrix.diagonal ![1, 0] ⊗ₖ P₀₂) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁₂)
  hComp1 : P₀₁ * (P₁₁ + P₁₂) * P₀₁ = c₁ • P₀₁
  hComp2 : P₀₂ * (P₁₁ + P₁₂) * P₀₂ = c₂ • P₀₂
  hd₁_nonneg : ∀ m, 0 ≤ d₁ m
  hd₂_nonneg : ∀ m, 0 ≤ d₂ m
  hSum1 : P₀₁ + P₁₁ = Matrix.diagonal (fun m => (d₁ m : ℂ))
  hSum2 : P₀₂ + P₁₂ = Matrix.diagonal (fun m => (d₂ m : ℂ))
  hP01_P1_P02 : P₀₁ * (P₁₁ + P₁₂) * P₀₂ = 0
  /-- **Exact `P₀ = P₁` or `H`-Separated Annihilator Dichotomy:**
  EITHER `P₀₁ + P₀₂ = P₁₁ + P₁₂`, OR there exists an edge choice (`0` for `E₁`, `1` for `E₂`)
  giving `c_bad ≠ 1` and disjoint `F`-annihilating supports such that for EVERY pair of vectors
  `e₁ ∈ range(P₀₁)`, `e₂ ∈ range(P₀₂)` and EVERY `F ∈ InStrictB2L H` supported inside
  `{m | d₁ m + d₂ m ≠ 0}`, the vectors `(1 - P₁) e_bad` and `e_other` satisfy
  `∑ m, ∑ n, star (ξ₁ m) * F m n * ξ₂ n = 0`! -/
  hDichotomy : (P₀₁ + P₀₂ = P₁₁ + P₁₂) ∨
    ((c₁ ≠ 1 ∧ ∀ (F : CMatrix M M), InStrictB2L H F →
      (∀ i j, (d₁ i + d₂ i = 0 ∨ d₁ j + d₂ j = 0) → F i j = 0) →
      ∀ (e₁ e₂ : M → ℂ), P₀₁.mulVec e₁ = e₁ → P₀₂.mulVec e₂ = e₂ →
        ∑ m : M, ∑ n : M, star (((1 - (P₁₁ + P₁₂)).mulVec e₁) m) * F m n *
          ((if c₂ = 1 then e₂ else (1 - (P₁₁ + P₁₂)).mulVec e₂) n) = 0) ∨
     (c₂ ≠ 1 ∧ ∀ (F : CMatrix M M), InStrictB2L H F →
      (∀ i j, (d₁ i + d₂ i = 0 ∨ d₁ j + d₂ j = 0) → F i j = 0) →
      ∀ (e₁ e₂ : M → ℂ), P₀₁.mulVec e₁ = e₁ → P₀₂.mulVec e₂ = e₂ →
        ∑ m : M, ∑ n : M, star (((1 - (P₁₁ + P₁₂)).mulVec e₂) m) * F m n *
          ((if c₁ = 1 then e₁ else (1 - (P₁₁ + P₁₂)).mulVec e₁) n) = 0))

set_option maxHeartbeats 2500000 in
/-- Construct the bundled `G16MatchingPullbackDecomp` for any G16 Alice gate `a` on any
weight-`w` matching `T = {x₁, y₁} ∪ {x₂, y₂}`. -/
private theorem r3_g16_matching_P0_P1_scalar_compression
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (hNeComp : compOf H hH x₁ ≠ compOf H hH x₂) :
    Nonempty (G16MatchingPullbackDecomp H a x₁ y₁ x₂ y₂) := by
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha'
  let F' := Fpkg'.1
  let c' : ℝ := F'.cK e3Vec / 2
  have hSqW := r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 aᴴ ha' hA'
  dsimp only at hSqW
  have hc'_ne : c' ≠ 0 := by
    intro hz
    have h0 : ((c' : ℂ) ^ 2) * largeWeight H hH c r0 = 0 := by rw [hz]; simp
    exact zero_ne_one (h0.symm.trans hSqW)
  have hSatEdge (u v : M) (hEp : EdgePair H hH (largeWeight H hH c r0) u v) :
      u ≠ v ∧ ‖((c' : ℂ) * H u v)‖ = 1 ∧ ‖((c' : ℂ) * H v u)‖ = 1 := by
    obtain ⟨hHuv, _, hWt⟩ := hEp
    have huv : u ≠ v := fun h => hHuv (h ▸ hDiag u)
    have hHvu : H v u = star (H u v) := (congrFun (congrFun hH.eq v) u).symm
    have hProd : ((c' : ℂ) * H u v) * star ((c' : ℂ) * H u v) = 1 := by
      rw [star_mul', ← hHvu, Complex.star_def, Complex.conj_ofReal]
      calc ((c' : ℂ) * H u v) * ((c' : ℂ) * H v u)
          = ((c' : ℂ) ^ 2) * (H u v * H v u) := by ring
        _ = ((c' : ℂ) ^ 2) * largeWeight H hH c r0 := by rw [hWt]
        _ = 1 := hSqW
    have hN : ‖((c' : ℂ) * H u v)‖ = 1 := by
      have hRe := congrArg Complex.re hProd
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        Complex.normSq_eq_norm_sq] at hRe
      nlinarith [norm_nonneg ((c' : ℂ) * H u v)]
    have hN2 : ‖((c' : ℂ) * H v u)‖ = 1 := by
      rw [hHvu, Complex.star_def, ← Complex.conj_ofReal c', ← map_mul, Complex.norm_conj]; exact hN
    exact ⟨huv, hN, hN2⟩
  obtain ⟨hxy1, hSat1, hSat1'⟩ := hSatEdge x₁ y₁ hE1
  obtain ⟨hxy2, hSat2, hSat2'⟩ := hSatEdge x₂ y₂ hE2
  set E₁ : Finset M := {x₁, y₁}
  set E₂ : Finset M := {x₂, y₂}
  set T : Finset M := E₁ ∪ E₂
  have hDisjE : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hu1' : u ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hu1
    have hu2' : u ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hu2
    exact hNeComp ((Finset.mem_filter.mp hu1').2.symm.trans (Finset.mem_filter.mp hu2').2)
  have hCommAll := r3_g16_edge_and_matching_proj_commutes_pauliZ ctx H hH hDiag hNe hKern hSlice hr
    c hc r0 hr0 a ha hA
  dsimp only at hCommAll
  have hCommE1 := hCommAll.1 x₁ y₁ hE1
  have hCommE2 := hCommAll.1 x₂ y₂ hE2
  -- Define the 4 blocks `P₀₁, P₁₁, P₀₂, P₁₂`
  let P₀₁ : CMatrix M M := fun i j => (aᴴ * Qproj E₁ * a) (0, i) (0, j)
  let P₁₁ : CMatrix M M := fun i j => (aᴴ * Qproj E₁ * a) (1, i) (1, j)
  let P₀₂ : CMatrix M M := fun i j => (aᴴ * Qproj E₂ * a) (0, i) (0, j)
  let P₁₂ : CMatrix M M := fun i j => (aᴴ * Qproj E₂ * a) (1, i) (1, j)
  have hBlockOfComm (S : Finset M)
      (hC : (aᴴ * Qproj S * a) * (pauliZ ⊗ₖ (1 : CMatrix M M)) =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj S * a)) :
      (∀ r s i j, r ≠ s → (aᴴ * Qproj S * a) (r, i) (s, j) = 0) := by
    intro r s i j hrs
    have h := congrFun (congrFun hC (r, i)) (s, j)
    have hL : ((aᴴ * Qproj S * a) * (pauliZ ⊗ₖ (1 : CMatrix M M))) (r, i) (s, j) =
        (aᴴ * Qproj S * a) (r, i) (s, j) * pauliZ s s := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkj]
        · simp
      · intro q _ hqs
        exact Finset.sum_eq_zero (fun k _ => by
          have hZ0 : pauliZ q s = 0 := by
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
              first | exact absurd rfl hqs | simp [pauliZ]
          simp [Matrix.kroneckerMap_apply, hZ0])
      · simp
    have hR : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj S * a)) (r, i) (s, j) =
        pauliZ r r * (aᴴ * Qproj S * a) (r, i) (s, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply]
        · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
        · simp
      · intro q _ hqr
        exact Finset.sum_eq_zero (fun k _ => by
          have hZ0 : pauliZ r q = 0 := by
            rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
              first | exact absurd rfl hqr | simp [pauliZ]
          simp [Matrix.kroneckerMap_apply, hZ0])
      · simp
    rw [hL, hR] at h
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · exact absurd rfl hrs
    · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination -h / 2
    · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linear_combination h / 2
    · exact absurd rfl hrs
  have hOff1 := hBlockOfComm E₁ hCommE1
  have hOff2 := hBlockOfComm E₂ hCommE2
  have hE1_blk (r s : Qubit) (i j : M) :
      (aᴴ * Qproj E₁ * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀₁ i j else if r = 1 ∧ s = 1 then P₁₁ i j else 0 := by
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp [P₀₁]
    · simp [hOff1 0 1 i j (by decide)]
    · simp [hOff1 1 0 i j (by decide)]
    · simp [P₁₁]
  have hE2_blk (r s : Qubit) (i j : M) :
      (aᴴ * Qproj E₂ * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀₂ i j else if r = 1 ∧ s = 1 then P₁₂ i j else 0 := by
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp [P₀₂]
    · simp [hOff2 0 1 i j (by decide)]
    · simp [hOff2 1 0 i j (by decide)]
    · simp [P₁₂]
  have hQproj_union : Qproj T = Qproj E₁ + Qproj E₂ := by
    rw [← Matrix.kronecker_add]
    congr 1; ext i j
    simp only [mediatorSupportProj, Matrix.add_apply, Matrix.diagonal_apply, T, Finset.mem_union]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ E₁
      · have h2 : i ∉ E₂ := Finset.disjoint_left.mp hDisjE h1
        simp [h1, h2]
      · by_cases h2 : i ∈ E₂ <;> simp [h1, h2]
    · simp [hij]
  have hT_blk (r s : Qubit) (i j : M) :
      (aᴴ * Qproj T * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then (P₀₁ + P₀₂) i j else if r = 1 ∧ s = 1 then (P₁₁ + P₁₂) i j else 0 := by
    rw [hQproj_union, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hE1_blk, hE2_blk]
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;> simp
  -- Basic Hermitian, idempotent, and orthogonality properties of `P₀₁, P₁₁, P₀₂, P₁₂`:
  have hQproj_herm (S : Finset M) : (aᴴ * Qproj S * a).IsHermitian := by
    rw [Matrix.IsHermitian]
    have hP : (mediatorSupportProj S)ᴴ = mediatorSupportProj S := by
      ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp
      · simp [hij, Ne.symm hij]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP, Matrix.mul_assoc]
  have hQproj_sq (S : Finset M) : (aᴴ * Qproj S * a) * (aᴴ * Qproj S * a) = aᴴ * Qproj S * a := by
    have hP : mediatorSupportProj S * mediatorSupportProj S = mediatorSupportProj S := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp
      · simp [hij]
    calc (aᴴ * Qproj S * a) * (aᴴ * Qproj S * a)
        = aᴴ * Qproj S * (a * aᴴ) * Qproj S * a := by simp only [Matrix.mul_assoc]
      _ = aᴴ * (Qproj S * Qproj S) * a := by rw [haR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = aᴴ * Qproj S * a := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hQproj_orth : (aᴴ * Qproj E₁ * a) * (aᴴ * Qproj E₂ * a) = 0 := by
    have hP : mediatorSupportProj E₁ * mediatorSupportProj E₂ = 0 := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ E₁
        · simp [h1, Finset.disjoint_left.mp hDisjE h1]
        · simp [h1]
      · simp [hij]
    calc (aᴴ * Qproj E₁ * a) * (aᴴ * Qproj E₂ * a)
        = aᴴ * Qproj E₁ * (a * aᴴ) * Qproj E₂ * a := by simp only [Matrix.mul_assoc]
      _ = aᴴ * (Qproj E₁ * Qproj E₂) * a := by rw [haR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hP01_H : P₀₁.IsHermitian := by
    ext i j; exact congrFun (congrFun (hQproj_herm E₁).eq (0, i)) (0, j)
  have hP11_H : P₁₁.IsHermitian := by
    ext i j; exact congrFun (congrFun (hQproj_herm E₁).eq (1, i)) (1, j)
  have hP02_H : P₀₂.IsHermitian := by
    ext i j; exact congrFun (congrFun (hQproj_herm E₂).eq (0, i)) (0, j)
  have hP12_H : P₁₂.IsHermitian := by
    ext i j; exact congrFun (congrFun (hQproj_herm E₂).eq (1, i)) (1, j)
  have hBlkMul (X Y : Gate) (hX : ∀ r s i j, r ≠ s → X (r, i) (s, j) = 0)
      (hY : ∀ r s i j, r ≠ s → Y (r, i) (s, j) = 0) (r : Qubit) (i j : M) :
      (X * Y) (r, i) (r, j) = ∑ k : M, X (r, i) (r, k) * Y (r, k) (r, j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by rw [hX r q i k hqr.symm, zero_mul])
    · simp
  have hP01_sq : P₀₁ * P₀₁ = P₀₁ := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff1 hOff1 0 i j, hQproj_sq E₁]
  have hP11_sq : P₁₁ * P₁₁ = P₁₁ := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff1 hOff1 1 i j, hQproj_sq E₁]
  have hP02_sq : P₀₂ * P₀₂ = P₀₂ := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff2 hOff2 0 i j, hQproj_sq E₂]
  have hP12_sq : P₁₂ * P₁₂ = P₁₂ := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff2 hOff2 1 i j, hQproj_sq E₂]
  have hP0_orth : P₀₁ * P₀₂ = 0 := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff1 hOff2 0 i j, hQproj_orth]; rfl
  have hP1_orth : P₁₁ * P₁₂ = 0 := by
    ext i j; rw [Matrix.mul_apply, ← hBlkMul _ _ hOff1 hOff2 1 i j, hQproj_orth]; rfl
  -- Exact action of `a * (pauliZ ⊗ 1) * aᴴ` on `E₁` and `E₂` via `r3_g16_matching_edge_Z_exact` on `aᴴ`!
  have hZ_edge (u v : M) (huv : u ≠ v) (hSuv : ‖((c' : ℂ) * H u v)‖ = 1)
      (hSvu : ‖((c' : ℂ) * H v u)‖ = 1) :
      (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj ({u, v} : Finset M) =
        (1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M) := by
    have hZ1 := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice aᴴ ha' u v huv (by simpa [c', F', Fpkg'] using hSuv)
    have hZ2 := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice aᴴ ha' v u huv.symm (by simpa [c', F', Fpkg'] using hSvu)
    dsimp only at hZ1 hZ2
    have hA_eq (r s : Qubit) (m k : M) :
        (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) =
          (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
      rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
    ext ⟨r, m⟩ ⟨s, k⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single k]
      · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, one_mul]
        by_cases hk : k ∈ ({u, v} : Finset M)
        · simp only [hk, if_true, mul_one]
          have hHermZ : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ).IsHermitian := by
            rw [Matrix.IsHermitian]
            have hZh : (pauliZ : QMat)ᴴ = pauliZ := by
              ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hZh, Matrix.mul_assoc]
          have hSym := (congrFun (congrFun hHermZ.eq (r, m)) (s, k)).symm
          rw [hSym, Matrix.conjTranspose_apply, hA_eq s r k m]
          have hEntry (x y : M) (hxy : x ≠ y)
              (hZ : F'.A e3Vec x y = (c' : ℂ) * H x y ∧ F'.E e3Vec x y = (c' : ℂ) * H x y ∧
                (∀ t, t ≠ y → F'.A e3Vec x t = 0 ∧ F'.E e3Vec x t = 0) ∧
                (∀ t, F'.B e3Vec x t = 0 ∧ F'.B e3Vec t x = 0)) :
              star ((aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (s, x) (r, m)) =
                (1 : QMat) r s * Hnorm H c' ({x, y} : Finset M) m x := by
            rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases r with rfl | rfl
            · rw [← Fpkg'.2.1 e3Vec x m]
              by_cases hmy : m = y
              · subst hmy; rw [hZ.1, star_mul', Complex.star_def, Complex.conj_ofReal,
                  show (starRingEnd ℂ) (H x m) = H m x from congrFun (congrFun hH.eq m) x]
                simp [Hnorm, mul_comm]
              · rw [(hZ.2.2.1 m hmy).1, star_zero]
                by_cases hmx : m = x
                · subst hmx; simp [Hnorm, hDiag m]
                · simp [Hnorm, hmx, hmy]
            · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, x) (1, m) = 0 := by
                rw [← Fpkg'.2.2.1 e3Vec x m]; exact (hZ.2.2.2 m).1
              rw [hB0, star_zero]; simp [Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0)]
            · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, x) (0, m) = 0 := by
                have hHs := congrFun (congrFun hHermZ.eq (1, x)) (0, m)
                rw [Matrix.conjTranspose_apply] at hHs
                have h01 : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, m) (1, x) = 0 := by
                  rw [hA_eq 0 1 m x, ← Fpkg'.2.2.1 e3Vec m x]; exact (hZ.2.2.2 m).2
                rw [← hA_eq 1 0 x m, ← hHs, h01, star_zero]
              rw [hB0, star_zero]; simp [Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1)]
            · rw [← Fpkg'.2.2.2 e3Vec x m]
              by_cases hmy : m = y
              · subst hmy; rw [hZ.2.1, star_mul', Complex.star_def, Complex.conj_ofReal,
                  show (starRingEnd ℂ) (H x m) = H m x from congrFun (congrFun hH.eq m) x]
                simp [Hnorm, mul_comm]
              · rw [(hZ.2.2.1 m hmy).2, star_zero]
                by_cases hmx : m = x
                · subst hmx; simp [Hnorm, hDiag m]
                · simp [Hnorm, hmx, hmy]
          rcases Finset.mem_insert.mp hk with hku | hkv
          · subst hku; exact hEntry k v huv hZ1
          · rw [Finset.mem_singleton.mp hkv]
            have hPair : ({v, u} : Finset M) = {u, v} := Finset.pair_comm v u
            simpa only [hPair] using hEntry v u huv.symm hZ2
        · simp [hk, Hnorm]
      · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
      · simp
    · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
    · simp
  have hH_E1_eq : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' E₁) * a =
      (Matrix.diagonal ![1, 0] ⊗ₖ P₀₁) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁₁) := by
    have hZ := hZ_edge x₁ y₁ hxy1 hSat1 hSat1'
    have hPull : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' E₁) * a =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₁ * a) := by
      rw [← hZ]
      calc aᴴ * ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj E₁) * a
          = (aᴴ * a) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₁ * a) := by simp only [Matrix.mul_assoc]
        _ = (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₁ * a) := by rw [haL, Matrix.one_mul]
    rw [hPull]
    ext ⟨r, i⟩ ⟨s, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, hE1_blk,
          Matrix.sub_apply, Matrix.diagonal_apply]
        rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
          simp [pauliZ]
      · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
      · simp
    · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
        have hZ0 : pauliZ r q = 0 := by
          rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
            first | exact absurd rfl hqr | simp [pauliZ]
        simp [Matrix.kroneckerMap_apply, hZ0])
    · simp
  have hH_E2_eq : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' E₂) * a =
      (Matrix.diagonal ![1, 0] ⊗ₖ P₀₂) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁₂) := by
    have hZ := hZ_edge x₂ y₂ hxy2 hSat2 hSat2'
    have hPull : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' E₂) * a =
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₂ * a) := by
      rw [← hZ]
      calc aᴴ * ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj E₂) * a
          = (aᴴ * a) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₂ * a) := by simp only [Matrix.mul_assoc]
        _ = (pauliZ ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj E₂ * a) := by rw [haL, Matrix.one_mul]
    rw [hPull]
    ext ⟨r, i⟩ ⟨s, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single i]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, hE2_blk,
          Matrix.sub_apply, Matrix.diagonal_apply]
        rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
          simp [pauliZ]
      · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
      · simp
    · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
        have hZ0 : pauliZ r q = 0 := by
          rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
            first | exact absurd rfl hqr | simp [pauliZ]
        simp [Matrix.kroneckerMap_apply, hZ0])
    · simp
  -- Traces: `P₀₁.trace = 2`, `P₁₁.trace = 2`, `P₀₂.trace = 2`, `P₁₂.trace = 2`!
  have hTrPair (u v : M) (huv : u ≠ v) (P₀k P₁k : CMatrix M M)
      (hBlk : ∀ r s i j, (aᴴ * Qproj ({u, v} : Finset M) * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀k i j else if r = 1 ∧ s = 1 then P₁k i j else 0)
      (hHk : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M)) * a =
        (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁k)) :
      P₀k.trace = 2 ∧ P₁k.trace = 2 := by
    have hSum : P₀k.trace + P₁k.trace = 4 := by
      have h1 : (aᴴ * Qproj ({u, v} : Finset M) * a).trace = (Qproj ({u, v} : Finset M)).trace := by
        rw [Matrix.trace_mul_cycle, haR, Matrix.one_mul]
      have h2 : (Qproj ({u, v} : Finset M)).trace = 4 := by
        rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
        have hP : (mediatorSupportProj ({u, v} : Finset M)).trace = 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, mediatorSupportProj, Matrix.diagonal_apply_eq,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_pair huv]
          norm_num
        rw [hP]; norm_num
      have h3 : (aᴴ * Qproj ({u, v} : Finset M) * a).trace = P₀k.trace + P₁k.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hBlk]
        simp
      rw [← h3, h1, h2]
    have hDiff : P₀k.trace - P₁k.trace = 0 := by
      have h1 : (aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M)) * a).trace = 0 := by
        rw [Matrix.trace_mul_cycle, haR, Matrix.one_mul, Matrix.trace_kronecker]
        have h0 : (Hnorm H c' ({u, v} : Finset M)).trace = 0 := by
          simp [Matrix.trace, Matrix.diag_apply, Hnorm_diag_zero H hDiag]
        rw [h0, mul_zero]
      have h2 : ((Matrix.diagonal ![1, 0] ⊗ₖ P₀k) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁k)).trace =
          P₀k.trace - P₁k.trace := by
        rw [Matrix.trace_sub, Matrix.trace_kronecker, Matrix.trace_kronecker]
        simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      rw [← h2, ← hHk, h1]
    exact ⟨by linear_combination (hSum + hDiff) / 2, by linear_combination (hSum - hDiff) / 2⟩
  obtain ⟨hTr01, hTr11⟩ := hTrPair x₁ y₁ hxy1 P₀₁ P₁₁ hE1_blk hH_E1_eq
  obtain ⟨hTr02, hTr12⟩ := hTrPair x₂ y₂ hxy2 P₀₂ P₁₂ hE2_blk hH_E2_eq
  -- 5-line Scalar Compression `P₀_k * (P₁₁ + P₁₂) * P₀_k = c_k • P₀_k`!
  have hScalarComp (u v : M) (huv : u ≠ v) (hSuv : ‖((c' : ℂ) * H u v)‖ = 1)
      (hSvu : ‖((c' : ℂ) * H v u)‖ = 1) (P₀k P₁k : CMatrix M M)
      (hBlk : ∀ r s i j, (aᴴ * Qproj ({u, v} : Finset M) * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀k i j else if r = 1 ∧ s = 1 then P₁k i j else 0)
      (hHk : aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M)) * a =
        (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁k)) :
      ∃ ck : ℂ, P₀k * (P₁₁ + P₁₂) * P₀k = ck • P₀k := by
    let Qk : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj ({u, v} : Finset M) + Hnorm H c' ({u, v} : Finset M))
    have hQk_eq : Qk = fun i j =>
        if i = u ∧ j = u then (1 / 2 : ℂ)
        else if i = v ∧ j = v then (1 / 2 : ℂ)
        else if i = u ∧ j = v then ((c' : ℂ) * H u v) / 2
        else if i = v ∧ j = u then star ((c' : ℂ) * H u v) / 2
        else 0 := by
      ext i j
      simp only [Qk, Matrix.smul_apply, Matrix.add_apply, mediatorSupportProj, Matrix.diagonal_apply,
        Hnorm, smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
      by_cases hiu : i = u
      · by_cases hju : j = u
        · simp [hiu, hju, hDiag u]
        · by_cases hjv : j = v
          · simp [hiu, hjv, huv, huv.symm, div_eq_inv_mul]
          · simp [hiu, hju, hjv, Ne.symm hju]
      · by_cases hiv : i = v
        · by_cases hju : j = u
          · have hSym : star ((c' : ℂ) * H u v) = (c' : ℂ) * H v u := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal,
                show (starRingEnd ℂ) (H u v) = H v u from congrFun (congrFun hH.eq v) u, mul_comm]
            simp [hiv, hju, huv, huv.symm, hSym, div_eq_inv_mul]
          · by_cases hjv : j = v
            · simp [hiv, hjv, huv.symm, hDiag v]
            · simp [hiv, hju, hjv, Ne.symm hjv]
        · simp [hiu, hiv]
    have hLamUnit : ((c' : ℂ) * H u v) * star ((c' : ℂ) * H u v) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hSuv]; norm_num
    have hPullQk : aᴴ * ((1 : QMat) ⊗ₖ Qk) * a = Matrix.diagonal ![1, 0] ⊗ₖ P₀k := by
      have h1 : aᴴ * Qproj ({u, v} : Finset M) * a =
          (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) + (Matrix.diagonal ![0, 1] ⊗ₖ P₁k) := by
        ext ⟨r, i⟩ ⟨s, j⟩
        rw [hBlk]; rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
          simp [Matrix.kroneckerMap_apply]
      calc aᴴ * ((1 : QMat) ⊗ₖ Qk) * a
          = (1 / 2 : ℂ) • (aᴴ * Qproj ({u, v} : Finset M) * a +
              aᴴ * ((1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M)) * a) := by
                simp only [Qk, Matrix.kronecker_smul, Matrix.kronecker_add, Matrix.mul_smul,
                  Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
        _ = (1 / 2 : ℂ) • (((Matrix.diagonal ![1, 0] ⊗ₖ P₀k) + (Matrix.diagonal ![0, 1] ⊗ₖ P₁k)) +
              ((Matrix.diagonal ![1, 0] ⊗ₖ P₀k) - (Matrix.diagonal ![0, 1] ⊗ₖ P₁k))) := by rw [h1, hHk]
        _ = Matrix.diagonal ![1, 0] ⊗ₖ P₀k := by ext ⟨r, i⟩ ⟨s, j⟩; simp; ring
    have hPushQk : a * (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) * aᴴ = (1 : QMat) ⊗ₖ Qk := by
      rw [← hPullQk]
      calc a * (aᴴ * ((1 : QMat) ⊗ₖ Qk) * a) * aᴴ
          = (a * aᴴ) * ((1 : QMat) ⊗ₖ Qk) * (a * aᴴ) := by simp only [Matrix.mul_assoc]
        _ = (1 : QMat) ⊗ₖ Qk := by rw [haR, Matrix.one_mul, Matrix.mul_one]
    -- Apply `r3_g16_saturated_edge_pauliXY_tensor` to `aᴴ` on `(u, v)` and `(v, u)`!
    have hXY1 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      v u huv.symm (by simpa [c', F', Fpkg'] using hSvu)
    have hXY2 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      u v huv (by simpa [c', F', Fpkg'] using hSuv)
    dsimp only at hXY1 hXY2
    let X : Gate := a * (pauliX ⊗ₖ (1 : CMatrix M M)) * aᴴ
    have hX_row (w : M) (hw : w ∈ ({u, v} : Finset M)) (r s : Qubit) (k : M) :
        X (r, w) (s, k) = pauliZ r s * F'.A e1Vec w k := by
      have hX_eq : X = aᴴᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * aᴴ := by simp [X]
      rw [hX_eq]
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hXY1.2.2.2.2.1 r s k
      · rw [Finset.mem_singleton.mp hwv]; exact hXY2.2.2.2.2.1 r s k
    have hX_herm : X.IsHermitian := by
      rw [Matrix.IsHermitian]
      have hXh : (pauliX : QMat)ᴴ = pauliX := by ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX]
      simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hXh, Matrix.mul_assoc]
    -- Compute `Qproj {u, v} * (X * Qproj T * X) * Qproj {u, v} = 1_A ⊗ C`!
    let C : CMatrix M M := fun i j => ∑ k ∈ T, F'.A e1Vec i k * star (F'.A e1Vec j k)
    have hSand : Qproj ({u, v} : Finset M) * (X * Qproj T * X) * Qproj ({u, v} : Finset M) =
        (1 : QMat) ⊗ₖ (mediatorSupportProj ({u, v} : Finset M) * C * mediatorSupportProj ({u, v} : Finset M)) := by
      ext ⟨r, i⟩ ⟨s, j⟩
      have hLHS : (Qproj ({u, v} : Finset M) * (X * Qproj T * X) * Qproj ({u, v} : Finset M)) (r, i) (s, j) =
          if i ∈ ({u, v} : Finset M) ∧ j ∈ ({u, v} : Finset M) then (X * Qproj T * X) (r, i) (s, j) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single j]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
                  Matrix.diagonal_apply_eq]
                by_cases hi : i ∈ ({u, v} : Finset M) <;> by_cases hj : j ∈ ({u, v} : Finset M) <;> simp [hi, hj]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
        · simp
      have hRHS : ((1 : QMat) ⊗ₖ (mediatorSupportProj ({u, v} : Finset M) * C * mediatorSupportProj ({u, v} : Finset M))) (r, i) (s, j) =
          if i ∈ ({u, v} : Finset M) ∧ j ∈ ({u, v} : Finset M) then (1 : QMat) r s * C i j else 0 := by
        simp only [Matrix.kroneckerMap_apply]
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
            by_cases hi : i ∈ ({u, v} : Finset M) <;> by_cases hj : j ∈ ({u, v} : Finset M) <;> simp [hi, hj]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      rw [hLHS, hRHS]
      split_ifs with hij
      · rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hMid (q : Qubit) (k : M) : (X * Qproj T) (r, i) (q, k) = if k ∈ T then X (r, i) (q, k) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single k]
            · simp [mediatorSupportProj, Matrix.kroneckerMap_apply]
            · intro m _ hmk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hmk]
            · simp
          · intro p _ hpq; exact Finset.sum_eq_zero (fun m _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpq])
          · simp
        have hXcol (q : Qubit) (k : M) : X (q, k) (s, j) = pauliZ q s * star (F'.A e1Vec j k) := by
          rw [← congrFun (congrFun hX_herm.eq (q, k)) (s, j), Matrix.conjTranspose_apply,
            hX_row j hij.2 s q k, star_mul']
          have hZ_sym : star (pauliZ s q) = pauliZ q s := by
            rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;> simp [pauliZ]
          rw [hZ_sym, mul_comm]
        calc ∑ q : Qubit, ∑ k : M, (X * Qproj T) (r, i) (q, k) * X (q, k) (s, j)
            = ∑ q : Qubit, ∑ k ∈ T, (pauliZ r q * F'.A e1Vec i k) * (pauliZ q s * star (F'.A e1Vec j k)) := by
                apply Finset.sum_congr rfl; intro q _
                rw [← Finset.sum_subset (Finset.subset_univ T)]
                · apply Finset.sum_congr rfl; intro k hk
                  rw [hMid q k, if_pos hk, hX_row i hij.1 r q k, hXcol q k]
                · intro k _ hk; rw [hMid q k, if_neg hk, zero_mul]
          _ = (∑ q : Qubit, pauliZ r q * pauliZ q s) * ∑ k ∈ T, F'.A e1Vec i k * star (F'.A e1Vec j k) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro q _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = (1 : QMat) r s * C i j := by
                congr 1
                rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                  simp [Fin.sum_univ_two, pauliZ]
      · rfl
    have hQk_mul_proj : Qk * mediatorSupportProj ({u, v} : Finset M) = Qk := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
        by_cases hj : j ∈ ({u, v} : Finset M)
        · simp [hj]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hQk_eq, hj.1, hj.2]
      · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
      · simp
    have hProj_mul_Qk : mediatorSupportProj ({u, v} : Finset M) * Qk = Qk := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
        by_cases hi : i ∈ ({u, v} : Finset M)
        · simp [hi]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hQk_eq, hi.1, hi.2]
      · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    have hRank1 : Qk * C * Qk = (Qk * C).trace • Qk := by
      rw [hQk_eq]; exact edge_rank1_proj_sandwich u v huv ((c' : ℂ) * H u v) hLamUnit C
    refine ⟨(Qk * C).trace, ?_⟩
    -- Conjugate `((1 ⊗ Qk) * (X * Qproj T * X) * (1 ⊗ Qk)) = ck • (1 ⊗ Qk)` back by `aᴴ`!
    have hConj : (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) * (aᴴ * (X * Qproj T * X) * a) *
        (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) = (Qk * C).trace • (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) := by
      have hMid : ((1 : QMat) ⊗ₖ Qk) * (X * Qproj T * X) * ((1 : QMat) ⊗ₖ Qk) =
          (Qk * C).trace • ((1 : QMat) ⊗ₖ Qk) := by
        calc ((1 : QMat) ⊗ₖ Qk) * (X * Qproj T * X) * ((1 : QMat) ⊗ₖ Qk)
            = (((1 : QMat) ⊗ₖ Qk) * Qproj ({u, v} : Finset M)) * (X * Qproj T * X) *
                (Qproj ({u, v} : Finset M) * ((1 : QMat) ⊗ₖ Qk)) := by
                  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
                    hQk_mul_proj, hProj_mul_Qk]
          _ = ((1 : QMat) ⊗ₖ Qk) * (Qproj ({u, v} : Finset M) * (X * Qproj T * X) *
                Qproj ({u, v} : Finset M)) * ((1 : QMat) ⊗ₖ Qk) := by simp only [Matrix.mul_assoc]
          _ = ((1 : QMat) ⊗ₖ Qk) * ((1 : QMat) ⊗ₖ (mediatorSupportProj ({u, v} : Finset M) * C *
                mediatorSupportProj ({u, v} : Finset M))) * ((1 : QMat) ⊗ₖ Qk) := by rw [hSand]
          _ = (1 : QMat) ⊗ₖ ((Qk * mediatorSupportProj ({u, v} : Finset M)) * C *
                (mediatorSupportProj ({u, v} : Finset M) * Qk)) := by
                  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
                  simp only [Matrix.mul_assoc]
          _ = (1 : QMat) ⊗ₖ (Qk * C * Qk) := by rw [hQk_mul_proj, hProj_mul_Qk]
          _ = (Qk * C).trace • ((1 : QMat) ⊗ₖ Qk) := by rw [hRank1, Matrix.kronecker_smul]
      have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
      calc (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) * (aᴴ * (X * Qproj T * X) * a) * (Matrix.diagonal ![1, 0] ⊗ₖ P₀k)
          = aᴴ * ((a * (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) * aᴴ) * (X * Qproj T * X) *
              (a * (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) * aᴴ)) * a := by
                simp only [Matrix.mul_assoc, hA1, haL, Matrix.mul_one]
        _ = aᴴ * (((1 : QMat) ⊗ₖ Qk) * (X * Qproj T * X) * ((1 : QMat) ⊗ₖ Qk)) * a := by rw [hPushQk]
        _ = (Qk * C).trace • (aᴴ * ((1 : QMat) ⊗ₖ Qk) * a) := by
              rw [hMid, Matrix.mul_smul, Matrix.smul_mul]
        _ = (Qk * C).trace • (Matrix.diagonal ![1, 0] ⊗ₖ P₀k) := by rw [hPullQk]
    have hXTX : aᴴ * (X * Qproj T * X) * a =
        (pauliX ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj T * a) * (pauliX ⊗ₖ (1 : CMatrix M M)) := by
      have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
      simp only [X, Matrix.mul_assoc, hA1, haL, Matrix.mul_one]
    rw [hXTX] at hConj
    have h00_XTX (i j : M) :
        ((pauliX ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj T * a) * (pauliX ⊗ₖ (1 : CMatrix M M))) (0, i) (0, j) =
          (P₁₁ + P₁₂) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
      · rw [Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
          · rw [Finset.sum_eq_single i]
            · simp [pauliX, Matrix.kroneckerMap_apply, hT_blk]
            · intro k _ hki; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hki)]
            · simp
          · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by
              have hX0 : pauliX 0 q = 0 := by
                rcases qubit_cases q with rfl | rfl
                · simp [pauliX]
                · exact absurd rfl hq1
              simp [Matrix.kroneckerMap_apply, hX0])
          · simp
        · intro k _ hkj; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkj]
        · simp
      · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by
          have hX0 : pauliX q 0 = 0 := by
            rcases qubit_cases q with rfl | rfl
            · simp [pauliX]
            · exact absurd rfl hq1
          simp [Matrix.kroneckerMap_apply, hX0])
      · simp
    ext i j
    have hE := congrFun (congrFun hConj (0, i)) (0, j)
    let D0 : QMat := Matrix.diagonal (![1, 0] : Qubit → ℂ)
    have hL : ((D0 ⊗ₖ P₀k) *
        ((pauliX ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj T * a) * (pauliX ⊗ₖ (1 : CMatrix M M))) *
        (D0 ⊗ₖ P₀k)) (0, i) (0, j) = (P₀k * (P₁₁ + P₁₂) * P₀k) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
      · simp only [D0, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, one_mul]
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro k _
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
        · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, one_mul]
          rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro m _; rw [h00_XTX m k]
        · intro q _ hq0; exact Finset.sum_eq_zero (fun m _ => by
            have hD0 : Matrix.diagonal (![1, 0] : Qubit → ℂ) 0 q = 0 := by
              rw [Matrix.diagonal_apply_ne _ (Ne.symm hq0)]
            simp [Matrix.kroneckerMap_apply, hD0])
        · simp
      · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by
          have hD0 : Matrix.diagonal (![1, 0] : Qubit → ℂ) q 0 = 0 := by
            rw [Matrix.diagonal_apply_ne _ hq0]
          simp [D0, Matrix.kroneckerMap_apply, hD0])
      · simp
    change ((D0 ⊗ₖ P₀k) *
        ((pauliX ⊗ₖ (1 : CMatrix M M)) * (aᴴ * Qproj T * a) * (pauliX ⊗ₖ (1 : CMatrix M M))) *
        (D0 ⊗ₖ P₀k)) (0, i) (0, j) = _ at hE
    rw [hL] at hE
    simpa [Matrix.smul_apply, Matrix.kroneckerMap_apply] using hE
  obtain ⟨c₁, hComp1⟩ := hScalarComp x₁ y₁ hxy1 hSat1 hSat1' P₀₁ P₁₁ hE1_blk hH_E1_eq
  obtain ⟨c₂, hComp2⟩ := hScalarComp x₂ y₂ hxy2 hSat2 hSat2' P₀₂ P₁₂ hE2_blk hH_E2_eq
  -- Diagonal sums `P₀₁ + P₁₁ = diag(d₁)` and `P₀₂ + P₁₂ = diag(d₂)`!
  have hRedA : reducedA_r3 ctx.ω.matrix = (1 / 2 : ℂ) • (1 : QMat) :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA).2.1
  -- `a` maps `compSet c` to a 4-vertex `Good4` set `S_a` (by `g16_image_shape`)
  obtain ⟨S_a, hMove_a, _⟩ := g16_image_shape ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 a ha hA
  dsimp only at hMove_a
  have hMove_aW : localLiftA a * Wproj (compSet H hH c) * (localLiftA a)ᴴ = Wproj S_a := by
    rw [wproj_eq_localLiftA, wproj_eq_localLiftA, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul, hMove_a]
  -- Every vertex `u` in `E₁` or `E₂` is outside `compSet c`, and `compSet c` contains an edge!
  have hEdgeInC : ∃ p q : M, p ∈ compSet H hH c ∧ q ∈ compSet H hH c ∧ p ≠ q ∧ H p q ≠ 0 := by
    obtain ⟨p, hp, q, _, hpq, _, _, hHpq, _⟩ := exists_two_neighbors_in_large_component H hH c hc
    have hpc : compOf H hH p = c := (Finset.mem_filter.mp hp).2
    have hq : q ∈ compSet H hH c := by
      show q ∈ Finset.univ.filter (fun i => compOf H hH i = c)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH p q).mpr (Relation.ReflTransGen.single ⟨hpq, hHpq⟩)).symm.trans hpc⟩
    exact ⟨p, q, hp, hq, hpq, hHpq⟩
  have hX1NotC : x₁ ∉ compSet H hH c := by
    intro hxC
    have hEq : compSet H hH c = ({x₁, y₁} : Finset M) := by
      rw [← (Finset.mem_filter.mp hxC).2, hE1.2.1]
    rw [hEq, Finset.card_pair hxy1] at hc; omega
  have hEffLiftA (u : M) (i j : M) :
      compressedEffect ctx.ω.matrix (localLiftA a) u i j =
        (1 / 2 : ℂ) * ((aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (0, i) (0, j) +
          (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (1, i) (1, j)) := by
    apply compressedEffect_of_localLiftA ctx (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (localLiftA a) u hRedA
    have hMid : ((1 : PMat) ⊗ₖ Matrix.single u u (1 : ℂ)) =
        localLiftA ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha12 : a1 = a2 <;> by_cases hb12 : b1 = b2 <;> simp [ha12, hb12]
    rw [hMid, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose,
      ← HeadlineShadowGQFTExclusion.localLiftA_mul, ← HeadlineShadowGQFTExclusion.localLiftA_mul]
  have hPopDiagEdge (u : M) :
      compressedEffect ctx.ω.matrix (localLiftA a) u =
        Matrix.diagonal (fun i => compressedEffect ctx.ω.matrix (localLiftA a) u i i) := by
    by_cases huS : u ∈ S_a
    · exact (r3_g16_w_compressedEffect_diagonal_of_outside_edge ctx H hDiag hNe hKern
        (localLiftA a) ha (compSet H hH c) S_a hMove_aW x₁ y₁ hE1.1 (Or.inl hX1NotC) u huS).2.2
    · have hInL : InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA a) u) := by
        apply mem_L_complex_of_ann_kern H hDiag hNe
        intro X hXd hTrH
        exact (ctx.hAnn (localLiftA a) ha X ((hKern X).mpr ⟨hXd, hTrH⟩)).2 u
      obtain ⟨diagF, lam, hF⟩ := hInL
      obtain ⟨p, q, hp, hq, hpq, hHpq⟩ := hEdgeInC
      have hInterA : Qproj S_a * a = a * Qproj (compSet H hH c) := by
        rw [← hMove_a, Matrix.mul_assoc (a * _), haL, Matrix.mul_one]
      have hRowZero (r s : Qubit) (k : M) (hk : k ∈ compSet H hH c) : a (r, u) (s, k) = 0 := by
        have h0 := congrFun (congrFun hInterA (r, u)) (s, k)
        have hL : (Qproj S_a * a) (r, u) (s, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single u]
            · simp [mediatorSupportProj, huS]
            · intro x _ hxu; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hxu)]
            · simp
          · intro t _ htr; exact Finset.sum_eq_zero (fun x _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm htr)])
          · simp
        have hR : (a * Qproj (compSet H hH c)) (r, u) (s, k) = a (r, u) (s, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single k]
            · simp [mediatorSupportProj, hk]
            · intro x _ hxk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hxk]
            · simp
          · intro t _ hts; exact Finset.sum_eq_zero (fun x _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hts])
          · simp
        rw [hL, hR] at h0; exact h0.symm
      have hZeroPQ : compressedEffect ctx.ω.matrix (localLiftA a) u p q = 0 := by
        rw [hEffLiftA u p q]
        have hBlk0 (t : Qubit) : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) (t, p) (t, q) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro m _
          have hL : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ))) (t, p) (r, m) =
              if m = u then aᴴ (t, p) (r, u) else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single u]
              · by_cases hmu : m = u
                · subst hmu; simp [Matrix.kroneckerMap_apply]
                · simp [Matrix.kroneckerMap_apply, hmu, Ne.symm hmu]
              · intro x _ hxu; simp [Matrix.kroneckerMap_apply, Ne.symm hxu]
              · simp
            · intro s _ hsr; exact Finset.sum_eq_zero (fun x _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hsr])
            · simp
          rw [hL]
          split_ifs with hmu
          · subst hmu; rw [hRowZero r t q hq, mul_zero]
          · rw [zero_mul]
        simp [hBlk0 0, hBlk0 1]
      have hLam0 : lam = 0 := by
        have hEq := congrFun (congrFun hF p) q
        simp only [hZeroPQ, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, zero_add, Matrix.smul_apply, smul_eq_mul] at hEq
        exact (mul_eq_zero.mp hEq.symm).resolve_right hHpq
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp only [Matrix.diagonal_apply_ne _ hij]
        have hEq := congrFun (congrFun hF i) j
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul,
          hLam0, zero_mul] at hEq
        exact hEq
  have hEdgeSumDiag (u v : M) (huv : u ≠ v) (P₀k P₁k : CMatrix M M)
      (hBlk : ∀ r s i j, (aᴴ * Qproj ({u, v} : Finset M) * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀k i j else if r = 1 ∧ s = 1 then P₁k i j else 0)
      (hPHerm0 : P₀k.IsHermitian) (hPHerm1 : P₁k.IsHermitian)
      (hPsq0 : P₀k * P₀k = P₀k) (hPsq1 : P₁k * P₁k = P₁k) :
      ∃ dk : M → ℝ, (∀ m, 0 ≤ dk m) ∧ P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ)) := by
    have hEffEq : compressedEffect ctx.ω.matrix (localLiftA a) u +
        compressedEffect ctx.ω.matrix (localLiftA a) v = (1 / 2 : ℂ) • (P₀k + P₁k) := by
      ext i j
      have hEu := hEffLiftA u i j
      have hEv := hEffLiftA v i j
      have hSumS : ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) + ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) =
          Qproj ({u, v} : Finset M) := by
        rw [← Matrix.kronecker_add]; congr 1; ext p q
        simp only [Matrix.add_apply, Matrix.single_apply, mediatorSupportProj, Matrix.diagonal_apply,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hpq : p = q
        · subst hpq; by_cases hpu : p = u
          · subst hpu; simp [huv, huv.symm]
          · by_cases hpv : p = v
            · subst hpv; simp [huv, huv.symm]
            · simp [hpu, hpv, Ne.symm hpu, Ne.symm hpv]
        · have h1 : ¬ (u = p ∧ u = q) := fun ⟨x, y⟩ => hpq (x.symm.trans y)
          have h2 : ¬ (v = p ∧ v = q) := fun ⟨x, y⟩ => hpq (x.symm.trans y)
          simp [hpq, h1, h2]
      have hAdd : (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single u u (1 : ℂ)) * a) +
          (aᴴ * ((1 : QMat) ⊗ₖ Matrix.single v v (1 : ℂ)) * a) = aᴴ * Qproj ({u, v} : Finset M) * a := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hSumS]
      have h00 := congrFun (congrFun hAdd (0, i)) (0, j)
      have h11 := congrFun (congrFun hAdd (1, i)) (1, j)
      rw [hBlk] at h00 h11
      simp only [Matrix.add_apply, hEu, hEv, Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.add_apply, and_self, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h00 h11
      linear_combination (1 / 2 : ℂ) * (h00 + h11)
    have hRealDiag (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) (m : M) :
        0 ≤ (P m m).re ∧ (P m m).im = 0 := by
      have hIm : (P m m).im = 0 := by
        have h := congrFun (congrFun hPh.eq m) m
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h
        exact h
      have hRe : 0 ≤ (P m m).re := by
        have h := congrArg Complex.re (congrFun (congrFun hPs m) m)
        rw [Matrix.mul_apply, Complex.re_sum] at h
        rw [← h]
        apply Finset.sum_nonneg; intro k _
        have hSym : P k m = star (P m k) := (congrFun (congrFun hPh.eq k) m).symm
        rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      exact ⟨hRe, hIm⟩
    refine ⟨fun m => (P₀k m m + P₁k m m).re, fun m => ?_, ?_⟩
    · simp only [Complex.add_re]
      linarith [(hRealDiag P₀k hPHerm0 hPsq0 m).1, (hRealDiag P₁k hPHerm1 hPsq1 m).1]
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im, Complex.add_im, (hRealDiag P₀k hPHerm0 hPsq0 i).2,
            (hRealDiag P₁k hPHerm1 hPsq1 i).2, add_zero]
      · simp only [Matrix.diagonal_apply_ne _ hij]
        have h1 := congrFun (congrFun hEffEq i) j
        rw [hPopDiagEdge u, hPopDiagEdge v] at h1
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero, Matrix.smul_apply, smul_eq_mul] at h1
        simp only [Matrix.add_apply] at h1 ⊢
        linear_combination -2 * h1
  obtain ⟨d₁, hd₁_nn, hSum1⟩ := hEdgeSumDiag x₁ y₁ hxy1 P₀₁ P₁₁ hE1_blk hP01_H hP11_H hP01_sq hP11_sq
  obtain ⟨d₂, hd₂_nn, hSum2⟩ := hEdgeSumDiag x₂ y₂ hxy2 P₀₂ P₁₂ hE2_blk hP02_H hP12_H hP02_sq hP12_sq
  -- Set `P₀ := P₀₁ + P₀₂`, `P₁ := P₁₁ + P₁₂` and establish their projector & support identities!
  set P₀ : CMatrix M M := P₀₁ + P₀₂
  set P₁ : CMatrix M M := P₁₁ + P₁₂
  have hP0_H : P₀.IsHermitian := hP01_H.add hP02_H
  have hP1_H : P₁.IsHermitian := hP11_H.add hP12_H
  have hP02_01 : P₀₂ * P₀₁ = 0 := by
    have h := congrArg Matrix.conjTranspose hP0_orth
    rwa [Matrix.conjTranspose_mul, hP01_H.eq, hP02_H.eq, Matrix.conjTranspose_zero] at h
  have hP12_11 : P₁₂ * P₁₁ = 0 := by
    have h := congrArg Matrix.conjTranspose hP1_orth
    rwa [Matrix.conjTranspose_mul, hP11_H.eq, hP12_H.eq, Matrix.conjTranspose_zero] at h
  have hP0_sq : P₀ * P₀ = P₀ := by
    simp only [P₀, Matrix.add_mul, Matrix.mul_add, hP01_sq, hP02_sq, hP0_orth, hP02_01, add_zero, zero_add]
  have hP1_sq : P₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.add_mul, Matrix.mul_add, hP11_sq, hP12_sq, hP1_orth, hP12_11, add_zero, zero_add]
  have hSumP : P₀ + P₁ = Matrix.diagonal (fun k => ((d₁ k + d₂ k : ℝ) : ℂ)) := by
    calc P₀ + P₁ = (P₀₁ + P₁₁) + (P₀₂ + P₁₂) := by dsimp only [P₀, P₁]; abel
      _ = Matrix.diagonal (fun k => (d₁ k : ℂ)) + Matrix.diagonal (fun k => (d₂ k : ℂ)) := by rw [hSum1, hSum2]
      _ = Matrix.diagonal (fun k => ((d₁ k + d₂ k : ℝ) : ℂ)) := by
            ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_add]
            split_ifs <;> simp
  let eVec (k : M) : M → ℂ := fun i => if i = k then 1 else 0
  have hDiagVec (f : M → ℂ) (k : M) : (Matrix.diagonal f).mulVec (eVec k) = f k • eVec k := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, eVec, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · by_cases hik : i = k <;> simp [hik]
    · intro j _ hjk; simp [hjk]
    · simp
  have hP_le_one (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) (k : M) :
      (P k k).re ≤ 1 ∧ ((P k k).re = 1 → P.mulVec (eVec k) = eVec k) := by
    have hIm : (P k k).im = 0 := by
      have h := congrFun (congrFun hPh.eq k) k
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at h
      exact h
    have hDiagEq : ∑ i : M, Complex.normSq (P i k) = (P k k).re := by
      have h := congrArg Complex.re (congrFun (congrFun hPs k) k)
      rw [Matrix.mul_apply, Complex.re_sum] at h
      rw [← h]
      apply Finset.sum_congr rfl; intro i _
      have hSym : P k i = star (P i k) := (congrFun (congrFun hPh.eq k) i).symm
      rw [hSym, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hTermLe : Complex.normSq (P k k) ≤ (P k k).re := by
      rw [← hDiagEq]
      exact Finset.single_le_sum (f := fun i => Complex.normSq (P i k))
        (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
    have hSq : Complex.normSq (P k k) = (P k k).re ^ 2 := by
      rw [Complex.normSq_apply, hIm]; ring
    rw [hSq] at hTermLe
    refine ⟨by nlinarith, fun hEq1 => ?_⟩
    have hRest0 : ∑ i ∈ Finset.univ.erase k, Complex.normSq (P i k) = 0 := by
      have hAdd := Finset.add_sum_erase Finset.univ (fun i => Complex.normSq (P i k)) (Finset.mem_univ k)
      dsimp only at hAdd
      rw [hDiagEq, hEq1, hSq, hEq1] at hAdd; linarith
    have hOff0 : ∀ i, i ≠ k → P i k = 0 := fun i hik =>
      Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Complex.normSq_nonneg _)).mp hRest0 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ _⟩))
    ext i
    have hMV : P.mulVec (eVec k) i = P i k := by
      simp only [Matrix.mulVec, dotProduct, eVec]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · simp
    rw [hMV]
    by_cases hik : i = k
    · subst hik; simp only [eVec, if_true]
      exact Complex.ext (by simpa using hEq1) (by simpa using hIm)
    · simp [eVec, hik, hOff0 i hik]
  -- Helper: if `P` is a Hermitian idempotent with `P k k = 0`, then row `k` and col `k` of `P` are `0`!
  have hZeroRow (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) (k : M) (hk : (P k k).re = 0) :
      ∀ j, P k j = 0 ∧ P j k = 0 := by
    have hSum0 : ∑ j : M, Complex.normSq (P k j) = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hPs k) k)
      rw [Matrix.mul_apply, Complex.re_sum, hk] at h
      rw [← h]
      apply Finset.sum_congr rfl; intro j _
      have hSym : P j k = star (P k j) := (congrFun (congrFun hPh.eq j) k).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    intro j
    have h1 : P k j = 0 := Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hSum0 j (Finset.mem_univ j))
    have h2 : P j k = 0 := by
      have hSym : P j k = star (P k j) := (congrFun (congrFun hPh.eq j) k).symm
      rw [hSym, h1, star_zero]
    exact ⟨h1, h2⟩
  -- Helper: if `P₀k * P₁ * P₀k = P₀k` (i.e. `ck = 1`), then `P₁ * P₀k = P₀k`!
  have hSubProj (Pk : CMatrix M M) (hPkh : Pk.IsHermitian) (hPksq : Pk * Pk = Pk)
      (hLe : Pk * P₁ * Pk = Pk) : P₁ * Pk = Pk := by
    have hDiff : ((1 - P₁) * Pk)ᴴ * ((1 - P₁) * Pk) = 0 := by
      have h1P1_h : (1 - P₁)ᴴ = 1 - P₁ := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1_H.eq]
      have h1P1_sq : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP1_sq]; abel
      calc ((1 - P₁) * Pk)ᴴ * ((1 - P₁) * Pk)
          = Pk * ((1 - P₁) * (1 - P₁)) * Pk := by
              rw [Matrix.conjTranspose_mul, hPkh.eq, h1P1_h]; simp only [Matrix.mul_assoc]
        _ = Pk * (1 - P₁) * Pk := by rw [h1P1_sq]
        _ = Pk * Pk - Pk * P₁ * Pk := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = 0 := by rw [hPksq, hLe, sub_self]
    have hZero : (1 - P₁) * Pk = 0 := by
      ext i j
      have hSum0 : ∑ r : M, Complex.normSq (((1 - P₁) * Pk) r j) = 0 := by
        have h := congrArg Complex.re (congrFun (congrFun hDiff j) j)
        rw [Matrix.mul_apply, Matrix.zero_apply, Complex.zero_re, Complex.re_sum] at h
        rw [← h]
        apply Finset.sum_congr rfl; intro r _
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Complex.normSq_nonneg _)).mp hSum0 i (Finset.mem_univ i))
    rw [Matrix.sub_mul, Matrix.one_mul] at hZero
    exact (sub_eq_zero.mp hZero).symm
  -- Helper: if `c₁ = 1 ∧ c₂ = 1`, then `P₀ = P₁`!
  have hBothOne : c₁ = 1 → c₂ = 1 → P₀ = P₁ := by
    intro h1 h2
    rw [h1, one_smul] at hComp1
    rw [h2, one_smul] at hComp2
    have hP1P0 : P₁ * P₀ = P₀ := by
      rw [Matrix.mul_add, hSubProj P₀₁ hP01_H hP01_sq hComp1, hSubProj P₀₂ hP02_H hP02_sq hComp2]
    have hP0P1 : P₀ * P₁ = P₀ := by
      have h := congrArg Matrix.conjTranspose hP1P0
      rwa [Matrix.conjTranspose_mul, hP0_H.eq, hP1_H.eq] at h
    have hDiff : (P₁ - P₀)ᴴ * (P₁ - P₀) = P₁ - P₀ := by
      rw [Matrix.conjTranspose_sub, hP1_H.eq, hP0_H.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hP1_sq, hP0_sq, hP1P0, hP0P1]; abel
    have hTr0 : ((P₁ - P₀)ᴴ * (P₁ - P₀)).trace = 0 := by
      rw [hDiff, Matrix.trace_sub]
      simp only [P₀, P₁, Matrix.trace_add, hTr01, hTr02, hTr11, hTr12]; norm_num
    have hSum0 : ∑ i : M, ∑ j : M, Complex.normSq ((P₁ - P₀) i j) = 0 := by
      have hRe := congrArg Complex.re hTr0
      rw [Matrix.trace, Complex.re_sum, Complex.zero_re] at hRe
      rw [← hRe, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hZ : P₁ - P₀ = 0 := by
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => Finset.sum_nonneg
        (fun s _ => Complex.normSq_nonneg _))).mp hSum0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ j))
    exact (sub_eq_zero.mp hZ).symm
  -- Helper: if `d₁ k + d₂ k = 2`, then `P₁ (P₀₁ e_k) = P₀₁ e_k` and `P₁ (P₀₂ e_k) = P₀₂ e_k`!
  have hFix_of_sum2 (k : M) (hk2 : d₁ k + d₂ k = 2) :
      P₁.mulVec (eVec k) = eVec k ∧
      P₁.mulVec (P₀₁.mulVec (eVec k)) = P₀₁.mulVec (eVec k) ∧
      P₁.mulVec (P₀₂.mulVec (eVec k)) = P₀₂.mulVec (eVec k) := by
    have hSumRe : (P₀ k k).re + (P₁ k k).re = 2 := by
      have h := congrArg Complex.re (congrFun (congrFun hSumP k) k)
      simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
      linarith
    have h0le := (hP_le_one P₀ hP0_H hP0_sq k).1
    have h1le := (hP_le_one P₁ hP1_H hP1_sq k).1
    have hP1_ek : P₁.mulVec (eVec k) = eVec k := (hP_le_one P₁ hP1_H hP1_sq k).2 (by linarith)
    have h1 : P₁₁.mulVec (eVec k) = (d₁ k : ℂ) • eVec k - P₀₁.mulVec (eVec k) := by
      have h := congrArg (fun X : CMatrix M M => X.mulVec (eVec k)) hSum1
      dsimp only at h
      rw [Matrix.add_mulVec, hDiagVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢
      linear_combination hi
    have h1_P1 : P₁.mulVec (P₁₁.mulVec (eVec k)) = P₁₁.mulVec (eVec k) := by
      rw [show P₁ = P₁₁ + P₁₂ from rfl, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hP11_sq, hP12_11, Matrix.zero_mulVec, add_zero]
    have hFix1 : P₁.mulVec (P₀₁.mulVec (eVec k)) = P₀₁.mulVec (eVec k) := by
      have hA := congrArg P₁.mulVec h1
      rw [h1_P1, Matrix.mulVec_sub, Matrix.mulVec_smul, hP1_ek, h1] at hA
      ext i; have hi := congrFun hA i; simp only [Pi.sub_apply, Pi.smul_apply] at hi ⊢
      linear_combination hi
    have h2 : P₁₂.mulVec (eVec k) = (d₂ k : ℂ) • eVec k - P₀₂.mulVec (eVec k) := by
      have h := congrArg (fun X : CMatrix M M => X.mulVec (eVec k)) hSum2
      dsimp only at h
      rw [Matrix.add_mulVec, hDiagVec] at h
      ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢
      linear_combination hi
    have h2_P1 : P₁.mulVec (P₁₂.mulVec (eVec k)) = P₁₂.mulVec (eVec k) := by
      rw [show P₁ = P₁₁ + P₁₂ from rfl, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hP12_sq, hP1_orth, Matrix.zero_mulVec, zero_add]
    have hFix2 : P₁.mulVec (P₀₂.mulVec (eVec k)) = P₀₂.mulVec (eVec k) := by
      have hA := congrArg P₁.mulVec h2
      rw [h2_P1, Matrix.mulVec_sub, Matrix.mulVec_smul, hP1_ek, h2] at hA
      ext i; have hi := congrFun hA i; simp only [Pi.sub_apply, Pi.smul_apply] at hi ⊢
      linear_combination hi
    exact ⟨hP1_ek, hFix1, hFix2⟩
  -- Helper: if `c₁ ≠ 1 ∧ c₂ ≠ 1`, then `∀ m, d₁ m = 0 ∨ d₂ m = 0` (`S₀ = ∅`)!
  have hDisjOfBothNe1 (hc1 : c₁ ≠ 1) (hc2 : c₂ ≠ 1) : ∀ m, d₁ m = 0 ∨ d₂ m = 0 := by
    intro m; by_contra hNot; push_neg at hNot; obtain ⟨hm1, hm2⟩ := hNot
    have hd1_C : (d₁ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm1
    have hd2_C : (d₂ m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm2
    let u₁ : M → ℂ := ((d₁ m : ℂ)⁻¹) • P₀₁.mulVec (eVec m)
    let u₂ : M → ℂ := ((d₂ m : ℂ)⁻¹) • P₀₂.mulVec (eVec m)
    let v : M → ℂ := u₁ - u₂
    have hv_eq_P1 : v = ((d₂ m : ℂ)⁻¹) • P₁₂.mulVec (eVec m) - ((d₁ m : ℂ)⁻¹) • P₁₁.mulVec (eVec m) := by
      have h1 : P₀₁.mulVec (eVec m) + P₁₁.mulVec (eVec m) = (d₁ m : ℂ) • eVec m := by
        rw [← Matrix.add_mulVec, hSum1, hDiagVec]
      have h2 : P₀₂.mulVec (eVec m) + P₁₂.mulVec (eVec m) = (d₂ m : ℂ) • eVec m := by
        rw [← Matrix.add_mulVec, hSum2, hDiagVec]
      ext i
      have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2
      simp only [v, u₁, u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1' : (d₁ m : ℂ)⁻¹ * (P₀₁.mulVec (eVec m) i + P₁₁.mulVec (eVec m) i) = eVec m i := by
        rw [hi1, inv_mul_cancel_left₀ hd1_C]
      have h2' : (d₂ m : ℂ)⁻¹ * (P₀₂.mulVec (eVec m) i + P₁₂.mulVec (eVec m) i) = eVec m i := by
        rw [hi2, inv_mul_cancel_left₀ hd2_C]
      linear_combination h1' - h2'
    have hP0_v : P₀.mulVec v = v := by
      dsimp only [v, u₁, u₂]
      rw [show P₀ = P₀₁ + P₀₂ from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP01_sq, hP02_sq, hP0_orth, hP02_01,
        Matrix.zero_mulVec, add_zero, zero_add]
    have hP1_v : P₁.mulVec v = v := by
      rw [hv_eq_P1, show P₁ = P₁₁ + P₁₂ from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP11_sq, hP12_sq, hP1_orth, hP12_11,
        Matrix.zero_mulVec, add_zero, zero_add]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hu12 : u₁ = u₂ := sub_eq_zero.mp hv0
      have hu1_0 : u₁ = 0 := by
        have h := congrArg P₀₁.mulVec hu12
        dsimp only [u₁, u₂] at h
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hP01_sq, hP0_orth, Matrix.zero_mulVec, smul_zero] at h
        exact h
      have hu2_0 : u₂ = 0 := hu12.symm.trans hu1_0
      have hP01_m : P₀₁.mulVec (eVec m) = 0 := by
        have h := congrArg (fun f => (d₁ m : ℂ) • f) hu1_0
        simpa [u₁, smul_smul, mul_inv_cancel₀ hd1_C] using h
      have hP02_m : P₀₂.mulVec (eVec m) = 0 := by
        have h := congrArg (fun f => (d₂ m : ℂ) • f) hu2_0
        simpa [u₂, smul_smul, mul_inv_cancel₀ hd2_C] using h
      have hP11_m : P₁₁.mulVec (eVec m) = (d₁ m : ℂ) • eVec m := by
        have h := congrArg (fun X : CMatrix M M => X.mulVec (eVec m)) hSum1
        dsimp only at h
        rw [Matrix.add_mulVec, hDiagVec, hP01_m, zero_add] at h; exact h
      have hP12_m : P₁₂.mulVec (eVec m) = (d₂ m : ℂ) • eVec m := by
        have h := congrArg (fun X : CMatrix M M => X.mulVec (eVec m)) hSum2
        dsimp only at h
        rw [Matrix.add_mulVec, hDiagVec, hP02_m, zero_add] at h; exact h
      have hContr : ((d₁ m : ℂ) * (d₂ m : ℂ)) • eVec m = 0 := by
        calc ((d₁ m : ℂ) * (d₂ m : ℂ)) • eVec m
            = (d₂ m : ℂ) • P₁₁.mulVec (eVec m) := by rw [hP11_m, smul_smul, mul_comm]
          _ = P₁₁.mulVec (P₁₂.mulVec (eVec m)) := by rw [hP12_m, Matrix.mulVec_smul]
          _ = 0 := by rw [Matrix.mulVec_mulVec, hP1_orth, Matrix.zero_mulVec]
      have hm0 := congrFun hContr m
      simp only [Pi.smul_apply, smul_eq_mul, eVec, if_true, mul_one, Pi.zero_apply] at hm0
      exact mul_ne_zero hd1_C hd2_C hm0
    obtain ⟨k, hvk⟩ : ∃ k : M, v k ≠ 0 := by
      by_contra hAll; push_neg at hAll; exact hv_ne (funext hAll)
    have hk2 : d₁ k + d₂ k = 2 := by
      have h2v : (P₀ + P₁).mulVec v k = 2 * v k := by
        rw [Matrix.add_mulVec, hP0_v, hP1_v]; simp [two_mul]
      rw [hSumP] at h2v
      have hD : (Matrix.diagonal (fun j => ((d₁ j + d₂ j : ℝ) : ℂ))).mulVec v k =
          ((d₁ k + d₂ k : ℝ) : ℂ) * v k := by simp [Matrix.mulVec_diagonal]
      rw [hD] at h2v
      have hC : ((d₁ k + d₂ k : ℝ) : ℂ) = 2 := mul_right_cancel₀ hvk h2v
      simpa using congrArg Complex.re hC
    obtain ⟨_, hFix1, hFix2⟩ := hFix_of_sum2 k hk2
    have hP0_ek : P₀.mulVec (eVec k) = eVec k := by
      have hSumRe : (P₀ k k).re + (P₁ k k).re = 2 := by
        have h := congrArg Complex.re (congrFun (congrFun hSumP k) k)
        simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re] at h
        linarith
      exact (hP_le_one P₀ hP0_H hP0_sq k).2 (by linarith [(hP_le_one P₀ hP0_H hP0_sq k).1, (hP_le_one P₁ hP1_H hP1_sq k).1])
    have hSumEk : P₀₁.mulVec (eVec k) + P₀₂.mulVec (eVec k) = eVec k := by
      rw [← Matrix.add_mulVec]; exact hP0_ek
    by_cases h10 : P₀₁.mulVec (eVec k) = 0
    · have h2ne : P₀₂.mulVec (eVec k) ≠ 0 := by
        rw [h10, zero_add] at hSumEk
        intro h20; rw [h20] at hSumEk
        have := congrFun hSumEk k; simp [eVec] at this
      have hC2 : c₂ • P₀₂.mulVec (eVec k) = P₀₂.mulVec (eVec k) := by
        calc c₂ • P₀₂.mulVec (eVec k)
            = (c₂ • P₀₂).mulVec (eVec k) := by rw [Matrix.smul_mulVec]
          _ = ((P₀₂ * P₁) * P₀₂).mulVec (eVec k) := by rw [← hComp2]
          _ = P₀₂.mulVec (P₁.mulVec (P₀₂.mulVec (eVec k))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = P₀₂.mulVec (P₀₂.mulVec (eVec k)) := by rw [hFix2]
          _ = P₀₂.mulVec (eVec k) := by rw [Matrix.mulVec_mulVec, hP02_sq]
      obtain ⟨j, hj⟩ : ∃ j, P₀₂.mulVec (eVec k) j ≠ 0 := by
        by_contra hAll; push_neg at hAll; exact h2ne (funext hAll)
      have hc2_1 : c₂ = 1 := mul_right_cancel₀ hj (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hC2 j)
      exact hc2 hc2_1
    · have hC1 : c₁ • P₀₁.mulVec (eVec k) = P₀₁.mulVec (eVec k) := by
        calc c₁ • P₀₁.mulVec (eVec k)
            = (c₁ • P₀₁).mulVec (eVec k) := by rw [Matrix.smul_mulVec]
          _ = ((P₀₁ * P₁) * P₀₁).mulVec (eVec k) := by rw [← hComp1]
          _ = P₀₁.mulVec (P₁.mulVec (P₀₁.mulVec (eVec k))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = P₀₁.mulVec (P₀₁.mulVec (eVec k)) := by rw [hFix1]
          _ = P₀₁.mulVec (eVec k) := by rw [Matrix.mulVec_mulVec, hP01_sq]
      obtain ⟨j, hj⟩ : ∃ j, P₀₁.mulVec (eVec k) j ≠ 0 := by
        by_contra hAll; push_neg at hAll; exact h10 (funext hAll)
      have hc1_1 : c₁ = 1 := mul_right_cancel₀ hj (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hC1 j)
      exact hc1 hc1_1
  -- Support helper: if `P₀k.mulVec e = e` and `dk m = 0`, then `e m = 0` AND `((1 - P₁) e) m = 0` when `d₁ m + d₂ m = 2`!
  have hSupp_of_d0 (P₀k P₁k : CMatrix M M) (dk : M → ℝ)
      (h0h : P₀k.IsHermitian) (h1h : P₁k.IsHermitian) (h0sq : P₀k * P₀k = P₀k) (h1sq : P₁k * P₁k = P₁k)
      (hS : P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ)))
      (e : M → ℂ) (he : P₀k.mulVec e = e) (m : M) (hm : dk m = 0) : e m = 0 := by
    have hSum0 : (P₀k m m).re + (P₁k m m).re = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hS m) m)
      simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re, hm] at h
      exact h
    have hNonneg (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) : 0 ≤ (P m m).re := by
      have h := congrArg Complex.re (congrFun (congrFun hPs m) m)
      rw [Matrix.mul_apply, Complex.re_sum] at h; rw [← h]
      apply Finset.sum_nonneg; intro k _
      have hSym : P k m = star (P m k) := (congrFun (congrFun hPh.eq k) m).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have h0re : (P₀k m m).re = 0 := by linarith [hNonneg P₀k h0h h0sq, hNonneg P₁k h1h h1sq]
    have hR := hZeroRow P₀k h0h h0sq m h0re
    rw [← he]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero (fun j _ => by rw [(hR j).1, zero_mul])
  -- Helper: if `e ∈ range(P₀k)` and `ck = 1`, then `e m ≠ 0 → d₁ m + d₂ m = 2`!
  have hSupp_of_c1 (P₀k : CMatrix M M) (h0h : P₀k.IsHermitian) (h0sq : P₀k * P₀k = P₀k)
      (h0_le_P0 : P₀ * P₀k = P₀k) (hLe : P₀k * P₁ * P₀k = P₀k)
      (e : M → ℂ) (he : P₀k.mulVec e = e) (m : M) (hm : e m ≠ 0) : d₁ m + d₂ m = 2 := by
    have hP0e : P₀.mulVec e = e := by rw [← he, Matrix.mulVec_mulVec, h0_le_P0]
    have hP1e : P₁.mulVec e = e := by
      rw [← he, Matrix.mulVec_mulVec, hSubProj P₀k h0h h0sq hLe]
    have h2e : (P₀ + P₁).mulVec e m = 2 * e m := by
      rw [Matrix.add_mulVec, hP0e, hP1e]; simp [two_mul]
    rw [hSumP] at h2e
    have hD : (Matrix.diagonal (fun j => ((d₁ j + d₂ j : ℝ) : ℂ))).mulVec e m =
        ((d₁ m + d₂ m : ℝ) : ℂ) * e m := by simp [Matrix.mulVec_diagonal]
    rw [hD] at h2e
    simpa using congrArg Complex.re (mul_right_cancel₀ hm h2e)
  -- Helper: if `d₁ m + d₂ m = 2`, then `((1 - P₁).mulVec e) m = 0`!
  have hZero_on_sum2 (e : M → ℂ) (m : M) (hm2 : d₁ m + d₂ m = 2) :
      ((1 - P₁).mulVec e) m = 0 := by
    have hP1m := (hFix_of_sum2 m hm2).1
    have hRow : ∀ j, P₁ m j = if j = m then 1 else 0 := fun j => by
      have hSym : P₁ m j = star (P₁ j m) := (congrFun (congrFun hP1_H.eq m) j).symm
      have hCol : P₁ j m = eVec m j := by
        have h := congrFun hP1m j
        simp only [Matrix.mulVec, dotProduct, eVec] at h
        rw [Finset.sum_eq_single m] at h
        · simpa using h
        · intro t _ htm; simp [htm]
        · simp
      rw [hSym, hCol]; by_cases hjm : j = m <;> simp [eVec, hjm]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single m]
    · simp [hRow m]
    · intro j _ hjm; simp [hRow j, hjm, Ne.symm hjm]
    · simp
  -- Helper: if `F ∈ InStrictB2L H` vanishes on `compSet c × compSet c`, then `F` is diagonal!
  have hF_diag_of_zero_on_c (F : CMatrix M M) (hFL : InStrictB2L H F)
      (hZeroC : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c, F i j = 0) :
      ∀ m n, m ≠ n → F m n = 0 := by
    obtain ⟨diagF, lam, hF⟩ := hFL
    obtain ⟨p, q, hp, hq, hpq, hHpq⟩ := hEdgeInC
    have hLam0 : lam = 0 := by
      have hEq := congrFun (congrFun hF p) q
      simp only [hZeroC p hp q hq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, zero_add,
        Matrix.smul_apply, smul_eq_mul] at hEq
      exact (mul_eq_zero.mp hEq.symm).resolve_right hHpq
    intro m n hmn
    have hEq := congrFun (congrFun hF m) n
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn, zero_add, Matrix.smul_apply,
      smul_eq_mul, hLam0, zero_mul] at hEq
    exact hEq
  -- Helper: if `d₁` and `d₂` have disjoint supports (`S₀ = ∅`), then `(1 - P₁) e₁` is supported on `{d₁ ≠ 0}`!
  have hSupp_1mP1 (P₀k P₁k P₁o : CMatrix M M) (dk d_o : M → ℝ)
      (h0h : P₀k.IsHermitian) (h1h : P₁k.IsHermitian) (hoh : P₁o.IsHermitian)
      (h0sq : P₀k * P₀k = P₀k) (h1sq : P₁k * P₁k = P₁k) (hosq : P₁o * P₁o = P₁o)
      (hSk : P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ)))
      (hP1_eq : P₁ = P₁k + P₁o)
      (hDisj : ∀ m, dk m = 0 ∨ d_o m = 0)
      (hP1o_supp : ∀ m, d_o m = 0 → (P₁o m m).re = 0)
      (e : M → ℂ) (he : P₀k.mulVec e = e) (m : M) (hm : dk m = 0) :
      ((1 - P₁).mulVec e) m = 0 := by
    have hem : e m = 0 := hSupp_of_d0 P₀k P₁k dk h0h h1h h0sq h1sq hSk e he m hm
    have hNonneg (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) (j : M) : 0 ≤ (P j j).re := by
      have h := congrArg Complex.re (congrFun (congrFun hPs j) j)
      rw [Matrix.mul_apply, Complex.re_sum] at h; rw [← h]
      apply Finset.sum_nonneg; intro t _
      have hSym : P t j = star (P j t) := (congrFun (congrFun hPh.eq t) j).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have hP1k_m0 : (P₁k m m).re = 0 := by
      have h := congrArg Complex.re (congrFun (congrFun hSk m) m)
      simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re, hm] at h
      linarith [hNonneg P₀k h0h h0sq m, hNonneg P₁k h1h h1sq m]
    have hR1k := hZeroRow P₁k h1h h1sq m hP1k_m0
    have hP1k_e : (P₁k.mulVec e) m = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero (fun j _ => by rw [(hR1k j).1, zero_mul])
    have hP1o_e : (P₁o.mulVec e) m = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero; intro j _
      rcases hDisj j with hdk0 | hdo0
      · rw [hSupp_of_d0 P₀k P₁k dk h0h h1h h0sq h1sq hSk e he j hdk0, mul_zero]
      · rw [(hZeroRow P₁o hoh hosq j (hP1o_supp j hdo0) m).2, zero_mul]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP1_eq, Matrix.add_mulVec]
    simp [hem, hP1k_e, hP1o_e]
  have hP1k_zero_of_d0 (P₀k P₁k : CMatrix M M) (dk : M → ℝ)
      (h0h : P₀k.IsHermitian) (h1h : P₁k.IsHermitian) (h0sq : P₀k * P₀k = P₀k) (h1sq : P₁k * P₁k = P₁k)
      (hSk : P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ))) (m : M) (hm : dk m = 0) :
      (P₁k m m).re = 0 := by
    have hNonneg (P : CMatrix M M) (hPh : P.IsHermitian) (hPs : P * P = P) : 0 ≤ (P m m).re := by
      have h := congrArg Complex.re (congrFun (congrFun hPs m) m)
      rw [Matrix.mul_apply, Complex.re_sum] at h; rw [← h]
      apply Finset.sum_nonneg; intro t _
      have hSym : P t m = star (P m t) := (congrFun (congrFun hPh.eq t) m).symm
      rw [hSym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have h := congrArg Complex.re (congrFun (congrFun hSk m) m)
    simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re, hm] at h
    linarith [hNonneg P₀k h0h h0sq, hNonneg P₁k h1h h1sq]
  -- Now compare `S_a` (`a * Qproj (compSet c) * aᴴ = Qproj S_a`) with `T = E₁ ∪ E₂`!
  -- Because `S_a` is `H`-closed (`g16_image_shape`), `E₁ ⊆ S_a ∨ Disjoint E₁ S_a`, and same for `E₂`!
  have hSa_props : S_a.card = 4 ∧ (∀ u ∈ S_a, ∀ v, H u v ≠ 0 → v ∈ S_a) := by
    rcases r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA with
      ⟨_, _, _, _, _, _, Ts, _, hRest⟩
    have hTsc : Ts.card = 4 := hRest.2.2.2.2.2.1
    have hTsCl : ∀ m ∈ Ts, ∀ n, n ∉ Ts → H m n = 0 := hRest.2.2.2.2.2.2.2.1
    have hMoveTs := hRest.2.2.2.2.2.2.2.2.2.2.1
    have hPc_eq : Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0) =
        mediatorSupportProj (compSet H hH c) := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [compSet]
      · simp [hij]
    have hMoveTs' : a * Qproj (compSet H hH c) * aᴴ = Qproj Ts := by
      simpa only [hPc_eq] using hMoveTs
    have hEqSa : S_a = Ts := coordinate_support_injective (hMove_a.symm.trans hMoveTs')
    rw [hEqSa]
    exact ⟨hTsc, fun u hu v hHuv => by by_contra hv; exact hHuv (hTsCl u hu v hv)⟩
  have hSa_card : S_a.card = 4 := hSa_props.1
  have hSa_closed : ∀ u ∈ S_a, ∀ v, H u v ≠ 0 → v ∈ S_a := hSa_props.2
  have hEdgeSplit (u v : M) (hHuv : H u v ≠ 0) :
      ({u, v} : Finset M) ⊆ S_a ∨ Disjoint ({u, v} : Finset M) S_a := by
    by_cases hu : u ∈ S_a
    · left; intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hu
      · rw [Finset.mem_singleton.mp hwv]; exact hSa_closed u hu v hHuv
    · right; rw [Finset.disjoint_left]; intro w hw hwS
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hu hwS
      · rw [Finset.mem_singleton.mp hwv] at hwS
        exact hu (hSa_closed v hwS u (herm_entry_ne_zero H hH u v hHuv))
  have hPullSa : aᴴ * Qproj S_a * a = Qproj (compSet H hH c) := by
    rw [← hMove_a]
    calc aᴴ * (a * Qproj (compSet H hH c) * aᴴ) * a
        = (aᴴ * a) * Qproj (compSet H hH c) * (aᴴ * a) := by simp only [Matrix.mul_assoc]
      _ = Qproj (compSet H hH c) := by rw [haL, Matrix.one_mul, Matrix.mul_one]
  -- Support localization from `E_k ⊆ S_a` or `Disjoint E_k S_a`!
  have hEdgeSuppInC (Ek : Finset M) (P₀k P₁k : CMatrix M M) (dk : M → ℝ)
      (hSub : Ek ⊆ S_a)
      (hBlk : ∀ r s i j, (aᴴ * Qproj Ek * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀k i j else if r = 1 ∧ s = 1 then P₁k i j else 0)
      (hSk : P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ))) :
      ∀ m, m ∉ compSet H hH c → dk m = 0 := by
    have hProd : (aᴴ * Qproj Ek * a) * Qproj (compSet H hH c) = aᴴ * Qproj Ek * a := by
      rw [← hPullSa]
      calc (aᴴ * Qproj Ek * a) * (aᴴ * Qproj S_a * a)
          = aᴴ * (Qproj Ek * (a * aᴴ) * Qproj S_a) * a := by simp only [Matrix.mul_assoc]
        _ = aᴴ * (Qproj Ek * Qproj S_a) * a := by rw [haR, Matrix.mul_one]
        _ = aᴴ * Qproj Ek * a := by
              have hP : mediatorSupportProj Ek * mediatorSupportProj S_a = mediatorSupportProj Ek := by
                ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                by_cases hij : i = j
                · subst hij; by_cases hi : i ∈ Ek
                  · simp [hi, hSub hi]
                  · simp [hi]
                · simp [hij]
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
    intro m hm
    have hEntry (r : Qubit) : (aᴴ * Qproj Ek * a) (r, m) (r, m) = 0 := by
      have h := congrFun (congrFun hProd (r, m)) (r, m)
      have hL : ((aᴴ * Qproj Ek * a) * Qproj (compSet H hH c)) (r, m) (r, m) = 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single m]
          · simp [mediatorSupportProj, hm]
          · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
        · simp
      rw [hL] at h; exact h.symm
    have h0 := hEntry 0; have h1 := hEntry 1
    rw [hBlk] at h0 h1; simp only [and_self, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h0 h1
    have hD := congrFun (congrFun hSk m) m
    simp only [Matrix.add_apply, h0, h1, add_zero, Matrix.diagonal_apply_eq] at hD
    simpa using congrArg Complex.re hD.symm
  have hEdgeSuppOutC (Ek : Finset M) (P₀k P₁k : CMatrix M M) (dk : M → ℝ)
      (hDisj : Disjoint Ek S_a)
      (hBlk : ∀ r s i j, (aᴴ * Qproj Ek * a) (r, i) (s, j) =
        if r = 0 ∧ s = 0 then P₀k i j else if r = 1 ∧ s = 1 then P₁k i j else 0)
      (hSk : P₀k + P₁k = Matrix.diagonal (fun m => (dk m : ℂ))) :
      ∀ m, m ∈ compSet H hH c → dk m = 0 := by
    have hProd : (aᴴ * Qproj Ek * a) * Qproj (compSet H hH c) = 0 := by
      rw [← hPullSa]
      calc (aᴴ * Qproj Ek * a) * (aᴴ * Qproj S_a * a)
          = aᴴ * (Qproj Ek * (a * aᴴ) * Qproj S_a) * a := by simp only [Matrix.mul_assoc]
        _ = aᴴ * (Qproj Ek * Qproj S_a) * a := by rw [haR, Matrix.mul_one]
        _ = 0 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
              have hZ : mediatorSupportProj Ek * mediatorSupportProj S_a = 0 := by
                ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]
                by_cases hij : i = j
                · subst hij; by_cases hi : i ∈ Ek
                  · simp [hi, Finset.disjoint_left.mp hDisj hi]
                  · simp [hi]
                · simp [hij]
              rw [hZ, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
    intro m hm
    have hEntry (r : Qubit) : (aᴴ * Qproj Ek * a) (r, m) (r, m) = 0 := by
      have h := congrFun (congrFun hProd (r, m)) (r, m)
      have hL : ((aᴴ * Qproj Ek * a) * Qproj (compSet H hH c)) (r, m) (r, m) = (aᴴ * Qproj Ek * a) (r, m) (r, m) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single m]
          · simp [mediatorSupportProj, hm]
          · intro k _ hkm; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqr])
        · simp
      rw [hL, Matrix.zero_apply] at h; exact h
    have h0 := hEntry 0; have h1 := hEntry 1
    rw [hBlk] at h0 h1; simp only [and_self, if_true, show (1 : Qubit) ≠ 0 by decide, if_false] at h0 h1
    have hD := congrFun (congrFun hSk m) m
    simp only [Matrix.add_apply, h0, h1, add_zero, Matrix.diagonal_apply_eq] at hD
    simpa using congrArg Complex.re hD.symm
  -- Assemble `hDichotomy` across the 4 cases of `(E₁ ⊆ S_a ∨ Disjoint E₁ S_a)` × `(E₂ ⊆ S_a ∨ Disjoint E₂ S_a)`!
  have hDichotomy : (P₀₁ + P₀₂ = P₁₁ + P₁₂) ∨
      ((c₁ ≠ 1 ∧ ∀ (F : CMatrix M M), InStrictB2L H F →
        (∀ i j, (d₁ i + d₂ i = 0 ∨ d₁ j + d₂ j = 0) → F i j = 0) →
        ∀ (e₁ e₂ : M → ℂ), P₀₁.mulVec e₁ = e₁ → P₀₂.mulVec e₂ = e₂ →
          ∑ m : M, ∑ n : M, star (((1 - (P₁₁ + P₁₂)).mulVec e₁) m) * F m n *
            ((if c₂ = 1 then e₂ else (1 - (P₁₁ + P₁₂)).mulVec e₂) n) = 0) ∨
       (c₂ ≠ 1 ∧ ∀ (F : CMatrix M M), InStrictB2L H F →
        (∀ i j, (d₁ i + d₂ i = 0 ∨ d₁ j + d₂ j = 0) → F i j = 0) →
        ∀ (e₁ e₂ : M → ℂ), P₀₁.mulVec e₁ = e₁ → P₀₂.mulVec e₂ = e₂ →
          ∑ m : M, ∑ n : M, star (((1 - (P₁₁ + P₁₂)).mulVec e₂) m) * F m n *
            ((if c₁ = 1 then e₁ else (1 - (P₁₁ + P₁₂)).mulVec e₁) n) = 0)) := by
    by_cases hEqP : P₀ = P₁
    · exact Or.inl hEqP
    · right
      have hNotBoth : ¬ (c₁ = 1 ∧ c₂ = 1) := fun ⟨h1, h2⟩ => hEqP (hBothOne h1 h2)
      -- First handle the two `H`-separated cases (`E₁ ⊆ S_a ∧ Disjoint E₂ S_a` and vice versa),
      -- then `Disjoint E₁ S_a ∧ Disjoint E₂ S_a` (where `F` is diagonal!), and `E₁ ⊆ S_a ∧ E₂ ⊆ S_a` (`T = S_a ⇒ P₀ = P₁`)!
      rcases hEdgeSplit x₁ y₁ hE1.1 with h1In | h1Out <;> rcases hEdgeSplit x₂ y₂ hE2.1 with h2In | h2Out
      · -- Both `E₁ ⊆ S_a` and `E₂ ⊆ S_a` ⇒ `T = S_a` ⇒ `aᴴ Qproj T a = Qproj (compSet c)` ⇒ `P₀ = P₁`!
        exfalso
        have hSub : T ⊆ S_a := Finset.union_subset h1In h2In
        have hTcard : T.card = 4 := by
          rw [Finset.card_union_of_disjoint hDisjE, Finset.card_pair hxy1, Finset.card_pair hxy2]
        have hEqT : T = S_a := Finset.eq_of_subset_of_card_le hSub (by rw [hSa_card, hTcard])
        have hPeq : P₀ = P₁ := by
          ext i j
          have h0 := congrFun (congrFun (hEqT ▸ hPullSa) (0, i)) (0, j)
          have h1 := congrFun (congrFun (hEqT ▸ hPullSa) (1, i)) (1, j)
          rw [hT_blk] at h0 h1; simp only [and_self, if_true] at h0 h1
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at h0 h1
          exact h0.trans h1.symm
        exact hEqP hPeq
      · -- `E₁ ⊆ S_a` (`supp(d₁) ⊆ compSet c`) and `Disjoint E₂ S_a` (`supp(d₂) ⊆ (compSet c)ᶜ`)!
        have hd1_in := hEdgeSuppInC E₁ P₀₁ P₁₁ d₁ h1In hE1_blk hSum1
        have hd2_out := hEdgeSuppOutC E₂ P₀₂ P₁₂ d₂ h2Out hE2_blk hSum2
        have hDisj12 : ∀ m, d₁ m = 0 ∨ d₂ m = 0 := fun m => by
          by_cases hm : m ∈ compSet H hH c
          · exact Or.inr (hd2_out m hm)
          · exact Or.inl (hd1_in m hm)
        have hF_cross (F : CMatrix M M) (hFL : InStrictB2L H F) (m n : M)
            (hm : m ∈ compSet H hH c) (hn : n ∉ compSet H hH c) : F m n = 0 := by
          obtain ⟨diagF, lam, hF⟩ := hFL
          have hmn : m ≠ n := fun h => hn (h ▸ hm)
          have hHmn : H m n = 0 := by
            by_contra hne
            apply hn
            show n ∈ Finset.univ.filter (fun i => compOf H hH i = c)
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH m n).mpr
              (Relation.ReflTransGen.single ⟨hmn, hne⟩)).symm.trans (Finset.mem_filter.mp hm).2⟩
          have hEq := congrFun (congrFun hF m) n
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn, zero_add, Matrix.smul_apply,
            smul_eq_mul, hHmn, mul_zero] at hEq
          exact hEq
        by_cases hc1 : c₁ = 1
        · right
          refine ⟨fun hc2 => hNotBoth ⟨hc1, hc2⟩, fun F hFL _ e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmC : m ∈ compSet H hH c
          · have h0 := hSupp_1mP1 P₀₂ P₁₂ P₁₁ d₂ d₁ hP02_H hP12_H hP11_H hP02_sq hP12_sq hP11_sq
              hSum2 (add_comm P₁₁ P₁₂) (fun k => (hDisj12 k).symm)
              (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1) e₂ he₂ m (hd2_out m hmC)
            rw [h0, star_zero, zero_mul, zero_mul]
          · by_cases hnC : n ∈ compSet H hH c
            · have hSym : F m n = 0 := by
                obtain ⟨diagF, lam, hF⟩ := hFL
                have hmn : m ≠ n := fun h => hmC (h ▸ hnC)
                have hHnm : H n m = 0 := by
                  by_contra hne
                  apply hmC
                  show m ∈ Finset.univ.filter (fun i => compOf H hH i = c)
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH n m).mpr
                    (Relation.ReflTransGen.single ⟨hmn.symm, hne⟩)).symm.trans (Finset.mem_filter.mp hnC).2⟩
                have hHmn : H m n = 0 := by
                  have h := congrFun (congrFun hH.eq m) n; rw [Matrix.conjTranspose_apply, hHnm, star_zero] at h; exact h.symm
                have hEq := congrFun (congrFun hF m) n
                simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn, zero_add, Matrix.smul_apply,
                  smul_eq_mul, hHmn, mul_zero] at hEq
                exact hEq
              rw [hSym, mul_zero, zero_mul]
            · simp only [hc1, if_true]
              rw [hSupp_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1 e₁ he₁ n (hd1_in n hnC), mul_zero]
        · left
          refine ⟨hc1, fun F hFL _ e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmC : m ∈ compSet H hH c
          · by_cases hnC : n ∈ compSet H hH c
            · split_ifs
              · rw [hSupp_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2 e₂ he₂ n (hd2_out n hnC), mul_zero]
              · have h0 := hSupp_1mP1 P₀₂ P₁₂ P₁₁ d₂ d₁ hP02_H hP12_H hP11_H hP02_sq hP12_sq hP11_sq
                  hSum2 (add_comm P₁₁ P₁₂) (fun k => (hDisj12 k).symm)
                  (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1) e₂ he₂ n (hd2_out n hnC)
                rw [h0, mul_zero]
            · rw [hF_cross F hFL m n hmC hnC, mul_zero, zero_mul]
          · have h0 := hSupp_1mP1 P₀₁ P₁₁ P₁₂ d₁ d₂ hP01_H hP11_H hP12_H hP01_sq hP11_sq hP12_sq
              hSum1 rfl hDisj12
              (hP1k_zero_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2) e₁ he₁ m (hd1_in m hmC)
            rw [h0, star_zero, zero_mul, zero_mul]
      · -- `Disjoint E₁ S_a` (`supp(d₁) ⊆ (compSet c)ᶜ`) and `E₂ ⊆ S_a` (`supp(d₂) ⊆ compSet c`)!
        have hd1_out := hEdgeSuppOutC E₁ P₀₁ P₁₁ d₁ h1Out hE1_blk hSum1
        have hd2_in := hEdgeSuppInC E₂ P₀₂ P₁₂ d₂ h2In hE2_blk hSum2
        have hDisj12 : ∀ m, d₁ m = 0 ∨ d₂ m = 0 := fun m => by
          by_cases hm : m ∈ compSet H hH c
          · exact Or.inl (hd1_out m hm)
          · exact Or.inr (hd2_in m hm)
        have hF_cross (F : CMatrix M M) (hFL : InStrictB2L H F) (m n : M)
            (hm : m ∈ compSet H hH c) (hn : n ∉ compSet H hH c) : F m n = 0 := by
          obtain ⟨diagF, lam, hF⟩ := hFL
          have hmn : m ≠ n := fun h => hn (h ▸ hm)
          have hHmn : H m n = 0 := by
            by_contra hne
            apply hn
            show n ∈ Finset.univ.filter (fun i => compOf H hH i = c)
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH m n).mpr
              (Relation.ReflTransGen.single ⟨hmn, hne⟩)).symm.trans (Finset.mem_filter.mp hm).2⟩
          have hEq := congrFun (congrFun hF m) n
          simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn, zero_add, Matrix.smul_apply,
            smul_eq_mul, hHmn, mul_zero] at hEq
          exact hEq
        by_cases hc1 : c₁ = 1
        · right
          refine ⟨fun hc2 => hNotBoth ⟨hc1, hc2⟩, fun F hFL _ e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmC : m ∈ compSet H hH c
          · by_cases hnC : n ∈ compSet H hH c
            · simp only [hc1, if_true]
              rw [hSupp_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1 e₁ he₁ n (hd1_out n hnC), mul_zero]
            · rw [hF_cross F hFL m n hmC hnC, mul_zero, zero_mul]
          · have h0 := hSupp_1mP1 P₀₂ P₁₂ P₁₁ d₂ d₁ hP02_H hP12_H hP11_H hP02_sq hP12_sq hP11_sq
              hSum2 (add_comm P₁₁ P₁₂) (fun k => (hDisj12 k).symm)
              (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1) e₂ he₂ m (hd2_in m hmC)
            rw [h0, star_zero, zero_mul, zero_mul]
        · left
          refine ⟨hc1, fun F hFL _ e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmC : m ∈ compSet H hH c
          · have h0 := hSupp_1mP1 P₀₁ P₁₁ P₁₂ d₁ d₂ hP01_H hP11_H hP12_H hP01_sq hP11_sq hP12_sq
              hSum1 rfl hDisj12
              (hP1k_zero_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2) e₁ he₁ m (hd1_out m hmC)
            rw [h0, star_zero, zero_mul, zero_mul]
          · by_cases hnC : n ∈ compSet H hH c
            · have hSym : F m n = 0 := by
                obtain ⟨diagF, lam, hF⟩ := hFL
                have hmn : m ≠ n := fun h => hmC (h ▸ hnC)
                have hHnm : H n m = 0 := by
                  by_contra hne
                  apply hmC
                  show m ∈ Finset.univ.filter (fun i => compOf H hH i = c)
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, ((compOf_eq_iff H hH n m).mpr
                    (Relation.ReflTransGen.single ⟨hmn.symm, hne⟩)).symm.trans (Finset.mem_filter.mp hnC).2⟩
                have hHmn : H m n = 0 := by
                  have h := congrFun (congrFun hH.eq m) n; rw [Matrix.conjTranspose_apply, hHnm, star_zero] at h; exact h.symm
                have hEq := congrFun (congrFun hF m) n
                simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hmn, zero_add, Matrix.smul_apply,
                  smul_eq_mul, hHmn, mul_zero] at hEq
                exact hEq
              rw [hSym, mul_zero, zero_mul]
            · split_ifs
              · rw [hSupp_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2 e₂ he₂ n (hd2_in n hnC), mul_zero]
              · have h0 := hSupp_1mP1 P₀₂ P₁₂ P₁₁ d₂ d₁ hP02_H hP12_H hP11_H hP02_sq hP12_sq hP11_sq
                  hSum2 (add_comm P₁₁ P₁₂) (fun k => (hDisj12 k).symm)
                  (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1) e₂ he₂ n (hd2_in n hnC)
                rw [h0, mul_zero]
      · -- `Disjoint E₁ S_a ∧ Disjoint E₂ S_a` ⇒ `d₁ + d₂ = 0` on `compSet c` ⇒ `F` is PURELY DIAGONAL!
        have hd1_out := hEdgeSuppOutC E₁ P₀₁ P₁₁ d₁ h1Out hE1_blk hSum1
        have hd2_out := hEdgeSuppOutC E₂ P₀₂ P₁₂ d₂ h2Out hE2_blk hSum2
        have hF_diag (F : CMatrix M M) (hFL : InStrictB2L H F)
            (hSuppF : ∀ i j, (d₁ i + d₂ i = 0 ∨ d₁ j + d₂ j = 0) → F i j = 0) :
            ∀ m n, m ≠ n → F m n = 0 :=
          hF_diag_of_zero_on_c F hFL (fun i hi _ _ => hSuppF i _ (Or.inl (by rw [hd1_out i hi, hd2_out i hi, add_zero])))
        by_cases hc1 : c₁ = 1
        · right
          refine ⟨fun hc2 => hNotBoth ⟨hc1, hc2⟩, fun F hFL hSuppF e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmn : m = n
          · subst hmn
            simp only [hc1, if_true]
            by_cases he1m : e₁ m = 0
            · rw [he1m, mul_zero]
            · have hm2 : d₁ m + d₂ m = 2 := hSupp_of_c1 P₀₁ hP01_H hP01_sq
                (by simp only [P₀, Matrix.add_mul, hP01_sq, hP02_01, add_zero])
                (by rwa [hc1, one_smul] at hComp1) e₁ he₁ m he1m
              rw [hZero_on_sum2 e₂ m hm2, star_zero, zero_mul, zero_mul]
          · rw [hF_diag F hFL hSuppF m n hmn, mul_zero, zero_mul]
        · left
          refine ⟨hc1, fun F hFL hSuppF e₁ e₂ he₁ he₂ => ?_⟩
          apply Finset.sum_eq_zero; intro m _
          apply Finset.sum_eq_zero; intro n _
          by_cases hmn : m = n
          · subst hmn
            by_cases hc2 : c₂ = 1
            · simp only [hc2, if_true]
              by_cases he2m : e₂ m = 0
              · rw [he2m, mul_zero]
              · have hm2 : d₁ m + d₂ m = 2 := hSupp_of_c1 P₀₂ hP02_H hP02_sq
                  (by simp only [P₀, Matrix.add_mul, hP02_sq, hP0_orth, zero_add])
                  (by rwa [hc2, one_smul] at hComp2) e₂ he₂ m he2m
                rw [hZero_on_sum2 e₁ m hm2, star_zero, zero_mul, zero_mul]
            · simp only [hc2, if_false]
              have hDisj12 := hDisjOfBothNe1 hc1 hc2
              rcases hDisj12 m with hd1m | hd2m
              · have h0 := hSupp_1mP1 P₀₁ P₁₁ P₁₂ d₁ d₂ hP01_H hP11_H hP12_H hP01_sq hP11_sq hP12_sq
                  hSum1 rfl hDisj12
                  (hP1k_zero_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2) e₁ he₁ m hd1m
                rw [h0, star_zero, zero_mul, zero_mul]
              · have h0 := hSupp_1mP1 P₀₂ P₁₂ P₁₁ d₂ d₁ hP02_H hP12_H hP11_H hP02_sq hP12_sq hP11_sq
                  hSum2 (add_comm P₁₁ P₁₂) (fun k => (hDisj12 k).symm)
                  (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1) e₂ he₂ m hd2m
                rw [h0, mul_zero]
          · rw [hF_diag F hFL hSuppF m n hmn, mul_zero, zero_mul]
  have hP01_P1_P02 : P₀₁ * (P₁₁ + P₁₂) * P₀₂ = 0 := by
    by_cases hc1 : c₁ = 1
    · have h1 : P₁ * P₀₁ = P₀₁ := hSubProj P₀₁ hP01_H hP01_sq (by rwa [hc1, one_smul] at hComp1)
      have h1' : P₀₁ * P₁ = P₀₁ := by
        have h := congrArg Matrix.conjTranspose h1
        rwa [Matrix.conjTranspose_mul, hP01_H.eq, hP1_H.eq] at h
      calc P₀₁ * (P₁₁ + P₁₂) * P₀₂ = (P₀₁ * P₁) * P₀₂ := rfl
        _ = P₀₁ * P₀₂ := by rw [h1']
        _ = 0 := hP0_orth
    · by_cases hc2 : c₂ = 1
      · have h2 : P₁ * P₀₂ = P₀₂ := hSubProj P₀₂ hP02_H hP02_sq (by rwa [hc2, one_smul] at hComp2)
        calc P₀₁ * (P₁₁ + P₁₂) * P₀₂ = P₀₁ * (P₁ * P₀₂) := by rw [Matrix.mul_assoc]
          _ = P₀₁ * P₀₂ := by rw [h2]
          _ = 0 := hP0_orth
      · have hDisj12 := hDisjOfBothNe1 hc1 hc2
        have h11 : P₁₁ * P₀₂ = 0 := by
          ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
          apply Finset.sum_eq_zero; intro k _
          rcases hDisj12 k with hk1 | hk2
          · rw [(hZeroRow P₁₁ hP11_H hP11_sq k (hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1 k hk1) i).2, zero_mul]
          · have h02k : (P₀₂ k k).re = 0 := by
              have h := congrArg Complex.re (congrFun (congrFun hSum2 k) k)
              simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re, hk2] at h
              have h12k := hP1k_zero_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2 k hk2
              rw [h12k, add_zero] at h; exact h
            rw [(hZeroRow P₀₂ hP02_H hP02_sq k h02k j).1, mul_zero]
        have h12 : P₀₁ * P₁₂ = 0 := by
          ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
          apply Finset.sum_eq_zero; intro k _
          rcases hDisj12 k with hk1 | hk2
          · have h01k : (P₀₁ k k).re = 0 := by
              have h := congrArg Complex.re (congrFun (congrFun hSum1 k) k)
              simp only [Matrix.add_apply, Complex.add_re, Matrix.diagonal_apply_eq, Complex.ofReal_re, hk1] at h
              have h11k := hP1k_zero_of_d0 P₀₁ P₁₁ d₁ hP01_H hP11_H hP01_sq hP11_sq hSum1 k hk1
              rw [h11k, add_zero] at h; exact h
            rw [(hZeroRow P₀₁ hP01_H hP01_sq k h01k i).2, zero_mul]
          · rw [(hZeroRow P₁₂ hP12_H hP12_sq k (hP1k_zero_of_d0 P₀₂ P₁₂ d₂ hP02_H hP12_H hP02_sq hP12_sq hSum2 k hk2) j).1, mul_zero]
        calc P₀₁ * (P₁₁ + P₁₂) * P₀₂ = P₀₁ * (P₁₁ * P₀₂) + (P₀₁ * P₁₂) * P₀₂ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 0 := by rw [h11, h12, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  exact ⟨⟨c', hc'_ne, P₀₁, P₁₁, P₀₂, P₁₂, c₁, c₂, d₁, d₂,
    hP01_H, hP11_H, hP02_H, hP12_H, hP01_sq, hP11_sq, hP02_sq, hP12_sq,
    hP0_orth, hP1_orth, hTr01, hTr11, hTr02, hTr12,
    hE1_blk, hE2_blk, hT_blk, hH_E1_eq, hH_E2_eq, hComp1, hComp2,
    hd₁_nn, hd₂_nn, hSum1, hSum2, hP01_P1_P02, hDichotomy⟩⟩

end CoreHelpers

/-! ## Section 1: Branch 1 (`Active H`-Phase-Uniform Bob, Arbitrary `iso`) -/

section Branch1Closure

omit [Nonempty B] in
/-- For an `Active H`-phase-uniform `TiltedBobActiveSpec` on an active nonempty support `S`,
`localLiftB b` factors on `Wproj S` as a pure Site-B unitary `(1_A ⊗ U_B) ⊗ 1_M` times a pure
mediator monomial phase-permutation `localLiftA (1_A ⊗ P_b)` — with **ZERO `iso` hypothesis**. -/
private theorem phaseUniform_bob_wproj_factor
    (H : CMatrix M M) {σ : QMat} (sp : TiltedBSpectral σ)
    (b : Gate) (spec : TiltedBobActiveSpec H sp b)
    (hUnif : ∀ i j, Active H i → Active H j →
      spec.β i * star (spec.α i) = spec.β j * star (spec.α j))
    (S : Finset M) (hS_act : ∀ i ∈ S, Active H i) (hS_ne : S.Nonempty) :
    ∃ (U_B : QMat) (P_b : CMatrix M M),
      U_Bᴴ * U_B = 1 ∧ U_B * U_Bᴴ = 1 ∧
      P_bᴴ * P_b = 1 ∧ P_b * P_bᴴ = 1 ∧
      P_b * mediatorSupportProj S * P_bᴴ = mediatorSupportProj (S.map spec.π.toEmbedding) ∧
      (∀ (κ : ℝ), P_b * Hnorm H κ S * P_bᴴ =
        spec.ξ₁ • Hnorm H κ (S.map spec.π.toEmbedding)) ∧
      localLiftB b * Wproj S =
        (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) * Wproj S ∧
      localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj (S.map spec.π.toEmbedding) := by
  obtain ⟨i0, hi0⟩ := hS_ne
  let γ₀ : ℂ := spec.β i0 * star (spec.α i0)
  have hγ₀_unit : γ₀ * star γ₀ = 1 := by
    dsimp only [γ₀]
    calc (spec.β i0 * star (spec.α i0)) * star (spec.β i0 * star (spec.α i0))
        = (spec.β i0 * star (spec.β i0)) * (spec.α i0 * star (spec.α i0)) := by
            rw [star_mul', star_star]; ring
      _ = 1 := by rw [spec.hβ_unit i0, spec.hα_unit i0, mul_one]
  have hγ₀_unit' : star γ₀ * γ₀ = 1 := by rw [mul_comm]; exact hγ₀_unit
  let D_γ : QMat := sp.P₁ + γ₀ • sp.P₂
  have hP21 : sp.P₂ * sp.P₁ = 0 := tiltedB_P2_mul_P1 sp
  have hD_unit : D_γᴴ * D_γ = 1 := by
    have hDh : D_γᴴ = sp.P₁ + star γ₀ • sp.P₂ := by
      simp only [D_γ, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sp.hP₁_herm.eq, sp.hP₂_herm.eq]
    rw [hDh]
    simp only [D_γ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sp.hP₁_sq, sp.hP₂_sq, sp.hP_orth, hP21, smul_zero, add_zero, zero_add, hγ₀_unit, one_smul, sp.hP_sum]
  let U_B : QMat := spec.U_b * D_γ
  have hUB_L : U_Bᴴ * U_B = 1 := by
    calc U_Bᴴ * U_B = D_γᴴ * (spec.U_bᴴ * spec.U_b) * D_γ := by
          simp only [U_B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D_γᴴ * D_γ := by rw [spec.hUb_unit, Matrix.mul_one]
      _ = 1 := hD_unit
  have hUB_R : U_B * U_Bᴴ = 1 := mul_eq_one_comm.mp hUB_L
  let φ : M → ℂ := fun i => if Active H i then spec.α i else 1
  have hφ_unit (i : M) : φ i * star (φ i) = 1 := by
    dsimp only [φ]; split_ifs
    · exact spec.hα_unit i
    · simp
  have hφ_unit' (i : M) : star (φ i) * φ i = 1 := by rw [mul_comm]; exact hφ_unit i
  let P_b : CMatrix M M := fun j i => if j = spec.π i then φ i else 0
  have hPb_L : P_bᴴ * P_b = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π i)]
    · simp only [P_b, Matrix.conjTranspose_apply, if_true]
      by_cases hij : i = j
      · subst hij; simp only [if_true, Matrix.one_apply_eq]; exact hφ_unit' i
      · have hne : spec.π i ≠ spec.π j := fun h => hij (spec.π.injective h)
        simp [hij, hne]
    · intro k _ hki; simp [P_b, Matrix.conjTranspose_apply, hki]
    · simp
  have hPb_R : P_b * P_bᴴ = 1 := mul_eq_one_comm.mp hPb_L
  have hPb_proj : P_b * mediatorSupportProj S * P_bᴴ = mediatorSupportProj (S.map spec.π.toEmbedding) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm j)]
      · simp only [P_b, Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply,
          Equiv.apply_symm_apply, if_true, Finset.mem_map, Equiv.toEmbedding_apply]
        by_cases hij : i = j
        · subst hij
          have hIff : (∃ a ∈ S, spec.π a = i) ↔ spec.π.symm i ∈ S :=
            ⟨fun ⟨a, ha, hEq⟩ => by simpa [← hEq] using ha, fun h => ⟨spec.π.symm i, h, spec.π.apply_symm_apply i⟩⟩
          by_cases hmem : spec.π.symm i ∈ S
          · simp only [hmem, if_true, mul_one, hIff.mpr hmem]; exact hφ_unit _
          · simp [hmem, show ¬ ∃ a ∈ S, spec.π a = i from fun h => hmem (hIff.mp h)]
        · simp [hij]
      · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
      · simp
    · intro k _ hkj
      have hne : j ≠ spec.π k := fun h => hkj (spec.π.symm_apply_eq.mpr h).symm
      simp [P_b, Matrix.conjTranspose_apply, hne]
    · simp
  have hPb_Hnorm (κ : ℝ) : P_b * Hnorm H κ S * P_bᴴ = spec.ξ₁ • Hnorm H κ (S.map spec.π.toEmbedding) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (spec.π.symm i)]
      · simp only [P_b, Matrix.conjTranspose_apply, Hnorm, Matrix.smul_apply, smul_eq_mul,
          Equiv.apply_symm_apply, if_true, Finset.mem_map, Equiv.toEmbedding_apply]
        have hIff (x : M) : (∃ a ∈ S, spec.π a = x) ↔ spec.π.symm x ∈ S :=
          ⟨fun ⟨a, ha, hEq⟩ => by simpa [← hEq] using ha, fun h => ⟨spec.π.symm x, h, spec.π.apply_symm_apply x⟩⟩
        by_cases hi : spec.π.symm i ∈ S <;> by_cases hj : spec.π.symm j ∈ S
        · have hiA : Active H (spec.π.symm i) := hS_act _ hi
          have hjA : Active H (spec.π.symm j) := hS_act _ hj
          simp only [hi, hj, and_self, if_true, (hIff i).mpr hi, (hIff j).mpr hj, φ, hiA, hjA]
          have hE := spec.hEdge₁ (spec.π.symm i) (spec.π.symm j)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hE
          have hE' : spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) * H (spec.π.symm i) (spec.π.symm j) =
              spec.ξ₁ * H i j := by
            have h1 := congrArg (fun z => spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) * z) hE
            have hξ_sq : spec.ξ₁ * spec.ξ₁ = 1 := by rcases spec.hξ₁_sign with h | h <;> simp [h]
            calc spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) * H (spec.π.symm i) (spec.π.symm j)
                = spec.ξ₁ * (spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) *
                    (spec.ξ₁ * H (spec.π.symm i) (spec.π.symm j))) := by
                      calc _ = (spec.ξ₁ * spec.ξ₁) * (spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) *
                                  H (spec.π.symm i) (spec.π.symm j)) := by rw [hξ_sq, one_mul]
                        _ = _ := by ring
              _ = spec.ξ₁ * ((spec.α (spec.π.symm i) * star (spec.α (spec.π.symm i))) *
                    (spec.α (spec.π.symm j) * star (spec.α (spec.π.symm j))) * H i j) := by
                      rw [← hE]; ring
              _ = spec.ξ₁ * H i j := by rw [spec.hα_unit, spec.hα_unit, one_mul, one_mul]
          calc spec.α (spec.π.symm i) * ((κ : ℂ) * H (spec.π.symm i) (spec.π.symm j)) * star (spec.α (spec.π.symm j))
              = (κ : ℂ) * (spec.α (spec.π.symm i) * star (spec.α (spec.π.symm j)) * H (spec.π.symm i) (spec.π.symm j)) := by ring
            _ = (κ : ℂ) * (spec.ξ₁ * H i j) := by rw [hE']
            _ = spec.ξ₁ * ((κ : ℂ) * H i j) := by ring
        · simp [hi, hj, show ¬ ∃ a ∈ S, spec.π a = j from fun h => hj ((hIff j).mp h)]
        · simp [hi, hj, show ¬ ∃ a ∈ S, spec.π a = i from fun h => hi ((hIff i).mp h)]
        · simp [hi, hj, show ¬ ∃ a ∈ S, spec.π a = i from fun h => hi ((hIff i).mp h)]
      · intro k _ hki
        have hne : i ≠ spec.π k := fun h => hki (spec.π.symm_apply_eq.mpr h).symm
        simp [P_b, hne]
      · simp
    · intro k _ hkj
      have hne : j ≠ spec.π k := fun h => hkj (spec.π.symm_apply_eq.mpr h).symm
      simp [P_b, Matrix.conjTranspose_apply, hne]
    · simp
  have hV_eq (i : M) (hi : Active H i) : spec.V i = φ i • U_B := by
    have hβ : spec.β i = γ₀ * spec.α i := by
      have hU := hUnif i i0 hi (hS_act i0 hi0)
      calc spec.β i = (spec.β i * star (spec.α i)) * spec.α i := by
            rw [mul_assoc, mul_comm (star _) _, spec.hα_unit i, mul_one]
        _ = γ₀ * spec.α i := by rw [hU]
    rw [spec.hV_active i hi, hβ]
    simp only [φ, hi, if_true, U_B, D_γ, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul, mul_comm]
  have hFactor : localLiftB b * Wproj S =
      (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) * Wproj S := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    have hLHS : (localLiftB b * Wproj S) ((a1, b1), m1) ((a2, b2), m2) =
        if m2 ∈ S then (if a1 = a2 then (if m1 = spec.π m2 then spec.V m2 b1 b2 else 0) else 0) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a2, b2)]
      · rw [Finset.sum_eq_single m2]
        · simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, spec.hCols, mediatorSupportProj,
            Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_mul]
          by_cases hm2 : m2 ∈ S <;> by_cases ha : a1 = a2 <;> by_cases hm : m1 = spec.π m2 <;> simp [hm2, ha, hm]
        · intro k _ hkm2; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm2]
        · simp
      · intro p _ hp; exact Finset.sum_eq_zero (fun k _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp])
      · simp
    have hRHS : ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) * Wproj S)
        ((a1, b1), m1) ((a2, b2), m2) =
        if m2 ∈ S then (if a1 = a2 then (if m1 = spec.π m2 then φ m2 * U_B b1 b2 else 0) else 0) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a2, b2)]
      · rw [Finset.sum_eq_single m2]
        · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
            Matrix.diagonal_apply_eq, one_mul]
          by_cases hm2 : m2 ∈ S
          · simp only [hm2, if_true, mul_one]
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a1, b2)]
            · rw [Finset.sum_eq_single m1]
              · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, P_b]
                by_cases ha : a1 = a2
                · subst ha; by_cases hm : m1 = spec.π m2 <;> simp [hm, mul_comm]
                · simp [ha]
              · intro k _ hkm1; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm1)]
              · simp
            · intro ⟨pa, pb⟩ _ hp
              exact Finset.sum_eq_zero (fun k _ => by
                by_cases hpa : pa = a1
                · subst hpa
                  have hpb : pb ≠ b2 := fun h => hp (by rw [h])
                  simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hpb]
                · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpa)])
            · simp
          · simp [hm2]
        · intro k _ hkm2; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkm2]
        · simp
      · intro p _ hp; exact Finset.sum_eq_zero (fun k _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp])
      · simp
    rw [hLHS, hRHS]
    by_cases hm2 : m2 ∈ S
    · simp only [hm2, if_true, hV_eq m2 (hS_act m2 hm2), Matrix.smul_apply, smul_eq_mul]
    · simp [hm2]
  have hMove : localLiftB b * Wproj S * (localLiftB b)ᴴ = Wproj (S.map spec.π.toEmbedding) := by
    have hProjSq : Wproj S * Wproj S = Wproj S := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ S <;> simp [hi]
      · simp [hij]
    have hProjH : (Wproj S)ᴴ = Wproj S := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]; congr 1
      ext i j; simp only [Matrix.conjTranspose_apply, mediatorSupportProj, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ S <;> simp [hi]
      · simp [hij, Ne.symm hij]
    have hUB_comm (X : Gate) : (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA X =
        localLiftA X * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a1, b2)]
      · rw [Finset.sum_eq_single m1]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a2, b1)]
          · rw [Finset.sum_eq_single m2]
            · simp [Matrix.kroneckerMap_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, mul_comm]
            · intro k _ hkm2; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkm2]
            · simp
          · intro ⟨pa, pb⟩ _ hp; exact Finset.sum_eq_zero (fun k _ => by
              by_cases hpa : pa = a2
              · subst hpa; have hpb : pb ≠ b1 := fun h => hp (by rw [h])
                simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hpb]
              · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hpa])
          · simp
        · intro k _ hkm1; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm1)]
        · simp
      · intro ⟨pa, pb⟩ _ hp; exact Finset.sum_eq_zero (fun k _ => by
          by_cases hpa : pa = a1
          · subst hpa; have hpb : pb ≠ b2 := fun h => hp (by rw [h])
            simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hpb]
          · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hpa)])
      · simp
    calc localLiftB b * Wproj S * (localLiftB b)ᴴ
        = (localLiftB b * Wproj S) * (localLiftB b * Wproj S)ᴴ := by
            rw [Matrix.conjTranspose_mul, hProjH]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (Wproj S) (Wproj S), hProjSq]
      _ = ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) * Wproj S) *
            ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * localLiftA ((1 : QMat) ⊗ₖ P_b) * Wproj S)ᴴ := by
              rw [hFactor]
      _ = ((((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ) *
            localLiftA (((1 : QMat) ⊗ₖ P_b) * Qproj S * ((1 : QMat) ⊗ₖ P_b)ᴴ) := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hProjH, wproj_eq_localLiftA,
                HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
              have hUBH_comm (X : Gate) : (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ * localLiftA X =
                  localLiftA X * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ := by
                have h := congrArg Matrix.conjTranspose (hUB_comm Xᴴ)
                simpa [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using h.symm
              calc _ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
                        (localLiftA ((1 : QMat) ⊗ₖ P_b) * (localLiftA (Qproj S) * localLiftA (Qproj S)) *
                        localLiftA ((1 : QMat) ⊗ₖ P_b)ᴴ) * (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ := by
                          simp only [Matrix.mul_assoc]
                _ = (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
                      (localLiftA (((1 : QMat) ⊗ₖ P_b) * Qproj S * ((1 : QMat) ⊗ₖ P_b)ᴴ) *
                      (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ) := by
                        rw [HeadlineShadowGQFTExclusion.localLiftA_mul, HeadlineShadowGQFTExclusion.localLiftA_mul,
                          HeadlineShadowGQFTExclusion.localLiftA_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
                        have hPS : mediatorSupportProj S * mediatorSupportProj S = mediatorSupportProj S := by
                          ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
                          by_cases hij : i = j
                          · subst hij; by_cases hi : i ∈ S <;> simp [hi]
                          · simp [hij]
                        rw [hPS]; simp only [Matrix.mul_assoc]
                _ = _ := by rw [← hUBH_comm, ← Matrix.mul_assoc]
      _ = localLiftA ((1 : QMat) ⊗ₖ (P_b * mediatorSupportProj S * P_bᴴ)) := by
            have hU1 : (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M)) *
                (((1 : QMat) ⊗ₖ U_B) ⊗ₖ (1 : CMatrix M M))ᴴ = 1 := by
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
                Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.one_mul, hUB_R, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
            rw [hU1, Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      _ = Wproj (S.map spec.π.toEmbedding) := by rw [hPb_proj, ← wproj_eq_localLiftA]
  exact ⟨U_B, P_b, hUB_L, hUB_R, hPb_L, hPb_R, hPb_proj, hPb_Hnorm, hFactor, hMove⟩

/-- **3-Line `B₀ = B₁` and `H`-Closed Commutation Lemma for G16 Pullbacks of Matchings:**
If `a` is G16, `T = {x₁, y₁} ∪ {x₂, y₂}` is a weight-`w` matching, `aᴴ * Qproj T * a = Qproj U`,
and `aᴴ * (1_A ⊗ Hnorm H c' T) * a = pauliZ ⊗ P_U`, then `B := aᴴ * (pauliZ ⊗ P_T) * a` commutes
with `pauliX ⊗ P_U` (via `r3_g16_saturated_edge_pauliXY_tensor` on `aᴴ`), forcing `B = 1_A ⊗ B₀`
with `B₀ = (1/2) • P_U * (diag(DK e3Vec) + cK e3Vec • H) * P_U`, so `B₀` and `aᴴ * (pauliZ ⊗ 1) * a`
both commute with `Qproj U₁` for every `H`-closed subset `U₁ ⊆ U`! -/
private theorem g16_matching_pullback_B0_eq_B1
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) (r0 : M) (hr0 : r0 ∈ compSet H hH c)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (hA : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1)
    (x₁ y₁ x₂ y₂ : M)
    (hE1 : EdgePair H hH (largeWeight H hH c r0) x₁ y₁)
    (hE2 : EdgePair H hH (largeWeight H hH c r0) x₂ y₂)
    (U : Finset M)
    (hPullU : aᴴ * Qproj (({x₁, y₁} : Finset M) ∪ {x₂, y₂}) * a = Qproj U) :
    let T : Finset M := ({x₁, y₁} : Finset M) ∪ {x₂, y₂}
    let F := (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha).1
    let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
      (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
    aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a = (1 : QMat) ⊗ₖ B₀ ∧
    (∀ U₁ : Finset M, U₁ ⊆ U → (∀ m ∈ U₁, ∀ n ∉ U₁, H m n = 0) →
      B₀ * mediatorSupportProj U₁ = mediatorSupportProj U₁ * B₀ ∧
      (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U₁ =
        Qproj U₁ * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) := by
  set T : Finset M := ({x₁, y₁} : Finset M) ∪ {x₂, y₂}
  have haL : aᴴ * a = 1 := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have haR : a * aᴴ = 1 := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have ha' : localLiftA aᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ ha
  have hA' : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha').1 :=
    r3_g16_adj ctx hr H hH hDiag hNe hKern hSlice c hc a ha hA
  let Fpkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice a ha
  let F := Fpkg.1
  let Fpkg' := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice aᴴ ha'
  let F' := Fpkg'.1
  let c' : ℝ := F'.cK e3Vec / 2
  have hSqW : ((c' : ℂ) ^ 2) * largeWeight H hH c r0 = 1 :=
    r3_g16_cK_e3_sq_mul_largeWeight ctx H hH hDiag hNe hKern hSlice hr c hc r0 hr0 aᴴ ha' hA'
  have hSatEdge (u v : M) (hEp : EdgePair H hH (largeWeight H hH c r0) u v) :
      u ≠ v ∧ ‖((c' : ℂ) * H u v)‖ = 1 ∧ ‖((c' : ℂ) * H v u)‖ = 1 := by
    obtain ⟨hHuv, _, hWt⟩ := hEp
    have huv : u ≠ v := fun h => hHuv (h ▸ hDiag u)
    have hHvu : H v u = star (H u v) := (congrFun (congrFun hH.eq v) u).symm
    have hProd : ((c' : ℂ) * H u v) * star ((c' : ℂ) * H u v) = 1 := by
      rw [star_mul', ← hHvu, Complex.star_def, Complex.conj_ofReal]
      calc ((c' : ℂ) * H u v) * ((c' : ℂ) * H v u)
          = ((c' : ℂ) ^ 2) * (H u v * H v u) := by ring
        _ = ((c' : ℂ) ^ 2) * largeWeight H hH c r0 := by rw [hWt]
        _ = 1 := hSqW
    have hN : ‖((c' : ℂ) * H u v)‖ = 1 := by
      have hRe := congrArg Complex.re hProd
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        Complex.normSq_eq_norm_sq] at hRe
      nlinarith [norm_nonneg ((c' : ℂ) * H u v)]
    have hN2 : ‖((c' : ℂ) * H v u)‖ = 1 := by
      rw [hHvu, Complex.star_def, ← Complex.conj_ofReal c', ← map_mul, Complex.norm_conj]; exact hN
    exact ⟨huv, hN, hN2⟩
  obtain ⟨hxy1, hSat1, hSat1'⟩ := hSatEdge x₁ y₁ hE1
  obtain ⟨hxy2, hSat2, hSat2'⟩ := hSatEdge x₂ y₂ hE2
  -- By `r3_g16_saturated_edge_pauliXY_tensor` on `aᴴ`, `X := a * (pauliX ⊗ 1) * aᴴ` has rows on `T` equal to `pauliZ ⊗ F'.A e1Vec`,
  -- hence `Qproj T * X` commutes with `pauliZ ⊗ P_T`!
  let X : Gate := a * (pauliX ⊗ₖ (1 : CMatrix M M)) * aᴴ
  have hX_row (w : M) (hw : w ∈ T) (r s : Qubit) (k : M) :
      X (r, w) (s, k) = pauliZ r s * F'.A e1Vec w k := by
    have hX_eq : X = aᴴᴴ * (pauliX ⊗ₖ (1 : CMatrix M M)) * aᴴ := by simp [X]
    rw [hX_eq]
    have h1 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      y₁ x₁ hxy1.symm (by simpa [c', F', Fpkg'] using hSat1')
    have h2 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      x₁ y₁ hxy1 (by simpa [c', F', Fpkg'] using hSat1)
    have h3 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      y₂ x₂ hxy2.symm (by simpa [c', F', Fpkg'] using hSat2')
    have h4 := r3_g16_saturated_edge_pauliXY_tensor ctx H hH hDiag hNe hKern hSlice hr c hc aᴴ ha' hA'
      x₂ y₂ hxy2 (by simpa [c', F', Fpkg'] using hSat2)
    dsimp only at h1 h2 h3 h4
    rcases Finset.mem_union.mp hw with hE | hE
    · rcases Finset.mem_insert.mp hE with rfl | hy
      · exact h1.2.2.2.2.1 r s k
      · rw [Finset.mem_singleton.mp hy]; exact h2.2.2.2.2.1 r s k
    · rcases Finset.mem_insert.mp hE with rfl | hy
      · exact h3.2.2.2.2.1 r s k
      · rw [Finset.mem_singleton.mp hy]; exact h4.2.2.2.2.1 r s k
  have hPushU : a * Qproj U * aᴴ = Qproj T := by
    rw [← hPullU]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc a aᴴ, haR, Matrix.one_mul, Matrix.mul_one]
  have hCommX_T : (pauliZ ⊗ₖ mediatorSupportProj T) * (Qproj T * X * Qproj T) =
      (Qproj T * X * Qproj T) * (pauliZ ⊗ₖ mediatorSupportProj T) := by
    have hQT_X : Qproj T * X * Qproj T = pauliZ ⊗ₖ (mediatorSupportProj T * F'.A e1Vec * mediatorSupportProj T) := by
      ext ⟨r, i⟩ ⟨s, j⟩
      have hL : (Qproj T * X * Qproj T) (r, i) (s, j) = if i ∈ T ∧ j ∈ T then X (r, i) (s, j) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single j]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single i]
              · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
                by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
              · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
              · simp
            · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
            · simp
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
        · simp
      have hR : (pauliZ ⊗ₖ (mediatorSupportProj T * F'.A e1Vec * mediatorSupportProj T)) (r, i) (s, j) =
          if i ∈ T ∧ j ∈ T then pauliZ r s * F'.A e1Vec i j else 0 := by
        simp only [Matrix.kroneckerMap_apply]
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq]
            by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      rw [hL, hR]; split_ifs with hij
      · exact hX_row i hij.1 r s j
      · rfl
    rw [hQT_X, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    congr 1
    have hPT_sq : mediatorSupportProj T * mediatorSupportProj T = mediatorSupportProj T := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [hi]
      · simp [hij]
    simp only [Matrix.mul_assoc, hPT_sq]
    rw [← Matrix.mul_assoc (mediatorSupportProj T) (mediatorSupportProj T), hPT_sq]
  -- Also `Qproj T * X * Qproj T = a * (pauliX ⊗ P_U) * aᴴ`!
  have hQTX_eq : Qproj T * X * Qproj T = a * (pauliX ⊗ₖ mediatorSupportProj U) * aᴴ := by
    have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
    have hPU_sq : mediatorSupportProj U * mediatorSupportProj U = mediatorSupportProj U := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U <;> simp [hi]
      · simp [hij]
    calc Qproj T * X * Qproj T
        = (a * Qproj U * aᴴ) * (a * (pauliX ⊗ₖ (1 : CMatrix M M)) * aᴴ) * (a * Qproj U * aᴴ) := by rw [hPushU]
      _ = a * (Qproj U * (pauliX ⊗ₖ (1 : CMatrix M M)) * Qproj U) * aᴴ := by
            simp only [Matrix.mul_assoc, hA1]
      _ = a * (pauliX ⊗ₖ mediatorSupportProj U) * aᴴ := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_one, hPU_sq]
  -- Same for `pauliZ ⊗ P_U`: since `a * (pauliZ ⊗ P_U) * aᴴ = 1_A ⊗ ...` wait: even simpler,
  -- `Qproj T * (pauliY ⊗ 1)`? No, we ONLY need `B` to commute with `pauliX ⊗ P_U` AND `pauliZ ⊗ P_U`!
  -- Wait: why does `B := aᴴ * (pauliZ ⊗ P_T) * a` commute with `pauliZ ⊗ P_U`?
  -- Because `a * (pauliZ ⊗ P_U) * aᴴ = (a * (pauliZ ⊗ 1) * aᴴ) * Qproj T`, and by `r3_g16_matching_edge_Z_exact` on `aᴴ`,
  -- `(a * (pauliZ ⊗ 1) * aᴴ) * Qproj T = 1_A ⊗ Hnorm H c' T`, which commutes with `pauliZ ⊗ P_T`!
  have hZ_on_T : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj T = (1 : QMat) ⊗ₖ Hnorm H c' T := by
    have hZ_edge (u v : M) (huv : u ≠ v) (hSuv : ‖((c' : ℂ) * H u v)‖ = 1)
        (hSvu : ‖((c' : ℂ) * H v u)‖ = 1) :
        (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj ({u, v} : Finset M) =
          (1 : QMat) ⊗ₖ Hnorm H c' ({u, v} : Finset M) := by
      have hZ1 := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice aᴴ ha' u v huv (by simpa [c', F', Fpkg'] using hSuv)
      have hZ2 := r3_g16_matching_edge_Z_exact ctx H hH hDiag hNe hKern hSlice aᴴ ha' v u huv.symm (by simpa [c', F', Fpkg'] using hSvu)
      dsimp only at hZ1 hZ2
      have hA_eq (r s : Qubit) (m k : M) :
          (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) =
            (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
        rw [Matrix.conjTranspose_conjTranspose, pauliVec_e3]
      ext ⟨r, m⟩ ⟨s, k⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single k]
        · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
            Matrix.diagonal_apply_eq, one_mul]
          by_cases hk : k ∈ ({u, v} : Finset M)
          · simp only [hk, if_true, mul_one]
            have hHermZ : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ).IsHermitian := by
              rw [Matrix.IsHermitian]
              have hZh : (pauliZ : QMat)ᴴ = pauliZ := by
                ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hZh, Matrix.mul_assoc]
            have hSym := (congrFun (congrFun hHermZ.eq (r, m)) (s, k)).symm
            rw [hSym, Matrix.conjTranspose_apply, hA_eq s r k m]
            have hEntry (x y : M) (hxy : x ≠ y)
                (hZ : F'.A e3Vec x y = (c' : ℂ) * H x y ∧ F'.E e3Vec x y = (c' : ℂ) * H x y ∧
                  (∀ t, t ≠ y → F'.A e3Vec x t = 0 ∧ F'.E e3Vec x t = 0) ∧
                  (∀ t, F'.B e3Vec x t = 0 ∧ F'.B e3Vec t x = 0)) :
                star ((aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (s, x) (r, m)) =
                  (1 : QMat) r s * Hnorm H c' ({x, y} : Finset M) m x := by
              rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases r with rfl | rfl
              · rw [← Fpkg'.2.1 e3Vec x m]
                by_cases hmy : m = y
                · subst hmy; rw [hZ.1, star_mul', Complex.star_def, Complex.conj_ofReal,
                    show (starRingEnd ℂ) (H x m) = H m x from congrFun (congrFun hH.eq m) x]
                  simp [Hnorm, mul_comm]
                · rw [(hZ.2.2.1 m hmy).1, star_zero]
                  by_cases hmx : m = x
                  · subst hmx; simp [Hnorm, hDiag m]
                  · simp [Hnorm, hmx, hmy]
              · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, x) (1, m) = 0 := by
                  rw [← Fpkg'.2.2.1 e3Vec x m]; exact (hZ.2.2.2 m).1
                rw [hB0, star_zero]; simp [Matrix.one_apply_ne (by decide : (1 : Qubit) ≠ 0)]
              · have hB0 : (aᴴᴴ * (pauliVec e3Vec ⊗ₖ (1 : CMatrix M M)) * aᴴ) (1, x) (0, m) = 0 := by
                  have hHs := congrFun (congrFun hHermZ.eq (1, x)) (0, m)
                  rw [Matrix.conjTranspose_apply] at hHs
                  have h01 : (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (0, m) (1, x) = 0 := by
                    rw [hA_eq 0 1 m x, ← Fpkg'.2.2.1 e3Vec m x]; exact (hZ.2.2.2 m).2
                  rw [← hA_eq 1 0 x m, ← hHs, h01, star_zero]
                rw [hB0, star_zero]; simp [Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1)]
              · rw [← Fpkg'.2.2.2 e3Vec x m]
                by_cases hmy : m = y
                · subst hmy; rw [hZ.2.1, star_mul', Complex.star_def, Complex.conj_ofReal,
                    show (starRingEnd ℂ) (H x m) = H m x from congrFun (congrFun hH.eq m) x]
                  simp [Hnorm, mul_comm]
                · rw [(hZ.2.2.1 m hmy).2, star_zero]
                  by_cases hmx : m = x
                  · subst hmx; simp [Hnorm, hDiag m]
                  · simp [Hnorm, hmx, hmy]
            rcases Finset.mem_insert.mp hk with hku | hkv
            · subst hku; exact hEntry k v huv hZ1
            · rw [Finset.mem_singleton.mp hkv]
              have hPair : ({v, u} : Finset M) = {u, v} := Finset.pair_comm v u
              simpa only [hPair] using hEntry v u huv.symm hZ2
          · simp [hk, Hnorm]
        · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
      · simp
    -- Split `T = {x₁, y₁} ∪ {x₂, y₂}`: wait, `E₁` and `E₂` might or might not be disjoint if caller didn't pass `hNeComp`;
    -- instead just check entrywise on `k ∈ T`!
    ext ⟨r, m⟩ ⟨s, k⟩
    by_cases hk1 : k ∈ ({x₁, y₁} : Finset M)
    · have h1 := congrFun (congrFun (hZ_edge x₁ y₁ hxy1 hSat1 hSat1') (r, m)) (s, k)
      have hL1 : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj ({x₁, y₁} : Finset M)) (r, m) (s, k) =
          (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single k]
          · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
              Matrix.diagonal_apply_eq, hk1, if_true, mul_one]
          · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
        · simp
      have hLT : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj T) (r, m) (s, k) =
          (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single k]
          · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
              Matrix.diagonal_apply_eq, T, Finset.mem_union, hk1, true_or, if_true, mul_one]
          · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
        · simp
      rw [hLT, ← hL1, h1]
      simp only [Matrix.kroneckerMap_apply, Hnorm]
      by_cases hm1 : m ∈ ({x₁, y₁} : Finset M)
      · simp only [T, Finset.mem_union, hm1, hk1, true_or, and_self, if_true]
      · have hHmk : H m k = 0 := by
          by_contra hne
          have hcomp : compOf H hH m = compOf H hH k :=
            (compOf_eq_iff H hH m k).mpr (Relation.ReflTransGen.single ⟨fun h => hm1 (h ▸ hk1), hne⟩)
          have hkC : compOf H hH k = compOf H hH x₁ := by
            have hk' : k ∈ compSet H hH (compOf H hH x₁) := by rw [hE1.2.1]; exact hk1
            exact (Finset.mem_filter.mp hk').2
          have hmC : m ∈ compSet H hH (compOf H hH x₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp.trans hkC⟩
          rw [hE1.2.1] at hmC; exact hm1 hmC
        simp [T, hm1, hk1, hHmk]
    · by_cases hk2 : k ∈ ({x₂, y₂} : Finset M)
      · have h2 := congrFun (congrFun (hZ_edge x₂ y₂ hxy2 hSat2 hSat2') (r, m)) (s, k)
        have hL2 : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj ({x₂, y₂} : Finset M)) (r, m) (s, k) =
            (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single k]
            · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
                Matrix.diagonal_apply_eq, hk2, if_true, mul_one]
            · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
            · simp
          · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
          · simp
        have hLT : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj T) (r, m) (s, k) =
            (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) (r, m) (s, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single k]
            · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
                Matrix.diagonal_apply_eq, T, Finset.mem_union, hk2, or_true, if_true, mul_one]
            · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
            · simp
          · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
          · simp
        rw [hLT, ← hL2, h2]
        simp only [Matrix.kroneckerMap_apply, Hnorm]
        by_cases hm2 : m ∈ ({x₂, y₂} : Finset M)
        · simp only [T, Finset.mem_union, hm2, hk2, or_true, and_self, if_true]
        · have hHmk : H m k = 0 := by
            by_contra hne
            have hcomp : compOf H hH m = compOf H hH k :=
              (compOf_eq_iff H hH m k).mpr (Relation.ReflTransGen.single ⟨fun h => hm2 (h ▸ hk2), hne⟩)
            have hkC : compOf H hH k = compOf H hH x₂ := by
              have hk' : k ∈ compSet H hH (compOf H hH x₂) := by rw [hE2.2.1]; exact hk2
              exact (Finset.mem_filter.mp hk').2
            have hmC : m ∈ compSet H hH (compOf H hH x₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp.trans hkC⟩
            rw [hE2.2.1] at hmC; exact hm2 hmC
          simp [T, hm2, hk2, hHmk]
      · have hkT : k ∉ T := by simp only [T, Finset.mem_union, not_or]; exact ⟨hk1, hk2⟩
        have hLT : ((a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj T) (r, m) (s, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
          · rw [Finset.sum_eq_single k]
            · simp [mediatorSupportProj, Matrix.kroneckerMap_apply, hkT]
            · intro t _ htk; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ htk]
            · simp
          · intro q _ hqs; exact Finset.sum_eq_zero (fun t _ => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
          · simp
        rw [hLT]; simp [Matrix.kroneckerMap_apply, Hnorm, hkT]
  -- Now conjugate both commutators back by `aᴴ` to show `B := aᴴ * (pauliZ ⊗ P_T) * a` commutes with BOTH `pauliX ⊗ P_U` AND `pauliZ ⊗ P_U`!
  set B : Gate := aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a
  have hA1 (Y : Gate) : aᴴ * (a * Y) = Y := by rw [← Matrix.mul_assoc, haL, Matrix.one_mul]
  have hA2 (Y : Gate) : a * (aᴴ * Y) = Y := by rw [← Matrix.mul_assoc, haR, Matrix.one_mul]
  have hB_commX : B * (pauliX ⊗ₖ mediatorSupportProj U) = (pauliX ⊗ₖ mediatorSupportProj U) * B := by
    calc B * (pauliX ⊗ₖ mediatorSupportProj U)
        = aᴴ * ((pauliZ ⊗ₖ mediatorSupportProj T) * (a * (pauliX ⊗ₖ mediatorSupportProj U) * aᴴ)) * a := by
            simp only [B, Matrix.mul_assoc, haL, Matrix.mul_one]
      _ = aᴴ * ((pauliZ ⊗ₖ mediatorSupportProj T) * (Qproj T * X * Qproj T)) * a := by rw [← hQTX_eq]
      _ = aᴴ * ((Qproj T * X * Qproj T) * (pauliZ ⊗ₖ mediatorSupportProj T)) * a := by rw [hCommX_T]
      _ = aᴴ * ((a * (pauliX ⊗ₖ mediatorSupportProj U) * aᴴ) * (pauliZ ⊗ₖ mediatorSupportProj T)) * a := by rw [hQTX_eq]
      _ = (pauliX ⊗ₖ mediatorSupportProj U) * B := by simp only [B, Matrix.mul_assoc, hA1]
  have hB_commZ : B * (pauliZ ⊗ₖ mediatorSupportProj U) = (pauliZ ⊗ₖ mediatorSupportProj U) * B := by
    have hZ_push : a * (pauliZ ⊗ₖ mediatorSupportProj U) * aᴴ = (1 : QMat) ⊗ₖ Hnorm H c' T := by
      calc a * (pauliZ ⊗ₖ mediatorSupportProj U) * aᴴ
          = (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * (a * Qproj U * aᴴ) := by
              simp only [Matrix.mul_assoc, hA1]
              rw [← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        _ = (a * (pauliZ ⊗ₖ (1 : CMatrix M M)) * aᴴ) * Qproj T := by rw [hPushU]
        _ = (1 : QMat) ⊗ₖ Hnorm H c' T := hZ_on_T
    have hCommZ_T : (pauliZ ⊗ₖ mediatorSupportProj T) * ((1 : QMat) ⊗ₖ Hnorm H c' T) =
        ((1 : QMat) ⊗ₖ Hnorm H c' T) * (pauliZ ⊗ₖ mediatorSupportProj T) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      congr 1; ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Hnorm]
          by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
      · simp
    calc B * (pauliZ ⊗ₖ mediatorSupportProj U)
        = aᴴ * ((pauliZ ⊗ₖ mediatorSupportProj T) * (a * (pauliZ ⊗ₖ mediatorSupportProj U) * aᴴ)) * a := by
            simp only [B, Matrix.mul_assoc, haL, Matrix.mul_one]
      _ = aᴴ * ((pauliZ ⊗ₖ mediatorSupportProj T) * ((1 : QMat) ⊗ₖ Hnorm H c' T)) * a := by rw [hZ_push]
      _ = aᴴ * (((1 : QMat) ⊗ₖ Hnorm H c' T) * (pauliZ ⊗ₖ mediatorSupportProj T)) * a := by rw [hCommZ_T]
      _ = aᴴ * ((a * (pauliZ ⊗ₖ mediatorSupportProj U) * aᴴ) * (pauliZ ⊗ₖ mediatorSupportProj T)) * a := by rw [← hZ_push]
      _ = (pauliZ ⊗ₖ mediatorSupportProj U) * B := by simp only [B, Matrix.mul_assoc, hA1]
  have hB_supp : Qproj U * B * Qproj U = B := by
    have hPT_sq : mediatorSupportProj T * mediatorSupportProj T = mediatorSupportProj T := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [hi]
      · simp [hij]
    calc Qproj U * B * Qproj U
        = (aᴴ * Qproj T * a) * (aᴴ * (pauliZ ⊗ₖ mediatorSupportProj T) * a) * (aᴴ * Qproj T * a) := by rw [← hPullU]
      _ = aᴴ * (Qproj T * (pauliZ ⊗ₖ mediatorSupportProj T) * Qproj T) * a := by simp only [Matrix.mul_assoc, hA2]
      _ = B := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              hPT_sq, hPT_sq]
  -- Extract `B = 1_A ⊗ B₀`!
  have hB_entry_supp (r s : Qubit) (i j : M) (hij : ¬ (i ∈ U ∧ j ∈ U)) : B (r, i) (s, j) = 0 := by
    have h := congrFun (congrFun hB_supp (r, i)) (s, j)
    have hL : (Qproj U * B * Qproj U) (r, i) (s, j) = if i ∈ U ∧ j ∈ U then B (r, i) (s, j) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single i]
            · simp only [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
              by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hi, hj]
            · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
            · simp
          · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hqr)])
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
        · simp
      · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hqs])
      · simp
    rw [hL, if_neg hij] at h; exact h.symm
  have hB_eq_F : B = Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U := by
    have hPT_sq : mediatorSupportProj T * mediatorSupportProj T = mediatorSupportProj T := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [hi]
      · simp [hij]
    calc B = aᴴ * (Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T) * a := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_one, hPT_sq]
      _ = (aᴴ * Qproj T * a) * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * (aᴴ * Qproj T * a) := by
          simp only [Matrix.mul_assoc, hA2]
      _ = Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U := by rw [hPullU]
  have hB_01 (r s : Qubit) (hrs : r ≠ s) (i j : M) : B (r, i) (s, j) = 0 := by
    by_cases hij : i ∈ U ∧ j ∈ U
    · have h := congrFun (congrFun hB_commZ (r, i)) (s, j)
      have hL : (B * (pauliZ ⊗ₖ mediatorSupportProj U)) (r, i) (s, j) = B (r, i) (s, j) * pauliZ s s := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hij.2, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hqs; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ q s = 0 := by
              rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases s with rfl | rfl <;>
                first | exact absurd rfl hqs | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
      have hR : ((pauliZ ⊗ₖ mediatorSupportProj U) * B) (r, i) (s, j) = pauliZ r r * B (r, i) (s, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hij.1, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hqr; exact Finset.sum_eq_zero (fun k _ => by
            have hZ0 : pauliZ r q = 0 := by
              rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
                first | exact absurd rfl hqr | simp [pauliZ]
            simp [Matrix.kroneckerMap_apply, hZ0])
        · simp
      rw [hL, hR] at h
      rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
      · exact absurd rfl hrs
      · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linear_combination -h / 2
      · simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linear_combination h / 2
      · exact absurd rfl hrs
    · exact hB_entry_supp r s i j hij
  have hB_00_eq_11 (i j : M) : B (0, i) (0, j) = B (1, i) (1, j) := by
    by_cases hij : i ∈ U ∧ j ∈ U
    · have h := congrFun (congrFun hB_commX (0, i)) (1, j)
      have hL : (B * (pauliX ⊗ₖ mediatorSupportProj U)) (0, i) (1, j) = B (0, i) (0, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
        · rw [Finset.sum_eq_single j]
          · simp [mediatorSupportProj, hij.2, pauliX, Matrix.kroneckerMap_apply]
          · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
          · simp
        · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by
            have hX0 : pauliX q 1 = 0 := by
              rcases qubit_cases q with rfl | rfl
              · exact absurd rfl hq0
              · simp [pauliX]
            simp [Matrix.kroneckerMap_apply, hX0])
        · simp
      have hR : ((pauliX ⊗ₖ mediatorSupportProj U) * B) (0, i) (1, j) = B (1, i) (1, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
        · rw [Finset.sum_eq_single i]
          · simp [mediatorSupportProj, hij.1, pauliX, Matrix.kroneckerMap_apply]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by
            have hX0 : pauliX 0 q = 0 := by
              rcases qubit_cases q with rfl | rfl
              · simp [pauliX]
              · exact absurd rfl hq1
            simp [Matrix.kroneckerMap_apply, hX0])
        · simp
      rw [hL, hR] at h; exact h
    · rw [hB_entry_supp 0 0 i j hij, hB_entry_supp 1 1 i j hij]
  -- Now identify `B (0, i) (0, j)` via `F.hK e3Vec : F.E e3Vec + F.A e3Vec = diag(DK e3Vec) + cK e3Vec • H`!
  let B₀ : CMatrix M M := (1 / 2 : ℂ) • (mediatorSupportProj U *
    (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) * mediatorSupportProj U)
  have hB_eq_tensor : B = (1 : QMat) ⊗ₖ B₀ := by
    have hK3 := F.hK e3Vec
    have hK3' : F.E e3Vec + F.A e3Vec = Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H := by
      simpa [sub_eq_add_neg] using hK3
    have hB0_entry (i j : M) : B (0, i) (0, j) = B₀ i j := by
      have hRHS : B₀ i j = if i ∈ U ∧ j ∈ U then (1 / 2 : ℂ) * (F.E e3Vec i j + F.A e3Vec i j) else 0 := by
        simp only [B₀, ← hK3', Matrix.smul_apply, smul_eq_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.add_apply]
            by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [hi, hj]
          · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
          · simp
        · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
        · simp
      rw [hRHS]
      by_cases hij : i ∈ U ∧ j ∈ U
      · rw [if_pos hij]
        have hF0 : B (0, i) (0, j) = F.A e3Vec i j := by
          have h := congrFun (congrFun hB_eq_F (0, i)) (0, j)
          rw [Fpkg.2.1 e3Vec i j, pauliVec_e3]
          have hS : (Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U) (0, i) (0, j) =
              (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (0, i) (0, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
            · rw [Finset.sum_eq_single j]
              · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hij.1, hij.2]
                  · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
                  · simp
                · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by
                    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq0)])
                · simp
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
              · simp
            · intro q _ hq0; exact Finset.sum_eq_zero (fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq0])
            · simp
          rw [hS] at h; exact h
        have hF1 : B (1, i) (1, j) = F.E e3Vec i j := by
          have h := congrFun (congrFun hB_eq_F (1, i)) (1, j)
          rw [Fpkg.2.2.2 e3Vec i j, pauliVec_e3]
          have hS : (Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U) (1, i) (1, j) =
              (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (1, i) (1, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
            · rw [Finset.sum_eq_single j]
              · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
                · rw [Finset.sum_eq_single i]
                  · simp [mediatorSupportProj, hij.1, hij.2]
                  · intro k _ hki; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
                  · simp
                · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by
                    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hq1)])
                · simp
              · intro k _ hkj; simp [mediatorSupportProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ hkj]
              · simp
            · intro q _ hq1; exact Finset.sum_eq_zero (fun k _ => by
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hq1])
            · simp
          rw [hS] at h; exact h
        have hEq := hB_00_eq_11 i j
        rw [hF0, hF1] at hEq
        rw [hF0, ← hEq]; ring
      · rw [if_neg hij, hB_entry_supp 0 0 i j hij]
    ext ⟨r, i⟩ ⟨s, j⟩
    rcases qubit_cases r with rfl | rfl <;> rcases qubit_cases s with rfl | rfl
    · simp [Matrix.kroneckerMap_apply, hB0_entry]
    · simp [Matrix.kroneckerMap_apply, hB_01 0 1 (by decide)]
    · simp [Matrix.kroneckerMap_apply, hB_01 1 0 (by decide)]
    · simp [Matrix.kroneckerMap_apply, ← hB_00_eq_11, hB0_entry]
  refine ⟨hB_eq_tensor, fun U₁ hU1_sub hU1_cl => ?_⟩
  have hPU1_comm_B0 : B₀ * mediatorSupportProj U₁ = mediatorSupportProj U₁ * B₀ := by
    have hCommL : (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) * mediatorSupportProj U₁ =
        mediatorSupportProj U₁ * (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [mediatorSupportProj, Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hi : i ∈ U₁ <;> by_cases hj : j ∈ U₁
          · simp [hi, hj]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [hi, hj, Matrix.diagonal_apply_ne _ hij, hU1_cl i hi j hj]
          · have hij : i ≠ j := fun h => hi (h ▸ hj)
            have hHji : H j i = 0 := hU1_cl j hj i hi
            have hHij : H i j = 0 := by
              have h := congrFun (congrFun hH.eq i) j; rw [Matrix.conjTranspose_apply, hHji, star_zero] at h; exact h.symm
            simp [hi, hj, Matrix.diagonal_apply_ne _ hij, hHij]
          · simp [hi, hj]
        · intro k _ hki; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
        · simp
      · intro k _ hkj; simp [mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
      · simp
    have hPU_comm_U1 : mediatorSupportProj U * mediatorSupportProj U₁ = mediatorSupportProj U₁ * mediatorSupportProj U := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U <;> by_cases h1 : i ∈ U₁ <;> simp [hi, h1]
      · simp [hij]
    simp only [B₀, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc mediatorSupportProj U * (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) *
            mediatorSupportProj U * mediatorSupportProj U₁
        = mediatorSupportProj U * ((Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) *
            mediatorSupportProj U₁) * mediatorSupportProj U := by
              simp only [Matrix.mul_assoc, hPU_comm_U1]
      _ = (mediatorSupportProj U * mediatorSupportProj U₁) *
            (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) * mediatorSupportProj U := by
              rw [hCommL]; simp only [Matrix.mul_assoc]
      _ = mediatorSupportProj U₁ * (mediatorSupportProj U *
            (Matrix.diagonal (fun i => (F.DK e3Vec i : ℂ)) + (F.cK e3Vec : ℂ) • H) * mediatorSupportProj U) := by
              rw [hPU_comm_U1]; simp only [Matrix.mul_assoc]
  refine ⟨hPU1_comm_B0, ?_⟩
  have hQ1_Q : Qproj U₁ * Qproj U = Qproj U₁ ∧ Qproj U * Qproj U₁ = Qproj U₁ := by
    have h1 : mediatorSupportProj U₁ * mediatorSupportProj U = mediatorSupportProj U₁ := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U₁
        · simp [hi, hU1_sub hi]
        · simp [hi]
      · simp [hij]
    have h2 : mediatorSupportProj U * mediatorSupportProj U₁ = mediatorSupportProj U₁ := by
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U₁
        · simp [hi, hU1_sub hi]
        · simp [hi]
      · simp [hij]
    exact ⟨by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1],
           by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h2]⟩
  have hA_comm_QU : (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U =
      Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) := by
    calc (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U
        = aᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T) * a := by
            rw [← hPullU]; simp only [Matrix.mul_assoc, hA2]
      _ = aᴴ * (Qproj T * (pauliZ ⊗ₖ (1 : CMatrix M M))) * a := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.one_mul, Matrix.mul_one]
      _ = Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) := by
            rw [← hPullU]; simp only [Matrix.mul_assoc, hA2]
  have hB_eq_QU : B = (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U := by
    have hQUsq : Qproj U * Qproj U = Qproj U := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; congr 1
      ext i j; simp only [mediatorSupportProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ U <;> simp [hi]
      · simp [hij]
    calc B = Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U := hB_eq_F
      _ = (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * (Qproj U * Qproj U) := by
            rw [← hA_comm_QU, Matrix.mul_assoc]
      _ = (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U := by rw [hQUsq]
  calc (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * Qproj U₁
      = (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) * (Qproj U * Qproj U₁) := by rw [hQ1_Q.2]
    _ = B * Qproj U₁ := by rw [← Matrix.mul_assoc, ← hB_eq_QU]
    _ = Qproj U₁ * B := by
          rw [hB_eq_tensor, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul, hPU1_comm_B0]
    _ = Qproj U₁ * (Qproj U * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a)) := by
          rw [hB_eq_QU, hA_comm_QU]
    _ = Qproj U₁ * (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) := by rw [← Matrix.mul_assoc, hQ1_Q.1]

end Branch1Closure

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Close
