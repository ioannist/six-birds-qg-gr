import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell2AClose

/-!
# Structural Foundations for `G16_C2B_EQ_I2` (`V2.V.ROWS.Q.3.G16`)

Strictly additive child module importing frozen `HeadlineShadowGQuantumB2R3G16Cell2AClose`
with ZERO edits to any frozen upstream Lean file and ZERO extra axioms.

Establishes four core structural theorems across 100% of cell `G16_C2B_EQ_I2`
(`G16Cell3_EqB_I2 ctx := G16Cell_EquatorialB ctx ∧ reducedA_r3 ctx.swap.ω.matrix = (1/2) • 1`):

1. **`SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis`**:
   Exact Site-A / Site-B slice algebra on `G16Cell3_EqB_I2`: `σ_A = (1/2) • 1`, `σ_B = (1/2) • 1`,
   `sliceA_r3 ctx.ω.matrix pauliZ = 0`, `sliceA_r3 ctx.ω.matrix (Matrix.single 0 1 1) ≠ 0`,
   and zero diagonal for every traceless `O_B`.
2. **`SixBirdsQGGR.Verdict.g16_eqI2_bob_edge_alignment_herm_unit`**:
   For every active-local Bob gate `b` on `G16Cell3_EqB_I2`, the edge-alignment matrix
   `M := (H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * (V a₀)ᴴ)` is independent of the edge `(a, b)`,
   Hermitian (`Mᴴ = M`), unitary (`M * M = 1`), and hence satisfies `M = 1 ∨ M = -1 ∨ M.trace = 0`.
3. **`SixBirdsQGGR.Verdict.g16_eqI2_active_local_bob_edge_scalar`** (Complete Piece 2):
   Eliminates `M.trace = 0` unconditionally across 100% of `G16Cell3_EqB_I2` via
   `W = localLiftB b * localLiftA g`, Hermitian anticommuting `O_B`, the `A_X, A_Y`
   skew-Hermitian cancellation, and the `1/2 ≠ 1/4` trace-square / matching-swap obstruction,
   proving `∃ ξ : ℂ, (ξ = 1 ∨ ξ = -1) ∧ ∀ a b, H a b ≠ 0 → (H (π a) (π b) / H a b) • (V b * (V a)ᴴ) = ξ • 1`
   (100% component phase-uniformity on `G16_C2B_EQ_I2`).
4. **`SixBirdsQGGR.Verdict.g16_eqI2_matching_proj_structure`**:
   Universal matching-projector structure theorem for any swapped-true unitary `K` transporting
   `Qproj (compSet c)` onto a weight-`w` matching `S = {i₁, j₁} ∪ {i₂, j₂}`:
   `R₀ + R₁ = P_c`, `R₀ * R₁ = 0`, `R₀ * R₀ = R₀`, and `(2 • R₀ - P_c) m m = 0` for all `m ∈ compSet c`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.G16Cell2BDev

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
open HeadlineShadowGQuantumB2R3G16Cell1Close G16Cell1Dev G16Cell2ADev

open private r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private qubit_cases from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AllLargeClose
open private herm_entry_ne_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16ActualBobOrbit
open private diag_comm_H_const_on_compSet inL_comm_H_eq_linear from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Cell1Base

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "QMat" => CMatrix Qubit Qubit
local notation "PMat" => CMatrix Path Path
local notation "Gate" => CMatrix (Qubit × M) (Qubit × M)
local notation "WMat" => CMatrix (Whole M) (Whole M)
local notation:max "Qproj " S:arg => ((1 : QMat) ⊗ₖ mediatorSupportProj S)
local notation:max "Wproj " S:arg => ((1 : PMat) ⊗ₖ mediatorSupportProj S)

/-! ## Section 1: Exact `G16_C2B_EQ_I2` Slice Algebra (`σ_A = σ_B = (1/2) • 1`, `sliceA(Z) = 0`) -/

/-- For any `2×2` Hermitian unitary `M` (`Mᴴ = M`, `M * M = 1`), either `M = 1`, `M = -1`,
or `M.trace = 0`. -/
private lemma herm_unitary_qmat_cases (U : QMat) (hH : U.IsHermitian) (hSq : U * U = 1) :
    U = 1 ∨ U = -1 ∨ U.trace = 0 := by
  have h10 : U 1 0 = star (U 0 1) := (congrFun (congrFun hH.eq 1) 0).symm
  have h00_sq : U 0 0 * U 0 0 + U 0 1 * U 1 0 = 1 := by
    have h := congrFun (congrFun hSq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11_sq : U 1 0 * U 0 1 + U 1 1 * U 1 1 = 1 := by
    have h := congrFun (congrFun hSq 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01_sq : U 0 0 * U 0 1 + U 0 1 * U 1 1 = 0 := by
    have h := congrFun (congrFun hSq 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  by_cases hTr : U.trace = 0
  · exact Or.inr (Or.inr hTr)
  · have hSumNe : U 0 0 + U 1 1 ≠ 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
    have h01 : U 0 1 = 0 := by
      have hfac : U 0 1 * (U 0 0 + U 1 1) = 0 := by linear_combination h01_sq
      exact (mul_eq_zero.mp hfac).resolve_right hSumNe
    have h10z : U 1 0 = 0 := by rw [h10, h01, star_zero]
    rw [h01, zero_mul, add_zero] at h00_sq
    rw [h10z, zero_mul, zero_add] at h11_sq
    have h00_c : U 0 0 = 1 ∨ U 0 0 = -1 := by
      have h : (U 0 0 - 1) * (U 0 0 + 1) = 0 := by linear_combination h00_sq
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have h11_c : U 1 1 = 1 ∨ U 1 1 = -1 := by
      have h : (U 1 1 - 1) * (U 1 1 + 1) = 0 := by linear_combination h11_sq
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases h00_c with h0 | h0 <;> rcases h11_c with h1 | h1
    · left; ext p q; fin_cases p <;> fin_cases q <;> simp [h0, h1, h01, h10z]
    · exfalso; apply hSumNe; rw [h0, h1]; norm_num
    · exfalso; apply hSumNe; rw [h0, h1]; norm_num
    · right; left; ext p q; fin_cases p <;> fin_cases q <;> simp [h0, h1, h01, h10z]

/-- Any `2×2` traceless Hermitian unitary `U` (`Uᴴ = U`, `U * U = 1`, `U.trace = 0`) admits two
nonzero orthogonal Hermitian anti-commuting unitaries `O₁, O₂` (`Oₖᴴ = Oₖ`, `Oₖ * Oₖ = 1`,
`U * Oₖ = -(Oₖ * U)`, `O₁ * O₂ = -O₂ * O₁`, `Oₖ.trace = 0`). -/
private lemma traceless_herm_unitary_anticomm_pair (U : QMat)
    (hH : U.IsHermitian) (hSq : U * U = 1) (hTr : U.trace = 0) :
    ∃ O₁ O₂ : QMat,
      O₁.IsHermitian ∧ O₂.IsHermitian ∧
      O₁ * O₁ = 1 ∧ O₂ * O₂ = 1 ∧
      U * O₁ = -(O₁ * U) ∧ U * O₂ = -(O₂ * U) ∧
      O₁.trace = 0 ∧ O₂.trace = 0 ∧
      O₁ * O₂ = -(O₂ * O₁) := by
  -- Write `U = [[a, b], [star b, -a]]` with `a ∈ ℝ`, `a² + |b|² = 1`.
  have hTr0 : U 0 0 + U 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTr
  have h11 : U 1 1 = -U 0 0 := eq_neg_of_add_eq_zero_right hTr0
  have h10 : U 1 0 = star (U 0 1) := (congrFun (congrFun hH.eq 1) 0).symm
  have h00_im : (U 0 0).im = 0 := by
    have h := congrFun (congrFun hH.eq 0) 0
    simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] using h
  have h00_star : star (U 0 0) = U 0 0 := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]; exact h00_im
  have hNormSq : U 0 0 * U 0 0 + U 0 1 * star (U 0 1) = 1 := by
    have h := congrFun (congrFun hSq 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using h
  by_cases hb : U 0 1 = 0
  · -- `U = ± pauliZ`, so `O₁ = pauliX, O₂ = pauliY` work directly!
    have ha2 : U 0 0 * U 0 0 = 1 := by rw [hb, zero_mul, add_zero] at hNormSq; exact hNormSq
    have hU : U = U 0 0 • pauliZ := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [pauliZ, h11, hb, h10]
    refine ⟨pauliX, pauliY, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX]
    · rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [pauliY]
    · ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    · ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hU]; ext p q; fin_cases p <;> fin_cases q <;>
        simp [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hU]; ext p q; fin_cases p <;> fin_cases q <;>
        simp [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simp [Matrix.trace, pauliX, Fin.sum_univ_two]
    · simp [Matrix.trace, pauliY, Fin.sum_univ_two]
    · ext p q; fin_cases p <;> fin_cases q <;>
        simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  · -- `b := U 0 1 ≠ 0`, `r := ‖b‖ > 0`, `u := b / r` (`|u| = 1`):
    -- `O₁ := [[0, i u], [-i star u, 0]]`, `O₂ := [[r, -a u], [-a star u, -r]]`!
    set a : ℂ := U 0 0
    set b : ℂ := U 0 1
    set r : ℝ := ‖b‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hb
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hr_star : star (r : ℂ) = (r : ℂ) := by simp
    set u : ℂ := b / (r : ℂ)
    have hb_eq : b = (r : ℂ) * u := by simp only [u]; field_simp [hr_ne]
    have hu_unit : u * star u = 1 := by
      have hbn : b * star b = ((r : ℂ) ^ 2) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hsu : star u = star b / (r : ℂ) := by simp only [u, star_div₀, hr_star]
      rw [hsu]
      simp only [u]
      field_simp [hr_ne]
      exact hbn
    have ha2_r2 : a * a + (r : ℂ) * (r : ℂ) = 1 := by
      have hbn : b * star b = (r : ℂ) * (r : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      rw [← hbn]; exact hNormSq
    let O₁ : QMat := Matrix.of ![![0, Complex.I * u], ![-Complex.I * star u, 0]]
    let O₂ : QMat := Matrix.of ![![(r : ℂ), -(a * u)], ![-(a * star u), -(r : ℂ)]]
    have hU_ent : ∀ p q : Qubit, U p q =
        Matrix.of ![![a, (r : ℂ) * u], ![(r : ℂ) * star u, -a]] p q := by
      intro p q; fin_cases p <;> fin_cases q
      · rfl
      · exact hb_eq
      · change U 1 0 = (r : ℂ) * star u
        rw [h10, hb_eq, star_mul', hr_star, mul_comm]
      · exact h11
    refine ⟨O₁, O₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;> simp [O₁]
    · rw [Matrix.IsHermitian]; ext p q; fin_cases p <;> fin_cases q <;>
        simp [O₂, h00_star, hr_star]
    · ext p q; fin_cases p <;> fin_cases q
      · change (O₁ * O₁) 0 0 = 1
        simp only [O₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_add]
        calc (Complex.I * u) * (-Complex.I * star u) = (-(Complex.I * Complex.I)) * (u * star u) := by ring
          _ = 1 := by rw [Complex.I_mul_I, hu_unit]; ring
      · change (O₁ * O₁) 0 1 = 0
        simp [O₁, Matrix.mul_apply, Fin.sum_univ_two]
      · change (O₁ * O₁) 1 0 = 0
        simp [O₁, Matrix.mul_apply, Fin.sum_univ_two]
      · change (O₁ * O₁) 1 1 = 1
        simp only [O₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero]
        calc (-Complex.I * star u) * (Complex.I * u) = (-(Complex.I * Complex.I)) * (u * star u) := by ring
          _ = 1 := by rw [Complex.I_mul_I, hu_unit]; ring
    · ext p q; fin_cases p <;> fin_cases q
      · change (O₂ * O₂) 0 0 = 1
        simp only [O₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination ha2_r2 + (a * a) * hu_unit
      · change (O₂ * O₂) 0 1 = 0
        simp only [O₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      · change (O₂ * O₂) 1 0 = 0
        simp only [O₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      · change (O₂ * O₂) 1 1 = 1
        simp only [O₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        linear_combination ha2_r2 + (a * a) * hu_unit
    · ext p q
      simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hU_ent]
      fin_cases p <;> fin_cases q <;>
        simp [O₁] <;> ring
    · ext p q
      fin_cases p <;> fin_cases q
      · change (U * O₂) 0 0 = -(O₂ * U) 0 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hU_ent, O₂, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -2 * ((r : ℂ) * a) * hu_unit
      · change (U * O₂) 0 1 = -(O₂ * U) 0 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hU_ent, O₂, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · change (U * O₂) 1 0 = -(O₂ * U) 1 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hU_ent, O₂, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · change (U * O₂) 1 1 = -(O₂ * U) 1 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hU_ent, O₂, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -2 * ((r : ℂ) * a) * hu_unit
    · simp [Matrix.trace, O₁, Fin.sum_univ_two]
    · simp [Matrix.trace, O₂, Fin.sum_univ_two]
    · ext p q
      simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two]
      fin_cases p <;> fin_cases q <;> simp [O₁, O₂] <;> ring

/-- For any `2×2` matrix `O`, `sliceA_r3 ctx.ω.matrix O` has trace equal to
`(reducedA_r3 ctx.swap.ω.matrix * O).trace`. -/
private lemma trace_sliceA_eq_trace_reducedB_mul (ω : PMat) (O : QMat) :
    (sliceA_r3 ω O).trace = (reducedA_r3 (swapPathMatrix ω) * O).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sliceA_r3, reducedA_r3,
    swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Fin.sum_univ_two]
  ring

/-- `sliceA_r3 ω Oᴴ = (sliceA_r3 ω O)ᴴ` whenever `ω` is Hermitian. -/
private lemma sliceA_conjTranspose (ω : PMat) (hω : ω.IsHermitian) (O : QMat) :
    sliceA_r3 ω Oᴴ = (sliceA_r3 ω O)ᴴ := by
  ext a1 a2
  simp only [sliceA_r3, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul']
  have hE (p1 q1 p2 q2 : Qubit) : star (ω (p1, q1) (p2, q2)) = ω (p2, q2) (p1, q1) := by
    have h := congrFun (congrFun hω.eq (p2, q2)) (p1, q1)
    simpa [Matrix.conjTranspose_apply] using h
  simp only [hE]
  ring

/-- `sliceA_r3` is `ℂ`-linear in `O`. -/
private lemma sliceA_add (ω : PMat) (X Y : QMat) :
    sliceA_r3 ω (X + Y) = sliceA_r3 ω X + sliceA_r3 ω Y := by
  ext a1 a2; simp only [sliceA_r3, Matrix.add_apply, Fin.sum_univ_two]; ring

private lemma sliceA_smul (ω : PMat) (c : ℂ) (X : QMat) :
    sliceA_r3 ω (c • X) = c • sliceA_r3 ω X := by
  ext a1 a2; simp only [sliceA_r3, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

/-- **Theorem 1 (`g16_eqI2_sigmaA_and_slice_basis`):**
On 100% of `G16Cell3_EqB_I2 ctx` with `hr3 : finrank = 3`, large component `c`, and G16 gate `g`:
1. `reducedA_r3 ctx.ω.matrix = (1 / 2) • 1` (`σ_A = (1/2) I₂`),
2. `sliceA_r3 ctx.ω.matrix 1 = (1 / 2) • 1`,
3. `sliceA_r3 ctx.ω.matrix pauliZ = 0`,
4. For every traceless `O_B` (`O_B.trace = 0`), `sliceA_r3 ctx.ω.matrix O_B 0 0 = 0` and
   `sliceA_r3 ctx.ω.matrix O_B 1 1 = 0`,
5. For any two linearly independent traceless Hermitian unitaries `O₁, O₂` with `O₁ * O₂ = -(O₂ * O₁)`,
   at least one of `sliceA_r3 ctx.ω.matrix O₁` or `sliceA_r3 ctx.ω.matrix O₂` is nonzero. -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx) :
    reducedA_r3 ctx.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∧
    sliceA_r3 ctx.ω.matrix (1 : QMat) = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) ∧
    sliceA_r3 ctx.ω.matrix pauliZ = 0 ∧
    (∀ O : QMat, O.trace = 0 →
      sliceA_r3 ctx.ω.matrix O 0 0 = 0 ∧ sliceA_r3 ctx.ω.matrix O 1 1 = 0) ∧
    (∀ O₁ O₂ : QMat, O₁ * O₁ = 1 → O₂ * O₂ = 1 → O₁.trace = 0 → O₂.trace = 0 →
      O₁ * O₂ = -(O₂ * O₁) →
      sliceA_r3 ctx.ω.matrix O₁ ≠ 0 ∨ sliceA_r3 ctx.ω.matrix O₂ ≠ 0) := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  have hσA : reducedA_r3 ctx.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) := by
    simpa using (r3_g16_comp_structure ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG).2.1
  have hS1 : sliceA_r3 ctx.ω.matrix (1 : QMat) = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) := by
    rw [← reducedA_r3_eq_sliceA_one, hσA]
  have hEqB : G16Cell_EquatorialB ctx := hEqI2.1
  have hσB : reducedA_r3 ctx.swap.ω.matrix = ((1 / 2 : ℝ) : ℂ) • (1 : QMat) := hEqI2.2
  -- `sliceA_r3 ctx.ω.matrix pauliZ = 0` directly from `hEqB` (`Y 0 0 = Y 1 1` for all Site-B slices)!
  have hSZ : sliceA_r3 ctx.ω.matrix pauliZ = 0 := by
    ext a1 a2
    have hMem : sliceA_r3 ctx.swap.ω.matrix (Matrix.single a2 a1 (1 : ℂ)) ∈
        sliceSubspaceA_r3 ctx.swap.ω.matrix := ⟨Matrix.single a2 a1 1, rfl⟩
    have hRel := (hEqB _).mp hMem
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hRel
    have hEq : sliceA_r3 ctx.ω.matrix pauliZ a1 a2 =
        sliceA_r3 ctx.swap.ω.matrix (Matrix.single a2 a1 1) 0 0 -
        sliceA_r3 ctx.swap.ω.matrix (Matrix.single a2 a1 1) 1 1 := by
      simp only [sliceA_r3, pauliZ, Matrix.single_apply, Fin.sum_univ_two]
      fin_cases a1 <;> fin_cases a2 <;>
        simp [QuantumContext.swap, Density.reindex, Matrix.submatrix_apply] <;> ring
    rw [hEq, Matrix.zero_apply]
    linear_combination hRel
  have hTraceless (O : QMat) (hTr : O.trace = 0) :
      sliceA_r3 ctx.ω.matrix O 0 0 = 0 ∧ sliceA_r3 ctx.ω.matrix O 1 1 = 0 := by
    have hMem : sliceA_r3 ctx.ω.matrix O ∈ sliceSubspaceA_r3 ctx.ω.matrix := ⟨O, rfl⟩
    have hRel := (hSlice _).mp hMem
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hRel
    have hTrS : (sliceA_r3 ctx.ω.matrix O).trace = 0 := by
      rw [trace_sliceA_eq_trace_reducedB_mul, show swapPathMatrix ctx.ω.matrix = ctx.swap.ω.matrix from rfl,
        hσB, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hTr, smul_zero]
    have hSum : sliceA_r3 ctx.ω.matrix O 0 0 + sliceA_r3 ctx.ω.matrix O 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hTrS
    constructor
    · have h2 : (2 : ℂ) * sliceA_r3 ctx.ω.matrix O 0 0 = 0 := by linear_combination hSum + hRel
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · have h2 : (2 : ℂ) * sliceA_r3 ctx.ω.matrix O 1 1 = 0 := by linear_combination hSum - hRel
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hPair : ∀ O₁ O₂ : QMat, O₁ * O₁ = 1 → O₂ * O₂ = 1 → O₁.trace = 0 → O₂.trace = 0 →
      O₁ * O₂ = -(O₂ * O₁) →
      sliceA_r3 ctx.ω.matrix O₁ ≠ 0 ∨ sliceA_r3 ctx.ω.matrix O₂ ≠ 0 := by
    intro O₁ O₂ h1sq h2sq h1tr h2tr hAnti
    by_contra hBoth; push_neg at hBoth
    -- `1, O₁, O₂, O₃ := O₁ * O₂` form a basis of `M₂(ℂ)`, so if `sliceA O₁ = sliceA O₂ = 0`,
    -- then `sliceSubspaceA_r3 ctx.ω.matrix` is spanned by `{sliceA 1, sliceA (O₁ * O₂)}` (finrank ≤ 2 < 3)!
    let O₃ : QMat := O₁ * O₂
    have h3tr : O₃.trace = 0 := by
      have h : O₃.trace = -O₃.trace := by
        calc O₃.trace = (O₁ * O₂).trace := rfl
          _ = (O₂ * O₁).trace := Matrix.trace_mul_comm _ _
          _ = (-(O₁ * O₂)).trace := by rw [← neg_eq_iff_eq_neg.mpr hAnti]
          _ = -O₃.trace := Matrix.trace_neg _
      have h2 : (2 : ℂ) * O₃.trace = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h13 : (O₁ * O₃).trace = 0 := by
      calc (O₁ * (O₁ * O₂)).trace = ((O₁ * O₁) * O₂).trace := by rw [Matrix.mul_assoc]
        _ = O₂.trace := by rw [h1sq, Matrix.one_mul]
        _ = 0 := h2tr
    have h23 : (O₂ * O₃).trace = 0 := by
      calc (O₂ * (O₁ * O₂)).trace = (-(O₁ * O₂) * O₂).trace := by
            rw [← Matrix.mul_assoc, show O₂ * O₁ = -(O₁ * O₂) from (neg_eq_iff_eq_neg.mpr hAnti).symm]
        _ = -(O₁ * (O₂ * O₂)).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
        _ = -O₁.trace := by rw [h2sq, Matrix.mul_one]
        _ = 0 := by rw [h1tr, neg_zero]
    have h12 : (O₁ * O₂).trace = 0 := h3tr
    have h3sq : O₃ * O₃ = -(1 : QMat) := by
      calc (O₁ * O₂) * (O₁ * O₂) = O₁ * ((O₂ * O₁) * O₂) := by simp only [Matrix.mul_assoc]
        _ = O₁ * ((-(O₁ * O₂)) * O₂) := by rw [show O₂ * O₁ = -(O₁ * O₂) from (neg_eq_iff_eq_neg.mpr hAnti).symm]
        _ = -((O₁ * O₁) * (O₂ * O₂)) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(1 : QMat) := by rw [h1sq, h2sq, Matrix.one_mul]
    -- Every `X : QMat` expands as `c0 • 1 + c1 • O₁ + c2 • O₂ + c3 • O₃`!
    have hSpan (X : QMat) : X = ((X.trace / 2) • (1 : QMat) + ((X * O₁).trace / 2) • O₁) +
        (((X * O₂).trace / 2) • O₂ + (-((X * O₃).trace / 2)) • O₃) := by
      -- Prove the orthogonal projection identity by showing `D := X - RHS` is orthogonal to `1, O₁, O₂, O₃`,
      -- and `{1, O₁, O₂, O₃}` is linearly independent in the 4-dim space `QMat`!
      let D : QMat := X - (((X.trace / 2) • (1 : QMat) + ((X * O₁).trace / 2) • O₁) +
        (((X * O₂).trace / 2) • O₂ + (-((X * O₃).trace / 2)) • O₃))
      have hT1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      have hD0 : (D * 1).trace = 0 := by
        simp only [D, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, hT1, h1tr, h2tr, h3tr]
        ring
      have hD1 : (D * O₁).trace = 0 := by
        have h21 : (O₂ * O₁).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h12
        have h31 : (O₃ * O₁).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h13
        simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, h1sq,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hT1, h1tr, h21, h31]
        ring
      have hD2 : (D * O₂).trace = 0 := by
        have h32 : (O₃ * O₂).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h23
        simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, h2sq,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hT1, h2tr, h12, h32]
        ring
      have hD3 : (D * O₃).trace = 0 := by
        simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, h3sq,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul,
          hT1, h3tr, h13, h23]
        ring
      -- Show `{1, O₁, O₂, O₃}` spans `QMat` via `finrank ℂ QMat = 4` and linear independence!
      let v : Fin 4 → QMat := ![1, O₁, O₂, O₃]
      have hv_li : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have htr0 := congrArg Matrix.trace hg
        have htr1 := congrArg (fun Z : QMat => (Z * O₁).trace) hg
        have htr2 := congrArg (fun Z : QMat => (Z * O₂).trace) hg
        have htr3 := congrArg (fun Z : QMat => (Z * O₃).trace) hg
        have h21 : (O₂ * O₁).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h12
        have h31 : (O₃ * O₁).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h13
        have h32 : (O₃ * O₂).trace = 0 := by rw [Matrix.trace_mul_comm]; exact h23
        simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul,
          h1sq, h2sq, h3sq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg,
          Matrix.trace_zero, smul_eq_mul, hT1, h1tr, h2tr, h3tr, h12, h13, h23, h21, h31, h32,
          mul_zero, add_zero, zero_add] at htr0 htr1 htr2 htr3
        intro i; fin_cases i
        · exact (mul_eq_zero.mp htr0).resolve_right (by norm_num)
        · exact (mul_eq_zero.mp htr1).resolve_right (by norm_num)
        · exact (mul_eq_zero.mp htr2).resolve_right (by norm_num)
        · have hneg : g 3 * (-2 : ℂ) = 0 := by linear_combination htr3
          exact (mul_eq_zero.mp hneg).resolve_right (by norm_num)
      have hTop : Submodule.span ℂ (Set.range v) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hv_li, Fintype.card_fin]
        have hfr : Module.finrank ℂ QMat = 4 := by
          rw [Module.finrank_matrix, Fintype.card_fin]; norm_num
        exact hfr.symm
      have hD_zero : D = 0 := by
        apply eq_zero_of_trace_mul_eq_zero
        intro Y
        have hYmem : Y ∈ Submodule.span ℂ (Set.range v) := by rw [hTop]; trivial
        induction hYmem using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨i, rfl⟩
          fin_cases i
          · exact hD0
          · exact hD1
          · exact hD2
          · exact hD3
        | zero => simp
        | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.trace_add, hy, hz, add_zero]
        | smul c y _ hy => rw [Matrix.mul_smul, Matrix.trace_smul, hy, smul_zero]
      exact sub_eq_zero.mp hD_zero
    -- Therefore `sliceSubspaceA_r3 ctx.ω.matrix ≤ span {sliceA 1, sliceA O₃}` (finrank ≤ 2 < 3)!
    have hLe : sliceSubspaceA_r3 ctx.ω.matrix ≤
        Submodule.span ℂ ({sliceA_r3 ctx.ω.matrix (1 : QMat), sliceA_r3 ctx.ω.matrix O₃} : Set QMat) := by
      intro Y hY
      rcases hY with ⟨X, rfl⟩
      have hSX : sliceA_r3 ctx.ω.matrix X =
          (X.trace / 2) • sliceA_r3 ctx.ω.matrix (1 : QMat) +
          (-((X * O₃).trace / 2)) • sliceA_r3 ctx.ω.matrix O₃ := by
        conv_lhs => rw [hSpan X]
        rw [sliceA_add, sliceA_add, sliceA_add, sliceA_smul, sliceA_smul, sliceA_smul,
          sliceA_smul, hBoth.1, hBoth.2, smul_zero, smul_zero, add_zero, zero_add]
      change sliceA_r3 ctx.ω.matrix X ∈ _
      rw [hSX]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hFinLe : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) ≤ 2 := by
      calc Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix)
          ≤ Module.finrank ℂ (Submodule.span ℂ
              ({sliceA_r3 ctx.ω.matrix (1 : QMat), sliceA_r3 ctx.ω.matrix O₃} : Set QMat)) :=
              Submodule.finrank_mono hLe
        _ ≤ ({sliceA_r3 ctx.ω.matrix (1 : QMat), sliceA_r3 ctx.ω.matrix O₃} : Finset QMat).card := by
              simpa [Finset.coe_insert, Finset.coe_singleton] using
                finrank_span_le_card ({sliceA_r3 ctx.ω.matrix (1 : QMat), sliceA_r3 ctx.ω.matrix O₃} : Set QMat)
        _ ≤ 2 := Finset.card_le_two
    omega
  exact ⟨hσA, hS1, hSZ, hTraceless, hPair⟩

/-! ## Section 2: Active-Local Bob Edge-Alignment Hermitian Unitary & Component Phase-Uniformity -/

/-- **Theorem 2 (`g16_eqI2_bob_edge_alignment_herm_unit`):**
On `G16Cell3_EqB_I2 ctx`, for every active-local Bob gate `b` (`LocalColumn b i (π i) (V i)` on
`Active H` with graph norm preservation `‖H (π i) (π j)‖ = ‖H i j‖`), there exists a SINGLE
constant Hermitian unitary `M : QMat` (`Mᴴ = M`, `M * M = 1`) such that for EVERY directed edge
`(a, b_v)` of `H`, `(H (π a) (π b_v) / H a b_v) • (V b_v * (V a)ᴴ) = M`, and hence
`M = 1 ∨ M = -1 ∨ M.trace = 0`. -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_bob_edge_alignment_herm_unit
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (π : M ≃ M) (V : M → QMat)
    (hV_unit : ∀ i, Active H i → (V i)ᴴ * V i = 1)
    (hCols : ∀ i, Active H i → LocalColumn b i (π i) (V i))
    (hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) :
    ∃ M_edge : QMat,
      M_edge.IsHermitian ∧ M_edge * M_edge = 1 ∧
      (M_edge = 1 ∨ M_edge = -1 ∨ M_edge.trace = 0) ∧
      ∀ a₀ b₀ : M, H a₀ b₀ ≠ 0 →
        (H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * (V a₀)ᴴ) = M_edge := by
  have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 :=
    norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
  have hExEdge : ∃ a₀ b₀ : M, H a₀ b₀ ≠ 0 := by
    by_contra h0; push_neg at h0; apply hNe; ext i j; exact h0 i j
  obtain ⟨a₀, b₀, hE₀⟩ := hExEdge
  let M_edge : QMat := (H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * (V a₀)ᴴ)
  have hAlign (u v : M) (huv : H u v ≠ 0) :
      (H (π u) (π v) / H u v) • (V v * (V u)ᴴ) = M_edge := by
    have hA := r3_g16_active_local_bob_matching_edge_alignment ctx H hH hDiag hNe hKern hSlice
      g b hg hb hG π V hCols hGraph u v a₀ b₀ huv hE₀
    rw [hEqI2.2] at hA
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul] at hA
    have hHalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hMul : ((1 / 2 : ℝ) : ℂ) • ((H (π u) (π v) / H u v) • (V v * (V u)ᴴ)) =
        ((1 / 2 : ℝ) : ℂ) • M_edge := by
      simp only [M_edge, smul_smul]
      rw [mul_comm ((1 / 2 : ℝ) : ℂ), mul_comm ((1 / 2 : ℝ) : ℂ)]
      exact hA
    exact (smul_right_injective QMat hHalf) hMul
  have hM_herm : M_edge.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hE₀' : H b₀ a₀ ≠ 0 := herm_entry_ne_zero H hH a₀ b₀ hE₀
    have hRev := hAlign b₀ a₀ hE₀'
    have hHba : H b₀ a₀ = star (H a₀ b₀) := (congrFun (congrFun hH.eq b₀) a₀).symm
    have hHπba : H (π b₀) (π a₀) = star (H (π a₀) (π b₀)) :=
      (congrFun (congrFun hH.eq (π b₀)) (π a₀)).symm
    calc M_edgeᴴ = star (H (π a₀) (π b₀) / H a₀ b₀) • (V a₀ * (V b₀)ᴴ) := by
          simp only [M_edge, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
      _ = (H (π b₀) (π a₀) / H b₀ a₀) • (V a₀ * (V b₀)ᴴ) := by
          rw [star_div₀, hHba, hHπba]
      _ = M_edge := hRev
  have hM_sq : M_edge * M_edge = 1 := by
    have hRatioUnit : (H (π a₀) (π b₀) / H a₀ b₀) * star (H (π a₀) (π b₀) / H a₀ b₀) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, hNorm a₀ b₀,
        div_self (norm_ne_zero_iff.mpr hE₀), one_pow, Complex.ofReal_one]
    have hVaR : V a₀ * (V a₀)ᴴ = 1 := mul_eq_one_comm.mp (hV_unit a₀ ⟨b₀, hE₀⟩)
    have hVbR : V b₀ * (V b₀)ᴴ = 1 :=
      mul_eq_one_comm.mp (hV_unit b₀ ⟨a₀, herm_entry_ne_zero H hH a₀ b₀ hE₀⟩)
    calc M_edge * M_edge = M_edge * M_edgeᴴ := by rw [hM_herm.eq]
      _ = ((H (π a₀) (π b₀) / H a₀ b₀) * star (H (π a₀) (π b₀) / H a₀ b₀)) •
            (V b₀ * ((V a₀)ᴴ * (V a₀ * (V b₀)ᴴ))) := by
          simp only [M_edge, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc, mul_comm (star _)]
      _ = 1 := by
          rw [hRatioUnit, one_smul, ← Matrix.mul_assoc (V a₀)ᴴ, hV_unit a₀ ⟨b₀, hE₀⟩,
            Matrix.one_mul, hVbR]
  exact ⟨M_edge, hM_herm, hM_sq, herm_unitary_qmat_cases M_edge hM_herm hM_sq, hAlign⟩

omit [Nonempty B] in
/-- Explicit evaluation of `compressedEffect ω (localLiftA g) m i j` in terms of `reducedA_r3 ω`. -/
private lemma compressedEffect_localLiftA (ω : PMat) (g : Gate) (m i j : M) :
    compressedEffect ω (localLiftA g) m i j =
    ∑ p : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit,
      reducedA_r3 ω a2 a1 * star (g (p, m) (a1, i)) * g (p, m) (a2, j) := by
  have hMid (a1 b1 a2 b2 : Qubit) :
      ((localLiftA g)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * localLiftA g) ((a1, b1), i) ((a2, b2), j) =
      if b1 = b2 then ∑ p : Qubit, star (g (p, m) (a1, i)) * g (p, m) (a2, j) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hIn (r s : Qubit) (k : M) :
        ((localLiftA g)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single m m (1 : ℂ))) ((a1, b1), i) ((r, s), k) =
        if s = b1 ∧ k = m then star (g (r, m) (a1, i)) else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single k]
          · by_cases hsb : s = b1
            · subst hsb; by_cases hkm : k = m
              · subst hkm; simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
                  Matrix.kroneckerMap_apply]
              · simp [Matrix.kroneckerMap_apply, Ne.symm hkm, hkm]
            · simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hsb]
          · intro x _ hx
            have hne : ¬(m = x ∧ m = k) := fun ⟨h1, h2⟩ => hx (h1.symm.trans h2)
            simp [Matrix.kroneckerMap_apply, hne]
          · simp
        · intro t _ ht; apply Finset.sum_eq_zero; intro x _
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (show (r, t) ≠ (r, s) from fun h => ht (congrArg Prod.snd h))]
        · simp
      · intro t _ ht; apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro x _
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (show (t, u) ≠ (r, s) from fun h => ht (congrArg Prod.fst h))]
      · simp
    simp_rw [hIn]
    by_cases hbb : b1 = b2
    · subst hbb; rw [if_pos rfl]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single m]
        · simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
        · intro k _ hk; simp [hk]
        · simp
      · intro s _ hs; apply Finset.sum_eq_zero; intro k _; simp [hs]
      · simp
    · rw [if_neg hbb]; apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro s _; apply Finset.sum_eq_zero; intro k _
      by_cases hsb : s = b1
      · subst hsb; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hbb]
      · simp [hsb]
  simp only [compressedEffect]
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext a2; rw [Finset.sum_congr rfl (fun b2 _ => by rw [Fintype.sum_prod_type])]
  simp_rw [hMid]
  have hB2 (a2 : Qubit) :
      (∑ b2 : Qubit, ∑ a1 : Qubit, ∑ b1 : Qubit,
        ω (a2, b2) (a1, b1) * if b1 = b2 then ∑ p : Qubit, star (g (p, m) (a1, i)) * g (p, m) (a2, j) else 0) =
      ∑ a1 : Qubit, ∑ p : Qubit, reducedA_r3 ω a2 a1 * star (g (p, m) (a1, i)) * g (p, m) (a2, j) := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a1 _
    trans (∑ b2 : Qubit, ω (a2, b2) (a1, b2) * ∑ p : Qubit, star (g (p, m) (a1, i)) * g (p, m) (a2, j))
    · apply Finset.sum_congr rfl; intro b2 _
      rw [Finset.sum_eq_single b2]
      · simp
      · intro b1 _ hb1; simp [hb1]
      · simp
    · rw [← Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      simp only [reducedA_r3, mul_assoc]
  simp_rw [hB2]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **Theorem 3 (`g16_eqI2_active_local_bob_edge_scalar`, Complete Piece 2):**
On 100% of `G16Cell3_EqB_I2 ctx` with `hr3 : finrank = 3`, large component `c`, and G16 gate `g`,
EVERY active-local Bob gate `b` is **component phase-uniform**: its edge-alignment unitary `M`
is a scalar sign `ξ • 1` (`ξ = 1 ∨ ξ = -1`). -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_active_local_bob_edge_scalar
    (ctx : QuantumContext B)
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hSlice : ∀ Y : QMat, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g b : Gate) (hg : localLiftA g ∈ ctx.G) (hb : localLiftB b ∈ ctx.G)
    (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hEqI2 : G16Cell3_EqB_I2 ctx)
    (π : M ≃ M) (V : M → QMat)
    (hV_unit : ∀ i, Active H i → (V i)ᴴ * V i = 1)
    (hCols : ∀ i, Active H i → LocalColumn b i (π i) (V i))
    (hNorm : ∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) :
    ∃ ξ : ℂ, (ξ = 1 ∨ ξ = -1) ∧
      ∀ a₀ b₀ : M, H a₀ b₀ ≠ 0 →
        (H (π a₀) (π b₀) / H a₀ b₀) • (V b₀ * (V a₀)ᴴ) = ξ • (1 : QMat) := by
  have hr2 : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) := by omega
  obtain ⟨M_edge, hM_herm, hM_sq, hM_cases, hAlign⟩ :=
    SixBirdsQGGR.Verdict.g16_eqI2_bob_edge_alignment_herm_unit ctx H hH hDiag hNe hKern hSlice
      g b hg hb hG hEqI2 π V hV_unit hCols hNorm
  rcases hM_cases with rfl | rfl | hM_tr
  · exact ⟨1, Or.inl rfl, fun a₀ b₀ h => by simpa using hAlign a₀ b₀ h⟩
  · exact ⟨-1, Or.inr rfl, fun a₀ b₀ h => by simpa using hAlign a₀ b₀ h⟩
  · -- Eliminate `M_edge.trace = 0` unconditionally via `W = localLiftB b * localLiftA g`!
    exfalso
    -- Step 1: Extract `g`'s component structure on `compSet c` (with 4-vertex target `T`).
    obtain ⟨hc4, hσA_half, cK_fwd, cK_inv, ε_fwd, ε_inv, T, J_X,
      hcK_ne, hcKi_ne, _, hε_fwd, hε_inv, hT4, hT_noniso, hT_closed,
      hKc_sq, hJ3_sq, hMoveG, hPullZ_L, hPullZ_R, hPushZ_L, hPushZ_R,
      hJX_herm, hJX_sq, hJX_diag, hJX_anti, hG_X, _⟩ :=
      r3_g16_comp_structure ctx hr2 H hH hDiag hNe hKern hSlice c hc g hg hG
    set Pc : CMatrix M M := mediatorSupportProj (compSet H hH c) with hPc_def
    set PT : CMatrix M M := mediatorSupportProj T with hPT_def
    have hPc_eq : (Matrix.diagonal fun i => if compOf H hH i = c then (1 : ℂ) else 0) = Pc := by
      ext i j; by_cases h : i = j <;> simp [Pc, mediatorSupportProj, compSet, h]
    have hPT_eq : (Matrix.diagonal fun k => if k ∈ T then (1 : ℂ) else 0) = PT := rfl
    rw [hPc_eq] at hKc_sq hMoveG hPullZ_L hPullZ_R hG_X
    rw [hPT_eq] at hJ3_sq hMoveG hPushZ_L hPushZ_R hJX_sq
    let Kc : CMatrix M M := fun i j =>
      if compOf H hH i = c ∧ compOf H hH j = c then ((cK_fwd / 2 : ℝ) : ℂ) * H i j else 0
    let J3 : CMatrix M M := Matrix.of fun m n =>
      if m ∈ T ∧ n ∈ T then ((cK_inv / 2 : ℝ) : ℂ) * H m n else 0
    have hgl : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    have hgr : g * gᴴ = 1 := localLiftA_unitary_right g (ctx.hG_unit _ hg).2
    have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨u₀, hu₀T⟩ := hT_nonempty
    have hu₀A : Active H u₀ := by obtain ⟨v, _, huv⟩ := hT_noniso u₀ hu₀T; exact ⟨v, huv⟩
    -- Step 2: Pick a Hermitian traceless unitary `OB` anticommuting with `M_edge` such that
    -- `sliceA_r3 ctx.ω.matrix ((V u₀)ᴴ * OB * V u₀) ≠ 0`!
    obtain ⟨O₁, O₂, hO₁_h, hO₂_h, hO₁_sq, hO₂_sq, hO₁_anti, hO₂_anti, hO₁_tr, hO₂_tr, hO₁₂_anti⟩ :=
      traceless_herm_unitary_anticomm_pair M_edge hM_herm hM_sq hM_tr
    obtain ⟨_, _, _, hTraceless, hPair⟩ :=
      SixBirdsQGGR.Verdict.g16_eqI2_sigmaA_and_slice_basis ctx H hH hDiag hNe hKern hSlice hr3
        c hc g hg hG hEqI2
    have hVu₀L : (V u₀)ᴴ * V u₀ = 1 := hV_unit u₀ hu₀A
    have hVu₀R : V u₀ * (V u₀)ᴴ = 1 := mul_eq_one_comm.mp hVu₀L
    let C₁ : QMat := (V u₀)ᴴ * O₁ * V u₀
    let C₂ : QMat := (V u₀)ᴴ * O₂ * V u₀
    have hConjSq (O : QMat) (hO : O * O = 1) : ((V u₀)ᴴ * O * V u₀) * ((V u₀)ᴴ * O * V u₀) = 1 := by
      calc _ = (V u₀)ᴴ * (O * (V u₀ * (V u₀)ᴴ) * O) * V u₀ := by simp only [Matrix.mul_assoc]
        _ = (V u₀)ᴴ * (O * O) * V u₀ := by rw [hVu₀R, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := by rw [hO, Matrix.mul_one, hVu₀L]
    have hConjTr (O : QMat) (hO : O.trace = 0) : ((V u₀)ᴴ * O * V u₀).trace = 0 := by
      calc ((V u₀)ᴴ * O * V u₀).trace = ((V u₀ * (V u₀)ᴴ) * O).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = O.trace := by rw [hVu₀R, Matrix.one_mul]
        _ = 0 := hO
    have hC₁₂_anti : C₁ * C₂ = -(C₂ * C₁) := by
      calc C₁ * C₂ = (V u₀)ᴴ * (O₁ * (V u₀ * (V u₀)ᴴ) * O₂) * V u₀ := by simp only [C₁, C₂, Matrix.mul_assoc]
        _ = (V u₀)ᴴ * (O₁ * O₂) * V u₀ := by rw [hVu₀R, Matrix.mul_one, Matrix.mul_assoc]
        _ = (V u₀)ᴴ * (-(O₂ * O₁)) * V u₀ := by rw [hO₁₂_anti]
        _ = -((V u₀)ᴴ * (O₂ * (V u₀ * (V u₀)ᴴ) * O₁) * V u₀) := by
            rw [hVu₀R, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(C₂ * C₁) := by simp only [C₁, C₂, Matrix.mul_assoc]
    have hExOB : ∃ OB : QMat, OB.IsHermitian ∧ OB.trace = 0 ∧ M_edge * OB = -(OB * M_edge) ∧
        sliceA_r3 ctx.ω.matrix ((V u₀)ᴴ * OB * V u₀) ≠ 0 := by
      rcases hPair C₁ C₂ (hConjSq O₁ hO₁_sq) (hConjSq O₂ hO₂_sq)
          (hConjTr O₁ hO₁_tr) (hConjTr O₂ hO₂_tr) hC₁₂_anti with h1 | h2
      · exact ⟨O₁, hO₁_h, hO₁_tr, hO₁_anti, h1⟩
      · exact ⟨O₂, hO₂_h, hO₂_tr, hO₂_anti, h2⟩
    obtain ⟨OB, hOB_h, hOB_tr, hOB_anti, hSlice_u₀_ne⟩ := hExOB
    -- Step 3: For every `m ∈ T`, `Y m := sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m)` is Hermitian
    -- with zero diagonal and flips sign across every edge of `H`!
    let s : M → ℂ := fun m => sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m) 1 0
    have hY_herm (m : M) : (sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m)).IsHermitian := by
      rw [Matrix.IsHermitian, ← sliceA_conjTranspose ctx.ω.matrix ctx.ω.positive.isHermitian]
      congr 1
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hOB_h.eq, Matrix.mul_assoc]
    have hY_diag (m : M) (hm : Active H m) :
        sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m) 0 0 = 0 ∧
        sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m) 1 1 = 0 := by
      apply hTraceless
      have hVmR : V m * (V m)ᴴ = 1 := mul_eq_one_comm.mp (hV_unit m hm)
      calc ((V m)ᴴ * OB * V m).trace = ((V m * (V m)ᴴ) * OB).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = OB.trace := by rw [hVmR, Matrix.one_mul]
        _ = 0 := hOB_tr
    have hY_01 (m : M) : sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m) 0 1 = star (s m) := by
      have h := congrFun (congrFun (hY_herm m).eq 0) 1
      simpa [s, Matrix.conjTranspose_apply] using h.symm
    have hs_u₀_ne : s u₀ ≠ 0 := by
      intro h0
      apply hSlice_u₀_ne; ext p q
      fin_cases p <;> fin_cases q
      · exact (hY_diag u₀ hu₀A).1
      · change sliceA_r3 ctx.ω.matrix ((V u₀)ᴴ * OB * V u₀) 0 1 = 0
        rw [hY_01 u₀, h0, star_zero]
      · exact h0
      · exact (hY_diag u₀ hu₀A).2
    have hs_anti (u v : M) (huv : H u v ≠ 0) : s v = -(s u) := by
      have huA : Active H u := ⟨v, huv⟩
      have hvA : Active H v := ⟨u, herm_entry_ne_zero H hH u v huv⟩
      have hAl := hAlign u v huv
      -- From `(H(πu,πv)/H(u,v)) • (V v * (V u)ᴴ) = M_edge`, get `V v = c_uv • (M_edge * V u)` with `|c_uv| = 1`!
      set α : ℂ := H (π u) (π v) / H u v
      have hα_unit : α * star α = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, hNorm u v,
          div_self (norm_ne_zero_iff.mpr huv), one_pow, Complex.ofReal_one]
      have hVv : V v = star α • (M_edge * V u) := by
        have h1 : α • V v = M_edge * V u := by
          calc α • V v = (α • (V v * (V u)ᴴ)) * V u := by
                rw [Matrix.smul_mul, Matrix.mul_assoc, hV_unit u huA, Matrix.mul_one]
            _ = M_edge * V u := by rw [hAl]
        calc V v = (star α * α) • V v := by rw [mul_comm, hα_unit, one_smul]
          _ = star α • (α • V v) := by rw [smul_smul]
          _ = star α • (M_edge * V u) := by rw [h1]
      have hConj : (V v)ᴴ * OB * V v = -((V u)ᴴ * OB * V u) := by
        calc (V v)ᴴ * OB * V v
            = (α * star α) • ((V u)ᴴ * (M_edge * (OB * (M_edge * V u)))) := by
                rw [hVv]
                simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_star, hM_herm.eq,
                  Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (star α)]
          _ = (V u)ᴴ * (-(OB * M_edge) * M_edge) * V u := by
                rw [hα_unit, one_smul, ← Matrix.mul_assoc M_edge OB, hOB_anti,
                  ← Matrix.mul_assoc (-(OB * M_edge)), ← Matrix.mul_assoc (V u)ᴴ]
          _ = -((V u)ᴴ * OB * V u) := by
                rw [Matrix.neg_mul, Matrix.mul_assoc OB, hM_sq, Matrix.mul_one,
                  Matrix.mul_neg, Matrix.neg_mul]
      have hS := congrFun (congrFun (show sliceA_r3 ctx.ω.matrix ((V v)ᴴ * OB * V v) =
          -(sliceA_r3 ctx.ω.matrix ((V u)ᴴ * OB * V u)) by
            rw [hConj, show -((V u)ᴴ * OB * V u) = (-1 : ℂ) • ((V u)ᴴ * OB * V u) by simp,
              sliceA_smul]; simp) 1) 0
      simpa [s] using hS
    -- Step 4: Define `Ds := diag(m ∈ T ↦ s m)`, `Qs := gᴴ * (1_A ⊗ Ds) * g`, `Bs i j := Qs (0, i) (1, j)`.
    let Ds : CMatrix M M := Matrix.diagonal (fun m => if m ∈ T then s m else 0)
    have hDs_anti_J3 : Ds * J3 = -(J3 * Ds) := by
      ext m n
      simp only [Ds, J3, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.of_apply]
      by_cases hm : m ∈ T <;> by_cases hn : n ∈ T <;> simp only [hm, hn, and_true, and_false,
        ite_true, ite_false, zero_mul, mul_zero, neg_zero]
      by_cases hmn : H m n = 0
      · simp [hmn]
      · rw [hs_anti m n hmn]; ring
    have hDs_PT : Ds * PT = Ds := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [Ds, PT, mediatorSupportProj, hi]
      · simp [Ds, PT, mediatorSupportProj, hij]
    have hPT_Ds : PT * Ds = Ds := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [Ds, PT, mediatorSupportProj, hi]
      · simp [Ds, PT, mediatorSupportProj, hij]
    have hPT2 : PT * PT = PT := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ T <;> simp [PT, mediatorSupportProj, hi]
      · simp [PT, mediatorSupportProj, hij]
    have hPc2 : Pc * Pc = Pc := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, hi]
      · simp [Pc, mediatorSupportProj, hij]
    have hMoveG_inv : gᴴ * Qproj T * g = Qproj (compSet H hH c) := by
      calc gᴴ * Qproj T * g = gᴴ * (g * Qproj (compSet H hH c) * gᴴ) * g := by rw [hMoveG]
        _ = (gᴴ * g) * Qproj (compSet H hH c) * (gᴴ * g) := by simp only [Matrix.mul_assoc]
        _ = Qproj (compSet H hH c) := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
    let Qs : Gate := gᴴ * ((1 : QMat) ⊗ₖ Ds) * g
    have hQs_suppL : Qproj (compSet H hH c) * Qs = Qs := by
      calc Qproj (compSet H hH c) * Qs
          = gᴴ * (Qproj T * ((1 : QMat) ⊗ₖ Ds)) * g := by
              rw [← hMoveG_inv]; simp only [Qs, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        _ = Qs := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_Ds]
    have hQs_suppR : Qs * Qproj (compSet H hH c) = Qs := by
      calc Qs * Qproj (compSet H hH c)
          = gᴴ * (((1 : QMat) ⊗ₖ Ds) * Qproj T) * g := by
              rw [← hMoveG_inv]; simp only [Qs, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        _ = Qs := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hDs_PT]
    have hQs_antiZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * Qs = -(Qs * (pauliZ ⊗ₖ (1 : CMatrix M M))) := by
      have h1 : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qs) * gᴴ =
          (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * Ds)) := by
        calc g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qs) * gᴴ
            = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * ((1 : QMat) ⊗ₖ Ds) * (g * gᴴ) := by
                simp only [Qs, Matrix.mul_assoc]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * ((1 : QMat) ⊗ₖ Ds) := by
                rw [hgr, Matrix.mul_one, Matrix.mul_assoc (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ),
                  ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_Ds]
          _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * Ds)) := by
                rw [hPushZ_R, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have h2 : g * (Qs * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ =
          (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (Ds * J3)) := by
        calc g * (Qs * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ
            = (g * gᴴ) * ((1 : QMat) ⊗ₖ Ds) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                simp only [Qs, Matrix.mul_assoc]
          _ = ((1 : QMat) ⊗ₖ Ds) * (Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by
                rw [hgr, Matrix.one_mul]
                calc ((1 : QMat) ⊗ₖ Ds) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)
                    = (((1 : QMat) ⊗ₖ Ds) * Qproj T) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hDs_PT]
                  _ = _ := by simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (Ds * J3)) := by
                rw [hPushZ_L, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hConj : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qs) * gᴴ =
          -(g * (Qs * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ) := by
        rw [h1, h2, hDs_anti_J3, show ((1 : QMat) ⊗ₖ (-(J3 * Ds))) = -((1 : QMat) ⊗ₖ (J3 * Ds)) by
          ext ⟨p, i⟩ ⟨q, j⟩; simp [Matrix.kroneckerMap_apply], smul_neg, neg_neg]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) hConj
      dsimp only at hBack
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl,
        Matrix.one_mul, Matrix.mul_one] at hBack
      exact hBack
    have hQs_commKc : ((1 : QMat) ⊗ₖ Kc) * Qs = Qs * ((1 : QMat) ⊗ₖ Kc) := by
      have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
      have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * Qs) = (ε_fwd : ℂ) • (Qs * ((1 : QMat) ⊗ₖ Kc)) := by
        conv_lhs => rw [← Matrix.smul_mul, ← hPullZ_L]
        conv_rhs => rw [← Matrix.mul_smul, ← hPullZ_R]
        calc Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Qs
            = gᴴ * (Qproj T * (pauliZ ⊗ₖ Ds)) * g := by
                rw [← hMoveG_inv]; simp only [Qs, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                rw [← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
                  Matrix.mul_one, Matrix.one_mul]
          _ = gᴴ * ((pauliZ ⊗ₖ Ds) * Qproj T) * g := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                  hPT_Ds, hDs_PT]
          _ = Qs * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
                rw [← hMoveG_inv]; simp only [Qs, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Ds), ← Matrix.mul_kronecker_mul,
                  Matrix.one_mul, Matrix.mul_one]
      exact (smul_right_injective Gate hε_ne) hMul
    have hQs_diag0 (p : Qubit) (i j : M) : Qs (p, i) (p, j) = 0 := by
      have h := congrFun (congrFun hQs_antiZ (p, i)) (p, j)
      have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qs) (p, i) (p, j) = pauliZ p p * Qs (p, i) (p, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hR : (-(Qs * (pauliZ ⊗ₖ (1 : CMatrix M M)))) (p, i) (p, j) = -(pauliZ p p * Qs (p, i) (p, j)) := by
        rw [Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply, mul_comm]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      rw [hL, hR] at h
      have h2 : (2 * pauliZ p p) * Qs (p, i) (p, j) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by fin_cases p <;> norm_num [pauliZ])
    -- Step 5: Apply `ctx.hAnn W` with `W := localLiftB b * localLiftA g ∈ ctx.G` and `OA ⊗ OB`!
    let W : WMat := localLiftB b * localLiftA g
    have hW : W ∈ ctx.G := ctx.hG_mul _ hb _ hg
    let b_m : Gate := monoOfActiveLocal π V
    let W_m : WMat := localLiftB b_m * localLiftA g
    have hT_act : ∀ m ∈ T, Active H m := fun m hm => by
      obtain ⟨n, _, hmn⟩ := hT_noniso m hm; exact ⟨n, hmn⟩
    have hW_eq_Wm : W * Wproj (compSet H hH c) = W_m * Wproj (compSet H hH c) := by
      have hB_eq : localLiftB b * Wproj T = localLiftB b_m * Wproj T :=
        localLiftB_monoOfActiveLocal_eq_on_active H b π V hCols T hT_act
      have hG_moveW : localLiftA g * Wproj (compSet H hH c) = Wproj T * localLiftA g := by
        have hInter : Qproj T * g = g * Qproj (compSet H hH c) := by
          rw [← hMoveG, Matrix.mul_assoc (g * _), hgl, Matrix.mul_one]
        calc localLiftA g * Wproj (compSet H hH c)
            = localLiftA g * localLiftA (Qproj (compSet H hH c)) := by
                rw [localLiftA_kronecker, Matrix.one_kronecker_one]
          _ = localLiftA (g * Qproj (compSet H hH c)) := HeadlineShadowGQFTExclusion.localLiftA_mul _ _
          _ = localLiftA (Qproj T * g) := congrArg localLiftA hInter.symm
          _ = localLiftA (Qproj T) * localLiftA g := (HeadlineShadowGQFTExclusion.localLiftA_mul _ _).symm
          _ = Wproj T * localLiftA g := by rw [localLiftA_kronecker, Matrix.one_kronecker_one]
      calc W * Wproj (compSet H hH c)
          = localLiftB b * (localLiftA g * Wproj (compSet H hH c)) := by simp only [W, Matrix.mul_assoc]
        _ = (localLiftB b * Wproj T) * localLiftA g := by rw [hG_moveW, Matrix.mul_assoc]
        _ = (localLiftB b_m * Wproj T) * localLiftA g := by rw [hB_eq]
        _ = W_m * Wproj (compSet H hH c) := by simp only [W_m, Matrix.mul_assoc, hG_moveW]
    have hReadout_in_L (OA : QMat) :
        ∃ (d : M → ℂ) (lam : ℂ), ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
          (gᴴ * (OA ⊗ₖ Dsᴴ) * g) (1, i) (0, j) +
          (gᴴ * (OA ⊗ₖ Ds) * g) (0, i) (1, j) =
          (Matrix.diagonal d + lam • H) i j := by
      obtain ⟨d, lam, hL⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W hW (OA ⊗ₖ OB)
      refine ⟨d, lam, fun i hi j hj => ?_⟩
      have hAt := congrFun (congrFun hL i) j
      rw [← hAt]
      have hG_out (p : Qubit) (m : M) (hm : m ∉ T) (q : Qubit) (k : M) (hk : k ∈ compSet H hH c) :
          g (p, m) (q, k) = 0 := by
        have hInter : Qproj T * g = g * Qproj (compSet H hH c) := by
          rw [← hMoveG, Matrix.mul_assoc (g * _), hgl, Matrix.mul_one]
        have h0 := congrFun (congrFun hInter (p, m)) (q, k)
        have hL0 : (Qproj T * g) (p, m) (q, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r1 _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = m
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hm]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        have hR0 : (g * Qproj (compSet H hH c)) (p, m) (q, k) = g (p, m) (q, k) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single k]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hk]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
          · simp
          · intro r1 _ hr1; apply Finset.sum_eq_zero; intro x _
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr1]
          · simp
        rw [hL0, hR0] at h0; exact h0.symm
      have hEntry_eq_Wm (a1 b1 a2 b2 : Qubit) :
          (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W) ((a1, b1), i) ((a2, b2), j) =
          (W_mᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W_m) ((a1, b1), i) ((a2, b2), j) := by
        have hProj_herm : (Wproj (compSet H hH c))ᴴ = Wproj (compSet H hH c) := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          congr 1; ext x y; by_cases hxy : x = y <;> simp [mediatorSupportProj, hxy, eq_comm]
        have hConjEq : Wproj (compSet H hH c) * (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W) *
              Wproj (compSet H hH c) =
            Wproj (compSet H hH c) * (W_mᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W_m) *
              Wproj (compSet H hH c) := by
          calc _ = (W * Wproj (compSet H hH c))ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) *
                (W * Wproj (compSet H hH c)) := by
                  simp only [Matrix.conjTranspose_mul, hProj_herm, Matrix.mul_assoc]
            _ = (W_m * Wproj (compSet H hH c))ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) *
                (W_m * Wproj (compSet H hH c)) := by rw [hW_eq_Wm]
            _ = _ := by simp only [Matrix.conjTranspose_mul, hProj_herm, Matrix.mul_assoc]
        have hAtEq := congrFun (congrFun hConjEq ((a1, b1), i)) ((a2, b2), j)
        have hEval (X : WMat) :
            (Wproj (compSet H hH c) * X * Wproj (compSet H hH c)) ((a1, b1), i) ((a2, b2), j) =
            X ((a1, b1), i) ((a2, b2), j) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a2, b2), Finset.sum_eq_single j]
          · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (a1, b1), Finset.sum_eq_single i]
            · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi, hj]
            · intro k _ hki; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
            · simp
            · intro r _ hr; apply Finset.sum_eq_zero; intro k _
              simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
            · simp
          · intro k _ hkj; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ hkj]
          · simp
          · intro r _ hr; apply Finset.sum_eq_zero; intro k _
            simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
          · simp
        rw [hEval, hEval] at hAtEq; exact hAtEq
      -- Direct evaluation of `W_mᴴ * ((OA ⊗ OB) ⊗ 1_M) * W_m` at `((a1, b1), i), ((a2, b2), j)`:
      have hEntry (a1 b1 a2 b2 : Qubit) :
          (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W) ((a1, b1), i) ((a2, b2), j) =
          ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
            star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j) := by
        rw [hEntry_eq_Wm a1 b1 a2 b2]
        have hBobConj (p1 q1 p2 q2 : Qubit) (m1 m2 : M) :
            ((localLiftB b_m)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b_m) ((p1, q1), m1) ((p2, q2), m2) =
            if m1 = m2 then OA p1 p2 * ((V m1)ᴴ * OB * V m1) q1 q2 else 0 := by
          have hStep1 (r1 s1 : Qubit) (k : M) :
              (((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b_m) ((r1, s1), k) ((p2, q2), m2) =
              if k = π m2 then OA r1 p2 * (OB * V m2) s1 q2 else 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single p2]
            · rw [Finset.sum_comm, Finset.sum_eq_single k]
              · by_cases hk : k = π m2
                · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
                    HeadlineShadowGQFTExclusion.localLiftB_apply, if_true, one_mul, b_m,
                    monoOfActiveLocal, hk, Matrix.mul_apply, Fin.sum_univ_two]
                  ring
                · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
                    HeadlineShadowGQFTExclusion.localLiftB_apply, if_true, b_m,
                    monoOfActiveLocal, hk, if_false, mul_zero, Finset.sum_const_zero]
              · intro x _ hx; apply Finset.sum_eq_zero; intro t _
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
              · simp
            · intro a' _ ha'; apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro x _
              simp [HeadlineShadowGQFTExclusion.localLiftB_apply, ha']
            · simp
          rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single p1]
          · rw [Finset.sum_comm, Finset.sum_eq_single (π m1)]
            · by_cases hm12 : m1 = m2
              · subst hm12
                simp only [if_true, hStep1, Matrix.conjTranspose_apply,
                  HeadlineShadowGQFTExclusion.localLiftB_apply, b_m, monoOfActiveLocal,
                  one_mul]
                rw [Fin.sum_univ_two]
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
                ring
              · have hπne : π m1 ≠ π m2 := fun h => hm12 (π.injective h)
                simp only [hm12, if_false, hStep1, hπne, mul_zero, Finset.sum_const_zero]
            · intro k _ hk; apply Finset.sum_eq_zero; intro s1 _
              simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
                b_m, monoOfActiveLocal, hk]
            · simp
          · intro r1 _ hr1; apply Finset.sum_eq_zero; intro s1 _; apply Finset.sum_eq_zero; intro k _
            simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hr1]
          · simp
        calc (W_mᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W_m) ((a1, b1), i) ((a2, b2), j)
            = ((localLiftA g)ᴴ * (((localLiftB b_m)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) *
                localLiftB b_m) * localLiftA g)) ((a1, b1), i) ((a2, b2), j) := by
                simp only [W_m, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
                star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j) := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
                have hInner (p1 q1 : Qubit) (m1 : M) :
                    (((localLiftB b_m)ᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * localLiftB b_m) *
                      localLiftA g) ((p1, q1), m1) ((a2, b2), j) =
                    ∑ p2 : Qubit,
                      (OA p1 p2 * ((V m1)ᴴ * OB * V m1) q1 b2) * g (p2, m1) (a2, j) := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl; intro p2 _
                  rw [Finset.sum_eq_single b2]
                  · rw [Finset.sum_eq_single m1]
                    · simp [hBobConj, HeadlineShadowGQFTExclusion.localLiftA_apply]
                    · intro m2 _ hm2; rw [hBobConj, if_neg (Ne.symm hm2), zero_mul]
                    · simp
                  · intro q2 _ hq2; apply Finset.sum_eq_zero; intro m2 _
                    simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hq2]
                  · simp
                simp_rw [hInner]
                have hOuter :
                    (∑ p1 : Qubit, ∑ q1 : Qubit, ∑ m1 : M,
                      (localLiftA g)ᴴ ((a1, b1), i) ((p1, q1), m1) *
                        ∑ p2 : Qubit, (OA p1 p2 * ((V m1)ᴴ * OB * V m1) q1 b2) * g (p2, m1) (a2, j)) =
                    ∑ m1 : M, ∑ p1 : Qubit, ∑ p2 : Qubit,
                      star (g (p1, m1) (a1, i)) * (OA p1 p2 * ((V m1)ᴴ * OB * V m1) b1 b2) * g (p2, m1) (a2, j) := by
                  have h1 (p1 : Qubit) :
                      (∑ q1 : Qubit, ∑ m1 : M,
                        (localLiftA g)ᴴ ((a1, b1), i) ((p1, q1), m1) *
                          ∑ p2 : Qubit, (OA p1 p2 * ((V m1)ᴴ * OB * V m1) q1 b2) * g (p2, m1) (a2, j)) =
                      ∑ m1 : M, ∑ p2 : Qubit,
                        star (g (p1, m1) (a1, i)) * (OA p1 p2 * ((V m1)ᴴ * OB * V m1) b1 b2) * g (p2, m1) (a2, j) := by
                    rw [Finset.sum_eq_single b1]
                    · apply Finset.sum_congr rfl; intro m1 _
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p2 _
                      simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, mul_assoc]
                    · intro q1 _ hq1; apply Finset.sum_eq_zero; intro m1 _
                      simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hq1]
                    · simp
                  simp_rw [h1]
                  rw [Finset.sum_comm]
                rw [hOuter]
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro m1 _ hm1
                apply Finset.sum_eq_zero; intro p1 _; apply Finset.sum_eq_zero; intro p2 _
                rw [hG_out p1 m1 hm1 a1 i hi, star_zero, zero_mul, zero_mul]
      -- Sum `ω (a2, b2) (a1, b1) * hEntry a1 b1 a2 b2` over `a2, b2, a1, b1`!
      have hSwapSum :
          (∑ p1 : Path, ∑ p2 : Path,
            ctx.ω.matrix p1 p2 * (Wᴴ * ((OA ⊗ₖ OB) ⊗ₖ (1 : CMatrix M M)) * W) (p2, i) (p1, j)) =
          ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
            ctx.ω.matrix (a2, b2) (a1, b1) *
              ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
                star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j) := by
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro b1 _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a2 _
        apply Finset.sum_congr rfl; intro b2 _
        rw [hEntry a1 b1 a2 b2]
      rw [hSwapSum]
      -- Swap `∑ a1, ∑ b1, ∑ a2, ∑ b2` with `∑ m ∈ T, ∑ p1, ∑ p2` to recognize `sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m)`!
      have hEvalMat (D_m : CMatrix M M) (hDm : ∀ m1 m2, D_m m1 m2 = if m1 = m2 ∧ m1 ∈ T then D_m m1 m1 else 0)
          (a1 a2 : Qubit) :
          (gᴴ * (OA ⊗ₖ D_m) * g) (a1, i) (a2, j) =
          ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
            star (g (p1, m) (a1, i)) * (OA p1 p2 * D_m m m) * g (p2, m) (a2, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hI (p2 : Qubit) (m2 : M) :
            (gᴴ * (OA ⊗ₖ D_m)) (a1, i) (p2, m2) =
            if m2 ∈ T then ∑ p1 : Qubit, star (g (p1, m2) (a1, i)) * (OA p1 p2 * D_m m2 m2) else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          by_cases hm2 : m2 ∈ T
          · rw [if_pos hm2]; apply Finset.sum_congr rfl; intro p1 _
            rw [Finset.sum_eq_single m2]
            · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
            · intro m1 _ hm12; rw [Matrix.kroneckerMap_apply, hDm m1 m2, if_neg (fun h => hm12 h.1), mul_zero, mul_zero]
            · simp
          · rw [if_neg hm2]; apply Finset.sum_eq_zero; intro p1 _; apply Finset.sum_eq_zero; intro m1 _
            rw [Matrix.kroneckerMap_apply, hDm m1 m2]
            by_cases h12 : m1 = m2
            · subst h12; simp [hm2]
            · simp [h12]
        simp_rw [hI]
        rw [Finset.sum_comm]
        trans (∑ m2 ∈ T, ∑ p2 : Qubit,
            (if m2 ∈ T then ∑ p1 : Qubit, star (g (p1, m2) (a1, i)) * (OA p1 p2 * D_m m2 m2) else 0) *
              g (p2, m2) (a2, j))
        · symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro m2 _ hm2; apply Finset.sum_eq_zero; intro p2 _; simp [hm2]
        · apply Finset.sum_congr rfl; intro m2 hm2
          simp_rw [if_pos hm2, Finset.sum_mul]
          rw [Finset.sum_comm]
      have hDs_fmt : ∀ m1 m2, Ds m1 m2 = if m1 = m2 ∧ m1 ∈ T then Ds m1 m1 else 0 := by
        intro m1 m2; by_cases h1 : m1 = m2
        · subst h1; by_cases h2 : m1 ∈ T <;> simp [Ds, h2]
        · simp [Ds, h1]
      have hDsH_fmt : ∀ m1 m2, Dsᴴ m1 m2 = if m1 = m2 ∧ m1 ∈ T then Dsᴴ m1 m1 else 0 := by
        intro m1 m2; by_cases h1 : m1 = m2
        · subst h1; by_cases h2 : m1 ∈ T <;> simp [Ds, h2]
        · simp [Ds, h1, Ne.symm h1]
      rw [hEvalMat Dsᴴ hDsH_fmt 1 0, hEvalMat Ds hDs_fmt 0 1, ← Finset.sum_add_distrib]
      have hReord :
          (∑ a1 : Qubit, ∑ b1 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
            ctx.ω.matrix (a2, b2) (a1, b1) *
              ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
                star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j)) =
          ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
            ∑ a1 : Qubit, ∑ a2 : Qubit,
              sliceA_r3 ctx.ω.matrix ((V m)ᴴ * OB * V m) a2 a1 *
                (star (g (p1, m) (a1, i)) * OA p1 p2 * g (p2, m) (a2, j)) := by
        -- Pull `∑ m ∈ T, ∑ p1, ∑ p2` outside and collapse `∑ b1, ∑ b2` into `sliceA_r3`!
        simp_rw [Finset.mul_sum]
        have hS1 (a1 b1 a2 : Qubit) :
            (∑ b2 : Qubit, ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j))) =
            ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ b2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j)) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p1 _
          rw [Finset.sum_comm]
        simp_rw [hS1]
        have hS2 (a1 b1 : Qubit) :
            (∑ a2 : Qubit, ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ b2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j))) =
            ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j)) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p1 _
          rw [Finset.sum_comm]
        simp_rw [hS2]
        have hS3 (a1 : Qubit) :
            (∑ b1 : Qubit, ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ a2 : Qubit, ∑ b2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j))) =
            ∑ m ∈ T, ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ a2 : Qubit, ∑ b1 : Qubit, ∑ b2 : Qubit,
              ctx.ω.matrix (a2, b2) (a1, b1) *
                (star (g (p1, m) (a1, i)) * (OA p1 p2 * ((V m)ᴴ * OB * V m) b1 b2) * g (p2, m) (a2, j)) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p1 _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p2 _
          rw [Finset.sum_comm]
        simp_rw [hS3]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p1 _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p2 _
        apply Finset.sum_congr rfl; intro a1 _
        apply Finset.sum_congr rfl; intro a2 _
        simp only [sliceA_r3, Fin.sum_univ_two]; ring
      rw [hReord]
      apply Finset.sum_congr rfl; intro m hm
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p1 _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p2 _
      have hmA : Active H m := hT_act m hm
      have h00 := (hY_diag m hmA).1
      have h11 := (hY_diag m hmA).2
      have h01 := hY_01 m
      simp only [Fin.sum_univ_two, h00, h11, h01, Ds, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_eq, hm, if_true, zero_mul, add_zero, zero_add]
      change star (g (p1, m) (1, i)) * (OA p1 p2 * star (s m)) * g (p2, m) (0, j) +
          star (g (p1, m) (0, i)) * (OA p1 p2 * s m) * g (p2, m) (1, j) =
        s m * (star (g (p1, m) (0, i)) * OA p1 p2 * g (p2, m) (1, j)) +
        star (s m) * (star (g (p1, m) (1, i)) * OA p1 p2 * g (p2, m) (0, j))
      ring
    -- Step 6: Extract `Bs i j := Qs (0, i) (1, j)` and prove `Bs = Bsᴴ` via `pauliX`, `pauliY`!
    let Bs : CMatrix M M := fun i j => Qs (0, i) (1, j)
    let N : CMatrix M M := Bs - Bsᴴ
    have hBs_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : Bs i j = 0 := by
      rcases h with hi | hj
      · have h0 := congrFun (congrFun hQs_suppL (0, i)) (1, j)
        have hL : (Qproj (compSet H hH c) * Qs) (0, i) (1, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        rw [hL] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hQs_suppR (0, i)) (1, j)
        have hL : (Qs * Qproj (compSet H hH c)) (0, i) (1, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = j
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
        rw [hL] at h0; exact h0.symm
    have hBs_commKc : Kc * Bs = Bs * Kc := by
      ext i j
      have h0 := congrFun (congrFun hQs_commKc (0, i)) (1, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at h0
      rw [Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single (1 : Qubit)] at h0
      · simpa [Bs, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
      · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
      · simp
    have hKc_herm : Kc.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c
      · simp only [Kc, Matrix.conjTranspose_apply, hi, hj, and_self, if_true, star_mul']
        have hHji : star (H j i) = H i j := congrFun (congrFun hH.eq i) j
        rw [hHji, Complex.star_def, Complex.conj_ofReal, mul_comm]
      · simp [Kc, hi, hj]
      · simp [Kc, hi, hj]
      · simp [Kc, hi, hj]
    have hN_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : N i j = 0 := by
      simp only [N, Matrix.sub_apply, Matrix.conjTranspose_apply]
      rw [hBs_supp i j h, hBs_supp j i h.symm, star_zero, sub_self]
    have hN_commKc : Kc * N = N * Kc := by
      have hBsH_commKc : Kc * Bsᴴ = Bsᴴ * Kc := by
        have h := congrArg Matrix.conjTranspose hBs_commKc
        simpa only [Matrix.conjTranspose_mul, hKc_herm.eq] using h.symm
      simp only [N, Matrix.mul_sub, Matrix.sub_mul, hBs_commKc, hBsH_commKc]
    -- Build `K_X := gᴴ * (pauliX ⊗ PT) * g` and `K_Y := gᴴ * (pauliY ⊗ PT) * g` (exact `Cell2AStruct` 3-line symmetry!):
    let K_X : Gate := gᴴ * (pauliX ⊗ₖ PT) * g
    let K_Y : Gate := gᴴ * (pauliY ⊗ₖ PT) * g
    have hJ3PT : J3 * PT = J3 := by
      ext x y; simp only [J3, PT, mediatorSupportProj, Matrix.mul_diagonal, Matrix.of_apply]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
    have hPTJ3 : PT * J3 = J3 := by
      ext x y; simp only [J3, PT, mediatorSupportProj, Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
    have hZ_comm_K (OA : QMat) :
        (pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g) =
        (gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
      have h1 : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g)) * gᴴ =
          (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
        calc g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (gᴴ * (OA ⊗ₖ PT) * g)) * gᴴ
            = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (Qproj T * (OA ⊗ₖ PT)) := by
                simp only [Matrix.mul_assoc, hgr, Matrix.mul_one]
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT2]
          _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * (OA ⊗ₖ PT) := by simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
                rw [hPushZ_R, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ3PT]
      have h2 : g * ((gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ =
          (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
        calc g * ((gᴴ * (OA ⊗ₖ PT) * g) * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ
            = ((OA ⊗ₖ PT) * Qproj T) * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) := by
                have hA : (OA ⊗ₖ PT) * Qproj T = OA ⊗ₖ PT := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT2]
                rw [hA]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
          _ = (OA ⊗ₖ PT) * (Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by simp only [Matrix.mul_assoc]
          _ = (ε_inv : ℂ) • (OA ⊗ₖ J3) := by
                rw [hPushZ_L, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPTJ3]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) (h1.trans h2.symm)
      dsimp only at hBack
      have hInv (Z : Gate) : gᴴ * (g * Z * gᴴ) * g = Z := by
        calc _ = (gᴴ * g) * Z * (gᴴ * g) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
      rw [hInv, hInv] at hBack; exact hBack
    have hJX_PT : J_X * PT = J_X := by
      have h : (pauliZ ⊗ₖ J_X) * Qproj T = pauliZ ⊗ₖ J_X := by
        calc (pauliZ ⊗ₖ J_X) * Qproj T
            = (g * (pauliX ⊗ₖ Pc) * gᴴ) * (g * Qproj (compSet H hH c) * gᴴ) := by rw [hG_X, hMoveG]
          _ = g * (pauliX ⊗ₖ Pc) * gᴴ := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
                rw [← Matrix.mul_assoc (pauliX ⊗ₖ Pc), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPc2]
          _ = pauliZ ⊗ₖ J_X := hG_X
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one] at h
      ext x y
      have h0 := congrFun (congrFun h (0, x)) (0, y)
      simpa [Matrix.kroneckerMap_apply, pauliZ] using h0
    have hSwapSign (OA : QMat) (hAnti : pauliZ * OA * pauliZ = -OA) :
        (pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc) = -(gᴴ * (OA ⊗ₖ PT) * g) := by
      have hConj : g * ((pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc)) * gᴴ = -(OA ⊗ₖ PT) := by
        calc g * ((pauliX ⊗ₖ Pc) * (gᴴ * (OA ⊗ₖ PT) * g) * (pauliX ⊗ₖ Pc)) * gᴴ
            = (g * (pauliX ⊗ₖ Pc) * gᴴ) * (OA ⊗ₖ PT) * (g * (pauliX ⊗ₖ Pc) * gᴴ) := by simp only [Matrix.mul_assoc]
          _ = (pauliZ * OA * pauliZ) ⊗ₖ (J_X * PT * J_X) := by
                rw [hG_X, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          _ = -(OA ⊗ₖ PT) := by
                rw [hAnti, hJX_PT, hJX_sq]; ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]
      have hInv (Z : Gate) : gᴴ * (g * Z * gᴴ) * g = Z := by
        calc _ = (gᴴ * g) * Z * (gᴴ * g) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
      have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) hConj
      dsimp only at hBack
      rw [hInv, Matrix.mul_neg, Matrix.neg_mul] at hBack; exact hBack
    have hKX_neg : (pauliX ⊗ₖ Pc) * K_X * (pauliX ⊗ₖ Pc) = -K_X :=
      hSwapSign pauliX (by ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two])
    have hKY_neg : (pauliX ⊗ₖ Pc) * K_Y * (pauliX ⊗ₖ Pc) = -K_Y :=
      hSwapSign pauliY (by ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two])
    let A_X : CMatrix M M := fun i j => K_X (0, i) (0, j)
    let A_Y : CMatrix M M := fun i j => K_Y (0, i) (0, j)
    have hK_off0 (K0 : Gate) (hZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K0 = K0 * (pauliZ ⊗ₖ (1 : CMatrix M M)))
        (p q : Qubit) (hpq : p ≠ q) (i j : M) : K0 (p, i) (q, j) = 0 := by
      have h := congrFun (congrFun hZ (p, i)) (q, j)
      have hL : ((pauliZ ⊗ₖ (1 : CMatrix M M)) * K0) (p, i) (q, j) = pauliZ p p * K0 (p, i) (q, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single i]
        · simp [Matrix.kroneckerMap_apply]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hx)]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      have hR : (K0 * (pauliZ ⊗ₖ (1 : CMatrix M M))) (p, i) (q, j) = pauliZ q q * K0 (p, i) (q, j) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single j]
        · simp [Matrix.kroneckerMap_apply, mul_comm]
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hx]
        · simp
        · intro r _ hr'; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
            (first | exact absurd rfl hr' | simp [Matrix.kroneckerMap_apply, pauliZ])
        · simp
      rw [hL, hR] at h
      have hDiff : (pauliZ p p - pauliZ q q) * K0 (p, i) (q, j) = 0 := by linear_combination h
      have hNZ : pauliZ p p - pauliZ q q ≠ 0 := by
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          (first | exact absurd rfl hpq | norm_num [pauliZ])
      exact (mul_eq_zero.mp hDiff).resolve_left hNZ
    have hK_11_eq_neg (K0 : Gate) (hNeg : (pauliX ⊗ₖ Pc) * K0 * (pauliX ⊗ₖ Pc) = -K0)
        (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
        K0 (1, i) (1, j) = -K0 (0, i) (0, j) := by
      have h0 := congrFun (congrFun hNeg (0, i)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single j] at h0
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single i] at h0
        · simp only [Matrix.kroneckerMap_apply, pauliX, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pc, mediatorSupportProj, Matrix.diagonal_apply_eq,
            hi, hj, if_true, mul_one, one_mul, Matrix.neg_apply] at h0
          exact h0
        · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hx)]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _
          rcases qubit_cases p with rfl | rfl
          · simp [Matrix.kroneckerMap_apply, pauliX]
          · exact absurd rfl hp
        · simp
      · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ hx]
      · simp
      · intro p _ hp; apply Finset.sum_eq_zero; intro x _
        rcases qubit_cases p with rfl | rfl
        · simp [Matrix.kroneckerMap_apply, pauliX]
        · exact absurd rfl hp
      · simp
    have hK_supp (K0 : Gate) (OA : QMat) (hDef : K0 = gᴴ * (OA ⊗ₖ PT) * g)
        (p q : Qubit) (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : K0 (p, i) (q, j) = 0 := by
      have hL : Qproj (compSet H hH c) * K0 = K0 := by
        rw [hDef, ← hMoveG_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT2]
      have hR : K0 * Qproj (compSet H hH c) = K0 := by
        rw [hDef, ← hMoveG_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (OA ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT2]
      rcases h with hi | hj
      · have h0 := congrFun (congrFun hL (p, i)) (q, j)
        have hz : (Qproj (compSet H hH c) * K0) (p, i) (q, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]
        rw [hz] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hR (p, i)) (q, j)
        have hz : (K0 * Qproj (compSet H hH c)) (p, i) (q, j) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro x _
          by_cases hx : x = j
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]
        rw [hz] at h0; exact h0.symm
    have hAX_herm : A_X.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j
      have hKXh : K_X.IsHermitian := by
        rw [Matrix.IsHermitian]
        simp only [K_X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
        have hPXh : pauliXᴴ = pauliX := by ext p q; fin_cases p <;> fin_cases q <;> simp [pauliX]
        have hPTh : PTᴴ = PT := by ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
        rw [hPXh, hPTh]
      have h := congrFun (congrFun hKXh.eq (0, i)) (0, j)
      simpa [A_X, Matrix.conjTranspose_apply] using h
    have hAX_mul_AY : A_X * A_Y = (Complex.I * (ε_fwd : ℂ)) • Kc := by
      have hKprod : K_X * K_Y = (Complex.I * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ Kc) := by
        have hXY : pauliX * pauliY = Complex.I • pauliZ := by
          ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        calc K_X * K_Y = gᴴ * ((pauliX * pauliY) ⊗ₖ (PT * PT)) * g := by
              simp only [K_X, K_Y, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
              rw [← Matrix.mul_assoc (pauliX ⊗ₖ PT), ← Matrix.mul_kronecker_mul]
          _ = Complex.I • (gᴴ * (pauliZ ⊗ₖ PT) * g) := by
              rw [hXY, hPT2]; ext ⟨p, x⟩ ⟨q, y⟩
              simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
                Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
              ring
          _ = Complex.I • (gᴴ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj T) * g) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          _ = Complex.I • (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
              rw [← hMoveG_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
          _ = (Complex.I * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ Kc) := by rw [hPullZ_R, smul_smul]
      ext i j
      have h0 := congrFun (congrFun hKprod (0, i)) (0, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
      have hz : ∑ x : M, K_X (0, i) (1, x) * K_Y (1, x) (0, j) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hK_off0 K_X (hZ_comm_K pauliX) 0 1 zero_ne_one i x, zero_mul])
      rw [hz, add_zero] at h0
      simpa [A_X, A_Y, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
    -- Prove `A_X * N` and `A_Y * N` are diagonal, hence `N = 0`, i.e., `Bs = Bsᴴ`!
    have hAN_diag (OA : QMat) (K0 : Gate) (A0 : CMatrix M M)
        (hDef : K0 = gᴴ * (OA ⊗ₖ PT) * g) (hA0 : A0 = fun i j => K0 (0, i) (0, j))
        (hZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * K0 = K0 * (pauliZ ⊗ₖ (1 : CMatrix M M)))
        (hNegK : (pauliX ⊗ₖ Pc) * K0 * (pauliX ⊗ₖ Pc) = -K0)
        (hAntiZ_OA : pauliZ * OA = -(OA * pauliZ)) :
        ∀ i j : M, i ≠ j → (A0 * N) i j = 0 := by
      obtain ⟨d, lam, hRead⟩ := hReadout_in_L OA
      have hMulL (D0 : CMatrix M M) (hD0 : PT * D0 = D0) :
          gᴴ * (OA ⊗ₖ D0) * g = K0 * (gᴴ * ((1 : QMat) ⊗ₖ D0) * g) := by
        rw [hDef]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (OA ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hD0]
      have hPT_DsH : PT * Dsᴴ = Dsᴴ := by
        have h := congrArg Matrix.conjTranspose hDs_PT
        have hPTh : PTᴴ = PT := by ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
        rwa [Matrix.conjTranspose_mul, hPTh] at h
      have hEntryEq (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
          (A0 * N) i j =
          (gᴴ * (OA ⊗ₖ Ds) * g) (0, i) (1, j) + (gᴴ * (OA ⊗ₖ Dsᴴ) * g) (1, i) (0, j) := by
        rw [hMulL Ds hPT_Ds, hMulL Dsᴴ hPT_DsH]
        have hQsH_eq : gᴴ * ((1 : QMat) ⊗ₖ Dsᴴ) * g = Qsᴴ := by
          simp only [Qs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
        rw [hQsH_eq]
        have h01 : (K0 * Qs) (0, i) (1, j) = (A0 * Bs) i j := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, K0 (0, i) (1, x) * Qs (1, x) (1, j) = 0 :=
            Finset.sum_eq_zero (fun x _ => by rw [hQs_diag0 1 x j, mul_zero])
          rw [hz, add_zero, hA0]; rfl
        have h10 : (K0 * Qsᴴ) (1, i) (0, j) = -(A0 * Bsᴴ) i j := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, K0 (1, i) (0, x) * Qsᴴ (0, x) (0, j) = 0 :=
            Finset.sum_eq_zero (fun x _ => by rw [Matrix.conjTranspose_apply, hQs_diag0 0 j x, star_zero, mul_zero])
          rw [hz, zero_add, Matrix.mul_apply, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro x _
          by_cases hx : x ∈ compSet H hH c
          · rw [hK_11_eq_neg K0 hNegK i x hi hx, hA0]; simp [Bs, Matrix.conjTranspose_apply]
          · have h0 : Qsᴴ (1, x) (0, j) = 0 := by
              rw [Matrix.conjTranspose_apply]; change star (Bs j x) = 0
              rw [hBs_supp j x (Or.inr hx), star_zero]
            have h1 : Bsᴴ x j = 0 := by
              rw [Matrix.conjTranspose_apply, hBs_supp j x (Or.inr hx), star_zero]
            rw [h0, h1, mul_zero, mul_zero, neg_zero]
        rw [h01, h10]; simp only [N, Matrix.mul_sub, Matrix.sub_apply]; ring
      -- `A0` anticommutes with `Kc`, so `((A0 * N) * Kc).trace = 0`, forcing `lam = 0`!
      have hK0_antiKc : ((1 : QMat) ⊗ₖ Kc) * K0 = -(K0 * ((1 : QMat) ⊗ₖ Kc)) := by
        have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
        have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * K0) = (ε_fwd : ℂ) • (-(K0 * ((1 : QMat) ⊗ₖ Kc))) := by
          conv_lhs => rw [← Matrix.smul_mul, ← hPullZ_L, hDef]
          conv_rhs => rw [smul_neg, ← Matrix.mul_smul, ← hPullZ_R, hDef]
          have h1 : Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * (gᴴ * (OA ⊗ₖ PT) * g) =
              gᴴ * ((pauliZ * OA) ⊗ₖ PT) * g := by
            rw [← hMoveG_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
            rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
              ← Matrix.mul_assoc (pauliZ ⊗ₖ PT), ← Matrix.mul_kronecker_mul, hPT2]
          have h2 : gᴴ * (OA ⊗ₖ PT) * g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) =
              gᴴ * ((OA * pauliZ) ⊗ₖ PT) * g := by
            rw [← hMoveG_inv]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
            rw [← Matrix.mul_assoc (OA ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
              ← Matrix.mul_assoc ((OA * pauliZ) ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT2]
          rw [h1, h2, hAntiZ_OA]
          have hNegK' : (-(OA * pauliZ)) ⊗ₖ PT = -((OA * pauliZ) ⊗ₖ PT) := by
            ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]
          rw [hNegK', Matrix.mul_neg, Matrix.neg_mul]
        exact (smul_right_injective Gate hε_ne) hMul
      have hA0_antiKc : Kc * A0 = -(A0 * Kc) := by
        ext i j
        have h0 := congrFun (congrFun hK0_antiKc (0, i)) (0, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.neg_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit), Finset.sum_eq_single (0 : Qubit)] at h0
        · simpa [hA0, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · simp
      have hTrAN_Kc : ((A0 * N) * Kc).trace = 0 := by
        have hNegTr : ((A0 * N) * Kc).trace = -((A0 * N) * Kc).trace := by
          calc ((A0 * N) * Kc).trace
              = (A0 * (Kc * N)).trace := by rw [Matrix.mul_assoc, hN_commKc]
            _ = (-(Kc * A0) * N).trace := by rw [← Matrix.mul_assoc, hA0_antiKc, neg_neg]
            _ = -(Kc * (A0 * N)).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
            _ = -((A0 * N) * Kc).trace := by rw [Matrix.trace_mul_comm]
        exact (mul_eq_zero.mp (show (2 : ℂ) * ((A0 * N) * Kc).trace = 0 by linear_combination hNegTr)).resolve_left (by norm_num)
      have hLam0 : lam = 0 := by
        have hTrEq : ((A0 * N) * Kc).trace = lam * (H * Kc).trace := by
          have hDiagTr : (Matrix.diagonal d * Kc).trace = 0 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
            apply Finset.sum_eq_zero; intro x _
            by_cases hx : compOf H hH x = c <;> simp [Kc, hx, hDiag]
          have hLamTr : lam * (H * Kc).trace = ((lam • H) * Kc).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          conv_rhs => rw [← zero_add (lam * (H * Kc).trace), ← hDiagTr, hLamTr,
            ← Matrix.trace_add, ← Matrix.add_mul]
          simp only [Matrix.trace, Matrix.diag_apply]
          apply Finset.sum_congr rfl; intro x _
          rw [Matrix.mul_apply, Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro y _
          by_cases hx : x ∈ compSet H hH c
          · by_cases hy : y ∈ compSet H hH c
            · rw [hEntryEq x y hx hy, add_comm, hRead x hx y hy]
            · have hyc : compOf H hH y ≠ c := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [Kc, hyc]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Kc, hxc]
        rw [hTrAN_Kc] at hTrEq
        have hHKc_ne : (H * Kc).trace ≠ 0 := by
          have h1 : ((cK_fwd / 2 : ℝ) : ℂ) * (H * Kc).trace = (Kc * Kc).trace := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            by_cases hx : compOf H hH x = c <;> by_cases hy : compOf H hH y = c <;>
              simp [Kc, hx, hy, mul_assoc]
          have hPcTr : (Kc * Kc).trace = 4 := by
            rw [hKc_sq]
            have hCard : Pc.trace = ((compSet H hH c).card : ℂ) := by
              simp [Pc, mediatorSupportProj, Matrix.trace]
            rw [hCard, hc4]; norm_num
          intro h0; rw [h0, mul_zero, hPcTr] at h1; norm_num at h1
        exact (mul_eq_zero.mp hTrEq.symm).resolve_right hHKc_ne
      intro i j hij
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · rw [hEntryEq i j hi hj, add_comm, hRead i hi j hj, hLam0, zero_smul, add_zero,
            Matrix.diagonal_apply_ne _ hij]
        · rw [Matrix.mul_apply]; exact Finset.sum_eq_zero (fun x _ => by rw [hN_supp x j (Or.inr hj), mul_zero])
      · rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun x _ => by rw [hA0]; dsimp only; rw [hK_supp K0 OA hDef 0 0 i x (Or.inl hi), zero_mul])
    have hZ_anti_X : pauliZ * pauliX = -(pauliX * pauliZ) := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    have hZ_anti_Y : pauliZ * pauliY = -(pauliY * pauliZ) := by
      ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
    have hAXN_diag := hAN_diag pauliX K_X A_X rfl rfl (hZ_comm_K pauliX) hKX_neg hZ_anti_X
    have hAYN_diag := hAN_diag pauliY K_Y A_Y rfl rfl (hZ_comm_K pauliY) hKY_neg hZ_anti_Y
    have hN_zero : N = 0 := by
      have hProdDiag (i j : M) (hij : i ≠ j) : ((A_X * N)ᴴ * (A_Y * N)) i j = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
        by_cases hki : k = i
        · subst hki; rw [hAYN_diag k j hij, mul_zero]
        · rw [Matrix.conjTranspose_apply, hAXN_diag k i hki, star_zero, zero_mul]
      have hProdEq : (A_X * N)ᴴ * (A_Y * N) = (Complex.I * (ε_fwd : ℂ)) • (Nᴴ * N * Kc) := by
        calc (A_X * N)ᴴ * (A_Y * N) = Nᴴ * (A_X * A_Y) * N := by
              rw [Matrix.conjTranspose_mul, hAX_herm.eq]; simp only [Matrix.mul_assoc]
          _ = (Complex.I * (ε_fwd : ℂ)) • (Nᴴ * N * Kc) := by
              rw [hAX_mul_AY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hN_commKc, ← Matrix.mul_assoc]
      have hCoeffNe : Complex.I * (ε_fwd : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (by rcases hε_fwd with rfl | rfl <;> norm_num)
      have hNNKc_diag (i j : M) (hij : i ≠ j) : (Nᴴ * N * Kc) i j = 0 := by
        have h0 := hProdDiag i j hij
        rw [hProdEq, Matrix.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hCoeffNe
      have hNPc : N * Pc = N := by
        ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single y]
        · by_cases hy : y ∈ compSet H hH c
          · simp [Pc, mediatorSupportProj, hy]
          · simp [Pc, mediatorSupportProj, hy, hN_supp x y (Or.inr hy)]
        · intro k _ hky; simp [Pc, mediatorSupportProj, hky]
        · simp
      have hNN_diag0 (i : M) : (Nᴴ * N) i i = 0 := by
        calc (Nᴴ * N) i i = ((Nᴴ * N * Kc) * Kc) i i := by
              rw [Matrix.mul_assoc (Nᴴ * N), hKc_sq, Matrix.mul_assoc Nᴴ N Pc, hNPc]
          _ = ∑ k : M, (Nᴴ * N * Kc) i k * Kc k i := by rw [Matrix.mul_apply]
          _ = 0 := by
              apply Finset.sum_eq_zero; intro k _
              by_cases hki : i = k
              · subst hki; by_cases hi : compOf H hH i = c <;> simp [Kc, hi, hDiag]
              · rw [hNNKc_diag i k hki, zero_mul]
      ext x y
      have hSum := hNN_diag0 y
      rw [Matrix.mul_apply] at hSum
      have hRe := congrArg Complex.re hSum
      rw [Complex.zero_re, Complex.re_sum] at hRe
      have hNonneg (k : M) : 0 ≤ (Nᴴ y k * N k y).re := by
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hx0 : (Nᴴ y x * N x y).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hNonneg k)).mp hRe x (Finset.mem_univ x)
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at hx0
      exact Complex.normSq_eq_zero.mp hx0
    have hBs_herm : Bs = Bsᴴ := sub_eq_zero.mp hN_zero
    -- Step 7: From `hReadout_in_L 1`, `2 • Bs = Bs + Bsᴴ` lies in `InStrictB2L H` and commutes with `Kc`,
    -- hence `Bs = α • Pc + β • Kc` with `α = 0` (since `Bs.trace = 0`), i.e., `Bs = β • Kc`!
    obtain ⟨dI, lamI, hReadI⟩ := hReadout_in_L 1
    have hBs_inL (i j : M) (hi : i ∈ compSet H hH c) (hj : j ∈ compSet H hH c) :
        (2 : ℂ) * Bs i j = (Matrix.diagonal dI + lamI • H) i j := by
      have h := hReadI i hi j hj
      have h1 : (gᴴ * ((1 : QMat) ⊗ₖ Dsᴴ) * g) (1, i) (0, j) = Bsᴴ i j := by
        have hQ : gᴴ * ((1 : QMat) ⊗ₖ Dsᴴ) * g = Qsᴴ := by
          simp only [Qs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc]
        rw [hQ]; rfl
      rw [h1, ← hBs_herm] at h
      change Bs i j + Bs i j = _ at h
      linear_combination h
    have hBs_commH : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
        (∑ k ∈ compSet H hH c, Bs i k * H k j) = ∑ k ∈ compSet H hH c, H i k * Bs k j := by
      have hKc_ne : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
      intro i hi j hj
      apply mul_left_cancel₀ hKc_ne
      have h0 := congrFun (congrFun hBs_commKc i) j
      have hL : (Kc * Bs) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, H i k * Bs k j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        trans (∑ k ∈ compSet H hH c, Kc i k * Bs k j)
        · symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk; rw [hBs_supp k j (Or.inl hk), mul_zero]
        · apply Finset.sum_congr rfl; intro k hk
          simp [Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hk).2, mul_assoc]
      have hR : (Bs * Kc) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, Bs i k * H k j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        trans (∑ k ∈ compSet H hH c, Bs i k * Kc k j)
        · symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk; rw [hBs_supp i k (Or.inr hk), zero_mul]
        · apply Finset.sum_congr rfl; intro k hk
          simp [Kc, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hj).2]; ring
      rw [hL, hR] at h0; exact h0.symm
    obtain ⟨d₀, hd₀⟩ := inL_comm_H_eq_linear H hH hDiag c Bs (lamI / 2)
      (fun i hi j hj hij => by
        have h := hBs_inL i j hi hj
        simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul] at h
        linear_combination h / 2)
      hBs_commH
    set β : ℂ := (lamI / 2) / ((cK_fwd / 2 : ℝ) : ℂ)
    have hKc_ne : ((cK_fwd / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hcK_ne two_ne_zero)
    have hBs_lin : Bs = d₀ • Pc + β • Kc := by
      ext i j
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · rw [hd₀ i hi j hj]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pc, mediatorSupportProj,
            Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, and_self, if_true]
          by_cases hij : i = j
          · subst hij; simp [hi, hDiag]
          · simp only [hij, if_false, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add, β]
            field_simp [hKc_ne]
        · rw [hBs_supp i j (Or.inr hj)]
          have hyc : compOf H hH j ≠ c := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          by_cases hij : i = j
          · subst hij; simp [Pc, mediatorSupportProj, Kc, hj, hyc]
          · simp [Pc, mediatorSupportProj, Kc, hyc, hij]
      · rw [hBs_supp i j (Or.inl hi)]
        have hxc : compOf H hH i ≠ c := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hij : i = j
        · subst hij; simp [Pc, mediatorSupportProj, Kc, hi, hxc]
        · simp [Pc, mediatorSupportProj, Kc, hxc, hij]
    -- Show `d₀ = 0`: `Bs.trace = Tr(Qs * (|1⟩⟨0| ⊗ Pc)) = Tr((1_A ⊗ Ds) * g * (|1⟩⟨0| ⊗ Pc) * gᴴ) = 0`
    -- because `g * (pauliX ⊗ Pc) * gᴴ = pauliZ ⊗ J_X` and `g * (pauliY ⊗ Pc) * gᴴ = (-i ε_inv) • (pauliZ ⊗ J3 * J_X)`
    -- both have `pauliZ` on Site A (zero trace against `1_A`)!
    have hG_Y : g * (pauliY ⊗ₖ Pc) * gᴴ = (-Complex.I * (ε_inv : ℂ)) • (pauliZ ⊗ₖ (J3 * J_X)) := by
      have hYX : pauliY = (-Complex.I) • (pauliZ * pauliX) := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [pauliX, pauliY, pauliZ]
      have hEq : pauliY ⊗ₖ Pc = (-Complex.I) • ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (pauliX ⊗ₖ Pc)) := by
        rw [hYX, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
      calc g * (pauliY ⊗ₖ Pc) * gᴴ
          = (-Complex.I) • ((g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (g * (pauliX ⊗ₖ Pc) * gᴴ)) := by
              rw [hEq, Matrix.mul_smul, Matrix.smul_mul]
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
        _ = (-Complex.I) • ((g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * (pauliZ ⊗ₖ J_X)) := by
              rw [hG_X]
              have hPTJX : Qproj T * (pauliZ ⊗ₖ J_X) = pauliZ ⊗ₖ J_X := by
                have hPTh : PTᴴ = PT := by ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
                have hPT_JX : PT * J_X = J_X := by
                  have h := congrArg Matrix.conjTranspose hJX_PT
                  rwa [Matrix.conjTranspose_mul, hPTh, hJX_herm.eq] at h
                rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_JX]
              rw [Matrix.mul_assoc _ (Qproj T), hPTJX]
        _ = (-Complex.I * (ε_inv : ℂ)) • (pauliZ ⊗ₖ (J3 * J_X)) := by
              rw [hPushZ_R, Matrix.smul_mul, smul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hE10_tr : Bs.trace = 0 := by
      have hTr1 : Bs.trace = (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hS0 (i : M) : (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc)) (0, i) (0, i) = Bs i i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply]), zero_add,
            Finset.sum_eq_single i]
          · by_cases hi : i ∈ compSet H hH c
            · simp [Bs, Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hi]
            · simp [Bs, hBs_supp i i (Or.inl hi), Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hi]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ hx]
          · simp
        have hS1 (i : M) : (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc)) (1, i) (1, i) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp [Matrix.kroneckerMap_apply]
        simp only [hS0, hS1, Finset.sum_const_zero, add_zero]
      have hE10_eq : (Matrix.single 1 0 (1 : ℂ) : QMat) = (1 / 2 : ℂ) • pauliX + (-Complex.I / 2 : ℂ) • pauliY := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [pauliX, pauliY]
        · calc (0 : ℂ) = 2⁻¹ + (Complex.I * Complex.I) * 2⁻¹ := by rw [Complex.I_mul_I]; ring
            _ = _ := by ring
        · calc (1 : ℂ) = 2⁻¹ - (Complex.I * Complex.I) * 2⁻¹ := by rw [Complex.I_mul_I]; ring
            _ = _ := by ring
      have hConj : g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc) * gᴴ =
          pauliZ ⊗ₖ ((1 / 2 : ℂ) • J_X + ((-Complex.I / 2) * (-Complex.I * (ε_inv : ℂ))) • (J3 * J_X)) := by
        have hSp : (Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc =
            (1 / 2 : ℂ) • (pauliX ⊗ₖ Pc) + (-Complex.I / 2 : ℂ) • (pauliY ⊗ₖ Pc) := by
          rw [hE10_eq]; ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hSp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hG_X, hG_Y, smul_smul]
        ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hTr1]
      calc (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc)).trace
          = (((1 : QMat) ⊗ₖ Ds) * (g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc) * gᴴ)).trace := by
              rw [show Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc) =
                  gᴴ * (((1 : QMat) ⊗ₖ Ds) * g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Pc)) by
                    simp only [Qs, Matrix.mul_assoc]]
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (pauliZ ⊗ₖ (Ds * ((1 / 2 : ℂ) • J_X + ((-Complex.I / 2) * (-Complex.I * (ε_inv : ℂ))) • (J3 * J_X)))).trace := by
              rw [hConj, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = 0 := by
              rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
                Finset.sum_neg_distrib, add_neg_cancel]
    have hd₀_zero : d₀ = 0 := by
      have hTrLin : Bs.trace = 4 * d₀ := by
        rw [hBs_lin, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        have hTrKc : Kc.trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply]
          apply Finset.sum_eq_zero; intro x _
          by_cases hx : compOf H hH x = c <;> simp [Kc, hx, hDiag]
        have hTrPc : Pc.trace = 4 := by
          have h : Pc.trace = ((compSet H hH c).card : ℂ) := by simp [Pc, mediatorSupportProj, Matrix.trace]
          rw [h, hc4]; norm_num
        rw [hTrPc, hTrKc, mul_zero, add_zero]; ring
      rw [hE10_tr] at hTrLin
      exact (mul_eq_zero.mp hTrLin.symm).resolve_left (by norm_num)
    have hBs_eq_Kc : Bs = β • Kc := by rw [hBs_lin, hd₀_zero, zero_smul, zero_add]
    -- Step 8: Compute `‖Bs‖_F² = Tr(Bsᴴ * Bs) = 4 |β|² = ∑_{m ∈ T} |s m|² > 0`, so `β ≠ 0`!
    have hBs_normSq : (Bsᴴ * Bs).trace = ∑ m ∈ T, star (s m) * s m := by
      have h1 : (Bsᴴ * Bs).trace = (((Matrix.single 1 1 (1 : ℂ) : QMat) ⊗ₖ Pc) * (Qsᴴ * Qs)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hS0 (i : M) : (((Matrix.single 1 1 (1 : ℂ) : QMat) ⊗ₖ Pc) * (Qsᴴ * Qs)) (0, i) (0, i) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp [Matrix.kroneckerMap_apply]
        have hS1 (i : M) : (((Matrix.single 1 1 (1 : ℂ) : QMat) ⊗ₖ Pc) * (Qsᴴ * Qs)) (1, i) (1, i) =
            (Bsᴴ * Bs) i i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply]), zero_add,
            Finset.sum_eq_single i]
          · by_cases hi : i ∈ compSet H hH c
            · simp only [Matrix.kroneckerMap_apply, Matrix.single_apply, true_and, if_true, Pc,
                mediatorSupportProj, Matrix.diagonal_apply_eq, hi, mul_one, one_mul]
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
              have hz1 : ∑ x : M, Qsᴴ (1, i) (1, x) * Qs (1, x) (1, i) = 0 :=
                Finset.sum_eq_zero (fun x _ => by rw [hQs_diag0 1 x i, mul_zero])
              rw [hz1, add_zero]; rfl
            · simp only [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_eq,
                hi, if_false, mul_zero, zero_mul]
              symm; rw [Matrix.mul_apply]
              exact Finset.sum_eq_zero (fun x _ => by rw [hBs_supp x i (Or.inr hi), mul_zero])
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hx)]
          · simp
        simp only [hS0, hS1, Finset.sum_const_zero, zero_add]
      have hE11 : Matrix.single 1 1 (1 : ℂ) = (1 / 2 : ℂ) • (1 : QMat) - (1 / 2 : ℂ) • pauliZ := by
        ext p q; fin_cases p <;> fin_cases q <;> norm_num [Matrix.single_apply, pauliZ]
      have hConjE11 : g * (Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc) * gᴴ =
          (1 / 2 : ℂ) • Qproj T - ((1 / 2 : ℂ) * (ε_inv : ℂ)) • ((1 : QMat) ⊗ₖ J3) := by
        have hSp : Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc =
            (1 / 2 : ℂ) • Qproj (compSet H hH c) - (1 / 2 : ℂ) • (pauliZ ⊗ₖ Pc) := by
          rw [hE11]; ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
        have hPushPc : g * (pauliZ ⊗ₖ Pc) * gᴴ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := by
          calc g * (pauliZ ⊗ₖ Pc) * gᴴ
              = g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Qproj (compSet H hH c)) * gᴴ := by
                  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
            _ = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ) * (g * Qproj (compSet H hH c) * gᴴ) := by
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
            _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ J3) := by rw [hMoveG, hPushZ_R]
        rw [hSp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, hMoveG, hPushPc, smul_smul]
      rw [h1]
      have hQsHQs : Qsᴴ * Qs = gᴴ * ((1 : QMat) ⊗ₖ (Dsᴴ * Ds)) * g := by
        simp only [Qs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc,
          ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Dsᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hQsHQs]
      have hMove : ((Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc) * (gᴴ * ((1 : QMat) ⊗ₖ (Dsᴴ * Ds)) * g)).trace =
          ((g * (Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc) * gᴴ) * ((1 : QMat) ⊗ₖ (Dsᴴ * Ds))).trace := by
        calc _ = (g * ((Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc) * (gᴴ * ((1 : QMat) ⊗ₖ (Dsᴴ * Ds))))).trace := by
              rw [← Matrix.mul_assoc (Matrix.single 1 1 (1 : ℂ) ⊗ₖ Pc), Matrix.trace_mul_comm]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hMove, hConjE11, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hJ3DD : ((1 : QMat) ⊗ₖ (J3 * (Dsᴴ * Ds))).trace = 0 := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro m _
        simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single m]
        · by_cases hm : m ∈ T <;> simp [J3, hm, hDiag]
        · intro k _ hkm
          have hz : ∑ j : M, Dsᴴ k j * Ds j m = 0 := by
            apply Finset.sum_eq_zero; intro y _
            by_cases hy : y = k
            · subst hy; simp [Ds, Matrix.diagonal_apply_ne _ hkm]
            · dsimp only [Ds]; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hy, star_zero, zero_mul]
          rw [hz, mul_zero]
        · simp
      rw [hJ3DD, mul_zero, sub_zero]
      rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
      have hHalf2 (x : ℂ) : (1 / 2 : ℂ) * (x + x) = x := by ring
      rw [hHalf2]
      trans (∑ m ∈ T, (PT * (Dsᴴ * Ds)) m m)
      · symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm; rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
        simp [PT, mediatorSupportProj, Matrix.diagonal_apply, hm]
      · apply Finset.sum_congr rfl; intro m hm
        rw [Matrix.mul_apply, Finset.sum_eq_single m]
        · rw [Matrix.mul_apply, Finset.sum_eq_single m]
          · simp [PT, mediatorSupportProj, Ds, hm]
          · intro k _ hkm; simp [Ds, Matrix.diagonal_apply_ne _ hkm]
          · simp
        · intro k _ hkm; simp [PT, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hkm)]
        · simp
    have hSumPos : (∑ m ∈ T, star (s m) * s m) ≠ 0 := by
      intro h0
      have hRe := congrArg Complex.re h0
      rw [Complex.zero_re, Complex.re_sum] at hRe
      have hNonneg (m : M) : 0 ≤ (star (s m) * s m).re := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hNonneg m)).mp hRe u₀ hu₀T
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re] at hu0
      exact hs_u₀_ne (Complex.normSq_eq_zero.mp hu0)
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [hBs_eq_Kc, h0, zero_smul, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero] at hBs_normSq
      exact hSumPos hBs_normSq.symm
    -- Step 9: Extract `Bs = β • Kc` contradiction!
    -- From `g * (pauliX ⊗ Kc) * gᴴ = ε_fwd • (1_A ⊗ J_X)` and `g * (pauliY ⊗ Kc) * gᴴ = (-i ε_fwd ε_inv) • (1_A ⊗ J3 * J_X)`,
    -- compute `Tr(Bs * Kc) = 4 * β` directly in terms of `Ds * J_X` and `Ds * (J3 * J_X)`!
    -- Notice `hJX_diag` gives `Tr(Ds * J_X) = 0`, so `4 * β = c_Y * Tr(Ds * (J3 * J_X))`!
    -- Now split on whether `T` is a connected component or a 2-edge matching (using `hT_noniso` & `hT_closed` & `hT4`):
    have hT_conn_or_match :
        (∀ u ∈ T, ∀ v ∈ T, compOf H hH u = compOf H hH v) ∨
        (∃ E₁ E₂ : Finset M, E₁ ∪ E₂ = T ∧ Disjoint E₁ E₂ ∧ E₁.card = 2 ∧ E₂.card = 2 ∧
          (∀ u ∈ E₁, ∀ v ∈ E₂, H u v = 0) ∧
          (∀ u ∈ E₁, ∀ v ∈ T, H u v ≠ 0 → v ∈ E₁)) := by
      by_cases hConn : ∀ u ∈ T, ∀ v ∈ T, compOf H hH u = compOf H hH v
      · exact Or.inl hConn
      · right
        push_neg at hConn
        obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hConn
        let E₁ : Finset M := T.filter (fun m => compOf H hH m = compOf H hH x₁)
        let E₂ : Finset M := T.filter (fun m => compOf H hH m ≠ compOf H hH x₁)
        have hU : E₁ ∪ E₂ = T := Finset.filter_union_filter_not_eq _ T
        have hDisj : Disjoint E₁ E₂ := Finset.disjoint_filter_filter_not _ _ _
        have hE1_ge2 : 2 ≤ E₁.card := by
          obtain ⟨y₁, hy₁, hxy₁⟩ := hT_noniso x₁ hx₁
          have hy1_c : compOf H hH y₁ = compOf H hH x₁ :=
            (compOf_eq_iff H hH y₁ x₁).mpr (Relation.ReflTransGen.single ⟨fun h => hxy₁ (h ▸ hDiag x₁), herm_entry_ne_zero H hH x₁ y₁ hxy₁⟩)
          have hSub : ({x₁, y₁} : Finset M) ⊆ E₁ := by
            intro m hm; rcases Finset.mem_insert.mp hm with rfl | h'
            · exact Finset.mem_filter.mpr ⟨hx₁, rfl⟩
            · rw [Finset.mem_singleton.mp h']; exact Finset.mem_filter.mpr ⟨hy₁, hy1_c⟩
          have hne1 : x₁ ≠ y₁ := fun h => hxy₁ (h ▸ hDiag x₁)
          calc 2 = ({x₁, y₁} : Finset M).card := (Finset.card_pair hne1).symm
            _ ≤ E₁.card := Finset.card_le_card hSub
        have hE2_ge2 : 2 ≤ E₂.card := by
          obtain ⟨y₂, hy₂, hxy₂⟩ := hT_noniso x₂ hx₂
          have hy2_c : compOf H hH y₂ = compOf H hH x₂ :=
            (compOf_eq_iff H hH y₂ x₂).mpr (Relation.ReflTransGen.single ⟨fun h => hxy₂ (h ▸ hDiag x₂), herm_entry_ne_zero H hH x₂ y₂ hxy₂⟩)
          have hSub : ({x₂, y₂} : Finset M) ⊆ E₂ := by
            intro m hm; rcases Finset.mem_insert.mp hm with rfl | h'
            · exact Finset.mem_filter.mpr ⟨hx₂, hne.symm⟩
            · rw [Finset.mem_singleton.mp h']; exact Finset.mem_filter.mpr ⟨hy₂, hy2_c.symm ▸ hne.symm⟩
          have hne2 : x₂ ≠ y₂ := fun h => hxy₂ (h ▸ hDiag x₂)
          calc 2 = ({x₂, y₂} : Finset M).card := (Finset.card_pair hne2).symm
            _ ≤ E₂.card := Finset.card_le_card hSub
        have hSumCard : E₁.card + E₂.card = 4 := by
          rw [← Finset.card_union_of_disjoint hDisj, hU, hT4]
        refine ⟨E₁, E₂, hU, hDisj, by omega, by omega, ?_, ?_⟩
        · intro u hu v hv
          by_contra huv
          have hcuv : compOf H hH u = compOf H hH v :=
            (compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨fun h => huv (h ▸ hDiag u), huv⟩)
          exact (Finset.mem_filter.mp hv).2 (hcuv.symm.trans (Finset.mem_filter.mp hu).2)
        · intro u hu v hv huv
          have hcuv : compOf H hH u = compOf H hH v :=
            (compOf_eq_iff H hH u v).mpr (Relation.ReflTransGen.single ⟨fun h => huv (h ▸ hDiag u), huv⟩)
          exact Finset.mem_filter.mpr ⟨hv, hcuv.symm.trans (Finset.mem_filter.mp hu).2⟩
    rcases hT_conn_or_match with hT_conn | ⟨E₁, E₂, hU, hDisj, hE1_2, hE2_2, hNoCross, hE1_closed⟩
    · -- **CASE 8b (`T` is a single connected 4-vertex component):**
      -- Since `s` flips sign on every edge of `T` and `T` is connected, `s m = ± s u₀` for every `m ∈ T`!
      have hs_pm : ∀ m ∈ T, s m = s u₀ ∨ s m = -(s u₀) := by
        intro m hm
        have hPath : Relation.ReflTransGen (fun x y : M => x ≠ y ∧ H x y ≠ 0) u₀ m :=
          (compOf_eq_iff H hH u₀ m).mp (hT_conn u₀ hu₀T m hm)
        clear hm
        induction hPath with
        | refl => exact Or.inl rfl
        | tail _ hstep ih =>
          rcases ih with h | h
          · exact Or.inr (by rw [hs_anti _ _ hstep.2, h])
          · exact Or.inl (by rw [hs_anti _ _ hstep.2, h, neg_neg])
      -- Hence `Ds = s u₀ • D_sign` where `D_sign` is real diagonal `±1` on `T` (`D_signᴴ = D_sign`, `D_sign * D_sign = PT`)!
      let σm : M → ℂ := fun m => if m ∈ T then (if s m = s u₀ then 1 else -1) else 0
      let Dsign : CMatrix M M := Matrix.diagonal σm
      have hDs_eq : Ds = s u₀ • Dsign := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hi : i ∈ T
          · rcases hs_pm i hi with h | h
            · simp [Ds, Dsign, σm, hi, h]
            · simp only [Ds, Dsign, σm, hi, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, if_true]
              by_cases he : s i = s u₀
              · rw [if_pos he, mul_one, he]
              · rw [if_neg he, mul_neg_one, h]
          · simp [Ds, Dsign, σm, hi]
        · simp [Ds, Dsign, hij]
      -- From `Bs = β • Kc` and `Qsign := gᴴ * (1_A ⊗ Dsign) * g` Hermitian, we get `Qsign = U_φ ⊗ Kc`
      -- where `U_φ = u • E01 + star u • E10` with `u := β / s u₀`, `u * star u = 1`!
      let u : ℂ := β / s u₀
      have hQsign_eq : gᴴ * ((1 : QMat) ⊗ₖ Dsign) * g =
          (u • Matrix.single 0 1 (1 : ℂ) + star u • Matrix.single 1 0 (1 : ℂ)) ⊗ₖ Kc := by
        have hDsign_herm : Dsignᴴ = Dsign := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ T
            · by_cases he : s i = s u₀ <;> simp [Dsign, σm, hi, he]
            · simp [Dsign, σm, hi]
          · simp [Dsign, hij, Ne.symm hij]
        let Qsign : Gate := gᴴ * ((1 : QMat) ⊗ₖ Dsign) * g
        have hQsign_h : Qsignᴴ = Qsign := by
          simp only [Qsign, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hDsign_herm, Matrix.mul_assoc]
        have hQs_sc : Qs = s u₀ • Qsign := by
          simp only [Qs, Qsign, hDs_eq]
          ext ⟨p, x⟩ ⟨q, y⟩
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
          ring
        have hQsign_01 (i j : M) : Qsign (0, i) (1, j) = u * Kc i j := by
          have h0 : s u₀ * Qsign (0, i) (1, j) = β * Kc i j := by
            have h1 := congrFun (congrFun hQs_sc (0, i)) (1, j)
            have h2 := congrFun (congrFun hBs_eq_Kc i) j
            simpa [Bs] using h1.symm.trans h2
          simp only [u]; field_simp [hs_u₀_ne]; linear_combination h0
        have hQsign_10 (i j : M) : Qsign (1, i) (0, j) = star u * Kc i j := by
          have h0 := congrFun (congrFun hQsign_h (1, i)) (0, j)
          rw [Matrix.conjTranspose_apply, hQsign_01 j i, star_mul',
            show star (Kc j i) = Kc i j from congrFun (congrFun hKc_herm.eq i) j] at h0
          exact h0.symm
        have hQsign_diag (p : Qubit) (i j : M) : Qsign (p, i) (p, j) = 0 := by
          have h0 := congrFun (congrFun hQs_sc (p, i)) (p, j)
          rw [hQs_diag0 p i j, Matrix.smul_apply, smul_eq_mul] at h0
          exact (mul_eq_zero.mp h0.symm).resolve_left hs_u₀_ne
        ext ⟨p, i⟩ ⟨q, j⟩
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl
        · simp [Qsign, hQsign_diag 0 i j, Matrix.kroneckerMap_apply]
        · simpa [Qsign, Matrix.kroneckerMap_apply, Matrix.single_apply] using hQsign_01 i j
        · simpa [Qsign, Matrix.kroneckerMap_apply, Matrix.single_apply] using hQsign_10 i j
        · simp [Qsign, hQsign_diag 1 i j, Matrix.kroneckerMap_apply]
      have hu_unit : u * star u = 1 := by
        have hDsq : Dsign * Dsign = PT := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases hi : i ∈ T
            · by_cases he : s i = s u₀ <;> simp [Dsign, σm, PT, mediatorSupportProj, hi, he]
            · simp [Dsign, σm, PT, mediatorSupportProj, hi]
          · simp [Dsign, PT, mediatorSupportProj, hij]
        have hQsq : (gᴴ * ((1 : QMat) ⊗ₖ Dsign) * g) * (gᴴ * ((1 : QMat) ⊗ₖ Dsign) * g) =
            Qproj (compSet H hH c) := by
          calc _ = gᴴ * ((1 : QMat) ⊗ₖ (Dsign * Dsign)) * g := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Dsign), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = Qproj (compSet H hH c) := by rw [hDsq, hMoveG_inv]
        rw [hQsign_eq, ← Matrix.mul_kronecker_mul, hKc_sq] at hQsq
        obtain ⟨x, hx⟩ := compSet_nonempty H hH c
        have h0 := congrFun (congrFun hQsq (0, x)) (0, x)
        simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Pc, mediatorSupportProj,
          Matrix.diagonal_apply_eq, hx, if_true, if_false, Matrix.one_apply_eq, one_ne_zero,
          and_true, true_and, and_false, false_and, mul_one, mul_zero,
          add_zero, zero_add] at h0
        exact h0
      -- NOW THE 5-LINE `1/2 = 1/4` CONTRADICTION on `M_m := gᴴ * (1_A ⊗ |u₀⟩⟨u₀|) * g`!!
      let Pu₀ : CMatrix M M := Matrix.single u₀ u₀ (1 : ℂ)
      let Mm : Gate := gᴴ * ((1 : QMat) ⊗ₖ Pu₀) * g
      let M00 : CMatrix M M := fun i j => Mm (0, i) (0, j)
      let M01 : CMatrix M M := fun i j => Mm (0, i) (1, j)
      let M10 : CMatrix M M := fun i j => Mm (1, i) (0, j)
      let M11 : CMatrix M M := fun i j => Mm (1, i) (1, j)
      have hPu₀_sq : Pu₀ * Pu₀ = Pu₀ := by
        ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single u₀]
        · by_cases hx : u₀ = x <;> by_cases hy : u₀ = y <;>
            simp [Pu₀, Matrix.single_apply, hx, hy]
        · intro k _ hk; simp [Pu₀, Ne.symm hk]
        · simp
      have hPu₀_h : Pu₀ᴴ = Pu₀ := by
        ext x y; by_cases hx : u₀ = x <;> by_cases hy : u₀ = y <;>
          simp [Pu₀, Matrix.single_apply, hx, hy]
      have hPu₀_PT : PT * Pu₀ = Pu₀ := by
        ext x y; by_cases hx : x = u₀
        · by_cases hy : y = u₀
          · rw [hx, hy]; simp [PT, mediatorSupportProj, Pu₀, hu₀T]
          · simp [PT, mediatorSupportProj, Pu₀, Matrix.diagonal_mul, Ne.symm hy]
        · simp [PT, mediatorSupportProj, Pu₀, Matrix.diagonal_mul, Ne.symm hx]
      have hDsign_Pu₀ : Dsign * Pu₀ = Pu₀ := by
        ext x y; by_cases hx : x = u₀
        · by_cases hy : y = u₀
          · rw [hx, hy]; simp [Dsign, σm, Pu₀, hu₀T]
          · simp [Dsign, σm, Pu₀, Matrix.diagonal_mul, Ne.symm hy]
        · simp [Dsign, σm, Pu₀, Matrix.diagonal_mul, Ne.symm hx]
      have hMm_sq : Mm * Mm = Mm := by
        simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Pu₀), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPu₀_sq]
      have hMm_h : Mmᴴ = Mm := by
        simp only [Mm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hPu₀_h, Matrix.mul_assoc]
      have hMm_suppL : Qproj (compSet H hH c) * Mm = Mm := by
        rw [← hMoveG_inv]; simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPu₀_PT]
      have hMm_suppR : Mm * Qproj (compSet H hH c) = Mm := by
        have h := congrArg Matrix.conjTranspose hMm_suppL
        have hPch : (Qproj (compSet H hH c))ᴴ = Qproj (compSet H hH c) := by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          congr 1; ext x y; by_cases hxy : x = y <;> simp [mediatorSupportProj, hxy, eq_comm]
        rwa [Matrix.conjTranspose_mul, hMm_h, hPch] at h
      have hMm_commKc : ((1 : QMat) ⊗ₖ Kc) * Mm = Mm * ((1 : QMat) ⊗ₖ Kc) := by
        have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
        have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * Mm) = (ε_fwd : ℂ) • (Mm * ((1 : QMat) ⊗ₖ Kc)) := by
          conv_lhs => rw [← Matrix.smul_mul, ← hPullZ_L]
          conv_rhs => rw [← Matrix.mul_smul, ← hPullZ_R]
          have hPu₀_PT_R : Pu₀ * PT = Pu₀ := by
            have h := congrArg Matrix.conjTranspose hPu₀_PT
            have hPTh : PTᴴ = PT := by ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
            rwa [Matrix.conjTranspose_mul, hPTh, hPu₀_h] at h
          calc Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Mm
              = gᴴ * (pauliZ ⊗ₖ Pu₀) * g := by
                  rw [← hMoveG_inv]; simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                  rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                    ← Matrix.mul_assoc (pauliZ ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPu₀_PT]
            _ = Mm * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
                  rw [← hMoveG_inv]; simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                  rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Pu₀), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                    ← Matrix.mul_assoc (pauliZ ⊗ₖ Pu₀), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPu₀_PT_R]
        exact (smul_right_injective Gate hε_ne) hMul
      have hMm_eig : ((u • Matrix.single 0 1 (1 : ℂ) + star u • Matrix.single 1 0 (1 : ℂ)) ⊗ₖ Kc) * Mm = Mm := by
        rw [← hQsign_eq]
        simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ Dsign), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hDsign_Pu₀]
      -- From `hMm_eig`: `M01 = u • (Kc * M11)`, `M10 = M01ᴴ = star u • (Kc * M11)`, `M00 = u • (Kc * M10) = M11`!
      have hM11_commKc : Kc * M11 = M11 * Kc := by
        ext i j
        have h0 := congrFun (congrFun hMm_commKc (1, i)) (1, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type] at h0
        rw [Finset.sum_eq_single (1 : Qubit), Finset.sum_eq_single (1 : Qubit)] at h0
        · simpa [M11, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
        · simp
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · simp
      have hM11_supp : Pc * M11 = M11 := by
        ext i j
        have h0 := congrFun (congrFun hMm_suppL (1, i)) (1, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)] at h0
        · simpa [M11, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · simp
      have hM11_h : M11ᴴ = M11 := by
        ext i j; have h := congrFun (congrFun hMm_h (1, i)) (1, j); simpa [M11, Matrix.conjTranspose_apply] using h
      have hM01_eq : M01 = u • (Kc * M11) := by
        ext i j
        have h0 := congrFun (congrFun hMm_eig (0, i)) (1, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
        rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply]), zero_add] at h0
        simpa [M01, M11, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Finset.mul_sum, mul_assoc] using h0.symm
      have hM10_eq : M10 = star u • (Kc * M11) := by
        have h10h : M10 = M01ᴴ := by
          ext i j; have h := congrFun (congrFun hMm_h (1, i)) (0, j); simpa [M10, M01, Matrix.conjTranspose_apply] using h.symm
        rw [h10h, hM01_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hM11_h, hKc_herm.eq, hM11_commKc]
      have hM00_eq : M00 = M11 := by
        ext i j
        have h0 := congrFun (congrFun hMm_eig (0, i)) (0, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
        rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply]), zero_add] at h0
        have h1 : M00 i j = (u • (Kc * M10)) i j := by
          simpa [M00, M10, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Finset.mul_sum, mul_assoc] using h0.symm
        rw [h1, hM10_eq, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hKc_sq, hM11_supp, hu_unit, one_smul]
      -- From `Mm * Mm = Mm`: `M00 = M00² + M01 * M10 = 2 • M00²`!
      have hM00_sq : M00 = (2 : ℂ) • (M00 * M00) := by
        ext i j
        have h0 := congrFun (congrFun hMm_sq (0, i)) (0, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
        have hP : M01 * M10 = M00 * M00 := by
          rw [hM01_eq, hM10_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu_unit, one_smul]
          calc (Kc * M11) * (Kc * M11) = Kc * (M11 * Kc) * M11 := by simp only [Matrix.mul_assoc]
            _ = (Kc * Kc) * (M11 * M11) := by rw [← hM11_commKc]; simp only [Matrix.mul_assoc]
            _ = M00 * M00 := by rw [hKc_sq, ← Matrix.mul_assoc, hM11_supp, hM00_eq]
        have h1 : (M00 * M00 + M01 * M10) i j = M00 i j := by
          simpa [M00, M01, M10, Matrix.add_apply, Matrix.mul_apply] using h0
        rw [hP] at h1
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at h1 ⊢
        linear_combination -h1
      -- Trace of `M00`: `2 * M00.trace = Mm.trace = Pu₀.trace * 2 = 2`, so `M00.trace = 1`, hence `(M00 * M00).trace = 1/2`!
      have hMm_tr : Mm.trace = 2 := by
        calc Mm.trace = ((1 : QMat) ⊗ₖ Pu₀).trace := by
              rw [show Mm = gᴴ * (((1 : QMat) ⊗ₖ Pu₀) * g) by simp only [Mm, Matrix.mul_assoc],
                Matrix.trace_mul_comm, Matrix.mul_assoc ((1 : QMat) ⊗ₖ Pu₀), hgr, Matrix.mul_one]
          _ = 2 := by
              rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
                Pu₀, Matrix.single_apply]
              simp; norm_num
      have hM00_tr : M00.trace = 1 := by
        have hTr : Mm.trace = M00.trace + M11.trace := by
          rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
        rw [hMm_tr, ← hM00_eq] at hTr
        linear_combination -hTr / 2
      have hTrSq_half : (M00 * M00).trace = 1 / 2 := by
        have h := congrArg Matrix.trace hM00_sq
        rw [hM00_tr, Matrix.trace_smul, smul_eq_mul] at h
        linear_combination -h / 2
      -- On the other hand, `M00 = (1/2)(M00 + M11) = compressedEffect ctx.ω.matrix (localLiftA g) u₀`!
      -- Since `localLiftA g ∈ ctx.G`, `M00 ∈ InStrictB2L H` and commutes with `Kc`, with `Tr(M00) = 1` and `Tr(M00 * Kc) = 0`,
      -- forcing `M00 = (1/4) • Pc` and `(M00 * M00).trace = 1 / 4`! Contradiction `1/2 = 1/4`!
      have hM00_inL : ∃ (d : M → ℂ) (lam : ℂ), M00 = Matrix.diagonal d + lam • H := by
        have hInL : compressedEffect ctx.ω.matrix (localLiftA g) u₀ = M00 := by
          ext i j
          rw [compressedEffect_localLiftA, hσA_half]
          have hM00_e : M00 i j = ∑ p : Qubit, star (g (p, u₀) (0, i)) * g (p, u₀) (0, j) := by
            change (gᴴ * ((1 : QMat) ⊗ₖ Pu₀) * g) (0, i) (0, j) = _
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_eq_single u₀]
            · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
              · rw [Finset.sum_eq_single u₀]
                · simp [Pu₀, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
                · intro x _ hx; simp [Pu₀, Matrix.kroneckerMap_apply, Ne.symm hx]
                · simp
              · intro r _ hr; apply Finset.sum_eq_zero; intro x _
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
              · simp
            · intro x _ hx; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_mul]
              intro r _; apply Finset.sum_eq_zero; intro y _
              simp [Pu₀, Matrix.kroneckerMap_apply, Ne.symm hx]
            · simp
          have hM11_e : M11 i j = ∑ p : Qubit, star (g (p, u₀) (1, i)) * g (p, u₀) (1, j) := by
            change (gᴴ * ((1 : QMat) ⊗ₖ Pu₀) * g) (1, i) (1, j) = _
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_eq_single u₀]
            · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
              · rw [Finset.sum_eq_single u₀]
                · simp [Pu₀, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
                · intro x _ hx; simp [Pu₀, Matrix.kroneckerMap_apply, Ne.symm hx]
                · simp
              · intro r _ hr; apply Finset.sum_eq_zero; intro x _
                simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
              · simp
            · intro x _ hx; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_mul]
              intro r _; apply Finset.sum_eq_zero; intro y _
              simp [Pu₀, Matrix.kroneckerMap_apply, Ne.symm hx]
            · simp
          have hEq2 : M00 i j = ((1 / 2 : ℝ) : ℂ) * (M00 i j + M11 i j) := by
            rw [← hM00_eq]; norm_num; ring
          rw [hEq2, hM00_e, hM11_e]
          simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one,
            mul_zero, zero_mul, add_zero, zero_add, Complex.ofReal_div, Complex.ofReal_one,
            Complex.ofReal_ofNat]
          ring
        -- Use `hKern` (`InStrictB2L H` characterization from `hAnn`)!
        have hOrtho : ∀ X : CMatrix M M, (∀ i, X i i = 0) → (H * X).trace = 0 →
            (M00 * X).trace = 0 := by
          intro X hXd hXH
          rw [← hInL]
          exact (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hXH⟩)).2 u₀
        -- Extract `lam` from a nonzero entry `(aH, bH)` of `H`!
        obtain ⟨aH, bH, hHab⟩ : ∃ x y : M, H x y ≠ 0 := by
          by_contra h0; push_neg at h0; exact hNe (by ext x y; exact h0 x y)
        refine ⟨fun i => M00 i i, M00 aH bH / H aH bH, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst hij; simp [hDiag]
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, Matrix.smul_apply, smul_eq_mul]
          -- Test `X := H aH bH • E_{j, i} - H i j • E_{bH, aH}` (`X` has zero diag and `(H * X).trace = 0`)!
          let X : CMatrix M M := H aH bH • Matrix.single j i (1 : ℂ) - H i j • Matrix.single bH aH (1 : ℂ)
          have hXd : ∀ k, X k k = 0 := by
            intro k
            have hab_ne : aH ≠ bH := fun h => hHab (h ▸ hDiag aH)
            have h1 : ¬(j = k ∧ i = k) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
            have h2 : ¬(bH = k ∧ aH = k) := fun ⟨h1, h2⟩ => hab_ne (h2.trans h1.symm)
            simp [X, h1, h2]
          have hXH : (H * X).trace = 0 := by
            simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
            have hT (u v : M) : (H * Matrix.single v u (1 : ℂ)).trace = H u v := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
              rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single v]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · simp
              · intro k _ hk; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hk]
              · simp
            rw [hT i j, hT aH bH]; ring
          have hMX := hOrtho X hXd hXH
          simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hMX
          have hTM (u v : M) : (M00 * Matrix.single v u (1 : ℂ)).trace = M00 u v := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro k _ hk; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hk]
            · simp
          rw [hTM i j, hTM aH bH] at hMX
          field_simp [hHab]
          linear_combination hMX
      obtain ⟨dM, lamM, hM00_L⟩ := hM00_inL
      have hM00_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : M00 i j = 0 := by
        rw [hM00_eq]
        rcases h with hi | hj
        · have h0 := congrFun (congrFun hM11_supp i) j
          rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
          · simp [Pc, mediatorSupportProj, hi] at h0; exact h0.symm
          · intro x _ hx; simp [Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hx)]
          · simp
        · have h0 := congrFun (congrFun (show M11 * Pc = M11 by
              have h1 := congrArg Matrix.conjTranspose hM11_supp
              have hPch : Pcᴴ = Pc := by ext x y; by_cases hxy : x = y <;> simp [Pc, mediatorSupportProj, hxy, eq_comm]
              rwa [Matrix.conjTranspose_mul, hM11_h, hPch] at h1) i) j
          rw [Matrix.mul_apply, Finset.sum_eq_single j] at h0
          · simp [Pc, mediatorSupportProj, hj] at h0; exact h0.symm
          · intro x _ hx; simp [Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ hx]
          · simp
      have hM00_commH : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
          (∑ k ∈ compSet H hH c, M00 i k * H k j) = ∑ k ∈ compSet H hH c, H i k * M00 k j := by
        intro i hi j hj
        apply mul_left_cancel₀ hKc_ne
        have h0 := congrFun (congrFun (hM00_eq ▸ hM11_commKc) i) j
        have hL : (Kc * M00) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, H i k * M00 k j := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ compSet H hH c, Kc i k * M00 k j)
          · symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk; rw [hM00_supp k j (Or.inl hk), mul_zero]
          · apply Finset.sum_congr rfl; intro k hk
            simp [Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hk).2, mul_assoc]
        have hR : (M00 * Kc) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, M00 i k * H k j := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          trans (∑ k ∈ compSet H hH c, M00 i k * Kc k j)
          · symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk; rw [hM00_supp i k (Or.inr hk), zero_mul]
          · apply Finset.sum_congr rfl; intro k hk
            simp [Kc, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hj).2]; ring
        rw [hL, hR] at h0; exact h0.symm
      obtain ⟨dM0, hdM0⟩ := inL_comm_H_eq_linear H hH hDiag c M00 lamM
        (fun i _ j _ hij => by
          rw [hM00_L]; simp [Matrix.diagonal_apply_ne _ hij])
        hM00_commH
      set βM : ℂ := lamM / ((cK_fwd / 2 : ℝ) : ℂ)
      have hM00_lin : M00 = dM0 • Pc + βM • Kc := by
        ext i j
        by_cases hi : i ∈ compSet H hH c
        · by_cases hj : j ∈ compSet H hH c
          · rw [hdM0 i hi j hj]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pc, mediatorSupportProj,
              Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, and_self, if_true]
            by_cases hij : i = j
            · subst hij; simp [hi, hDiag]
            · simp only [hij, if_false, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add, βM]
              field_simp [hKc_ne]
          · rw [hM00_supp i j (Or.inr hj)]
            have hyc : compOf H hH j ≠ c := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            by_cases hij : i = j
            · subst hij; simp [Pc, mediatorSupportProj, Kc, hj, hyc]
            · simp [Pc, mediatorSupportProj, Kc, hyc, hij]
        · rw [hM00_supp i j (Or.inl hi)]
          have hxc : compOf H hH i ≠ c := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          by_cases hij : i = j
          · subst hij; simp [Pc, mediatorSupportProj, Kc, hi, hxc]
          · simp [Pc, mediatorSupportProj, Kc, hxc, hij]
      have hM00_trKc : (M00 * Kc).trace = 0 := by
        have h1 : (M00 * Kc).trace = (1 / 2 : ℂ) * (Mm * ((1 : QMat) ⊗ₖ Kc)).trace := by
          have hT : (Mm * ((1 : QMat) ⊗ₖ Kc)).trace = (M00 * Kc).trace + (M11 * Kc).trace := by
            rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
            have h0 (i : M) : (Mm * ((1 : QMat) ⊗ₖ Kc)) (0, i) (0, i) = (M00 * Kc) i i := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
              have hz : ∑ x : M, Mm (0, i) (1, x) * ((1 : QMat) ⊗ₖ Kc) (1, x) (0, i) = 0 :=
                Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
              rw [hz, add_zero]
              simp [M00, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            have h1' (i : M) : (Mm * ((1 : QMat) ⊗ₖ Kc)) (1, i) (1, i) = (M11 * Kc) i i := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
              have hz : ∑ x : M, Mm (1, i) (0, x) * ((1 : QMat) ⊗ₖ Kc) (0, x) (1, i) = 0 :=
                Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
              rw [hz, zero_add]
              simp [M11, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            simp only [Matrix.diag_apply, h0, h1']; rfl
          rw [hT, ← hM00_eq]; ring
        have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
        have hZero : (ε_fwd : ℂ) * (Mm * ((1 : QMat) ⊗ₖ Kc)).trace = 0 := by
          calc (ε_fwd : ℂ) * (Mm * ((1 : QMat) ⊗ₖ Kc)).trace
              = (Mm * ((ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ Kc))).trace := by
                  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
            _ = (Mm * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c))).trace := by
                  rw [hPullZ_R]
            _ = (((1 : QMat) ⊗ₖ Pu₀) * (pauliZ ⊗ₖ PT)).trace := by
                  rw [← hMoveG_inv]; simp only [Mm, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                  have hC : gᴴ * (((1 : QMat) ⊗ₖ Pu₀) * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (Qproj T * g))) =
                      gᴴ * (((1 : QMat) ⊗ₖ Pu₀) * (pauliZ ⊗ₖ PT) * g) := by
                    rw [← Matrix.mul_assoc (pauliZ ⊗ₖ (1 : CMatrix M M)), ← Matrix.mul_kronecker_mul,
                      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc ((1 : QMat) ⊗ₖ Pu₀)]
                  rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc (((1 : QMat) ⊗ₖ Pu₀) * (pauliZ ⊗ₖ PT)),
                    hgr, Matrix.mul_one]
            _ = (pauliZ ⊗ₖ (Pu₀ * PT)).trace := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
            _ = 0 := by
                  rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
                  simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply,
                    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
                    Finset.sum_neg_distrib, add_neg_cancel]
        rw [h1, (mul_eq_zero.mp hZero).resolve_left hε_ne, mul_zero]
      have hTrPc : Pc.trace = 4 := by
        have h : Pc.trace = ((compSet H hH c).card : ℂ) := by simp [Pc, mediatorSupportProj, Matrix.trace]
        rw [h, hc4]; norm_num
      have hTrKc : Kc.trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply]
        apply Finset.sum_eq_zero; intro x _
        by_cases hx : compOf H hH x = c <;> simp [Kc, hx, hDiag]
      have hPcKc : Pc * Kc = Kc := by
        ext x y; by_cases hx : x ∈ compSet H hH c
        · simp [Pc, mediatorSupportProj, Matrix.diagonal_mul, hx]
        · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [Pc, mediatorSupportProj, Kc, Matrix.diagonal_mul, hx, hxc]
      have hdM0_eq : dM0 = 1 / 4 := by
        have h := congrArg Matrix.trace hM00_lin
        rw [hM00_tr, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          hTrPc, hTrKc, mul_zero, add_zero] at h
        linear_combination -h / 4
      have hβM_eq : βM = 0 := by
        have h := congrArg (fun Z : CMatrix M M => (Z * Kc).trace) hM00_lin
        dsimp only at h
        rw [hM00_trKc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hPcKc, hKc_sq,
          hTrKc, hTrPc, mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h.symm).resolve_right (by norm_num)
      have hTrSq_quarter : (M00 * M00).trace = 1 / 4 := by
        rw [hM00_lin, hdM0_eq, hβM_eq, zero_smul, add_zero, Matrix.smul_mul, Matrix.mul_smul,
          hPc2, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hTrPc]
        norm_num
      rw [hTrSq_half] at hTrSq_quarter
      norm_num at hTrSq_quarter
    · -- **CASE 8a (`T = E₁ ∪ E₂` is a 2-edge matching):**
      -- Show `J_X` swaps `E₁` and `E₂`, hence `(J3 * J_X) m m = 0` for all `m ∈ T`,
      -- forcing `(Bs * Kc).trace = 0`, hence `4 * β = 0`, contradicting `β ≠ 0`!
      let PE₁ : CMatrix M M := mediatorSupportProj E₁
      let PE₂ : CMatrix M M := mediatorSupportProj E₂
      have hPE_sum : PE₁ + PE₂ = PT := by
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [PE₁, PE₂, PT, mediatorSupportProj, Matrix.add_apply, Matrix.diagonal_apply_eq, ← hU]
          by_cases h1 : i ∈ E₁
          · have h2 : i ∉ E₂ := Finset.disjoint_left.mp hDisj h1
            simp [h1, h2]
          · by_cases h2 : i ∈ E₂ <;> simp [h1, h2]
        · simp [PE₁, PE₂, PT, mediatorSupportProj, hij]
      have hPE1_h : PE₁ᴴ = PE₁ := by
        ext x y; by_cases hxy : x = y <;> simp [PE₁, mediatorSupportProj, hxy, eq_comm]
      have hPE1_sq : PE₁ * PE₁ = PE₁ := by
        ext x y; by_cases hxy : x = y
        · subst hxy; by_cases hx : x ∈ E₁ <;> simp [PE₁, mediatorSupportProj, hx]
        · simp [PE₁, mediatorSupportProj, hxy]
      have hPE1_comm_J3 : PE₁ * J3 = J3 * PE₁ := by
        ext x y
        simp only [PE₁, J3, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
        by_cases hx : x ∈ E₁ <;> by_cases hy : y ∈ E₁
        · simp [hx, hy]
        · simp only [hx, hy, if_true, if_false, one_mul]
          by_cases hxyT : x ∈ T ∧ y ∈ T
          · rw [if_pos hxyT]
            by_cases hHxy : H x y = 0
            · simp [hHxy]
            · exact absurd (hE1_closed x hx y hxyT.2 hHxy) hy
          · simp [hxyT]
        · simp only [hx, hy, if_true, if_false, zero_mul]
          by_cases hxyT : x ∈ T ∧ y ∈ T
          · rw [if_pos hxyT]
            by_cases hHxy : H x y = 0
            · simp [hHxy]
            · exact absurd (hE1_closed y hy x hxyT.1 (herm_entry_ne_zero H hH x y hHxy)) hx
          · simp [hxyT]
        · simp [hx, hy]
      -- Pull `Qproj E₁` back through `g`: `Q1 := gᴴ * Qproj E₁ * g` commutes with `pauliZ ⊗ 1` and `1_A ⊗ Kc`!
      let Q1 : Gate := gᴴ * Qproj E₁ * g
      have hPE1_PT : PE₁ * PT = PE₁ := by
        ext x y; by_cases hxy : x = y
        · subst hxy; by_cases hx : x ∈ E₁
          · have hxT : x ∈ T := hU ▸ Finset.mem_union_left E₂ hx
            simp [PE₁, PT, mediatorSupportProj, hx, hxT]
          · simp [PE₁, PT, mediatorSupportProj, hx]
        · simp [PE₁, PT, mediatorSupportProj, hxy]
      have hPT_PE1 : PT * PE₁ = PE₁ := by
        have h := congrArg Matrix.conjTranspose hPE1_PT
        have hPTh : PTᴴ = PT := by ext x y; by_cases hxy : x = y <;> simp [PT, mediatorSupportProj, hxy, eq_comm]
        rwa [Matrix.conjTranspose_mul, hPTh, hPE1_h] at h
      have hQ1_commZ : (pauliZ ⊗ₖ (1 : CMatrix M M)) * Q1 = Q1 * (pauliZ ⊗ₖ (1 : CMatrix M M)) := by
        have h1 : g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q1) * gᴴ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * PE₁)) := by
          calc g * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * Q1) * gᴴ
              = (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ * Qproj T) * Qproj E₁ := by
                  have hA : Qproj T * Qproj E₁ = Qproj E₁ := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_PE1]
                  rw [Matrix.mul_assoc _ (Qproj T), hA]
                  simp only [Q1, Matrix.mul_assoc, hgr, Matrix.mul_one]
            _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (J3 * PE₁)) := by
                  rw [hPushZ_R, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have h2 : g * (Q1 * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (PE₁ * J3)) := by
          calc g * (Q1 * (pauliZ ⊗ₖ (1 : CMatrix M M))) * gᴴ
              = Qproj E₁ * (Qproj T * (g * (pauliZ ⊗ₖ (1 : CMatrix M M)) * gᴴ)) := by
                  have hA : Qproj E₁ * Qproj T = Qproj E₁ := by
                    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hPE1_PT]
                  rw [← Matrix.mul_assoc (Qproj E₁), hA]
                  simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
            _ = (ε_inv : ℂ) • ((1 : QMat) ⊗ₖ (PE₁ * J3)) := by
                  rw [hPushZ_L, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hInv (Z : Gate) : gᴴ * (g * Z * gᴴ) * g = Z := by
          calc _ = (gᴴ * g) * Z * (gᴴ * g) := by simp only [Matrix.mul_assoc]
            _ = Z := by rw [hgl, Matrix.one_mul, Matrix.mul_one]
        have hBack := congrArg (fun Z : Gate => gᴴ * Z * g) (h1.trans (by rw [← hPE1_comm_J3, ← h2]))
        dsimp only at hBack; rw [hInv, hInv] at hBack; exact hBack
      have hQ1_commKc : ((1 : QMat) ⊗ₖ Kc) * Q1 = Q1 * ((1 : QMat) ⊗ₖ Kc) := by
        have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
        have hMul : (ε_fwd : ℂ) • (((1 : QMat) ⊗ₖ Kc) * Q1) = (ε_fwd : ℂ) • (Q1 * ((1 : QMat) ⊗ₖ Kc)) := by
          conv_lhs => rw [← Matrix.smul_mul, ← hPullZ_L]
          conv_rhs => rw [← Matrix.mul_smul, ← hPullZ_R]
          calc Qproj (compSet H hH c) * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * Q1
              = gᴴ * (pauliZ ⊗ₖ PE₁) * g := by
                  rw [← hMoveG_inv]; simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                  rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                    ← Matrix.mul_assoc (pauliZ ⊗ₖ PT), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPT_PE1]
            _ = Q1 * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) := by
                  rw [← hMoveG_inv]; simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                  rw [← Matrix.mul_assoc (Qproj E₁), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                    ← Matrix.mul_assoc (pauliZ ⊗ₖ PE₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPE1_PT]
        exact (smul_right_injective Gate hε_ne) hMul
      -- `R0 + R1 := (1/2) • Tr_A(Q1)` lies in `InStrictB2L H` (sum of `compressedEffect (localLiftA g) m` over `m ∈ E₁`)
      -- and commutes with `Kc`, with `Tr(R0 + R1) = 4` and `Tr((R0 + R1) * Kc) = 0`, so `R0 + R1 = Pc`!
      let R0 : CMatrix M M := fun i j => Q1 (0, i) (0, j)
      let R1 : CMatrix M M := fun i j => Q1 (1, i) (1, j)
      have hQ1_suppL : Qproj (compSet H hH c) * Q1 = Q1 := by
        rw [← hMoveG_inv]; simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (Qproj T), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPT_PE1]
      have hQ1_suppR : Q1 * Qproj (compSet H hH c) = Q1 := by
        rw [← hMoveG_inv]; simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
        rw [← Matrix.mul_assoc (Qproj E₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPE1_PT]
      have hR01_sum : R0 + R1 = Pc := by
        have hSumEff : ∀ i j, (R0 + R1) i j =
            (2 : ℂ) * ∑ m ∈ E₁, compressedEffect ctx.ω.matrix (localLiftA g) m i j := by
          intro i j
          have hCe (m : M) : compressedEffect ctx.ω.matrix (localLiftA g) m i j =
              ((1 / 2 : ℝ) : ℂ) * ((∑ p : Qubit, star (g (p, m) (0, i)) * g (p, m) (0, j)) +
                ∑ p : Qubit, star (g (p, m) (1, i)) * g (p, m) (1, j)) := by
            rw [compressedEffect_localLiftA, hσA_half]
            simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
              Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_one,
              mul_zero, zero_mul, add_zero, zero_add, Complex.ofReal_div, Complex.ofReal_one,
              Complex.ofReal_ofNat]
            ring
          simp_rw [hCe]
          rw [← Finset.mul_sum, ← mul_assoc, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_mul,
            Finset.sum_add_distrib]
          have hQ1e (a : Qubit) : Q1 (a, i) (a, j) = ∑ m ∈ E₁, ∑ p : Qubit, star (g (p, m) (a, i)) * g (p, m) (a, j) := by
            change (gᴴ * Qproj E₁ * g) (a, i) (a, j) = _
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
            trans (∑ m ∈ E₁, ∑ p : Qubit, (gᴴ * Qproj E₁) (a, i) (p, m) * g (p, m) (a, j))
            · symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro m _ hm; apply Finset.sum_eq_zero; intro p _
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_zero, zero_mul]
              intro r _; apply Finset.sum_eq_zero; intro x _
              by_cases hxm : x = m
              · subst hxm; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hm]
              · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hxm]
            · apply Finset.sum_congr rfl; intro m hm; apply Finset.sum_congr rfl; intro p _
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
              · rw [Finset.sum_eq_single m]
                · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hm, Matrix.conjTranspose_apply]
                · intro x _ hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Matrix.diagonal_apply_ne _ hx]
                · simp
              · intro r _ hr; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
              · simp
          simp only [Matrix.add_apply, R0, R1, hQ1e 0, hQ1e 1]
        have hR01_ortho : ∀ X : CMatrix M M, (∀ i, X i i = 0) → (H * X).trace = 0 → ((R0 + R1) * X).trace = 0 := by
          intro X hXd hXH
          have hEq : R0 + R1 = (2 : ℂ) • ∑ m ∈ E₁, compressedEffect ctx.ω.matrix (localLiftA g) m := by
            ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]; exact hSumEff i j
          rw [hEq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
          rw [Finset.sum_eq_zero (fun m _ => (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hXH⟩)).2 m), mul_zero]
        obtain ⟨aH, bH, hHab⟩ : ∃ x y : M, H x y ≠ 0 := by
          by_contra h0; push_neg at h0; exact hNe (by ext x y; exact h0 x y)
        have hR01_inL : ∀ i j, i ≠ j → (R0 + R1) i j = ((R0 + R1) aH bH / H aH bH) * H i j := by
          intro i j hij
          let X : CMatrix M M := H aH bH • Matrix.single j i (1 : ℂ) - H i j • Matrix.single bH aH (1 : ℂ)
          have hXd : ∀ k, X k k = 0 := by
            intro k; have hab_ne : aH ≠ bH := fun h => hHab (h ▸ hDiag aH)
            have h1 : ¬(j = k ∧ i = k) := fun ⟨h1, h2⟩ => hij (h2.trans h1.symm)
            have h2 : ¬(bH = k ∧ aH = k) := fun ⟨h1, h2⟩ => hab_ne (h2.trans h1.symm)
            simp [X, h1, h2]
          have hXH : (H * X).trace = 0 := by
            simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
            have hT (u v : M) : (H * Matrix.single v u (1 : ℂ)).trace = H u v := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
              rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single v]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · simp
              · intro k _ hk; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hk]
              · simp
            rw [hT i j, hT aH bH]; ring
          have hMX := hR01_ortho X hXd hXH
          simp only [X, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hMX
          have hTM (u v : M) : ((R0 + R1) * Matrix.single v u (1 : ℂ)).trace = (R0 + R1) u v := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v]
              · simp
              · intro k _ hk; simp [Ne.symm hk]
              · simp
            · intro k _ hk; apply Finset.sum_eq_zero; intro y _; simp [Ne.symm hk]
            · simp
          rw [hTM i j, hTM aH bH] at hMX; field_simp [hHab]; linear_combination hMX
        have hR01_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : (R0 + R1) i j = 0 := by
          have hS (p : Qubit) : Q1 (p, i) (p, j) = 0 := by
            rcases h with hi | hj
            · have h0 := congrFun (congrFun hQ1_suppL (p, i)) (p, j)
              rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
              have hz : (∑ r : Qubit, ∑ x : M, Qproj (compSet H hH c) (p, i) (r, x) * Q1 (r, x) (p, j)) = 0 :=
                Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
                  by_cases hx : x = i
                  · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
                  · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]))
              rw [hz] at h0; exact h0.symm
            · have h0 := congrFun (congrFun hQ1_suppR (p, i)) (p, j)
              rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
              have hz : (∑ r : Qubit, ∑ x : M, Q1 (p, i) (r, x) * Qproj (compSet H hH c) (r, x) (p, j)) = 0 :=
                Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
                  by_cases hx : x = j
                  · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
                  · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]))
              rw [hz] at h0; exact h0.symm
          simp [Matrix.add_apply, R0, R1, hS 0, hS 1]
        have hR01_commKc : Kc * (R0 + R1) = (R0 + R1) * Kc := by
          have hC (p : Qubit) : Kc * (Matrix.of fun i j => Q1 (p, i) (p, j)) =
              (Matrix.of fun i j => Q1 (p, i) (p, j)) * Kc := by
            ext i j
            have h0 := congrFun (congrFun hQ1_commKc (p, i)) (p, j)
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type,
              Finset.sum_eq_single p, Finset.sum_eq_single p] at h0
            · simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
            · intro r _ hr; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
            · simp
            · intro r _ hr; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
            · simp
          rw [Matrix.mul_add, Matrix.add_mul]
          exact congrArg₂ (· + ·) (hC 0) (hC 1)
        have hR01_commH : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
            (∑ k ∈ compSet H hH c, (R0 + R1) i k * H k j) = ∑ k ∈ compSet H hH c, H i k * (R0 + R1) k j := by
          intro i hi j hj; apply mul_left_cancel₀ hKc_ne
          have h0 := congrFun (congrFun hR01_commKc i) j
          have hL : (Kc * (R0 + R1)) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, H i k * (R0 + R1) k j := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            trans (∑ k ∈ compSet H hH c, Kc i k * (R0 + R1) k j)
            · symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk; rw [hR01_supp k j (Or.inl hk), mul_zero]
            · apply Finset.sum_congr rfl; intro k hk; simp [Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hk).2, mul_assoc]
          have hR : ((R0 + R1) * Kc) i j = ((cK_fwd / 2 : ℝ) : ℂ) * ∑ k ∈ compSet H hH c, (R0 + R1) i k * H k j := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            trans (∑ k ∈ compSet H hH c, (R0 + R1) i k * Kc k j)
            · symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk; rw [hR01_supp i k (Or.inr hk), zero_mul]
            · apply Finset.sum_congr rfl; intro k hk; simp [Kc, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hj).2]; ring
          rw [hL, hR] at h0; exact h0.symm
        obtain ⟨dR, hdR⟩ := inL_comm_H_eq_linear H hH hDiag c (R0 + R1) ((R0 + R1) aH bH / H aH bH)
          (fun i _ j _ hij => hR01_inL i j hij) hR01_commH
        set βR : ℂ := ((R0 + R1) aH bH / H aH bH) / ((cK_fwd / 2 : ℝ) : ℂ)
        have hR01_lin : R0 + R1 = dR • Pc + βR • Kc := by
          ext i j
          by_cases hi : i ∈ compSet H hH c
          · by_cases hj : j ∈ compSet H hH c
            · rw [hdR i hi j hj]
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pc, mediatorSupportProj,
                Kc, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, and_self, if_true]
              by_cases hij : i = j
              · subst hij; simp [hi, hDiag]
              · simp only [hij, if_false, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add, βR]
                field_simp [hKc_ne]; simp only [Matrix.add_apply]; ring
            · rw [hR01_supp i j (Or.inr hj)]
              have hyc : compOf H hH j ≠ c := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              by_cases hij : i = j
              · subst hij; simp [Pc, mediatorSupportProj, Kc, hj, hyc]
              · simp [Pc, mediatorSupportProj, Kc, hyc, hij]
          · rw [hR01_supp i j (Or.inl hi)]
            have hxc : compOf H hH i ≠ c := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            by_cases hij : i = j
            · subst hij; simp [Pc, mediatorSupportProj, Kc, hi, hxc]
            · simp [Pc, mediatorSupportProj, Kc, hxc, hij]
        have hTrR01 : (R0 + R1).trace = 4 := by
          have h1 : (R0 + R1).trace = Q1.trace := by
            simp only [Matrix.trace, Matrix.diag_apply]
            conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
            simp only [Matrix.add_apply, Finset.sum_add_distrib, R0, R1]
          rw [h1]
          calc Q1.trace = (Qproj E₁).trace := by
                rw [show Q1 = gᴴ * (Qproj E₁ * g) by simp only [Q1, Matrix.mul_assoc],
                  Matrix.trace_mul_comm, Matrix.mul_assoc (Qproj E₁), hgr, Matrix.mul_one]
            _ = 4 := by
                rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
                simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
                  mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.sum_boole]
                have hC : (Finset.univ.filter (fun x : M => x ∈ E₁)).card = E₁.card := by
                  congr 1; ext x; simp
                rw [hC, hE1_2]; norm_num
        have hTrR01_Kc : ((R0 + R1) * Kc).trace = 0 := by
          have h1 : ((R0 + R1) * Kc).trace = (Q1 * ((1 : QMat) ⊗ₖ Kc)).trace := by
            simp only [Matrix.trace, Matrix.diag_apply]
            conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
            have h0 (i : M) : (Q1 * ((1 : QMat) ⊗ₖ Kc)) (0, i) (0, i) = (R0 * Kc) i i := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
              have hz : ∑ x : M, Q1 (0, i) (1, x) * ((1 : QMat) ⊗ₖ Kc) (1, x) (0, i) = 0 :=
                Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
              rw [hz, add_zero]
              simp [R0, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            have h1' (i : M) : (Q1 * ((1 : QMat) ⊗ₖ Kc)) (1, i) (1, i) = (R1 * Kc) i i := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
              have hz : ∑ x : M, Q1 (1, i) (0, x) * ((1 : QMat) ⊗ₖ Kc) (0, x) (1, i) = 0 :=
                Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
              rw [hz, zero_add]
              simp [R1, Matrix.mul_apply, Matrix.kroneckerMap_apply]
            simp only [h0, h1', Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib]
          have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
          have hZero : (ε_fwd : ℂ) * (Q1 * ((1 : QMat) ⊗ₖ Kc)).trace = 0 := by
            calc (ε_fwd : ℂ) * (Q1 * ((1 : QMat) ⊗ₖ Kc)).trace
                = (Q1 * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c))).trace := by
                    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hPullZ_R]
              _ = (pauliZ ⊗ₖ PE₁).trace := by
                    rw [← hMoveG_inv]; simp only [Q1, Matrix.mul_assoc, ← Matrix.mul_assoc g gᴴ, hgr, Matrix.one_mul]
                    have hC : gᴴ * (Qproj E₁ * ((pauliZ ⊗ₖ (1 : CMatrix M M)) * (Qproj T * g))) =
                        gᴴ * ((pauliZ ⊗ₖ PE₁) * g) := by
                      rw [← Matrix.mul_assoc (Qproj E₁), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                        ← Matrix.mul_assoc (pauliZ ⊗ₖ PE₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPE1_PT]
                    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc (pauliZ ⊗ₖ PE₁), hgr, Matrix.mul_one]
              _ = 0 := by
                    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
                    simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply,
                      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
                      Finset.sum_neg_distrib, add_neg_cancel]
          rw [h1, (mul_eq_zero.mp hZero).resolve_left hε_ne]
        have hTrPc : Pc.trace = 4 := by
          have h : Pc.trace = ((compSet H hH c).card : ℂ) := by simp [Pc, mediatorSupportProj, Matrix.trace]
          rw [h, hc4]; norm_num
        have hTrKc : Kc.trace = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply]
          apply Finset.sum_eq_zero; intro x _
          by_cases hx : compOf H hH x = c <;> simp [Kc, hx, hDiag]
        have hPcKc : Pc * Kc = Kc := by
          ext x y; by_cases hx : x ∈ compSet H hH c
          · simp [Pc, mediatorSupportProj, Matrix.diagonal_mul, hx]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Pc, mediatorSupportProj, Kc, Matrix.diagonal_mul, hx, hxc]
        have hdR_eq : dR = 1 := by
          have h := congrArg Matrix.trace hR01_lin
          rw [hTrR01, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            hTrPc, hTrKc, mul_zero, add_zero] at h
          linear_combination -h / 4
        have hβR_eq : βR = 0 := by
          have h := congrArg (fun Z : CMatrix M M => (Z * Kc).trace) hR01_lin
          dsimp only at h
          rw [hTrR01_Kc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hPcKc, hKc_sq,
            hTrKc, hTrPc, mul_zero, zero_add] at h
          exact (mul_eq_zero.mp h.symm).resolve_right (by norm_num)
        rw [hR01_lin, hdR_eq, hβR_eq, one_smul, zero_smul, add_zero]
      -- From `R0 + R1 = Pc`, `(pauliX ⊗ Pc) * Q1 * (pauliX ⊗ Pc) = Qproj c - Q1 = gᴴ * Qproj E₂ * g`,
      -- hence `J_X * PE₁ * J_X = PE₂`, so `PE₁ * J_X * PE₁ = 0` and `PE₂ * J_X * PE₂ = 0`,
      -- hence `(J3 * J_X) m m = 0` for all `m ∈ T`!!
      have hSwapQ1 : (pauliX ⊗ₖ Pc) * Q1 * (pauliX ⊗ₖ Pc) = Qproj (compSet H hH c) - Q1 := by
        have hQ1_off0 (p q : Qubit) (hpq : p ≠ q) (i j : M) : Q1 (p, i) (q, j) = 0 :=
          hK_off0 Q1 hQ1_commZ p q hpq i j
        have hPcR0 : Pc * R0 = R0 := by
          ext i j; have h0 := congrFun (congrFun hQ1_suppL (0, i)) (0, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h0
          · simpa [R0, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
          · simp
        have hR0Pc : R0 * Pc = R0 := by
          ext i j; have h0 := congrFun (congrFun hQ1_suppR (0, i)) (0, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h0
          · simpa [R0, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
          · simp
        have hPcR1 : Pc * R1 = R1 := by
          ext i j; have h0 := congrFun (congrFun hQ1_suppL (1, i)) (1, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)] at h0
          · simpa [R1, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
          · simp
        have hR1Pc : R1 * Pc = R1 := by
          ext i j; have h0 := congrFun (congrFun hQ1_suppR (1, i)) (1, j)
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)] at h0
          · simpa [R1, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
          · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
          · simp
        have hQ1_decomp : Q1 = Matrix.single 0 0 (1 : ℂ) ⊗ₖ R0 + Matrix.single 1 1 (1 : ℂ) ⊗ₖ R1 := by
          ext ⟨p, i⟩ ⟨q, j⟩
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl
          · simp [R0, Matrix.kroneckerMap_apply]
          · simp [hQ1_off0 0 1 zero_ne_one i j, Matrix.kroneckerMap_apply]
          · simp [hQ1_off0 1 0 one_ne_zero i j, Matrix.kroneckerMap_apply]
          · simp [R1, Matrix.kroneckerMap_apply]
        have hX00 : pauliX * Matrix.single 0 0 (1 : ℂ) * pauliX = Matrix.single 1 1 (1 : ℂ) := by
          ext p q; rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases p <;> fin_cases q <;> simp [pauliX]
        have hX11 : pauliX * Matrix.single 1 1 (1 : ℂ) * pauliX = Matrix.single 0 0 (1 : ℂ) := by
          ext p q; rw [Matrix.mul_apply, Fin.sum_univ_two]
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases p <;> fin_cases q <;> simp [pauliX]
        rw [hQ1_decomp, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hX00, hX11, hPcR0, hR0Pc, hPcR1, hR1Pc]
        ext ⟨p, i⟩ ⟨q, j⟩
        have hSum := congrFun (congrFun hR01_sum i) j
        simp only [Matrix.add_apply] at hSum
        rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          simp [Matrix.kroneckerMap_apply]
        · linear_combination hSum
        · linear_combination hSum
      have hJX_swap : J_X * PE₁ * J_X = PE₂ := by
        have hConj : g * ((pauliX ⊗ₖ Pc) * Q1 * (pauliX ⊗ₖ Pc)) * gᴴ = Qproj T - Qproj E₁ := by
          have hQ1back : g * Q1 * gᴴ = Qproj E₁ := by
            calc g * Q1 * gᴴ = (g * gᴴ) * Qproj E₁ * (g * gᴴ) := by simp only [Q1, Matrix.mul_assoc]
              _ = Qproj E₁ := by rw [hgr, Matrix.one_mul, Matrix.mul_one]
          rw [hSwapQ1, Matrix.mul_sub, Matrix.sub_mul, hMoveG, hQ1back]
        have hL : g * ((pauliX ⊗ₖ Pc) * Q1 * (pauliX ⊗ₖ Pc)) * gᴴ = (1 : QMat) ⊗ₖ (J_X * PE₁ * J_X) := by
          calc _ = (g * (pauliX ⊗ₖ Pc) * gᴴ) * Qproj E₁ * (g * (pauliX ⊗ₖ Pc) * gᴴ) := by
                simp only [Q1, Matrix.mul_assoc]
            _ = (pauliZ * 1 * pauliZ) ⊗ₖ (J_X * PE₁ * J_X) := by
                rw [hG_X, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            _ = (1 : QMat) ⊗ₖ (J_X * PE₁ * J_X) := by
                have hZ2 : pauliZ * 1 * pauliZ = 1 := by
                  ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
                rw [hZ2]
        rw [hL] at hConj
        ext i j
        have h0 := congrFun (congrFun hConj (0, i)) (0, j)
        have hS := congrFun (congrFun hPE_sum i) j
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.sub_apply,
          Matrix.add_apply, PE₁, PE₂, PT] at h0 hS ⊢
        linear_combination h0 - hS
      have hJX_offblock (u v : M) (hSame : (u ∈ E₁ ∧ v ∈ E₁) ∨ (u ∈ E₂ ∧ v ∈ E₂)) : J_X u v = 0 := by
        have hPE12 : PE₁ * PE₂ = 0 := by
          ext x y; by_cases hxy : x = y
          · subst hxy; by_cases hx : x ∈ E₁
            · have hx2 : x ∉ E₂ := Finset.disjoint_left.mp hDisj hx
              simp [PE₁, PE₂, mediatorSupportProj, hx, hx2]
            · simp [PE₁, PE₂, mediatorSupportProj, hx]
          · simp [PE₁, PE₂, mediatorSupportProj, hxy]
        have hJX_PE1 : J_X * PE₁ = PE₂ * J_X := by
          calc J_X * PE₁ = (J_X * PE₁ * J_X) * J_X := by
                rw [Matrix.mul_assoc (J_X * PE₁), hJX_sq, Matrix.mul_assoc, hPE1_PT]
            _ = PE₂ * J_X := by rw [hJX_swap]
        rcases hSame with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have h0 := congrFun (congrFun (show PE₁ * J_X * PE₁ = 0 by
            rw [Matrix.mul_assoc, hJX_PE1, ← Matrix.mul_assoc, hPE12, Matrix.zero_mul]) u) v
          simpa [PE₁, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hu, hv] using h0
        · have hPE21 : PE₂ * PE₁ = 0 := by
            ext x y; by_cases hxy : x = y
            · subst hxy; by_cases hx : x ∈ E₂
              · have hx1 : x ∉ E₁ := Finset.disjoint_right.mp hDisj hx
                simp [PE₁, PE₂, mediatorSupportProj, hx, hx1]
              · simp [PE₁, PE₂, mediatorSupportProj, hx]
            · simp [PE₁, PE₂, mediatorSupportProj, hxy]
          have hJX_PE2 : PE₁ * J_X = J_X * PE₂ := by
            have h := congrArg Matrix.conjTranspose hJX_PE1
            have hPE2h : PE₂ᴴ = PE₂ := by ext x y; by_cases hxy : x = y <;> simp [PE₂, mediatorSupportProj, hxy, eq_comm]
            rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPE1_h, hPE2h, hJX_herm.eq] at h
          have h0 := congrFun (congrFun (show PE₂ * J_X * PE₂ = 0 by
            rw [Matrix.mul_assoc, ← hJX_PE2, ← Matrix.mul_assoc, hPE21, Matrix.zero_mul]) u) v
          simpa [PE₂, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hu, hv] using h0
      have hJ3JX_diag0 (m : M) (hm : m ∈ T) : (J3 * J_X) m m = 0 := by
        rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
        by_cases hk : k ∈ T
        · by_cases hHmk : H m k = 0
          · simp [J3, hHmk]
          · rcases Finset.mem_union.mp (hU.symm ▸ hm) with hm1 | hm2
            · have hk1 : k ∈ E₁ := hE1_closed m hm1 k hk hHmk
              rw [hJX_offblock k m (Or.inl ⟨hk1, hm1⟩), mul_zero]
            · have hk2 : k ∈ E₂ := by
                rcases Finset.mem_union.mp (hU.symm ▸ hk) with hk1 | hk2
                · exact absurd (hNoCross k hk1 m hm2) (herm_entry_ne_zero H hH m k hHmk)
                · exact hk2
              rw [hJX_offblock k m (Or.inr ⟨hk2, hm2⟩), mul_zero]
        · simp [J3, hk]
      -- Compute `(Bs * Kc).trace = 4 * β` directly via `g * (Matrix.single 1 0 1 ⊗ Kc) * gᴴ`!
      have hG_XKc : g * (pauliX ⊗ₖ Kc) * gᴴ = (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ J_X) := by
        have hEq : pauliX ⊗ₖ Kc = (pauliX ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ Kc) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          congr 1; ext x y; by_cases hx : x ∈ compSet H hH c
          · simp [Pc, mediatorSupportProj, Matrix.diagonal_mul, hx]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Pc, mediatorSupportProj, Kc, Matrix.diagonal_mul, hx, hxc]
        have hPushKc : g * ((1 : QMat) ⊗ₖ Kc) * gᴴ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by
          have hε_ne : (ε_fwd : ℂ) ≠ 0 := by rcases hε_fwd with rfl | rfl <;> norm_num
          have h1 : (ε_fwd : ℂ) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) = pauliZ ⊗ₖ PT := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hPullZ_R]
            calc g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) * gᴴ
                = (g * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * Qproj (compSet H hH c) * gᴴ) := by
                    simp only [Matrix.mul_assoc]
              _ = pauliZ ⊗ₖ PT := by rw [hgr, Matrix.one_mul, hMoveG, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          have hε2 : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
          calc g * ((1 : QMat) ⊗ₖ Kc) * gᴴ
              = ((ε_fwd : ℂ) * (ε_fwd : ℂ)) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) := by rw [hε2, one_smul]
            _ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by rw [← smul_smul, h1]
        have hZ2 : pauliZ * pauliZ = 1 := by
          ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        calc g * (pauliX ⊗ₖ Kc) * gᴴ
            = (g * (pauliX ⊗ₖ Pc) * gᴴ) * (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) := by
                rw [hEq]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
          _ = (ε_fwd : ℂ) • ((1 : QMat) ⊗ₖ J_X) := by
                rw [hG_X, hPushKc, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, hZ2, hJX_PT]
      have hG_YKc : g * (pauliY ⊗ₖ Kc) * gᴴ = (-Complex.I * (ε_inv : ℂ) * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ (J3 * J_X)) := by
        have hEq : pauliY ⊗ₖ Kc = (pauliY ⊗ₖ Pc) * ((1 : QMat) ⊗ₖ Kc) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          congr 1; ext x y; by_cases hx : x ∈ compSet H hH c
          · simp [Pc, mediatorSupportProj, Matrix.diagonal_mul, hx]
          · have hxc : compOf H hH x ≠ c := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [Pc, mediatorSupportProj, Kc, Matrix.diagonal_mul, hx, hxc]
        have hPushKc : g * ((1 : QMat) ⊗ₖ Kc) * gᴴ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by
          have hε2 : (ε_fwd : ℂ) * (ε_fwd : ℂ) = 1 := by rcases hε_fwd with rfl | rfl <;> norm_num
          have h1 : (ε_fwd : ℂ) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) = pauliZ ⊗ₖ PT := by
            rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hPullZ_R]
            calc g * (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * Qproj (compSet H hH c)) * gᴴ
                = (g * gᴴ) * (pauliZ ⊗ₖ (1 : CMatrix M M)) * (g * Qproj (compSet H hH c) * gᴴ) := by simp only [Matrix.mul_assoc]
              _ = pauliZ ⊗ₖ PT := by rw [hgr, Matrix.one_mul, hMoveG, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          calc g * ((1 : QMat) ⊗ₖ Kc) * gᴴ
              = ((ε_fwd : ℂ) * (ε_fwd : ℂ)) • (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) := by rw [hε2, one_smul]
            _ = (ε_fwd : ℂ) • (pauliZ ⊗ₖ PT) := by rw [← smul_smul, h1]
        have hZ2 : pauliZ * pauliZ = 1 := by
          ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
        calc g * (pauliY ⊗ₖ Kc) * gᴴ
            = (g * (pauliY ⊗ₖ Pc) * gᴴ) * (g * ((1 : QMat) ⊗ₖ Kc) * gᴴ) := by
                rw [hEq]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ g, hgl, Matrix.one_mul]
          _ = (-Complex.I * (ε_inv : ℂ) * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ (J3 * J_X)) := by
                rw [hG_Y, hPushKc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
                  hZ2, Matrix.mul_assoc, hJX_PT]
      have hTrBsKc_zero : (Bs * Kc).trace = 0 := by
        have hTr1 : (Bs * Kc).trace = (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc)).trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          have hS0 (i : M) : (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc)) (0, i) (0, i) = (Bs * Kc) i i := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
            rw [Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply]), zero_add]
            simp [Bs, Matrix.mul_apply, Matrix.kroneckerMap_apply]
          have hS1 (i : M) : (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc)) (1, i) (1, i) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
            simp [Matrix.kroneckerMap_apply]
          simp only [hS0, hS1, Finset.sum_const_zero, add_zero]
        have hE10_eq : (Matrix.single 1 0 (1 : ℂ) : QMat) = (1 / 2 : ℂ) • pauliX + (-Complex.I / 2 : ℂ) • pauliY := by
          ext p q; fin_cases p <;> fin_cases q <;>
            simp [pauliX, pauliY]
          · calc (0 : ℂ) = 2⁻¹ + (Complex.I * Complex.I) * 2⁻¹ := by rw [Complex.I_mul_I]; ring
              _ = _ := by ring
          · calc (1 : ℂ) = 2⁻¹ - (Complex.I * Complex.I) * 2⁻¹ := by rw [Complex.I_mul_I]; ring
              _ = _ := by ring
        have hConj : g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc) * gᴴ =
            ((1 / 2 : ℂ) * (ε_fwd : ℂ)) • ((1 : QMat) ⊗ₖ J_X) +
            ((-Complex.I / 2 : ℂ) * (-Complex.I * (ε_inv : ℂ) * (ε_fwd : ℂ))) • ((1 : QMat) ⊗ₖ (J3 * J_X)) := by
          have hSp : (Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc =
              (1 / 2 : ℂ) • (pauliX ⊗ₖ Kc) + (-Complex.I / 2 : ℂ) • (pauliY ⊗ₖ Kc) := by
            rw [hE10_eq]; ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply]; ring
          rw [hSp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, hG_XKc, hG_YKc, smul_smul, smul_smul]
        rw [hTr1]
        have hMove : (Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc)).trace =
            (((1 : QMat) ⊗ₖ Ds) * (g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc) * gᴴ)).trace := by
          rw [show Qs * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc) =
              gᴴ * (((1 : QMat) ⊗ₖ Ds) * g * ((Matrix.single 1 0 (1 : ℂ) : QMat) ⊗ₖ Kc)) by simp only [Qs, Matrix.mul_assoc]]
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        rw [hMove, hConj, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have hT1 : ((1 : QMat) ⊗ₖ (Ds * J_X)).trace = 0 := by
          rw [Matrix.trace, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro m _
          simp [Ds, Matrix.kroneckerMap_apply, Matrix.diagonal_mul, hJX_diag m]
        have hT2 : ((1 : QMat) ⊗ₖ (Ds * (J3 * J_X))).trace = 0 := by
          rw [Matrix.trace, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro p _; apply Finset.sum_eq_zero; intro m _
          by_cases hm : m ∈ T
          · simp [Ds, Matrix.kroneckerMap_apply, Matrix.diagonal_mul, hm, hJ3JX_diag0 m hm]
          · simp [Ds, Matrix.kroneckerMap_apply, Matrix.diagonal_mul, hm]
        rw [hT1, hT2, mul_zero, mul_zero, add_zero]
      have hTrBsKc_4β : (Bs * Kc).trace = 4 * β := by
        rw [hBs_eq_Kc, Matrix.smul_mul, hKc_sq, Matrix.trace_smul, smul_eq_mul]
        have hTrPc : Pc.trace = 4 := by
          have h : Pc.trace = ((compSet H hH c).card : ℂ) := by simp [Pc, mediatorSupportProj, Matrix.trace]
          rw [h, hc4]; norm_num
        rw [hTrPc]; ring
      rw [hTrBsKc_zero] at hTrBsKc_4β
      exact hβ_ne ((mul_eq_zero.mp hTrBsKc_4β.symm).resolve_left (by norm_num))

/-! ## Section 3: Universal Matching-Projector Complement & Zero-Diagonal Theorem -/

omit [Nonempty B] in
/-- **Theorem 4 (`g16_eqI2_matching_proj_structure`):**
For ANY unitary `K : Gate` transporting `Qproj (compSet c)` onto a weight-`w` matching
`S = E₁ ∪ E₂` (`E₁ = {i₁, j₁}`, `E₂ = {i₂, j₂}` disjoint 2-vertex components) with `swapped = true`
(`K * (pauliZ ⊗ P_c) * Kᴴ = s₁ • (1_A ⊗ Hnorm S)` and `K * (1_A ⊗ Hnorm D) * Kᴴ = s₂ • (pauliZ ⊗ P_S)`),
whose forward and adjoint population readouts (`(1/2) Tr_A(Kᴴ (1_A ⊗ |m⟩⟨m|) K)` and
`(1/2) Tr_A(K (1_A ⊗ |m⟩⟨m|) Kᴴ)`) lie in `InStrictB2L H`:
Let `Q₁ := Kᴴ * Qproj E₁ * K`, `R₀ i j := Q₁ (0, i) (0, j)`, `R₁ i j := Q₁ (1, i) (1, j)`.
Then:
1. `R₀ + R₁ = mediatorSupportProj (compSet H hH c)` (`R₁ = P_c - R₀`),
2. `R₀ * R₀ = R₀` and `R₀ * R₁ = 0`,
3. `∀ m ∈ compSet H hH c, (2 • R₀ - mediatorSupportProj (compSet H hH c)) m m = 0`
   (i.e. `R₀ m m = 1 / 2` for every `m ∈ compSet H hH c`). -/
theorem _root_.SixBirdsQGGR.Verdict.g16_eqI2_matching_proj_structure
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (c : GraphComp H hH) (hc4 : (compSet H hH c).card = 4)
    (κ₀ : ℝ) (hκ₀_ne : κ₀ ≠ 0)
    (E₁ E₂ : Finset M) (hDisj : Disjoint E₁ E₂) (hE1_2 : E₁.card = 2) (hE2_2 : E₂.card = 2)
    (hE1_closed : ∀ u ∈ E₁, ∀ v ∈ E₁ ∪ E₂, H u v ≠ 0 → v ∈ E₁)
    (hHnorm_c_sq : Hnorm H κ₀ (compSet H hH c) * Hnorm H κ₀ (compSet H hH c) =
      mediatorSupportProj (compSet H hH c))
    (K : Gate) (hKL : Kᴴ * K = 1) (hKR : K * Kᴴ = 1)
    (s₁ s₂ : ℂ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hMove : K * Qproj (compSet H hH c) * Kᴴ = Qproj (E₁ ∪ E₂))
    (hZ_to_H : K * (pauliZ ⊗ₖ mediatorSupportProj (compSet H hH c)) * Kᴴ =
      s₁ • ((1 : QMat) ⊗ₖ Hnorm H κ₀ (E₁ ∪ E₂)))
    (hH_to_Z : K * ((1 : QMat) ⊗ₖ Hnorm H κ₀ (compSet H hH c)) * Kᴴ =
      s₂ • (pauliZ ⊗ₖ mediatorSupportProj (E₁ ∪ E₂)))
    (hPopFwd : ∀ m ∈ E₁, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (0, i) (0, j) +
        (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * K) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hPopAdj : ∀ m ∈ compSet H hH c, ∃ (d : M → ℂ) (lam : ℂ),
      (fun i j => (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, j) +
        (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, j)) =
      Matrix.diagonal d + lam • H)
    (hE1_edge : ∃ u₁ v₁, u₁ ∈ E₁ ∧ v₁ ∈ E₁ ∧ H u₁ v₁ ≠ 0)
    (hE2_edge : ∃ u₂ v₂, u₂ ∈ E₂ ∧ v₂ ∈ E₂ ∧ H u₂ v₂ ≠ 0)
    (hSameWt : ∀ u₁ v₁ u₂ v₂, u₁ ∈ E₁ → v₁ ∈ E₁ → u₂ ∈ E₂ → v₂ ∈ E₂ →
      H u₁ v₁ ≠ 0 → H u₂ v₂ ≠ 0 → H u₁ v₁ * H v₁ u₁ = H u₂ v₂ * H v₂ u₂) :
    let Pc := mediatorSupportProj (compSet H hH c)
    let Q₁ := Kᴴ * Qproj E₁ * K
    let R₀ : CMatrix M M := fun i j => Q₁ (0, i) (0, j)
    let R₁ : CMatrix M M := fun i j => Q₁ (1, i) (1, j)
    R₀ + R₁ = Pc ∧ R₀ * R₀ = R₀ ∧ R₀ * R₁ = 0 ∧
    ∀ m ∈ compSet H hH c, ((2 : ℂ) • R₀ - Pc) m m = 0 := by
  intro Pc Q₁ R₀ R₁
  set S : Finset M := E₁ ∪ E₂ with hS_def
  set PS : CMatrix M M := mediatorSupportProj S with hPS_def
  set PE₁ : CMatrix M M := mediatorSupportProj E₁ with hPE1_def
  set PE₂ : CMatrix M M := mediatorSupportProj E₂ with hPE2_def
  set Hc : CMatrix M M := Hnorm H κ₀ (compSet H hH c) with hHc_def
  set HS : CMatrix M M := Hnorm H κ₀ S with hHS_def
  have hκ₀_c_ne : (κ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₀_ne
  have hMove_inv : Kᴴ * Qproj S * K = Qproj (compSet H hH c) := by
    calc Kᴴ * Qproj S * K = Kᴴ * (K * Qproj (compSet H hH c) * Kᴴ) * K := by rw [hMove]
      _ = (Kᴴ * K) * Qproj (compSet H hH c) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
      _ = Qproj (compSet H hH c) := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
  have hPE1_PS : PE₁ * PS = PE₁ := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ E₁
      · simp [PE₁, PS, S, mediatorSupportProj, hx]
      · simp [PE₁, PS, S, mediatorSupportProj, hx]
    · simp [PE₁, PS, mediatorSupportProj, hxy]
  have hPS_PE1 : PS * PE₁ = PE₁ := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ E₁
      · simp [PE₁, PS, S, mediatorSupportProj, hx]
      · simp [PE₁, PS, S, mediatorSupportProj, hx]
    · simp [PE₁, PS, mediatorSupportProj, hxy]
  have hPE1_sq : PE₁ * PE₁ = PE₁ := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ E₁ <;> simp [PE₁, mediatorSupportProj, hx]
    · simp [PE₁, mediatorSupportProj, hxy]
  have hPE1_comm_HS : PE₁ * HS = HS * PE₁ := by
    ext x y
    simp only [PE₁, HS, Hnorm, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : x ∈ E₁ <;> by_cases hy : y ∈ E₁
    · simp [hx, hy]
    · simp only [hx, hy, if_true, if_false, one_mul]
      by_cases hxyS : x ∈ S ∧ y ∈ S
      · rw [if_pos hxyS]; by_cases hHxy : H x y = 0
        · simp [hHxy]
        · exact absurd (hE1_closed x hx y hxyS.2 hHxy) hy
      · simp [hxyS]
    · simp only [hx, hy, if_true, if_false, zero_mul]
      by_cases hxyS : x ∈ S ∧ y ∈ S
      · rw [if_pos hxyS]; by_cases hHxy : H x y = 0
        · simp [hHxy]
        · exact absurd (hE1_closed y hy x hxyS.1 (herm_entry_ne_zero H hH x y hHxy)) hx
      · simp [hxyS]
    · simp [hx, hy]
  -- `Q₁` is idempotent, supported on `compSet c`, commutes with `pauliZ ⊗ Pc` and `1_A ⊗ Hc`!
  have hQ1_sq : Q₁ * Q₁ = Q₁ := by
    simp only [Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Qproj E₁), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPE1_sq]
  have hQ1_suppL : Qproj (compSet H hH c) * Q₁ = Q₁ := by
    rw [← hMove_inv]; simp only [Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Qproj S), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPS_PE1]
  have hQ1_suppR : Q₁ * Qproj (compSet H hH c) = Q₁ := by
    rw [← hMove_inv]; simp only [Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Qproj E₁), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPE1_PS]
  have hQ1_commZ : (pauliZ ⊗ₖ Pc) * Q₁ = Q₁ * (pauliZ ⊗ₖ Pc) := by
    have h1 : K * ((pauliZ ⊗ₖ Pc) * Q₁) * Kᴴ = s₁ • ((1 : QMat) ⊗ₖ (HS * PE₁)) := by
      calc _ = (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * Qproj E₁ := by
            simp only [Q₁, Matrix.mul_assoc, hKR, Matrix.mul_one]
        _ = s₁ • ((1 : QMat) ⊗ₖ (HS * PE₁)) := by
            rw [hZ_to_H, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have h2 : K * (Q₁ * (pauliZ ⊗ₖ Pc)) * Kᴴ = s₁ • ((1 : QMat) ⊗ₖ (PE₁ * HS)) := by
      calc _ = Qproj E₁ * (K * (pauliZ ⊗ₖ Pc) * Kᴴ) := by
            simp only [Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
        _ = s₁ • ((1 : QMat) ⊗ₖ (PE₁ * HS)) := by
            rw [hZ_to_H, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hInv (Z : Gate) : Kᴴ * (K * Z * Kᴴ) * K = Z := by
      calc _ = (Kᴴ * K) * Z * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
    have hBack := congrArg (fun Z : Gate => Kᴴ * Z * K) (h1.trans (by rw [← hPE1_comm_HS, ← h2]))
    dsimp only at hBack; rw [hInv, hInv] at hBack; exact hBack
  have hQ1_commHc : ((1 : QMat) ⊗ₖ Hc) * Q₁ = Q₁ * ((1 : QMat) ⊗ₖ Hc) := by
    have h1 : K * (((1 : QMat) ⊗ₖ Hc) * Q₁) * Kᴴ = s₂ • (pauliZ ⊗ₖ PE₁) := by
      calc _ = (K * ((1 : QMat) ⊗ₖ Hc) * Kᴴ) * Qproj E₁ := by
            simp only [Q₁, Matrix.mul_assoc, hKR, Matrix.mul_one]
        _ = s₂ • (pauliZ ⊗ₖ PE₁) := by
            rw [hH_to_Z, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hPS_PE1]
    have h2 : K * (Q₁ * ((1 : QMat) ⊗ₖ Hc)) * Kᴴ = s₂ • (pauliZ ⊗ₖ PE₁) := by
      calc _ = Qproj E₁ * (K * ((1 : QMat) ⊗ₖ Hc) * Kᴴ) := by
            simp only [Q₁, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
        _ = s₂ • (pauliZ ⊗ₖ PE₁) := by
            rw [hH_to_Z, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPE1_PS]
    have hInv (Z : Gate) : Kᴴ * (K * Z * Kᴴ) * K = Z := by
      calc _ = (Kᴴ * K) * Z * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = Z := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
    have hBack := congrArg (fun Z : Gate => Kᴴ * Z * K) (h1.trans h2.symm)
    dsimp only at hBack; rw [hInv, hInv] at hBack; exact hBack
  have hQ1_off0 (p q : Qubit) (hpq : p ≠ q) (i j : M) : Q₁ (p, i) (q, j) = 0 := by
    by_cases hi : i ∈ compSet H hH c
    · by_cases hj : j ∈ compSet H hH c
      · have h0 := congrFun (congrFun hQ1_commZ (p, i)) (q, j)
        have hL : ((pauliZ ⊗ₖ Pc) * Q₁) (p, i) (q, j) = pauliZ p p * Q₁ (p, i) (q, j) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p, Finset.sum_eq_single i]
          · simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hi]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ (Ne.symm hx)]
          · simp
          · intro r _ hr; apply Finset.sum_eq_zero; intro x _
            rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
              (first | exact absurd rfl hr | simp [Matrix.kroneckerMap_apply, pauliZ])
          · simp
        have hR : (Q₁ * (pauliZ ⊗ₖ Pc)) (p, i) (q, j) = pauliZ q q * Q₁ (p, i) (q, j) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q, Finset.sum_eq_single j]
          · simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, hj, mul_comm]
          · intro x _ hx; simp [Matrix.kroneckerMap_apply, Pc, mediatorSupportProj, Matrix.diagonal_apply_ne _ hx]
          · simp
          · intro r _ hr; apply Finset.sum_eq_zero; intro x _
            rcases qubit_cases q with rfl | rfl <;> rcases qubit_cases r with rfl | rfl <;>
              (first | exact absurd rfl hr | simp [Matrix.kroneckerMap_apply, pauliZ])
          · simp
        rw [hL, hR] at h0
        have hDiff : (pauliZ p p - pauliZ q q) * Q₁ (p, i) (q, j) = 0 := by linear_combination h0
        have hNZ : pauliZ p p - pauliZ q q ≠ 0 := by
          rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
            (first | exact absurd rfl hpq | norm_num [pauliZ])
        exact (mul_eq_zero.mp hDiff).resolve_left hNZ
      · have h0 := congrFun (congrFun hQ1_suppR (p, i)) (q, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
        have hz : (∑ r : Qubit, ∑ x : M, Q₁ (p, i) (r, x) * Qproj (compSet H hH c) (r, x) (q, j)) = 0 :=
          Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
            by_cases hx : x = j
            · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
            · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]))
        rw [hz] at h0; exact h0.symm
    · have h0 := congrFun (congrFun hQ1_suppL (p, i)) (q, j)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
      have hz : (∑ r : Qubit, ∑ x : M, Qproj (compSet H hH c) (p, i) (r, x) * Q₁ (r, x) (q, j)) = 0 :=
        Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
          by_cases hx : x = i
          · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
          · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]))
      rw [hz] at h0; exact h0.symm
  -- Step 1: `R₀ * R₀ = R₀` directly from `Q₁ * Q₁ = Q₁` and `hQ1_off0`!
  have hR0_sq : R₀ * R₀ = R₀ := by
    ext i j
    have h0 := congrFun (congrFun hQ1_sq (0, i)) (0, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
    have hz : ∑ x : M, Q₁ (0, i) (1, x) * Q₁ (1, x) (0, j) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hQ1_off0 0 1 zero_ne_one i x, zero_mul])
    rw [hz, add_zero] at h0
    simpa [R₀, Matrix.mul_apply] using h0
  -- Step 2: `R₀ + R₁ = Pc` from `hPopFwd` (summing over `m ∈ E₁`), `inL_comm_H_eq_linear`, `Tr = 4`, `Tr(· Hc) = 0`!
  have hR01_supp (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) : (R₀ + R₁) i j = 0 := by
    have hS (p : Qubit) : Q₁ (p, i) (p, j) = 0 := by
      rcases h with hi | hj
      · have h0 := congrFun (congrFun hQ1_suppL (p, i)) (p, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
        have hz : (∑ r : Qubit, ∑ x : M, Qproj (compSet H hH c) (p, i) (r, x) * Q₁ (r, x) (p, j)) = 0 :=
          Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
            by_cases hx : x = i
            · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hi]
            · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, Ne.symm hx]))
        rw [hz] at h0; exact h0.symm
      · have h0 := congrFun (congrFun hQ1_suppR (p, i)) (p, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
        have hz : (∑ r : Qubit, ∑ x : M, Q₁ (p, i) (r, x) * Qproj (compSet H hH c) (r, x) (p, j)) = 0 :=
          Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun x _ => by
            by_cases hx : x = j
            · subst hx; simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hj]
            · simp [Matrix.kroneckerMap_apply, mediatorSupportProj, hx]))
        rw [hz] at h0; exact h0.symm
    simp [Matrix.add_apply, R₀, R₁, hS 0, hS 1]
  have hR01_sum_eq : R₀ + R₁ = Pc := by
    choose dF lamF hF using hPopFwd
    have hR01_inL : ∃ lam : ℂ, ∀ i j, i ≠ j → (R₀ + R₁) i j = lam * H i j := by
      refine ⟨∑ m ∈ E₁.attach, lamF m.1 m.2, fun i j hij => ?_⟩
      have hPE1_sum : PE₁ = ∑ m ∈ E₁.attach, Matrix.single m.1 m.1 (1 : ℂ) := by
        ext x y; simp only [Matrix.sum_apply, PE₁, mediatorSupportProj]
        by_cases hxy : x = y
        · subst hxy; by_cases hx : x ∈ E₁
          · rw [Matrix.diagonal_apply_eq, if_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
            · simp
            · intro m _ hmx; simp [show m.1 ≠ x from fun h => hmx (Subtype.ext h)]
            · intro h; exact absurd (Finset.mem_attach E₁ ⟨x, hx⟩) h
          · rw [Matrix.diagonal_apply_eq, if_neg hx]; symm; apply Finset.sum_eq_zero
            intro m _; simp [show m.1 ≠ x from fun h => hx (h ▸ m.2)]
        · rw [Matrix.diagonal_apply_ne _ hxy]; symm; apply Finset.sum_eq_zero
          intro m _; simp [show ¬(m.1 = x ∧ m.1 = y) from fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)]
      have hQ1_sum : Q₁ = ∑ m ∈ E₁.attach, Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m.1 m.1 (1 : ℂ)) * K := by
        have hKron : Qproj E₁ = ∑ m ∈ E₁.attach, ((1 : QMat) ⊗ₖ Matrix.single m.1 m.1 (1 : ℂ)) := by
          rw [show mediatorSupportProj E₁ = PE₁ from rfl, hPE1_sum]
          ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
        rw [show Q₁ = Kᴴ * Qproj E₁ * K from rfl, hKron, Matrix.mul_sum, Finset.sum_mul]
      have hAt (p : Qubit) : Q₁ (p, i) (p, j) =
          ∑ m ∈ E₁.attach, (Kᴴ * ((1 : QMat) ⊗ₖ Matrix.single m.1 m.1 (1 : ℂ)) * K) (p, i) (p, j) := by
        rw [hQ1_sum]; simp [Matrix.sum_apply]
      simp only [Matrix.add_apply, R₀, R₁, hAt 0, hAt 1, ← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _
      have hm := congrFun (congrFun (hF m.1 m.2) i) j
      simpa [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij] using hm
    obtain ⟨lam, hlam⟩ := hR01_inL
    have hR01_commHc : Hc * (R₀ + R₁) = (R₀ + R₁) * Hc := by
      have hC (p : Qubit) : Hc * (Matrix.of fun i j => Q₁ (p, i) (p, j)) =
          (Matrix.of fun i j => Q₁ (p, i) (p, j)) * Hc := by
        ext i j
        have h0 := congrFun (congrFun hQ1_commHc (p, i)) (p, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.sum_eq_single p, Finset.sum_eq_single p] at h0
        · simpa [Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro r _ hr; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr]
        · simp
        · intro r _ hr; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr)]
        · simp
      rw [Matrix.mul_add, Matrix.add_mul]
      exact congrArg₂ (· + ·) (hC 0) (hC 1)
    have hR01_commH : ∀ i ∈ compSet H hH c, ∀ j ∈ compSet H hH c,
        (∑ k ∈ compSet H hH c, (R₀ + R₁) i k * H k j) = ∑ k ∈ compSet H hH c, H i k * (R₀ + R₁) k j := by
      intro i hi j hj; apply mul_left_cancel₀ hκ₀_c_ne
      have h0 := congrFun (congrFun hR01_commHc i) j
      have hL : (Hc * (R₀ + R₁)) i j = (κ₀ : ℂ) * ∑ k ∈ compSet H hH c, H i k * (R₀ + R₁) k j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        trans (∑ k ∈ compSet H hH c, Hc i k * (R₀ + R₁) k j)
        · symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk; rw [hR01_supp k j (Or.inl hk), mul_zero]
        · apply Finset.sum_congr rfl; intro k hk; simp [Hc, Hnorm, hi, hk, mul_assoc]
      have hR : ((R₀ + R₁) * Hc) i j = (κ₀ : ℂ) * ∑ k ∈ compSet H hH c, (R₀ + R₁) i k * H k j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        trans (∑ k ∈ compSet H hH c, (R₀ + R₁) i k * Hc k j)
        · symm; apply Finset.sum_subset (Finset.subset_univ _); intro k _ hk; rw [hR01_supp i k (Or.inr hk), zero_mul]
        · apply Finset.sum_congr rfl; intro k hk; simp [Hc, Hnorm, hk, hj]; ring
      rw [hL, hR] at h0; exact h0.symm
    obtain ⟨dR, hdR⟩ := inL_comm_H_eq_linear H hH hDiag c (R₀ + R₁) lam
      (fun i _ j _ hij => hlam i j hij) hR01_commH
    set βR : ℂ := lam / (κ₀ : ℂ)
    have hR01_lin : R₀ + R₁ = dR • Pc + βR • Hc := by
      ext i j
      by_cases hi : i ∈ compSet H hH c
      · by_cases hj : j ∈ compSet H hH c
        · rw [hdR i hi j hj]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pc, mediatorSupportProj,
            Hc, Hnorm, hi, hj, and_self, if_true]
          by_cases hij : i = j
          · subst hij; simp [hi, hDiag]
          · simp only [hij, if_false, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add, βR]
            field_simp [hκ₀_c_ne]
        · rw [hR01_supp i j (Or.inr hj)]
          by_cases hij : i = j
          · subst hij; simp [Pc, mediatorSupportProj, Hc, Hnorm, hj]
          · simp [Pc, mediatorSupportProj, Hc, Hnorm, hj, hij]
      · rw [hR01_supp i j (Or.inl hi)]
        by_cases hij : i = j
        · subst hij; simp [Pc, mediatorSupportProj, Hc, Hnorm, hi]
        · simp [Pc, mediatorSupportProj, Hc, Hnorm, hi, hij]
    have hTrR01 : (R₀ + R₁).trace = 4 := by
      have h1 : (R₀ + R₁).trace = Q₁.trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Matrix.add_apply, Finset.sum_add_distrib, R₀, R₁]
      rw [h1]
      calc Q₁.trace = (Qproj E₁).trace := by
            rw [show Q₁ = Kᴴ * (Qproj E₁ * K) by simp only [Q₁, Matrix.mul_assoc],
              Matrix.trace_mul_comm, Matrix.mul_assoc (Qproj E₁), hKR, Matrix.mul_one]
        _ = 4 := by
            rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
            simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
              mediatorSupportProj, Matrix.diagonal_apply_eq, Finset.sum_boole]
            have hC : (Finset.univ.filter (fun x : M => x ∈ E₁)).card = E₁.card := by
              congr 1; ext x; simp
            rw [hC, hE1_2]; norm_num
    have hTrR01_Hc : ((R₀ + R₁) * Hc).trace = 0 := by
      have h1 : ((R₀ + R₁) * Hc).trace = (Q₁ * ((1 : QMat) ⊗ₖ Hc)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have h0 (i : M) : (Q₁ * ((1 : QMat) ⊗ₖ Hc)) (0, i) (0, i) = (R₀ * Hc) i i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, Q₁ (0, i) (1, x) * ((1 : QMat) ⊗ₖ Hc) (1, x) (0, i) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
          rw [hz, add_zero]
          simp [R₀, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        have h1' (i : M) : (Q₁ * ((1 : QMat) ⊗ₖ Hc)) (1, i) (1, i) = (R₁ * Hc) i i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, Q₁ (1, i) (0, x) * ((1 : QMat) ⊗ₖ Hc) (0, x) (1, i) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
          rw [hz, zero_add]
          simp [R₁, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        simp only [h0, h1', Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib]
      rw [h1]
      calc (Q₁ * ((1 : QMat) ⊗ₖ Hc)).trace
          = (Qproj E₁ * (K * ((1 : QMat) ⊗ₖ Hc) * Kᴴ)).trace := by
              rw [show Q₁ * ((1 : QMat) ⊗ₖ Hc) = Kᴴ * (Qproj E₁ * K * ((1 : QMat) ⊗ₖ Hc)) by simp only [Q₁, Matrix.mul_assoc],
                Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (s₂ • (pauliZ ⊗ₖ PE₁)).trace := by
              rw [hH_to_Z, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPE1_PS]
        _ = 0 := by
              rw [Matrix.trace_smul, smul_eq_mul]
              have hz : (pauliZ ⊗ₖ PE₁).trace = 0 := by
                rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
                simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, pauliZ, Matrix.of_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
                  Finset.sum_neg_distrib, add_neg_cancel]
              rw [hz, mul_zero]
    have hTrPc : Pc.trace = 4 := by
      have h : Pc.trace = ((compSet H hH c).card : ℂ) := by simp [Pc, mediatorSupportProj, Matrix.trace]
      rw [h, hc4]; norm_num
    have hTrHc : Hc.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      apply Finset.sum_eq_zero; intro x _; by_cases hx : x ∈ compSet H hH c <;> simp [Hc, Hnorm, hx, hDiag]
    have hPcHc : Pc * Hc = Hc := by
      ext x y; by_cases hx : x ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, Hc, Hnorm, Matrix.diagonal_mul, hx]
    have hdR_eq : dR = 1 := by
      have h := congrArg Matrix.trace hR01_lin
      rw [hTrR01, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hTrPc, hTrHc, mul_zero, add_zero] at h
      linear_combination -h / 4
    have hβR_eq : βR = 0 := by
      have h := congrArg (fun Z : CMatrix M M => (Z * Hc).trace) hR01_lin
      dsimp only at h
      rw [hTrR01_Hc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hPcHc, hHnorm_c_sq,
        hTrHc, hTrPc, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (by norm_num)
    rw [hR01_lin, hdR_eq, hβR_eq, one_smul, zero_smul, add_zero]
  have hR0Pc : R₀ * Pc = R₀ := by
    ext i j; have h0 := congrFun (congrFun hQ1_suppR (0, i)) (0, j)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h0
    · simpa [R₀, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
    · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp]
    · simp
  have hR0_mul_R1 : R₀ * R₁ = 0 := by
    have hR1_eq : R₁ = Pc - R₀ := eq_sub_of_add_eq' hR01_sum_eq
    rw [hR1_eq, Matrix.mul_sub, hR0Pc, hR0_sq, sub_self]
  -- Step 3: `((2 : ℂ) • R₀ - Pc) m m = 0` for every `m ∈ compSet c` via `hPopAdj` and `H_{E₁} - H_{E₂}`!
  have hDiagZero (m : M) (hm : m ∈ compSet H hH c) : ((2 : ℂ) • R₀ - Pc) m m = 0 := by
    -- Pull `1_A ⊗ (HS * (PE₁ - PE₂))` back through `K`:
    -- `Kᴴ * (1_A ⊗ HS) * K = s₁ • (pauliZ ⊗ Pc)` and `Kᴴ * (1_A ⊗ (PE₁ - PE₂)) * K = pauliZ ⊗ (2 • R₀ - Pc)`,
    -- so `Kᴴ * (1_A ⊗ (HS * (PE₁ - PE₂))) * K = s₁ • (1_A ⊗ (2 • R₀ - Pc))`!
    have hBackZ : Kᴴ * ((1 : QMat) ⊗ₖ HS) * K = s₁ • (pauliZ ⊗ₖ Pc) := by
      have hs1_sq : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
      have h1 : s₁ • (Kᴴ * ((1 : QMat) ⊗ₖ HS) * K) = pauliZ ⊗ₖ Pc := by
        calc s₁ • (Kᴴ * ((1 : QMat) ⊗ₖ HS) * K)
            = Kᴴ * (s₁ • ((1 : QMat) ⊗ₖ HS)) * K := by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          _ = Kᴴ * (K * (pauliZ ⊗ₖ Pc) * Kᴴ) * K := by rw [← hZ_to_H]
          _ = (Kᴴ * K) * (pauliZ ⊗ₖ Pc) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
          _ = pauliZ ⊗ₖ Pc := by rw [hKL, Matrix.one_mul, Matrix.mul_one]
      calc Kᴴ * ((1 : QMat) ⊗ₖ HS) * K = (s₁ * s₁) • (Kᴴ * ((1 : QMat) ⊗ₖ HS) * K) := by rw [hs1_sq, one_smul]
        _ = s₁ • (pauliZ ⊗ₖ Pc) := by rw [← smul_smul, h1]
    have hPE_diff : PE₁ - PE₂ = (2 : ℂ) • PE₁ - PS := by
      ext x y; by_cases hxy : x = y
      · subst hxy; by_cases h1 : x ∈ E₁
        · have h2 : x ∉ E₂ := Finset.disjoint_left.mp hDisj h1
          simp [PE₁, PE₂, PS, S, mediatorSupportProj, h1, h2]; ring
        · by_cases h2 : x ∈ E₂ <;> simp [PE₁, PE₂, PS, S, mediatorSupportProj, h1, h2]
      · simp [PE₁, PE₂, PS, mediatorSupportProj, hxy]
    have hQdiff : Kᴴ * ((1 : QMat) ⊗ₖ (PE₁ - PE₂)) * K = pauliZ ⊗ₖ ((2 : ℂ) • R₀ - Pc) := by
      have hK1 : Kᴴ * ((1 : QMat) ⊗ₖ (PE₁ - PE₂)) * K = (2 : ℂ) • Q₁ - Qproj (compSet H hH c) := by
        rw [hPE_diff]
        have hSp : (1 : QMat) ⊗ₖ ((2 : ℂ) • PE₁ - PS) = (2 : ℂ) • Qproj E₁ - Qproj S := by
          ext ⟨p, x⟩ ⟨q, y⟩; simp [Matrix.kroneckerMap_apply, PE₁, PS]; ring
        rw [hSp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hMove_inv]
      rw [hK1]
      ext ⟨p, i⟩ ⟨q, j⟩
      have hSum := congrFun (congrFun hR01_sum_eq i) j
      simp only [Matrix.add_apply] at hSum
      rcases qubit_cases p with rfl | rfl <;> rcases qubit_cases q with rfl | rfl
      · simp [R₀, Matrix.kroneckerMap_apply, pauliZ, Pc]
      · simp [hQ1_off0 0 1 zero_ne_one i j, Matrix.kroneckerMap_apply, pauliZ]
      · simp [hQ1_off0 1 0 one_ne_zero i j, Matrix.kroneckerMap_apply, pauliZ]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
          pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, 
          Matrix.one_apply_eq, one_mul, neg_mul, Pc]
        change 2 * R₁ i j - Pc i j = -(2 * R₀ i j - Pc i j)
        linear_combination 2 * hSum
    have hBackProd : Kᴴ * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) * K = s₁ • ((1 : QMat) ⊗ₖ ((2 : ℂ) • R₀ - Pc)) := by
      have hZ2 : pauliZ * pauliZ = 1 := by
        ext p q; fin_cases p <;> fin_cases q <;> norm_num [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      have hPcR0 : Pc * R₀ = R₀ := by
        ext i j; have h0 := congrFun (congrFun hQ1_suppL (0, i)) (0, j)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)] at h0
        · simpa [R₀, Pc, Matrix.mul_apply, Matrix.kroneckerMap_apply] using h0
        · intro p _ hp; apply Finset.sum_eq_zero; intro x _; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp)]
        · simp
      have hPc2 : Pc * Pc = Pc := by
        ext i j; by_cases hxy : i = j
        · subst hxy; by_cases hx : i ∈ compSet H hH c <;> simp [Pc, mediatorSupportProj, hx]
        · simp [Pc, mediatorSupportProj, hxy]
      calc Kᴴ * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) * K
          = (Kᴴ * ((1 : QMat) ⊗ₖ HS) * K) * (Kᴴ * ((1 : QMat) ⊗ₖ (PE₁ - PE₂)) * K) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc K Kᴴ, hKR, Matrix.one_mul]
              rw [← Matrix.mul_assoc ((1 : QMat) ⊗ₖ HS), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = s₁ • ((1 : QMat) ⊗ₖ ((2 : ℂ) • R₀ - Pc)) := by
              rw [hBackZ, hQdiff, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, hZ2,
                Matrix.mul_sub, Matrix.mul_smul, hPcR0, hPc2]
    -- Compute `Tr( (K * (1_A ⊗ |m⟩⟨m|) * Kᴴ) * (1_A ⊗ (HS * (PE₁ - PE₂))) )` in TWO ways:
    -- Way 1 (pull back by `K`): equals `2 * s₁ * ((2 • R₀ - Pc) m m)`.
    -- Way 2 (using `hPopAdj m hm`): equals `Tr((diag(d) + lam • H) * (HS * (PE₁ - PE₂))) = 0`!
    obtain ⟨dA, lamA, hA⟩ := hPopAdj m hm
    let Dm : CMatrix M M := fun i j =>
      (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, j) +
      (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, j)
    have hWay1 : (Dm * (HS * (PE₁ - PE₂))).trace = (2 * s₁) * ((2 : ℂ) • R₀ - Pc) m m := by
      have hLift : (Dm * (HS * (PE₁ - PE₂))).trace =
          ((K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂)))).trace := by
        simp only [Matrix.trace, Matrix.diag_apply]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have h0 (i : M) :
            ((K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂)))) (0, i) (0, i) =
            ∑ x : M, (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, x) * (HS * (PE₁ - PE₂)) x i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (1, x) *
              ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) (1, x) (0, i) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
          rw [hz, add_zero]
          simp [Matrix.kroneckerMap_apply]
        have h1 (i : M) :
            ((K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂)))) (1, i) (1, i) =
            ∑ x : M, (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, x) * (HS * (PE₁ - PE₂)) x i := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hz : ∑ x : M, (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (0, x) *
              ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) (0, x) (1, i) = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [Matrix.kroneckerMap_apply])
          rw [hz, zero_add]
          simp [Matrix.kroneckerMap_apply]
        simp only [h0, h1, ← Finset.sum_add_distrib, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro x _
        change ((K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, x) +
            (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, x)) *
            (HS * (PE₁ - PE₂)) x i =
          (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (0, i) (0, x) * (HS * (PE₁ - PE₂)) x i +
          (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) (1, i) (1, x) * (HS * (PE₁ - PE₂)) x i
        ring
      rw [hLift]
      calc ((K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂)))).trace
          = (((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * (Kᴴ * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) * K)).trace := by
              rw [show (K * ((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ) * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂))) =
                  K * (((1 : QMat) ⊗ₖ Matrix.single m m (1 : ℂ)) * Kᴴ * ((1 : QMat) ⊗ₖ (HS * (PE₁ - PE₂)))) by
                    simp only [Matrix.mul_assoc]]
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (s₁ • ((1 : QMat) ⊗ₖ (Matrix.single m m (1 : ℂ) * ((2 : ℂ) • R₀ - Pc)))).trace := by
              rw [hBackProd, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        _ = (2 * s₁) * ((2 : ℂ) • R₀ - Pc) m m := by
              rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
              simp only [Matrix.diag_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply]
              have hS : (∑ x : M, ∑ k : M, Matrix.single m m (1 : ℂ) x k * ((2 : ℂ) • R₀ - Pc) k x) =
                  ((2 : ℂ) • R₀ - Pc) m m := by
                rw [Finset.sum_eq_single m]
                · rw [Finset.sum_eq_single m]
                  · simp
                  · intro k _ hk; simp [Ne.symm hk]
                  · simp
                · intro x _ hx; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm hx]
                · simp
              rw [hS]; ring
    have hWay2 : (Dm * (HS * (PE₁ - PE₂))).trace = 0 := by
      rw [show Dm = Matrix.diagonal dA + lamA • H from hA, Matrix.add_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have hDiag0 : (Matrix.diagonal dA * (HS * (PE₁ - PE₂))).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_sub, Matrix.sub_apply]
        apply Finset.sum_eq_zero; intro x _
        simp only [PE₁, PE₂, mediatorSupportProj, Matrix.mul_diagonal]
        by_cases hx : x ∈ S <;> simp [HS, Hnorm, hx, hDiag]
      have hH0 : (H * (HS * (PE₁ - PE₂))).trace = 0 := by
        -- Sum over `E₁` equals `2 * κ₀ * w`, sum over `E₂` equals `2 * κ₀ * w`, difference = `0`!
        obtain ⟨u₁, v₁, hu₁, hv₁, hH₁⟩ := hE1_edge
        obtain ⟨u₂, v₂, hu₂, hv₂, hH₂⟩ := hE2_edge
        have hu1v1 : u₁ ≠ v₁ := fun h => hH₁ (h ▸ hDiag u₁)
        have hu2v2 : u₂ ≠ v₂ := fun h => hH₂ (h ▸ hDiag u₂)
        have hE1_eq : E₁ = {u₁, v₁} := by
          have hSub : ({u₁, v₁} : Finset M) ⊆ E₁ := Finset.insert_subset hu₁ (Finset.singleton_subset_iff.mpr hv₁)
          exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hu1v1, hE1_2])).symm
        have hE2_eq : E₂ = {u₂, v₂} := by
          have hSub : ({u₂, v₂} : Finset M) ⊆ E₂ := Finset.insert_subset hu₂ (Finset.singleton_subset_iff.mpr hv₂)
          exact (Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hu2v2, hE2_2])).symm
        have hSumEdge (E : Finset M) (u v : M) (hE : E = {u, v}) (huv : u ≠ v)
            (hSubS : ∀ x ∈ E, x ∈ S)
            (hClosedE : ∀ x ∈ E, ∀ y ∈ S, H x y ≠ 0 → y ∈ E) :
            (H * (HS * mediatorSupportProj E)).trace = 2 * (κ₀ : ℂ) * (H u v * H v u) := by
          have hM (x : M) : (H * (HS * mediatorSupportProj E)) x x =
              ∑ y : M, H x y * (HS y x * if x ∈ E then (1 : ℂ) else 0) := by
            rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro y _
            simp [mediatorSupportProj, Matrix.mul_diagonal]
          simp only [Matrix.trace, Matrix.diag_apply, hM]
          have hSplit : (∑ x : M, ∑ y : M, H x y * (HS y x * if x ∈ E then (1 : ℂ) else 0)) =
              ∑ x ∈ E, ∑ y ∈ E, H x y * HS y x := by
            trans (∑ x ∈ E, ∑ y : M, H x y * (HS y x * if x ∈ E then (1 : ℂ) else 0))
            · symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro x _ hx; apply Finset.sum_eq_zero; intro y _; simp [hx]
            · apply Finset.sum_congr rfl; intro x hx
              trans (∑ y ∈ E, H x y * (HS y x * if x ∈ E then (1 : ℂ) else 0))
              · symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro y _ hy; simp only [hx, if_true, mul_one, HS, Hnorm]
                by_cases hyS : y ∈ S
                · by_cases hHxy : H x y = 0
                  · simp [hHxy]
                  · exact absurd (hClosedE x hx y hyS hHxy) hy
                · simp [hyS]
              · apply Finset.sum_congr rfl; intro y _; simp [hx]
          rw [hSplit, hE, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
          have huS : u ∈ S := hSubS u (hE ▸ Finset.mem_insert_self u {v})
          have hvS : v ∈ S := hSubS v (hE ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          simp only [HS, Hnorm, huS, hvS, and_self, if_true, hDiag u, hDiag v, mul_zero,
            zero_add, add_zero]
          ring
        have hE2_closed : ∀ x ∈ E₂, ∀ y ∈ S, H x y ≠ 0 → y ∈ E₂ := by
          intro x hx y hy hHxy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · exact absurd (hE1_closed y hy1 x (Finset.mem_union_right E₁ hx) (herm_entry_ne_zero H hH x y hHxy))
              (Finset.disjoint_right.mp hDisj hx)
          · exact hy2
        rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
          hSumEdge E₁ u₁ v₁ hE1_eq hu1v1 (fun x hx => Finset.mem_union_left E₂ hx) hE1_closed,
          hSumEdge E₂ u₂ v₂ hE2_eq hu2v2 (fun x hx => Finset.mem_union_right E₁ hx) hE2_closed,
          hSameWt u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hH₁ hH₂, sub_self]
      rw [hDiag0, hH0, mul_zero, add_zero]
    rw [hWay2] at hWay1
    have h2s₁_ne : 2 * s₁ ≠ 0 := mul_ne_zero (by norm_num) (by rcases hs₁ with rfl | rfl <;> norm_num)
    exact (mul_eq_zero.mp hWay1.symm).resolve_left h2s₁_ne
  exact ⟨hR01_sum_eq, hR0_sq, hR0_mul_R1, hDiagZero⟩

end SixBirdsQGGR.Verdict.G16Cell2BDev
