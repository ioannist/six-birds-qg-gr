import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity

/-!
# Non-Equatorial Relative-Clock Axis Dichotomy, All-Clock Rank-2 `Dg - g` Elimination,
and Unconditional All-Bus (`|B| ≥ 1`) Matter-Factoring Closure for `V2.V.ROWS.Q.3.EQ_EQ`

**Wave:** `WAVE-20261202B-EQEQ-ACTIVE-WORD-AND-CLOCK-AXIS-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.3.EQ_EQ`
**Route:** `ROUTE-EQEQ-LITERAL-PREFIX-CLOCK-FIBRE-RIGIDITY`
**Strict Additive Child of Frozen Module #185:**
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity` (zero frozen edits).

## Architecture (Arbitrary Finite Nonempty `B`, ZERO `PosDef`, ZERO Canonical-Arm Assumption)

1. **Section 1 — Exact Non-Equatorial Relative-Clock Axis Dichotomy (Closes Codex Round-1 Unproved Claim):**
   - `diffXYDet_pauliX_pauliY_eq`: For EVERY `2×2` unitary `U` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`),
     `diffXYDet U (pauli3 1) (pauli3 2) = Complex.normSq (U 0 0 - U 1 1)`.
   - `diffXYDet_eq_zero_of_diag_eq` & `exists_diffXYDet_ne_zero_iff_diag_ne`: Exact iff
     characterization: `(∃ B₁ B₂, B₁.IsHermitian ∧ B₂.IsHermitian ∧ diffXYDet U B₁ B₂ ≠ 0) ↔ U 0 0 ≠ U 1 1`.
   - `z_control_relClock_diag_eq`: Links `EqEqZControl.lean` (`L 1 = s • (pauliZ * L 0 * pauliZ)`)
     directly to equatorial relative-clock axis `((L 0)ᴴ * L 1) 0 0 = ((L 0)ᴴ * L 1) 1 1`.
   - `false_of_alice_order_mix_non_equatorial_clockB` & `false_of_bob_order_mix_non_equatorial_clockA`:
     Automatic ZERO-`PosDef` closure of EVERY active Alice/Bob order-mixing letter whenever the
     partner relative clock has a non-equatorial axis (`U 0 0 ≠ U 1 1`), with **ZERO manual
     `(B₁, B₂, hDet)` witnesses**!
   - `relative_clock_B_equatorial_of_alice_order_mix` & `relative_clock_A_equatorial_of_bob_order_mix`:
     Explicitly proves that any surviving Alice (resp. Bob) order-mixing contraction forces the
     partner relative clock axis to be strictly equatorial (`U 0 0 = U 1 1`).

2. **Section 2 — All-Clock (Equatorial & Non-Equatorial!) Rank-2 `Dg - g` Determinant Kill:**
   - `eqCoord1_conjDiff_pauliX_add_pauliY`: Exact entry identity
     `eqCoord1 (conjDiff U (pauli3 1)) 1 + eqCoord1 (conjDiff U (pauli3 2)) 2 = 2 * (star (U 0 0) * U 1 1).re - 2`.
   - `exists_nonzero_conjDiff_pauliXY_of_non_scalar`: For EVERY non-scalar `2×2` unitary `U`
     (INCLUDING equatorial-axis `U 0 0 = U 1 1`!), `∃ B₀ ∈ {pauli3 1, pauli3 2}` with
     `equatorialProj1 (conjDiff U B₀) ≠ 0` (automatically orthogonal to `pauli3 0 = 1`, giving a
     2D independent Bob/Alice column pair `{I, projXY(conjDiff U B₀)}` from `ctx.hTO_not_prop`!).
   - `det_eq_zero_of_two_by_two_annihilation`: Any `3×3` real matrix `M` with two linearly
     independent rows annihilating two linearly independent columns has `M.det = 0`.
   - `false_of_alice_order_rank2_all_clocks` & `false_of_bob_order_rank2_all_clocks` (plus single-gate
     `reHerm`/`imHerm` specializations): Unconditionally closes EVERY active word having two linearly
     independent equatorial Alice (or Bob) order contractions under **BOTH equatorial AND
     non-equatorial relative-clock axes**, singular rank-3 OR faithful rank-4 `ω`, ZERO `PosDef`!

3. **Section 3 — Unconditional All-Bus (`|B| ≥ 1`, Arbitrary Finite Nonempty `B`) Matter-Factoring Closure:**
   - `matter_factoring_same_order_edge_false`: Proves via `h.kernel`, `h.small`, and unitary row-norm
     counting `(S.card : ℝ) ≤ 2` that NO matter-factoring terminal `ctx.T = V ⊗ₖ U` on ANY finite
     nonempty `B` can support a same-order `H`-edge (`i₀.1 = j₀.1`), closing directly via
     `r3_terminal_same_order_edge_requires_third_arrival_label`.
   - `false_of_matter_factoring_terminal_all_bus` &
     `quantum_strict_b2_r3_eq_eq_matter_factoring_all_bus_not_gie`: Upgrades Module #185's 2-bus
     matter-factoring exclusion to **ALL finite nonempty buses (`rest > 0`)** of arbitrary word
     length, directly into `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`
     with ZERO `hCert` and ZERO `PosDef`!

4. **Section 4 — Unified `ActiveWordRigidityExit` & Master Model Consumer:**
   - `ActiveWordRigidityExit`, `eqeq_active_word_rigidity`, and
     `quantum_strict_b2_r3_eq_eq_active_word_not_gie`: Integrates all Section 1–3 exits directly
     on top of frozen Module #185 (`quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie`) and
     frozen `quantum_strict_b2_r3_eq_eq_quotientCert_not_gie` at exact `1 / 100, 1 / 1000`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqActiveWordClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqEqMatchCloseAll HeadlineShadowGQuantumB2R3EqEqSignFiber
open HeadlineShadowGQuantumB2R3EqEqConeDichotomy HeadlineShadowGQuantumB2R3EqEqFibreElim
open HeadlineShadowGQuantumB2R3EqEqObsGramian HeadlineShadowGQuantumB2R3EqEqMomentSep
open HeadlineShadowGQuantumB2R3EqEqQuotientCert
open HeadlineShadowGQuantumB2R3EqEqPrefixFibreRigidity

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))

/-! ## Section 1: Exact Non-Equatorial Relative-Clock Axis Dichotomy (ZERO Manual `B₁, B₂` Witnesses!) -/

private lemma pauli3_1_isHermitian : (pauli3 1).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3, Matrix.conjTranspose_apply]

private lemma pauli3_2_isHermitian : (pauli3 2).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3, Matrix.conjTranspose_apply]

private lemma pauliZ_isHermitian' : (pauliZ : QMat).IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- For ANY `2×2` unitary matrix `U`, `U 1 1 = U.det * star (U 0 0)` and
`U 1 0 = -U.det * star (U 0 1)` with `Complex.normSq U.det = 1`. -/
private lemma unitary2_adjugate_entries (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    Complex.normSq U.det = 1 ∧
    Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 ∧
    U 1 1 = U.det * star (U 0 0) ∧
    U 1 0 = -(U.det * star (U 0 1)) := by
  have hDetNorm : Complex.normSq U.det = 1 := by
    have hd : Uᴴ.det * U.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hUl
    have hconj : Uᴴ.det = star U.det := by
      rw [Matrix.det_conjTranspose]
    rw [hconj, Complex.star_def, mul_comm, Complex.mul_conj] at hd
    exact Complex.ofReal_injective (by simpa using hd)
  have hRow0 : Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 := by
    have h00 := congrFun (congrFun hUr 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.star_def] at h00
    have hEq : ((Complex.normSq (U 0 0) + Complex.normSq (U 0 1) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      exact h00
    exact Complex.ofReal_injective (by simpa using hEq)
  have hAdj : Matrix.adjugate U = U.det • Uᴴ := by
    have h1 := Matrix.mul_adjugate U
    calc Matrix.adjugate U = (Uᴴ * U) * Matrix.adjugate U := by rw [hUl, Matrix.one_mul]
      _ = Uᴴ * (U * Matrix.adjugate U) := by rw [Matrix.mul_assoc]
      _ = Uᴴ * (U.det • (1 : QMat)) := by rw [h1]
      _ = U.det • Uᴴ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have h11 : U 1 1 = U.det * star (U 0 0) := by
    have h00 := congrFun (congrFun hAdj 0) 0
    simpa only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply] using h00
  have h10 : U 1 0 = -(U.det * star (U 0 1)) := by
    have h10' := congrFun (congrFun hAdj 1) 0
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply] at h10'
    linear_combination -h10'
  exact ⟨hDetNorm, hRow0, h11, h10⟩

/-- Explicit entry-level formula for `eqCoord1 (conjDiff U (pauli3 1))`,
`eqCoord1 (conjDiff U (pauli3 2))`, and `eqCoord1 (conjDiff U pauliZ)`. -/
private lemma eqCoord1_conjDiff_pauli_formulas (U : QMat) :
    eqCoord1 (conjDiff U (pauli3 1)) 1 =
      (star (U 0 0) * U 1 1 + star (U 1 0) * U 0 1).re - 1 ∧
    eqCoord1 (conjDiff U (pauli3 1)) 2 =
      (-(star (U 0 0) * U 1 1) - star (U 1 0) * U 0 1).im ∧
    eqCoord1 (conjDiff U (pauli3 2)) 1 =
      (star (U 0 0) * U 1 1 - star (U 1 0) * U 0 1).im ∧
    eqCoord1 (conjDiff U (pauli3 2)) 2 =
      (star (U 0 0) * U 1 1 - star (U 1 0) * U 0 1).re - 1 ∧
    eqCoord1 (conjDiff U pauliZ) 1 =
      (star (U 0 0) * U 0 1 - star (U 1 0) * U 1 1).re ∧
    eqCoord1 (conjDiff U pauliZ) 2 =
      (-(star (U 0 0) * U 0 1) + star (U 1 0) * U 1 1).im := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [eqCoord1, conjDiff, pauli3, pauliZ, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Fin.isValue]
    ring

/-- **EXACT NON-EQUATORIAL RELATIVE-CLOCK AXIS IDENTITY:**
For EVERY `2×2` unitary matrix `U` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`),
`diffXYDet U (pauli3 1) (pauli3 2) = Complex.normSq (U 0 0 - U 1 1)`! -/
theorem diffXYDet_pauliX_pauliY_eq (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    diffXYDet U (pauli3 1) (pauli3 2) = Complex.normSq (U 0 0 - U 1 1) := by
  obtain ⟨hDet, hRow, h11, h10⟩ := unitary2_adjugate_entries U hUl hUr
  obtain ⟨hx1, hx2, hy1, hy2, _, _⟩ := eqCoord1_conjDiff_pauli_formulas U
  unfold diffXYDet
  rw [hx1, hx2, hy1, hy2, h11, h10]
  simp only [Complex.normSq_apply] at hDet hRow ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  set ur := (U 0 0).re
  set ui := (U 0 0).im
  set vr := (U 0 1).re
  set vi := (U 0 1).im
  set dr := U.det.re
  set di := U.det.im
  have hD : dr * dr + di * di - 1 = 0 := by linarith
  have hR : ur * ur + ui * ui + vr * vr + vi * vi - 1 = 0 := by linarith
  linear_combination
    (di ^ 2 * ui ^ 2 + di ^ 2 * ur ^ 2 - di ^ 2 * vi ^ 2 - di ^ 2 * vr ^ 2
      + dr ^ 2 * ui ^ 2 + dr ^ 2 * ur ^ 2 - dr ^ 2 * vi ^ 2 - dr ^ 2 * vr ^ 2 - 1) * hR
    + (-vi ^ 2 - vr ^ 2) * hD

/-- Whenever `U` is a `2×2` unitary with non-equatorial Bloch axis (`U 0 0 ≠ U 1 1`), the fixed
Pauli pair `(pauli3 1, pauli3 2) = (X, Y)` AUTOMATICALLY satisfies `diffXYDet U X Y ≠ 0`! -/
theorem diffXYDet_pauliX_pauliY_ne_zero_of_diag_ne (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hNe : U 0 0 ≠ U 1 1) :
    diffXYDet U (pauli3 1) (pauli3 2) ≠ 0 := by
  rw [diffXYDet_pauliX_pauliY_eq U hUl hUr]
  exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hNe)).ne'

/-- Exact converse: whenever a `2×2` unitary `U` has equatorial Bloch axis (`U 0 0 = U 1 1`),
`diffXYDet U B₁ B₂ = 0` for EVERY pair of Hermitian `2×2` matrices `B₁, B₂`! -/
theorem diffXYDet_eq_zero_of_diag_eq (U : QMat) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hEq : U 0 0 = U 1 1) (B₁ B₂ : QMat) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian) :
    diffXYDet U B₁ B₂ = 0 := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := eqCoord1_conjDiff_pauli_formulas U
  -- Every Hermitian 2×2 matrix expands over {I, X, Y, Z} with real coefficients.
  have hExpand (B : QMat) (hB : B.IsHermitian) :
      B = (((B 0 0 + B 1 1).re / 2 : ℝ) : ℂ) • (1 : QMat) +
          (((B 0 1).re : ℝ) : ℂ) • pauli3 1 +
          ((-(B 0 1).im : ℝ) : ℂ) • pauli3 2 +
          (((B 0 0 - B 1 1).re / 2 : ℝ) : ℂ) • pauliZ := by
    have h00im : (B 0 0).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hB.eq 0) 0)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h11im : (B 1 1).im = 0 := by
      have h := congrArg Complex.im (congrFun (congrFun hB.eq 1) 1)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    have h10eq : B 1 0 = star (B 0 1) := by
      have h := congrFun (congrFun hB.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    ext a b
    fin_cases a <;> fin_cases b <;>
    · apply Complex.ext <;>
        simp [pauli3, pauliZ, h00im, h11im, h10eq] <;> ring
  have hConj1 : conjDiff U (1 : QMat) = 0 := by
    simp [conjDiff, hUl]
  have hCoordLin (B : QMat) (hB : B.IsHermitian) (μ : Fin 3) :
      eqCoord1 (conjDiff U B) μ =
        (B 0 1).re * eqCoord1 (conjDiff U (pauli3 1)) μ +
        (-(B 0 1).im) * eqCoord1 (conjDiff U (pauli3 2)) μ +
        ((B 0 0 - B 1 1).re / 2) * eqCoord1 (conjDiff U pauliZ) μ := by
    conv_lhs => rw [hExpand B hB]
    simp only [conjDiff_add, conjDiff_smul, hConj1, smul_zero, zero_add,
      eqCoord1_add, eqCoord1_real_smul]
  have hRow0 : Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 :=
    (unitary2_adjugate_entries U hUl hUr).2.1
  have hCol0 : Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by
    have h00 := congrFun (congrFun hUl 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.star_def] at h00
    have hEqC : ((Complex.normSq (U 0 0) + Complex.normSq (U 1 0) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      simpa [mul_comm] using h00
    exact Complex.ofReal_injective (by simpa using hEqC)
  have hDXY : diffXYDet U (pauli3 1) (pauli3 2) = 0 := by
    rw [diffXYDet_pauliX_pauliY_eq U hUl hUr, hEq, sub_self, Complex.normSq_zero]
  have hDXZ : diffXYDet U (pauli3 1) pauliZ = 0 := by
    unfold diffXYDet
    rw [hx1, hx2, hz1, hz2, ← hEq]
    simp only [Complex.normSq_apply] at hRow0 hCol0
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    set ur := (U 0 0).re; set ui := (U 0 0).im
    set vr := (U 0 1).re; set vi := (U 0 1).im
    set wr := (U 1 0).re; set wi := (U 1 0).im
    have hR0 : ur * ur + ui * ui + vr * vr + vi * vi - 1 = 0 := by linarith
    have hC0 : ur * ur + ui * ui + wr * wr + wi * wi - 1 = 0 := by linarith
    linear_combination (ui * wr - ur * wi) * hR0 + (ui * vr - ur * vi) * hC0
  have hDYZ : diffXYDet U (pauli3 2) pauliZ = 0 := by
    unfold diffXYDet
    rw [hy1, hy2, hz1, hz2, ← hEq]
    simp only [Complex.normSq_apply] at hRow0 hCol0
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_im, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    set ur := (U 0 0).re; set ui := (U 0 0).im
    set vr := (U 0 1).re; set vi := (U 0 1).im
    set wr := (U 1 0).re; set wi := (U 1 0).im
    have hR0 : ur * ur + ui * ui + vr * vr + vi * vi - 1 = 0 := by linarith
    have hC0 : ur * ur + ui * ui + wr * wr + wi * wi - 1 = 0 := by linarith
    linear_combination (ui * wi + ur * wr) * hR0 + (-ui * vi - ur * vr) * hC0
  unfold diffXYDet at hDXY hDXZ hDYZ ⊢
  rw [hCoordLin B₁ hB₁ 1, hCoordLin B₁ hB₁ 2, hCoordLin B₂ hB₂ 1, hCoordLin B₂ hB₂ 2]
  linear_combination
    ((B₁ 0 1).re * (-(B₂ 0 1).im) - (-(B₁ 0 1).im) * (B₂ 0 1).re) * hDXY
    + ((B₁ 0 1).re * ((B₂ 0 0 - B₂ 1 1).re / 2) - ((B₁ 0 0 - B₁ 1 1).re / 2) * (B₂ 0 1).re) * hDXZ
    + ((-(B₁ 0 1).im) * ((B₂ 0 0 - B₂ 1 1).re / 2) - ((B₁ 0 0 - B₁ 1 1).re / 2) * (-(B₂ 0 1).im)) * hDYZ

/-- **EXACT NON-EQUATORIAL AXIS IFF DICHOTOMY:**
For any `2×2` unitary `U`, there exist Hermitian `B₁, B₂` with `diffXYDet U B₁ B₂ ≠ 0`
IF AND ONLY IF `U 0 0 ≠ U 1 1` (non-equatorial Bloch rotation axis)! -/
theorem exists_diffXYDet_ne_zero_iff_diag_ne (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) :
    (∃ B₁ B₂ : QMat, B₁.IsHermitian ∧ B₂.IsHermitian ∧ diffXYDet U B₁ B₂ ≠ 0) ↔
      U 0 0 ≠ U 1 1 := by
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, hNe⟩ hEq
    exact hNe (diffXYDet_eq_zero_of_diag_eq U hUl hUr hEq B₁ B₂ hB₁ hB₂)
  · intro hNe
    exact ⟨pauli3 1, pauli3 2, pauli3_1_isHermitian, pauli3_2_isHermitian,
      diffXYDet_pauliX_pauliY_ne_zero_of_diag_ne U hUl hUr hNe⟩

/-- **Z-Control Implies Equatorial Relative-Clock Axis:**
Whenever `L 1 = s • (pauliZ * L 0 * pauliZ)` (as forced by `EqEqZControl.lean` on any nonzero
cross-order off-phase block!), the relative clock `(L 0)ᴴ * L 1` automatically has equatorial axis
`((L 0)ᴴ * L 1) 0 0 = ((L 0)ᴴ * L 1) 1 1`. -/
theorem z_control_relClock_diag_eq (L : Qubit → QMat)
    (hL0 : (L 0)ᴴ * L 0 = 1) (s : ℂ) (hZ : L 1 = s • (pauliZ * L 0 * pauliZ)) :
    ((L 0)ᴴ * L 1) 0 0 = ((L 0)ᴴ * L 1) 1 1 := by
  have hTr0 : ((L 0)ᴴ * pauliZ * L 0).trace = 0 := by
    have hL0r : L 0 * (L 0)ᴴ = 1 := mul_eq_one_comm.mp hL0
    rw [Matrix.trace_mul_comm ((L 0)ᴴ * pauliZ) (L 0), ← Matrix.mul_assoc, hL0r, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, pauliZ]
  have hDiagOpp : ((L 0)ᴴ * pauliZ * L 0) 0 0 = -((L 0)ᴴ * pauliZ * L 0) 1 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hTr0
    linear_combination hTr0
  rw [hZ, Matrix.mul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc]
  congr 1
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add, mul_neg] using hDiagOpp

private lemma relClock_unitary {U0 U1 : QMat}
    (h0 : U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1) (h1 : U1ᴴ * U1 = 1 ∧ U1 * U1ᴴ = 1) :
    (U0ᴴ * U1)ᴴ * (U0ᴴ * U1) = 1 ∧ (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
  have hR : (U0ᴴ * U1) * (U0ᴴ * U1)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U1, h1.2, Matrix.one_mul, h0.1]
  exact ⟨mul_eq_one_comm.mp hR, hR⟩

/-- **AUTOMATIC NON-EQUATORIAL ALICE `Dg - g` CLOSURE (ZERO Manual `B₁, B₂` or `diffXYDet`, ZERO `PosDef`!):**
Whenever Bob's relative clock `(ctx.LB 0)ᴴ * ctx.LB 1` has a non-equatorial Bloch axis (`00 ≠ 11`),
ANY Alice gate `g` (`localLiftA g ∈ ctx.G`) with ANY nonzero equatorial order contraction
`aliceOrderContract g X 1` (`X ∈ Ker_T`) immediately yields `False`! -/
theorem false_of_alice_order_mix_non_equatorial_clockB
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNonEqB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 0 ≠ ((ctx.LB 0)ᴴ * ctx.LB 1) 1 1)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hEqNz :
      equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0) : False := by
  have hUB := relClock_unitary (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  exact false_of_alice_dg_elim_singular ctx h g hgMem hgUnit X hX
    (pauli3 1) (pauli3 2) pauli3_1_isHermitian pauli3_2_isHermitian
    (diffXYDet_pauliX_pauliY_ne_zero_of_diag_ne _ hUB.1 hUB.2 hNonEqB) hEqNz

/-- **AUTOMATIC NON-EQUATORIAL BOB `Dg - g` CLOSURE (ZERO Manual `A₁, A₂` or `diffXYDet`, ZERO `PosDef`!):**
Exact Bob mirror. -/
theorem false_of_bob_order_mix_non_equatorial_clockA
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hNonEqA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 0 ≠ ((ctx.LA 0)ᴴ * ctx.LA 1) 1 1)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hEqNz :
      equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0) : False := by
  have hUA := relClock_unitary (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  exact false_of_bob_dg_elim_singular ctx h hL hhMem hhUnit X hX
    (pauli3 1) (pauli3 2) pauli3_1_isHermitian pauli3_2_isHermitian
    (diffXYDet_pauliX_pauliY_ne_zero_of_diag_ne _ hUA.1 hUA.2 hNonEqA) hEqNz

/-- **PROVED EQUATORIAL-AXIS FORCING (Closes Codex Round-1 Observation):**
Any surviving `EquatorialMatchingContext` carrying an Alice gate `g` with nonzero equatorial
order contraction forces Bob's relative clock `(ctx.LB 0)ᴴ * ctx.LB 1` to have strictly
equatorial Bloch axis (`00 = 11`). -/
theorem relative_clock_B_equatorial_of_alice_order_mix
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hEqNz :
      equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0) :
    ((ctx.LB 0)ᴴ * ctx.LB 1) 0 0 = ((ctx.LB 0)ᴴ * ctx.LB 1) 1 1 := by
  by_contra hNe
  exact false_of_alice_order_mix_non_equatorial_clockB ctx h hNe g hgMem hgUnit X hX hEqNz

/-- Exact Bob mirror: any surviving Bob order-mixing contraction forces Alice's relative clock
`(ctx.LA 0)ᴴ * ctx.LA 1` to have strictly equatorial Bloch axis (`00 = 11`). -/
theorem relative_clock_A_equatorial_of_bob_order_mix
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hEqNz :
      equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
      equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0) :
    ((ctx.LA 0)ᴴ * ctx.LA 1) 0 0 = ((ctx.LA 0)ᴴ * ctx.LA 1) 1 1 := by
  by_contra hNe
  exact false_of_bob_order_mix_non_equatorial_clockA ctx h hNe hL hhMem hhUnit X hX hEqNz

/-! ## Section 2: All-Clock (Equatorial & Non-Equatorial!) Rank-2 `Dg - g` Determinant Kill -/

/-- Exact entry identity (requiring NO unitarity):
`eqCoord1 (conjDiff U X) 1 + eqCoord1 (conjDiff U Y) 2 = 2 * (star (U 0 0) * U 1 1).re - 2`. -/
theorem eqCoord1_conjDiff_pauliX_add_pauliY (U : QMat) :
    eqCoord1 (conjDiff U (pauli3 1)) 1 + eqCoord1 (conjDiff U (pauli3 2)) 2 =
      2 * (star (U 0 0) * U 1 1).re - 2 := by
  obtain ⟨hx1, _, _, hy2, _, _⟩ := eqCoord1_conjDiff_pauli_formulas U
  rw [hx1, hy2]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- **Every Non-Scalar `2×2` Unitary Has a Nonzero Equatorial `conjDiff` Image (EVEN ON EQUATORIAL AXES!):**
For ANY non-scalar `2×2` unitary `U`, either `pauli3 1` (`X`) or `pauli3 2` (`Y`) gives
`equatorialProj1 (conjDiff U B₀) ≠ 0` (and `eqCoord1 (conjDiff U B₀) 0 = 0`, so `{I, conjDiff U B₀}`
ALWAYS spans a 2D equatorial subspace!). -/
theorem exists_nonzero_conjDiff_pauliXY_of_non_scalar (U : QMat)
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hNonScalar : ∀ c : ℂ, U ≠ c • (1 : QMat)) :
    ∃ B₀ : QMat, B₀.IsHermitian ∧ eqCoord1 (conjDiff U B₀) ≠ 0 := by
  by_contra! hAll
  have hx0 : eqCoord1 (conjDiff U (pauli3 1)) 1 = 0 :=
    congrFun (hAll (pauli3 1) pauli3_1_isHermitian) 1
  have hy0 : eqCoord1 (conjDiff U (pauli3 2)) 2 = 0 :=
    congrFun (hAll (pauli3 2) pauli3_2_isHermitian) 2
  have hSum := eqCoord1_conjDiff_pauliX_add_pauliY U
  rw [hx0, hy0, add_zero] at hSum
  have hRe1 : (star (U 0 0) * U 1 1).re = 1 := by linarith
  -- From unitarity: |U 0 0|^2 + |U 0 1|^2 = 1 and |U 1 0|^2 + |U 1 1|^2 = 1
  have hRow0 : Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 :=
    (unitary2_adjugate_entries U hUl hUr).2.1
  have hRow1 : Complex.normSq (U 1 0) + Complex.normSq (U 1 1) = 1 := by
    have h11 := congrFun (congrFun hUr 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.star_def] at h11
    have hEq : ((Complex.normSq (U 1 0) + Complex.normSq (U 1 1) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      exact h11
    exact Complex.ofReal_injective (by simpa using hEq)
  -- Check |U 0 0 - U 1 1|^2 + |U 0 1|^2 + |U 1 0|^2 = 0!
  have hDiff0 :
      Complex.normSq (U 0 0 - U 1 1) + Complex.normSq (U 0 1) + Complex.normSq (U 1 0) = 0 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hRow0 hRow1 ⊢
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hRe1
    linarith
  have h0 : Complex.normSq (U 0 0 - U 1 1) = 0 := by
    nlinarith [Complex.normSq_nonneg (U 0 0 - U 1 1), Complex.normSq_nonneg (U 0 1),
      Complex.normSq_nonneg (U 1 0)]
  have h01 : U 0 1 = 0 := Complex.normSq_eq_zero.mp (by
    nlinarith [Complex.normSq_nonneg (U 0 0 - U 1 1), Complex.normSq_nonneg (U 0 1),
      Complex.normSq_nonneg (U 1 0)])
  have h10 : U 1 0 = 0 := Complex.normSq_eq_zero.mp (by
    nlinarith [Complex.normSq_nonneg (U 0 0 - U 1 1), Complex.normSq_nonneg (U 0 1),
      Complex.normSq_nonneg (U 1 0)])
  have hEqDiag : U 0 0 = U 1 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
  apply hNonScalar (U 0 0)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h01, h10, hEqDiag]

/-- **Elementary `3×3` `2×2`-Zero-Block Determinant Law:**
If two linearly independent row vectors `u₁, u₂ : Fin 3 → ℝ` annihilate two linearly independent
column vectors `v₁, v₂ : Fin 3 → ℝ` across a `3×3` real matrix `M`, then `M.det = 0`! -/
theorem det_eq_zero_of_two_by_two_annihilation (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u₁ u₂ v₁ v₂ : Fin 3 → ℝ)
    (huInd : ∀ a b : ℝ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0)
    (hvInd : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0)
    (h11 : dotProduct u₁ (M.mulVec v₁) = 0)
    (h12 : dotProduct u₁ (M.mulVec v₂) = 0)
    (h21 : dotProduct u₂ (M.mulVec v₁) = 0)
    (h22 : dotProduct u₂ (M.mulVec v₂) = 0) :
    M.det = 0 := by
  let w₁ : Fin 3 → ℝ := M.mulVec v₁
  let w₂ : Fin 3 → ℝ := M.mulVec v₂
  -- Cross product `n = u₁ × u₂` in `ℝ³`
  let n0 : ℝ := u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1
  let n1 : ℝ := u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2
  let n2 : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  have hn_ne : n0 ≠ 0 ∨ n1 ≠ 0 ∨ n2 ≠ 0 := by
    by_contra hZero
    push_neg at hZero
    rcases hZero with ⟨hn0, hn1, hn2⟩
    by_cases h0 : u₁ 0 ≠ 0
    · have hLin : (u₂ 0) • u₁ + (-u₁ 0) • u₂ = 0 := by
        funext i; fin_cases i
        · change u₂ 0 * u₁ 0 + -u₁ 0 * u₂ 0 = 0; ring
        · change u₂ 0 * u₁ 1 + -u₁ 0 * u₂ 1 = 0; dsimp only [n2] at hn2; linarith
        · change u₂ 0 * u₁ 2 + -u₁ 0 * u₂ 2 = 0; dsimp only [n1] at hn1; linarith
      exact h0 (neg_eq_zero.mp (huInd _ _ hLin).2)
    · by_cases h1 : u₁ 1 ≠ 0
      · have hLin : (u₂ 1) • u₁ + (-u₁ 1) • u₂ = 0 := by
          funext i; fin_cases i
          · change u₂ 1 * u₁ 0 + -u₁ 1 * u₂ 0 = 0; dsimp only [n2] at hn2; linarith
          · change u₂ 1 * u₁ 1 + -u₁ 1 * u₂ 1 = 0; ring
          · change u₂ 1 * u₁ 2 + -u₁ 1 * u₂ 2 = 0; dsimp only [n0] at hn0; linarith
        exact h1 (neg_eq_zero.mp (huInd _ _ hLin).2)
      · by_cases h2 : u₁ 2 ≠ 0
        · have hLin : (u₂ 2) • u₁ + (-u₁ 2) • u₂ = 0 := by
            funext i; fin_cases i
            · change u₂ 2 * u₁ 0 + -u₁ 2 * u₂ 0 = 0; dsimp only [n1] at hn1; linarith
            · change u₂ 2 * u₁ 1 + -u₁ 2 * u₂ 1 = 0; dsimp only [n0] at hn0; linarith
            · change u₂ 2 * u₁ 2 + -u₁ 2 * u₂ 2 = 0; ring
          exact h2 (neg_eq_zero.mp (huInd _ _ hLin).2)
        · push_neg at h0 h1 h2
          have hu1z : (1 : ℝ) • u₁ + (0 : ℝ) • u₂ = 0 := by
            funext i; fin_cases i <;> simp [h0, h1, h2]
          exact one_ne_zero (huInd 1 0 hu1z).1
  -- Any vector `w` orthogonal to both `u₁` and `u₂` is proportional to `n = (n0, n1, n2)`!
  have hProp (w : Fin 3 → ℝ) (h1 : dotProduct u₁ w = 0) (h2 : dotProduct u₂ w = 0) :
      ∃ c : ℝ, w 0 = c * n0 ∧ w 1 = c * n1 ∧ w 2 = c * n2 := by
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2
    have h01 : w 0 * n1 = w 1 * n0 := by
      dsimp only [n0, n1]; linear_combination -u₂ 2 * h1 + u₁ 2 * h2
    have h02 : w 0 * n2 = w 2 * n0 := by
      dsimp only [n0, n2]; linear_combination u₂ 1 * h1 - u₁ 1 * h2
    have h12' : w 1 * n2 = w 2 * n1 := by
      dsimp only [n1, n2]; linear_combination -u₂ 0 * h1 + u₁ 0 * h2
    rcases hn_ne with hne | hne | hne
    · refine ⟨w 0 / n0, ?_, ?_, ?_⟩
      · exact (div_mul_cancel₀ _ hne).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h01.symm
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h02.symm
    · refine ⟨w 1 / n1, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h01
      · exact (div_mul_cancel₀ _ hne).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h12'.symm
    · refine ⟨w 2 / n2, ?_, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h02
      · rw [div_mul_eq_mul_div, eq_div_iff hne]; exact h12'
      · exact (div_mul_cancel₀ _ hne).symm
  obtain ⟨c₁, hc10, hc11, hc12⟩ := hProp w₁ h11 h21
  obtain ⟨c₂, hc20, hc21, hc22⟩ := hProp w₂ h12 h22
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  by_cases hc : c₁ = 0 ∧ c₂ = 0
  · refine ⟨v₁, fun hv => one_ne_zero (hvInd 1 0 (by simp [hv])).1, ?_⟩
    funext i; fin_cases i <;> simp [w₁, hc10, hc11, hc12, hc.1]
  · refine ⟨c₂ • v₁ + (-c₁) • v₂, ?_, ?_⟩
    · intro h0
      have ⟨h20, h10⟩ := hvInd c₂ (-c₁) h0
      exact hc ⟨neg_eq_zero.mp h10, h20⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      funext i
      fin_cases i <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      · change c₂ * w₁ 0 + -c₁ * w₂ 0 = 0; rw [hc10, hc20]; ring
      · change c₂ * w₁ 1 + -c₁ * w₂ 1 = 0; rw [hc11, hc21]; ring
      · change c₂ * w₁ 2 + -c₁ * w₂ 2 = 0; rw [hc12, hc22]; ring

/-- Helper: trace bilinear pairing of `equatorialCoeff R` with `(eqCoord1 A, eqCoord1 B)` when
`A ⊗ B ∈ orbitEffectSpan ctx`. -/
private lemma equatorialCoeff_dot_eq_zero_of_tensor_mem
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) {R : PMat} (hR : R ∈ equatorialDual ctx)
    (A M : QMat) (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hMem : A ⊗ₖ M ∈ orbitEffectSpan ctx) :
    dotProduct (eqCoord1 A) ((equatorialCoeff R).mulVec (eqCoord1 M)) = 0 := by
  have hProj : InOrbitPlusPerp ctx (equatorialProj1 A ⊗ₖ equatorialProj1 M) := by
    rw [← equatorialProj_kronecker A M hA hM]
    exact inOrbitPlusPerp_equatorialProj ctx (inOrbitPlusPerp_of_mem_orbitEffectSpan ctx hMem)
  have hTr : (R * (equatorialProj1 A ⊗ₖ equatorialProj1 M)).trace = 0 :=
    trace_eq_zero_of_equatorialDual_inOrbitPlusPerp ctx hR hProj
  have hTrBasis (μ ν : Fin 3) :
      (R * (pauli3 μ ⊗ₖ pauli3 ν)).trace = 4 * ((equatorialCoeff R μ ν : ℝ) : ℂ) := by
    have hP : (pauli3 μ ⊗ₖ pauli3 ν).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker]
      have h3 (i : Fin 3) : (pauli3 i).IsHermitian := by
        fin_cases i
        · ext a b; fin_cases a <;> fin_cases b <;> simp [pauli3, Matrix.conjTranspose_apply]
        · exact pauli3_1_isHermitian
        · exact pauli3_2_isHermitian
      rw [(h3 μ).eq, (h3 ν).eq]
    have hIm : ((R * (pauli3 μ ⊗ₖ pauli3 ν)).trace).im = 0 := by
      have hConj : star ((R * (pauli3 μ ⊗ₖ pauli3 ν)).trace) = (R * (pauli3 μ ⊗ₖ pauli3 ν)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR.1.1.eq, hP.eq,
          Matrix.trace_mul_comm]
      have h := congrArg Complex.im hConj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    apply Complex.ext
    · simp [equatorialCoeff]; ring
    · simp [hIm]
  have hKron : equatorialProj1 A ⊗ₖ equatorialProj1 M =
      ∑ μ : Fin 3, ∑ ν : Fin 3,
        (((eqCoord1 A μ * eqCoord1 M ν : ℝ) : ℂ)) • (pauli3 μ ⊗ₖ pauli3 ν) := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [equatorialProj1, Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hKron, Matrix.mul_sum, Matrix.trace_sum] at hTr
  have hExpand :
      (∑ μ : Fin 3, (R * ∑ ν : Fin 3,
        ((eqCoord1 A μ * eqCoord1 M ν : ℝ) : ℂ) • (pauli3 μ ⊗ₖ pauli3 ν)).trace) =
      4 * ((dotProduct (eqCoord1 A) ((equatorialCoeff R).mulVec (eqCoord1 M)) : ℝ) : ℂ) := by
    simp only [Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, hTrBasis, dotProduct, Matrix.mulVec, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [hExpand] at hTr
  have hRe := congrArg Complex.re hTr
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hRe
  exact (mul_eq_zero.mp hRe).resolve_left (by norm_num)

/-- **ALL-CLOCK (EQUATORIAL & NON-EQUATORIAL!) RANK-2 ALICE `Dg - g` CLOSURE (ZERO `PosDef`!):**
Whenever TWO Alice order contractions `(A₁, A₂)` (each either `reHerm` or `imHerm` of
`aliceOrderContract g_i X_i 1` for ANY admitted Alice gates `g₁, g₂` and `X₁, X₂ ∈ Ker_T`) have
linearly independent equatorial coordinate vectors `eqCoord1 A₁, eqCoord1 A₂ : Fin 3 → ℝ`,
`False` holds UNCONDITIONALLY — for **BOTH equatorial AND non-equatorial relative-clock axes**,
singular rank-3 AND faithful rank-4 `ω`, ZERO `PosDef`! -/
theorem false_of_alice_order_rank2_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g₁ g₂ : SiteGate B)
    (hg₁Mem : localLiftA g₁ ∈ ctx.G) (hg₁Unit : g₁ᴴ * g₁ = 1)
    (hg₂Mem : localLiftA g₂ ∈ ctx.G) (hg₂Unit : g₂ᴴ * g₂ = 1)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hIndep : ∀ a b : ℝ,
      a • eqCoord1 (if useIm₁ then imHerm (aliceOrderContract g₁ X₁ 1)
                    else reHerm (aliceOrderContract g₁ X₁ 1)) +
      b • eqCoord1 (if useIm₂ then imHerm (aliceOrderContract g₂ X₂ 1)
                    else reHerm (aliceOrderContract g₂ X₂ 1)) = 0 →
      a = 0 ∧ b = 0) : False := by
  let U_B : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB := relClock_unitary (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hUB_ns : ∀ c : ℂ, U_B ≠ c • (1 : QMat) := by
    intro c hc
    apply ctx.hTO_not_prop.2 c⁻¹
    have hc_ne : c ≠ 0 := by
      intro h0
      have h1 : U_Bᴴ * U_B = 1 := hUB.1
      rw [hc, h0, zero_smul, Matrix.mul_zero] at h1
      exact zero_ne_one h1
    calc ctx.LB 0 = ctx.LB 0 * (U_B * U_Bᴴ) := by rw [hUB.2, Matrix.mul_one]
      _ = (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 * U_Bᴴ := by simp only [U_B, Matrix.mul_assoc]
      _ = ctx.LB 1 * U_Bᴴ := by rw [(ctx.hLB_unit 0).2, Matrix.one_mul]
      _ = ctx.LB 1 * (star c • (1 : QMat)) := by
            rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      _ = star c • ctx.LB 1 := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = c⁻¹ • ctx.LB 1 := by
            congr 1
            have h1 : (U_Bᴴ * U_B) 0 0 = (1 : QMat) 0 0 := congrFun (congrFun hUB.1 0) 0
            rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul] at h1
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h1
            exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h1)
  obtain ⟨B₀, hB₀, hCDne⟩ := exists_nonzero_conjDiff_pauliXY_of_non_scalar U_B hUB.1 hUB.2 hUB_ns
  let A₁ : QMat := if useIm₁ then imHerm (aliceOrderContract g₁ X₁ 1)
                   else reHerm (aliceOrderContract g₁ X₁ 1)
  let A₂ : QMat := if useIm₂ then imHerm (aliceOrderContract g₂ X₂ 1)
                   else reHerm (aliceOrderContract g₂ X₂ 1)
  have hA₁H : A₁.IsHermitian := by
    cases useIm₁ <;> simp [A₁, reHerm_isHermitian, imHerm_isHermitian]
  have hA₂H : A₂.IsHermitian := by
    cases useIm₂ <;> simp [A₂, reHerm_isHermitian, imHerm_isHermitian]
  have hA₁I : A₁ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g₁ hg₁Mem X₁ hX₁ 1).1
    · exact (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g₁ hg₁Mem X₁ hX₁ 1).2
  have hA₂I : A₂ ⊗ₖ (1 : QMat) ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g₂ hg₂Mem X₂ hX₂ 1).1
    · exact (reHerm_imHerm_aliceOrderContract_tensor_one_mem ctx g₂ hg₂Mem X₂ hX₂ 1).2
  have hA₁D : A₁ ⊗ₖ conjDiff U_B B₀ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (alice_dg_pullback_mem_orbitEffectSpan ctx g₁ hg₁Mem hg₁Unit B₀ hB₀ X₁ hX₁).1
    · exact (alice_dg_pullback_mem_orbitEffectSpan ctx g₁ hg₁Mem hg₁Unit B₀ hB₀ X₁ hX₁).2
  have hA₂D : A₂ ⊗ₖ conjDiff U_B B₀ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (alice_dg_pullback_mem_orbitEffectSpan ctx g₂ hg₂Mem hg₂Unit B₀ hB₀ X₂ hX₂).1
    · exact (alice_dg_pullback_mem_orbitEffectSpan ctx g₂ hg₂Mem hg₂Unit B₀ hB₀ X₂ hX₂).2
  -- Show `eqCoord1 (1 : QMat)` and `eqCoord1 (conjDiff U_B B₀)` are linearly independent!
  have hOne0 : eqCoord1 (1 : QMat) 0 = 1 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hOne1 : eqCoord1 (1 : QMat) 1 = 0 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hOne2 : eqCoord1 (1 : QMat) 2 = 0 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hCD0 : eqCoord1 (conjDiff U_B B₀) 0 = 0 := eqCoord1_conjDiff_zero hUB.2
  have hvInd : ∀ a b : ℝ, a • eqCoord1 (1 : QMat) + b • eqCoord1 (conjDiff U_B B₀) = 0 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 := congrFun hab 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hOne0, hCD0,
      mul_one, mul_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    by_contra hb
    apply hCDne
    funext i
    have hi := congrFun hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, zero_mul,
      zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left hb
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 A₁) (eqCoord1 A₂) (eqCoord1 (1 : QMat)) (eqCoord1 (conjDiff U_B B₀))
    hIndep hvInd
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR A₁ 1 hA₁H Matrix.isHermitian_one hA₁I)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR A₁ (conjDiff U_B B₀) hA₁H
      (conjDiff_isHermitian U_B B₀ hB₀) hA₁D)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR A₂ 1 hA₂H Matrix.isHermitian_one hA₂I)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR A₂ (conjDiff U_B B₀) hA₂H
      (conjDiff_isHermitian U_B B₀ hB₀) hA₂D)

/-- **ALL-CLOCK (EQUATORIAL & NON-EQUATORIAL!) RANK-2 BOB `Dg - g` CLOSURE (ZERO `PosDef`!):**
Exact Bob mirror! -/
theorem false_of_bob_order_rank2_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL₁ hL₂ : SiteGate B)
    (hh₁Mem : localLiftB hL₁ ∈ ctx.G) (hh₁Unit : hL₁ᴴ * hL₁ = 1)
    (hh₂Mem : localLiftB hL₂ ∈ ctx.G) (hh₂Unit : hL₂ᴴ * hL₂ = 1)
    (X₁ X₂ : CMatrix (Bus B) (Bus B))
    (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
    (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
    (useIm₁ useIm₂ : Bool)
    (hIndep : ∀ a b : ℝ,
      a • eqCoord1 (if useIm₁ then imHerm (bobOrderContract hL₁ X₁ 1)
                    else reHerm (bobOrderContract hL₁ X₁ 1)) +
      b • eqCoord1 (if useIm₂ then imHerm (bobOrderContract hL₂ X₂ 1)
                    else reHerm (bobOrderContract hL₂ X₂ 1)) = 0 →
      a = 0 ∧ b = 0) : False := by
  let U_A : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
  have hUA := relClock_unitary (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hUA_ns : ∀ c : ℂ, U_A ≠ c • (1 : QMat) := by
    intro c hc
    apply ctx.hTO_not_prop.1 c⁻¹
    have hc_ne : c ≠ 0 := by
      intro h0
      have h1 : U_Aᴴ * U_A = 1 := hUA.1
      rw [hc, h0, zero_smul, Matrix.mul_zero] at h1
      exact zero_ne_one h1
    calc ctx.LA 0 = ctx.LA 0 * (U_A * U_Aᴴ) := by rw [hUA.2, Matrix.mul_one]
      _ = (ctx.LA 0 * (ctx.LA 0)ᴴ) * ctx.LA 1 * U_Aᴴ := by simp only [U_A, Matrix.mul_assoc]
      _ = ctx.LA 1 * U_Aᴴ := by rw [(ctx.hLA_unit 0).2, Matrix.one_mul]
      _ = ctx.LA 1 * (star c • (1 : QMat)) := by
            rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      _ = star c • ctx.LA 1 := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = c⁻¹ • ctx.LA 1 := by
            congr 1
            have h1 : (U_Aᴴ * U_A) 0 0 = (1 : QMat) 0 0 := congrFun (congrFun hUA.1 0) 0
            rw [hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul] at h1
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h1
            exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h1)
  obtain ⟨A₀, hA₀, hCDne⟩ := exists_nonzero_conjDiff_pauliXY_of_non_scalar U_A hUA.1 hUA.2 hUA_ns
  let M₁ : QMat := if useIm₁ then imHerm (bobOrderContract hL₁ X₁ 1)
                   else reHerm (bobOrderContract hL₁ X₁ 1)
  let M₂ : QMat := if useIm₂ then imHerm (bobOrderContract hL₂ X₂ 1)
                   else reHerm (bobOrderContract hL₂ X₂ 1)
  have hM₁H : M₁.IsHermitian := by
    cases useIm₁ <;> simp [M₁, reHerm_isHermitian, imHerm_isHermitian]
  have hM₂H : M₂.IsHermitian := by
    cases useIm₂ <;> simp [M₂, reHerm_isHermitian, imHerm_isHermitian]
  have hIM₁ : (1 : QMat) ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL₁ hh₁Mem X₁ hX₁ 1).1
    · exact (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL₁ hh₁Mem X₁ hX₁ 1).2
  have hIM₂ : (1 : QMat) ⊗ₖ M₂ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL₂ hh₂Mem X₂ hX₂ 1).1
    · exact (reHerm_imHerm_bobOrderContract_tensor_one_mem ctx hL₂ hh₂Mem X₂ hX₂ 1).2
  have hDM₁ : conjDiff U_A A₀ ⊗ₖ M₁ ∈ orbitEffectSpan ctx := by
    cases useIm₁
    · exact (bob_dg_pullback_mem_orbitEffectSpan ctx hL₁ hh₁Mem hh₁Unit A₀ hA₀ X₁ hX₁).1
    · exact (bob_dg_pullback_mem_orbitEffectSpan ctx hL₁ hh₁Mem hh₁Unit A₀ hA₀ X₁ hX₁).2
  have hDM₂ : conjDiff U_A A₀ ⊗ₖ M₂ ∈ orbitEffectSpan ctx := by
    cases useIm₂
    · exact (bob_dg_pullback_mem_orbitEffectSpan ctx hL₂ hh₂Mem hh₂Unit A₀ hA₀ X₂ hX₂).1
    · exact (bob_dg_pullback_mem_orbitEffectSpan ctx hL₂ hh₂Mem hh₂Unit A₀ hA₀ X₂ hX₂).2
  have hOne0 : eqCoord1 (1 : QMat) 0 = 1 := by
    simp [eqCoord1, pauli3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hCD0 : eqCoord1 (conjDiff U_A A₀) 0 = 0 := eqCoord1_conjDiff_zero hUA.2
  have huInd : ∀ a b : ℝ, a • eqCoord1 (1 : QMat) + b • eqCoord1 (conjDiff U_A A₀) = 0 →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 := congrFun hab 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hOne0, hCD0,
      mul_one, mul_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    by_contra hb
    apply hCDne
    funext i
    have hi := congrFun hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, zero_mul,
      zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left hb
  refine false_of_det_zero_on_equatorialDual_singular ctx h fun R hR => ?_
  exact det_eq_zero_of_two_by_two_annihilation (equatorialCoeff R)
    (eqCoord1 (1 : QMat)) (eqCoord1 (conjDiff U_A A₀)) (eqCoord1 M₁) (eqCoord1 M₂)
    huInd hIndep
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR 1 M₁ Matrix.isHermitian_one hM₁H hIM₁)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR 1 M₂ Matrix.isHermitian_one hM₂H hIM₂)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR (conjDiff U_A A₀) M₁
      (conjDiff_isHermitian U_A A₀ hA₀) hM₁H hDM₁)
    (equatorialCoeff_dot_eq_zero_of_tensor_mem ctx hR (conjDiff U_A A₀) M₂
      (conjDiff_isHermitian U_A A₀ hA₀) hM₂H hDM₂)

/-- Single-gate specialization: whenever `reHerm` and `imHerm` of a SINGLE Alice contraction
`aliceOrderContract g X 1` are linearly independent in `ℝ³`, `False` holds for ALL clock axes! -/
theorem false_of_alice_single_gate_re_im_indep_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hIndep : ∀ a b : ℝ,
      a • eqCoord1 (reHerm (aliceOrderContract g X 1)) +
      b • eqCoord1 (imHerm (aliceOrderContract g X 1)) = 0 → a = 0 ∧ b = 0) : False :=
  false_of_alice_order_rank2_all_clocks ctx h g g hgMem hgUnit hgMem hgUnit X X hX hX false true hIndep

/-- Exact Bob single-gate specialization. -/
theorem false_of_bob_single_gate_re_im_indep_all_clocks
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
    (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (hIndep : ∀ a b : ℝ,
      a • eqCoord1 (reHerm (bobOrderContract hL X 1)) +
      b • eqCoord1 (imHerm (bobOrderContract hL X 1)) = 0 → a = 0 ∧ b = 0) : False :=
  false_of_bob_order_rank2_all_clocks ctx h hL hL hhMem hhUnit hhMem hhUnit X X hX hX false true hIndep

/-! ## Section 3: Unconditional All-Bus (`|B| ≥ 1`) Matter-Factoring Terminal Closure (ZERO `PosDef`, ZERO `hCert`!) -/

/-- Exact `compressedEffect` for a matter-factoring terminal `T = V ⊗ₖ U`. -/
private lemma compressedEffect_factor_eq' {B : Type} [Fintype B] [DecidableEq B]
    (ω : PMat) (hTr : ω.trace = 1) (V : PMat) (hVl : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (k i j : Bus B) :
    compressedEffect ω (V ⊗ₖ U) k i j = star (U k i) * U k j := by
  have hConj : (V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U) =
      (1 : PMat) ⊗ₖ (Uᴴ * Matrix.single k k (1 : ℂ) * U) := by
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVl]
  have hEnt (p q : Path) :
      ((V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U)) (q, i) (p, j) =
      (if q = p then (1 : ℂ) else 0) * (star (U k i) * U k j) := by
    rw [hConj, Matrix.kroneckerMap_apply, Matrix.one_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · simp
    · intro r _ hr
      have h0 : ∑ x : Bus B, star (U x i) * (if k = x ∧ k = r then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hr]
      rw [h0, zero_mul]
    · simp
  unfold compressedEffect
  calc ∑ p : Path, ∑ q : Path,
          ω p q * ((V ⊗ₖ U)ᴴ * ((1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)) * (V ⊗ₖ U)) (q, i) (p, j)
      = ∑ p : Path, ∑ q : Path, ω p q * ((if q = p then (1 : ℂ) else 0) * (star (U k i) * U k j)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hEnt p q]
    _ = ∑ p : Path, ω p p * (star (U k i) * U k j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · simp
    _ = ω.trace * (star (U k i) * U k j) := by rw [← Finset.sum_mul]; rfl
    _ = star (U k i) * U k j := by rw [hTr, one_mul]

/-- **NO SAME-ORDER `H`-EDGE ON ANY MATTER-FACTORING TERMINAL (ARBITRARY FINITE NONEMPTY `B`!):**
Via `h.kernel`, `h.small`, and unitary row-norm counting `(S.card : ℝ) ≤ 2`, any same-order
`H`-edge (`i₀.1 = j₀.1`) on `ctx.T = V ⊗ₖ U` contradicts `r3_terminal_same_order_edge_requires_third_arrival_label`
WITHOUT EVEN NEEDING `hCompare`! -/
theorem matter_factoring_same_order_edge_false
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (V : PMat) (hVl : Vᴴ * V = 1)
    (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hT : ctx.T = V ⊗ₖ U)
    (i₀ j₀ : Bus B) (hEdge : h.H j₀ i₀ ≠ 0) (hSame : i₀.1 = j₀.1) : False := by
  have hij : i₀ ≠ j₀ := fun heq => hEdge (by rw [heq]; exact h.diagonal_zero _)
  -- Step 1: Any two distinct entries in the same row of `U` must be an `H`-edge!
  have hRowEdge (k a b : Bus B) (hab : a ≠ b) (ha : U k a ≠ 0) (hb : U k b ≠ 0) :
      h.H a b ≠ 0 := by
    intro hH0
    have hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single b a (1 : ℂ)) := by
      apply (h.kernel _).mpr
      refine ⟨fun x => ?_, ?_⟩
      · simp [show ¬ (b = x ∧ a = x) from fun hEq => hab (hEq.2.trans hEq.1.symm)]
      · simpa only [Matrix.trace_mul_single, one_smul, MulOpposite.op_one] using hH0
    have hEk := hKer.1 k
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, hT,
      compressedEffect_factor_eq' ctx.ω.matrix ctx.ω.trace_one V hVl U k a b] at hEk
    exact mul_ne_zero (star_ne_zero.mpr ha) hb hEk
  -- Step 2: `i₀` and `j₀` lie in the same connected component of `H`, which has card ≤ 2 (`h.small`)!
  have hCompEq : compOf h.H h.hermitian j₀ = compOf h.H h.hermitian i₀ := by
    by_contra hne
    exact hEdge (H_eq_zero_across_comp h.H h.hermitian hne)
  have hCompOnly (r : Bus B) (hr : compOf h.H h.hermitian r = compOf h.H h.hermitian i₀) :
      r = i₀ ∨ r = j₀ := by
    by_contra hNot
    push_neg at hNot
    have hSub : ({i₀, j₀, r} : Finset (Bus B)) ⊆ compSet h.H h.hermitian (compOf h.H h.hermitian i₀) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact hCompEq
      · exact hr
    have hCard3 : ({i₀, j₀, r} : Finset (Bus B)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hNot.2.symm
      · simp [hij, Ne.symm hNot.1]
    have hLe2 := h.small (compOf h.H h.hermitian i₀)
    have h3Le := hCard3 ▸ Finset.card_le_card hSub
    omega
  -- Step 3: Define `S = {k | U k i₀ ≠ 0 ∨ U k j₀ ≠ 0}`. Every `k ∈ S` has `U k r = 0` for `r ∉ {i₀, j₀}`!
  let S : Finset (Bus B) := Finset.univ.filter (fun k => U k i₀ ≠ 0 ∨ U k j₀ ≠ 0)
  have hRowSupp (k : Bus B) (hk : k ∈ S) (r : Bus B) (hri : r ≠ i₀) (hrj : r ≠ j₀) :
      U k r = 0 := by
    by_contra hkr
    have hk' : U k i₀ ≠ 0 ∨ U k j₀ ≠ 0 := (Finset.mem_filter.mp hk).2
    have hCompR : compOf h.H h.hermitian r = compOf h.H h.hermitian i₀ := by
      rcases hk' with hi | hj
      · by_contra hne
        exact hRowEdge k i₀ r hri.symm hi hkr (H_eq_zero_across_comp h.H h.hermitian (Ne.symm hne))
      · by_contra hne
        have hne' : compOf h.H h.hermitian j₀ ≠ compOf h.H h.hermitian r := by
          rw [hCompEq]; exact Ne.symm hne
        exact hRowEdge k j₀ r hrj.symm hj hkr (H_eq_zero_across_comp h.H h.hermitian hne')
    rcases hCompOnly r hCompR with rfl | rfl
    · exact hri rfl
    · exact hrj rfl
  -- Step 4: Unitary row-norm counting: `(S.card : ℝ) = ∑ k ∈ S, (|U k i₀|^2 + |U k j₀|^2) ≤ 1 + 1 = 2`!
  have hRowSum (k : Bus B) (hk : k ∈ S) :
      Complex.normSq (U k i₀) + Complex.normSq (U k j₀) = 1 := by
    have hkk := congrFun (congrFun hUr k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have hSub : ∑ r : Bus B, U k r * star (U k r) =
        U k i₀ * star (U k i₀) + U k j₀ * star (U k j₀) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, j₀} : Finset (Bus B))),
        Finset.sum_pair hij]
      intro r _ hr
      have hr' : r ≠ i₀ ∧ r ≠ j₀ := by simpa using hr
      rw [hRowSupp k hk r hr'.1 hr'.2, zero_mul]
    rw [hSub] at hkk
    have hEq : ((Complex.normSq (U k i₀) + Complex.normSq (U k j₀) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      simpa [Complex.star_def] using hkk
    exact Complex.ofReal_injective (by simpa using hEq)
  have hColSum (a : Bus B) : ∑ k : Bus B, Complex.normSq (U k a) = 1 := by
    have haa := congrFun (congrFun hUl a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at haa
    have hEq : ((∑ k : Bus B, Complex.normSq (U k a) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      calc ∑ k : Bus B, (Complex.normSq (U k a) : ℂ)
          = ∑ k : Bus B, star (U k a) * U k a := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Complex.mul_conj, Complex.star_def, mul_comm]
        _ = 1 := haa
    exact Complex.ofReal_injective (by simpa using hEq)
  have hCardLe2 : S.card ≤ 2 := by
    have hReal : (S.card : ℝ) ≤ 2 := by
      calc (S.card : ℝ) = ∑ k ∈ S, (1 : ℝ) := by simp
        _ = ∑ k ∈ S, (Complex.normSq (U k i₀) + Complex.normSq (U k j₀)) :=
              Finset.sum_congr rfl fun k hk => (hRowSum k hk).symm
        _ = (∑ k ∈ S, Complex.normSq (U k i₀)) + (∑ k ∈ S, Complex.normSq (U k j₀)) :=
              Finset.sum_add_distrib
        _ ≤ (∑ k : Bus B, Complex.normSq (U k i₀)) + (∑ k : Bus B, Complex.normSq (U k j₀)) :=
              add_le_add
                (Finset.sum_le_univ_sum_of_nonneg fun k => Complex.normSq_nonneg _)
                (Finset.sum_le_univ_sum_of_nonneg fun k => Complex.normSq_nonneg _)
        _ = 1 + 1 := by rw [hColSum i₀, hColSum j₀]
        _ = 2 := by norm_num
    exact_mod_cast hReal
  -- Step 5: Pick `u ≠ v : Bus B` covering `S` and contradict `r3_terminal_same_order_edge_requires_third_arrival_label`!
  have hExPair : ∃ u v : Bus B, u ≠ v ∧ ∀ k ∈ S, k = u ∨ k = v := by
    let b0 : B := Classical.arbitrary B
    by_cases h0 : S.card = 0
    · refine ⟨(0, b0), (1, b0), by simp, fun k hk => ?_⟩
      exact ((Finset.card_eq_zero.mp h0) ▸ hk |> Finset.notMem_empty k).elim
    · by_cases h1 : S.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        let v : Bus B := if u.1 = 0 then (1, u.2) else (0, u.2)
        have huv : u ≠ v := by
          rcases u with ⟨a, bu⟩
          fin_cases a <;> simp [v]
        refine ⟨u, v, huv, fun k hk => Or.inl (by simpa [hu] using hk)⟩
      · have h2 : S.card = 2 := by omega
        obtain ⟨u, v, huv, hS2⟩ := Finset.card_eq_two.mp h2
        exact ⟨u, v, huv, fun k hk => by simpa [hS2] using hk⟩
  obtain ⟨u, v, huv, hCover⟩ := hExPair
  obtain ⟨k, hku, hkv, p, q, hTne⟩ := r3_terminal_same_order_edge_requires_third_arrival_label
    ctx h.H h.diagonal_zero h.kernel i₀ j₀ u v hEdge hSame huv
  have hkS : k ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hTne with hTi | hTj
    · left; intro h0
      exact hTi (by rw [hT, Matrix.kroneckerMap_apply, h0, mul_zero])
    · right; intro h0
      exact hTj (by rw [hT, Matrix.kroneckerMap_apply, h0, mul_zero])
  rcases hCover k hkS with rfl | rfl
  · exact hku rfl
  · exact hkv rfl

/-- **UNCONDITIONAL ALL-BUS (`|B| ≥ 1`) MATTER-FACTORING TERMINAL EXCLUSION (Branch-Local):**
Closes EVERY matter-factoring terminal `ctx.T = V ⊗ₖ U` on ANY finite nonempty bus `B`,
for BOTH cross-order AND same-order `H`-edges, arbitrary word length, ZERO `PosDef`! -/
theorem false_of_matter_factoring_terminal_all_bus
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (V : PMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hT_fact : ctx.T = V ⊗ₖ U)
    (A : PMat) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hCompare : reachedOrderReflection ctx *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f) : False := by
  obtain ⟨i₀, j₀, hEdge⟩ : ∃ i₀ j₀, h.H i₀ j₀ ≠ 0 := by
    by_contra! hAll; exact h.nonzero (Matrix.ext hAll)
  by_cases hSame : i₀.1 = j₀.1
  · exact matter_factoring_same_order_edge_false ctx h V hVl U hUl hUr hT_fact
      j₀ i₀ hEdge hSame.symm
  · exact false_of_matter_factoring_terminal_cross_order_edge ctx h wordLetters temporalLetters
      hW hD hT_word V hVl hVr U hUl hUr hT_fact A f hf hCompare i₀ j₀ hEdge hSame

/-- Helper: `h.H ∈ actualShadowSubspace ctx` (public replica of `EqEqMatchCloseAll.phase_mem_shadow`). -/
private lemma phase_mem_shadow' {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx) :
    h.H ∈ actualShadowSubspace ctx := by
  obtain ⟨k, i, j, hij, hk⟩ := r3_terminal_has_nondiagonal_population ctx h.H
    h.diagonal_zero h.nonzero h.kernel
  obtain ⟨d, t, ht⟩ := compressedEffect_in_L_real ctx h.H h.hermitian h.diagonal_zero
    h.nonzero h.kernel ctx.T ctx.hT_mem k
  have ht0 : t ≠ 0 := by
    intro hz
    apply hk
    rw [ht, hz]
    simp [Matrix.diagonal_apply_ne _ hij]
  have hd : Matrix.diagonal (fun r => (d r : ℂ)) ∈ actualShadowSubspace ctx := by
    apply diagRealSubspace_le_actualShadow ctx
    let D := diagRealSubspace (Bus B)
    have hsum : (∑ r : Bus B, d r • Matrix.single r r (1 : ℂ)) ∈ D :=
      D.sum_mem fun r _ => D.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    convert hsum using 1
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply]
    by_cases he : r = s
    · subst s
      rw [Finset.sum_eq_single r]
      · simp [Complex.real_smul]
      · intro x _ hx; simp [hx]
      · simp
    · rw [Matrix.diagonal_apply_ne _ he]
      symm
      exact Finset.sum_eq_zero fun x _ => by
        rw [if_neg (fun hx => he (hx.1.symm.trans hx.2)), smul_zero]
  have he : compressedEffect ctx.ω.matrix ctx.T k ∈ actualShadowSubspace ctx :=
    Submodule.subset_span (Or.inl ⟨k, rfl⟩)
  rw [ht] at he
  have hs := (actualShadowSubspace ctx).sub_mem he hd
  rw [add_sub_cancel_left] at hs
  have hReal : t • h.H = (t : ℂ) • h.H := by
    ext a b; simp [Complex.real_smul]
  rw [← hReal] at hs
  have hInv := (actualShadowSubspace ctx).smul_mem t⁻¹ hs
  simpa [smul_smul, inv_mul_cancel₀ ht0] using hInv

/-- **UNCONDITIONAL ALL-BUS (`|B| ≥ 1`, ARBITRARY `rest > 0`) MATTER-FACTORING MODEL EXCLUSION:**
Upgrades frozen Module #185's 2-bus `quantum_strict_b2_r3_eq_eq_matter_factoring_two_bus_not_gie`
to **EVERY finite nonempty bus (`rest > 0`)** and **ARBITRARY word length**, directly into
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` with ZERO `hCert`
and ZERO `PosDef`! -/
theorem quantum_strict_b2_r3_eq_eq_matter_factoring_all_bus_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        EquatorialMatchingContext ctx)
    (hFactAllBus : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        ∃ (V : PMat) (U : CMatrix (Bus (Fin rest)) (Bus (Fin rest))),
          Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ctx.T = V ⊗ₖ U) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie kappa m hBase hShadow hBg hEqCtx ?_
  intro rest hrest e ctx h wordLetters temporalLetters hOrder hω hW hD hT _ hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨V, U, hVl, hVr, hUl, hUr, hTfact⟩ := hFactAllBus rest hrest e ctx hOrder hω hReidx
  obtain ⟨f, F, rfl, hf, _, _, _, _, _, _, K, hWeighted, _⟩ :=
    ctx_reached_comparison_sign_commutes_H kappa m hBase hShadow hBg e hOrder ctx hω hReidx
      h.H (phase_mem_shadow' ctx h)
  have hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest)))) =
      K ⊗ₖ Matrix.diagonal f := by
    calc reachedOrderReflection ctx *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))
        = ctx.Tᴴ * ((outputOrderSign Prod.fst * ctx.T) *
            (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin rest)) (Bus (Fin rest))))) := by
          simp only [reachedOrderReflection, Matrix.mul_assoc]
      _ = K ⊗ₖ Matrix.diagonal f := by
          rw [hWeighted, ← Matrix.mul_assoc, (ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul]
  exact False.elim (false_of_matter_factoring_terminal_all_bus ctx h wordLetters temporalLetters
    hW hD hT V hVl hVr U hUl hUr hTfact K f hf hCompare)

/-! ## Section 4: Unified `ActiveWordRigidityExit` & Master Model Consumer -/

/-- **Extended Active-Word & Clock-Axis Exit Disjunction (`ActiveWordRigidityExit`):**
Strictly extends frozen Module #185's `PrefixClockRigidityExit` with:
1. Automatic non-equatorial clock-B Alice `Dg - g` closure (ZERO manual `B₁, B₂, hDet`!),
2. Automatic non-equatorial clock-A Bob `Dg - g` closure (ZERO manual `A₁, A₂, hDet`!),
3. All-clock (equatorial AND non-equatorial!) rank-2 Alice `Dg - g` `2×2`-zero-block closure,
4. All-clock (equatorial AND non-equatorial!) rank-2 Bob `Dg - g` `2×2`-zero-block closure,
5. Unconditional all-bus (`|B| ≥ 1`, same-order OR cross-order `H`-edge) matter-factoring closure. -/
inductive ActiveWordRigidityExit {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B)) : Prop
  | ofPrefixRigidity (hExit : PrefixClockRigidityExit ctx h wordLetters temporalLetters)
  | aliceOrderMixNonEquatorialClockB
      (hNonEqB : ((ctx.LB 0)ᴴ * ctx.LB 1) 0 0 ≠ ((ctx.LB 0)ᴴ * ctx.LB 1) 1 1)
      (g : SiteGate B) (hgMem : localLiftA g ∈ ctx.G) (hgUnit : gᴴ * g = 1)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (hEqNz :
        equatorialProj1 (reHerm (aliceOrderContract g X 1)) ≠ 0 ∨
        equatorialProj1 (imHerm (aliceOrderContract g X 1)) ≠ 0)
  | bobOrderMixNonEquatorialClockA
      (hNonEqA : ((ctx.LA 0)ᴴ * ctx.LA 1) 0 0 ≠ ((ctx.LA 0)ᴴ * ctx.LA 1) 1 1)
      (hL : SiteGate B) (hhMem : localLiftB hL ∈ ctx.G) (hhUnit : hLᴴ * hL = 1)
      (X : CMatrix (Bus B) (Bus B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
      (hEqNz :
        equatorialProj1 (reHerm (bobOrderContract hL X 1)) ≠ 0 ∨
        equatorialProj1 (imHerm (bobOrderContract hL X 1)) ≠ 0)
  | aliceOrderRank2AllClocks
      (g₁ g₂ : SiteGate B)
      (hg₁Mem : localLiftA g₁ ∈ ctx.G) (hg₁Unit : g₁ᴴ * g₁ = 1)
      (hg₂Mem : localLiftA g₂ ∈ ctx.G) (hg₂Unit : g₂ᴴ * g₂ = 1)
      (X₁ X₂ : CMatrix (Bus B) (Bus B))
      (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
      (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hIndep : ∀ a b : ℝ,
        a • eqCoord1 (if useIm₁ then imHerm (aliceOrderContract g₁ X₁ 1)
                      else reHerm (aliceOrderContract g₁ X₁ 1)) +
        b • eqCoord1 (if useIm₂ then imHerm (aliceOrderContract g₂ X₂ 1)
                      else reHerm (aliceOrderContract g₂ X₂ 1)) = 0 →
        a = 0 ∧ b = 0)
  | bobOrderRank2AllClocks
      (hL₁ hL₂ : SiteGate B)
      (hh₁Mem : localLiftB hL₁ ∈ ctx.G) (hh₁Unit : hL₁ᴴ * hL₁ = 1)
      (hh₂Mem : localLiftB hL₂ ∈ ctx.G) (hh₂Unit : hL₂ᴴ * hL₂ = 1)
      (X₁ X₂ : CMatrix (Bus B) (Bus B))
      (hX₁ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₁)
      (hX₂ : InQuantumShadowKernel ctx.ω.matrix ctx.T X₂)
      (useIm₁ useIm₂ : Bool)
      (hIndep : ∀ a b : ℝ,
        a • eqCoord1 (if useIm₁ then imHerm (bobOrderContract hL₁ X₁ 1)
                      else reHerm (bobOrderContract hL₁ X₁ 1)) +
        b • eqCoord1 (if useIm₂ then imHerm (bobOrderContract hL₂ X₂ 1)
                      else reHerm (bobOrderContract hL₂ X₂ 1)) = 0 →
        a = 0 ∧ b = 0)
  | matterFactoringTerminalAllBus
      (V : PMat) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
      (U : CMatrix (Bus B) (Bus B)) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
      (hT_fact : ctx.T = V ⊗ₖ U)
      (A : PMat) (f : Bus B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
      (hCompare : reachedOrderReflection ctx *
          (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) = A ⊗ₖ Matrix.diagonal f)

/-- Branch-local discharge of `ActiveWordRigidityExit` to `False` (ZERO `PosDef`, ZERO canonical-arm
assumption, arbitrary finite nonempty `B`). -/
theorem eqeq_active_word_rigidity {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (h : EquatorialMatchingContext ctx)
    (wordLetters temporalLetters : List (LocalLetter B))
    (hW : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hD : ∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G)
    (hT_word : localCircuit wordLetters = ctx.T)
    (hD_word : localCircuit temporalLetters = sharedTemporalOp (B := B) ctx.LA ctx.LB)
    (hExit : ActiveWordRigidityExit ctx h wordLetters temporalLetters) : False := by
  cases hExit with
  | ofPrefixRigidity hP =>
      exact eqeq_literal_prefix_clock_fibre_rigidity ctx h wordLetters temporalLetters
        hW hD hT_word hD_word hP
  | aliceOrderMixNonEquatorialClockB hNonEqB g hgMem hgUnit X hX hEqNz =>
      exact false_of_alice_order_mix_non_equatorial_clockB ctx h hNonEqB g hgMem hgUnit X hX hEqNz
  | bobOrderMixNonEquatorialClockA hNonEqA hL hhMem hhUnit X hX hEqNz =>
      exact false_of_bob_order_mix_non_equatorial_clockA ctx h hNonEqA hL hhMem hhUnit X hX hEqNz
  | aliceOrderRank2AllClocks g₁ g₂ hg₁Mem hg₁Unit hg₂Mem hg₂Unit X₁ X₂ hX₁ hX₂ u₁ u₂ hIndep =>
      exact false_of_alice_order_rank2_all_clocks ctx h g₁ g₂ hg₁Mem hg₁Unit hg₂Mem hg₂Unit
        X₁ X₂ hX₁ hX₂ u₁ u₂ hIndep
  | bobOrderRank2AllClocks hL₁ hL₂ hh₁Mem hh₁Unit hh₂Mem hh₂Unit X₁ X₂ hX₁ hX₂ u₁ u₂ hIndep =>
      exact false_of_bob_order_rank2_all_clocks ctx h hL₁ hL₂ hh₁Mem hh₁Unit hh₂Mem hh₂Unit
        X₁ X₂ hX₁ hX₂ u₁ u₂ hIndep
  | matterFactoringTerminalAllBus V hVl hVr U hUl hUr hT_fact A f hf hCompare =>
      exact false_of_matter_factoring_terminal_all_bus ctx h wordLetters temporalLetters
        hW hD hT_word V hVl hVr U hUl hUr hT_fact A f hf hCompare

/-- **MASTER MODEL-LEVEL CONSUMER (`quantum_strict_b2_r3_eq_eq_active_word_not_gie`):**
Wires `ActiveWordRigidityExit` directly through frozen Module #185
(`quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie`) and frozen `EqEqQuotientCert` into
`¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)` across EVERY finite
nonempty bus `B = Fin rest` with ZERO `PosDef` and ZERO canonical-arm assumption! -/
theorem quantum_strict_b2_r3_eq_eq_active_word_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqCtx : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        EquatorialMatchingContext ctx)
    (hActiveRigidity : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Bus (Fin rest))
        (ctx : QuantumContext (Fin rest))
        (h : EquatorialMatchingContext ctx)
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) → (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ActiveWordRigidityExit ctx h wordLetters temporalLetters ∨
        ((∀ g, localLiftA g ∈ ctx.G → HasDiagonalMediatorOrbit g) ∧
         (∀ g, localLiftB g ∈ ctx.G → HasDiagonalMediatorOrbit g))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine quantum_strict_b2_r3_eq_eq_prefix_rigidity_not_gie kappa m hBase hShadow hBg hEqCtx ?_
  intro rest hrest e ctx h wordLetters temporalLetters hOrder hω hW hD hT hDword hReidx
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rcases hActiveRigidity rest hrest e ctx h wordLetters temporalLetters hOrder hω hW hD hT hDword hReidx with
    hAct | hInact
  · exact False.elim (eqeq_active_word_rigidity ctx h wordLetters temporalLetters
      hW hD hT hDword hAct)
  · exact Or.inr hInact

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqEqActiveWordClose
