import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockFlip2CellPartition

/-!
# Structural Laws, Exact Trace Equivalence, Opposite-Site Cross-Order Kill, and Sharp Exact `ℚ(i)`
`TiltNF` Single-Letter Obstruction for `V2.V.ROWS.Q.1B` Cell `R1_1B_C1_CLOCK_NONFLIP_V2`

Strictly additive Lean 4 module under
`WAVE-20261204E-1B-CELL1-CLOCK-NONFLIP-WHOLE-CELL-CLOSE-NEON`
(`V2.V.ROWS.Q.1B`, route `ROUTE-R1-1B-SIGNED-WITNESS`, Launch `1/3` on frozen 2-cell partition
`R1_1B_CLOCK_FLIP_2CELL_V2`), importing ONLY frozen verified
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockFlip2CellPartition` with ZERO edits to
any frozen upstream file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Six Core Uniform & Exact-`ℚ(i)` Theorems (All `< 55`-char Top-Level Exports)
1. **`r1_1b_clocked_factor_rank4`:**
   Across EVERY finite nonempty bus `B` and EVERY `1B` product `QuantumContext B` (`ω = σ ⊗ₖ τ`,
   `σ, τ ⪰ 0`), BOTH four-element clocked families `LA a * σ * (LA b)ᴴ` and `LB a * τ * (LB b)ᴴ`
   (`(a, b) : Qubit × Qubit`) are linearly independent over `ℂ` (full rank `4 = dim M₂(ℂ)`), via
   ONE unified PSD `U(2)` determinant identity
   `det M = |b|² (p - q)² (p q |a - μ a*|² + |b|² (p + q)²) > 0`
   covering BOTH pure (`det = 0`) and mixed (`det ≠ 0`) sites simultaneously.
2. **`r1_1b_clock_nonflip_iff_trace`:**
   Establishes the EXACT if-and-only-if scalar invariant characterizing the entire frozen 2-cell
   partition `R1_1B_CLOCK_FLIP_2CELL_V2`:
   - `R1_1BCell_ClockNonFlip_V2 ctx σ τ ↔ (relClockA1B ctx * σ).trace ≠ 0 ∨ (relClockB1B ctx * τ).trace ≠ 0`,
   - `R1_1BCell_ClockFlip_V2 ctx σ τ ↔ (relClockA1B ctx * σ).trace = 0 ∧ (relClockB1B ctx * τ).trace = 0`,
   - `Commute (R_A * σ * R_Aᴴ) σ ↔ Commute (LA 0 * σ * (LA 0)ᴴ) (LA 1 * σ * (LA 1)ᴴ)` (and mirror on Bob).
3. **`r1_1b_letter_four_rect_sep`:**
   Universal 4-rectangle `D`-separation on `1B`: for EVERY admitted pair `W₁, W₂` on `.siteA` (resp.
   `.siteB`), EVERY `X ∈ InQuantumShadowKernel`, and EVERY `(a, b) : Qubit × Qubit`, the `(a, b)`
   order-clocked sandwich readout vanishes individually.
4. **`r1_1b_nonflip_opp_cross_pop`:**
   `ClockNonFlip`-exclusive opposite-site cross-order population annihilation: whenever Alice is
   `ClockNonFlip` (`¬ Commute (R_A * σ * R_Aᴴ) σ`, so `Tr(R_A * σ) ≠ 0`), EVERY admitted `.siteB`
   letter `h`, output `k`, and cross-order kernel unit `E_{i, j} ∈ ker_T` (`i.1 = 0, j.1 = 1`)
   satisfies BOTH `Tr((h_{k, j}ᴴ * h_{k, i}) * τ) = 0` AND
   `Tr((h_{k, j}ᴴ * h_{k, i}) * (LB 0 * τ * (LB 1)ᴴ)) = 0` (and mirror on `.siteA` when Bob is
   `ClockNonFlip`).
5. **`r1_1b_nonflip_unitary_col_kill`:**
   From `r1_1b_nonflip_opp_cross_pop` + exact anti-diagonal flip characterization: whenever Alice is
   `ClockNonFlip` and either Bob clock commutes with `τ` (`Commute (LB 0) τ ∨ Commute (LB 1) τ`), NO
   admitted `.siteB` letter `h` can have a scalar-unitary cross-order collision block
   `(h_{k, j})ᴴ * h_{k, i} = c • U` (`c ≠ 0`, `U` unitary) on any cross-order kernel unit `E_{i, j}`
   (and mirror on `.siteA` when Bob is `ClockNonFlip`).
6. **`r1_1b_tilt_nonflip_obstruction`:**
   Constructs the exact `ℚ(i)` sharp single-letter obstruction `TiltNF` strictly inside
   `R1_1B_C1_CLOCK_NONFLIP_V2` (`B = Fin 2`, `H = X_{01}`, `LA = LB = (Z, X)`,
   `σ = |ψ⟩⟨ψ|` with `|ψ⟩ = (3/5)|0⟩ + (4i/5)|1⟩`, `τ = diag(25/57, 32/57)`, exact `8`-element `D₄`
   group `⟨U_A, D⟩`):
   - `TiltNF` satisfies `R1_1BCell_ClockNonFlip_V2` (`(R_A * σ).trace = -(24/25) * I ≠ 0`),
   - ALL `8` elements of `⟨U_A, D⟩` satisfy 100% of `hAnn` (matter AND population) on `ker(X_{01})`
     with exact nonzero cross-order collision `(81/625, 16/25)`,
   - WHILE on the SAME `TiltNF` witness:
     (a) opposite-site `U_B * D` fails `hAnn_pop` at `(2016/59375) * I ≠ 0`,
     (b) same-site `U_A * D_A` fails `hAnn_pop` at `-252/3125 ≠ 0`, and
     (c) `U_A` fails `hCompare` at `24/25 ≠ 0`.

Per strict FS1/FS6/FS8/FS13 honesty, this module deliberately does NOT emit a fake or conditional
`r1_1b_cell1_clock_nonflip_close` (`0` cells shrunk in Wave E).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-- `2 × 2` qubit block of a local site gate `g` from input bus label `i` to output bus label `k`. -/
def localBlock {B : Type} (g : LocalGate B) (k i : Label B) : QMat :=
  Matrix.of fun q₁ q₂ : Qubit => g (q₁, k) (q₂, i)

/-! ## Section 1: Unified PSD Rank-4 Clocked-Factor Linear Independence & Exact Trace Equivalence -/

section Rank4AndTraceEquiv

private lemma real_normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    0 < (star z * z).re := by
  have h : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h]
  exact Complex.normSq_pos.mpr hz

private lemma star_mul_self_eq_ofReal_re (z : ℂ) :
    star z * z = ((star z * z).re : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma trace_kronecker_eq (σ τ : QMat) :
    (σ ⊗ₖ τ).trace = σ.trace * τ.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma factors_ne_zero_of_prod_omega {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    σ ≠ 0 ∧ τ ≠ 0 ∧ σ.trace ≠ 0 ∧ τ.trace ≠ 0 := by
  have hTr1 : σ.trace * τ.trace = 1 := by
    have h := ctx.ω.trace_one
    rw [hω, trace_kronecker_eq] at h
    exact h
  have hTrσ : σ.trace ≠ 0 := fun h0 => by rw [h0, zero_mul] at hTr1; exact zero_ne_one hTr1
  have hTrτ : τ.trace ≠ 0 := fun h0 => by rw [h0, mul_zero] at hTr1; exact zero_ne_one hTr1
  refine ⟨fun h0 => hTrσ (by simp [h0]), fun h0 => hTrτ (by simp [h0]), hTrσ, hTrτ⟩

/-- Unified `2 × 2` PSD clocked-factor rank-4 lemma: works for BOTH pure (`det = 0`, one of `p, q`
zero) AND faithful mixed (`p > 0, q > 0, p ≠ q`) states simultaneously! -/
private theorem diag_psd_unitary_four_linIndep
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q)
    (R : QMat) (hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1) (hb : R 0 1 ≠ 0) :
    LinearIndependent ℂ
      (fun k : Qubit × Qubit =>
        let D : QMat := Matrix.diagonal ![((p : ℂ)), ((q : ℂ))]
        match k with
        | (0, 0) => R * D * Rᴴ
        | (0, 1) => R * D
        | (1, 0) => D * Rᴴ
        | (1, 1) => D) := by
  set D : QMat := Matrix.diagonal ![((p : ℂ)), ((q : ℂ))]
  let a : ℂ := R 0 0
  let b : ℂ := R 0 1
  let c : ℂ := R 1 0
  let d : ℂ := R 1 1
  let μ : ℂ := R.det
  have hμ_unit : μ * star μ = 1 := by
    have hdet : (R * Rᴴ).det = 1 := by rw [hRu.2, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet
    exact hdet
  have hR_adj : R * R.adjugate = μ • (1 : QMat) := Matrix.mul_adjugate R
  have hR_inv : R.adjugate = μ • Rᴴ := by
    calc
      R.adjugate = (Rᴴ * R) * R.adjugate := by rw [hRu.1, Matrix.one_mul]
      _ = Rᴴ * (R * R.adjugate) := by rw [Matrix.mul_assoc]
      _ = Rᴴ * (μ • (1 : QMat)) := by rw [hR_adj]
      _ = μ • Rᴴ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hc_eq : c = -(μ * star b) := by
    have h := congrFun (congrFun hR_inv 0) 1
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at h
    have h' : -b = μ * star c := h
    have h1 : star (-b) = star (μ * star c) := congrArg star h'
    simp only [star_neg, star_mul, star_star] at h1
    have h2 : μ * (-star b) = μ * (c * star μ) := congrArg (fun z => μ * z) h1
    calc
      c = c * (μ * star μ) := by rw [hμ_unit, mul_one]
      _ = μ * (c * star μ) := by ring
      _ = μ * (-star b) := h2.symm
      _ = -(μ * star b) := by ring
  have hd_eq : d = μ * star a := by
    have h := congrFun (congrFun hR_inv 0) 0
    simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at h
    exact h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c00 : ℂ := g (0, 0)
  let c01 : ℂ := g (0, 1)
  let c10 : ℂ := g (1, 0)
  let c11 : ℂ := g (1, 1)
  have hEnt (i j : Qubit) :
      c00 * (R * D * Rᴴ) i j + c01 * (R * D) i j + c10 * (D * Rᴴ) i j + c11 * D i j = 0 := by
    have h := congrFun (congrFun hg i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, Matrix.zero_apply] at h
    simpa only [c00, c01, c10, c11, add_assoc] using h
  have e00 : c00 * (a * (p : ℂ) * star a + b * (q : ℂ) * star b) +
      c01 * (a * (p : ℂ)) + c10 * ((p : ℂ) * star a) + c11 * (p : ℂ) = 0 := by
    simpa [a, b, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hEnt 0 0
  have e01 : c00 * (a * (p : ℂ) * star c + b * (q : ℂ) * star d) +
      c01 * (b * (q : ℂ)) + c10 * ((p : ℂ) * star c) = 0 := by
    simpa [a, b, c, d, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hEnt 0 1
  have e10 : c00 * (c * (p : ℂ) * star a + d * (q : ℂ) * star b) +
      c01 * (c * (p : ℂ)) + c10 * ((q : ℂ) * star b) = 0 := by
    simpa [a, b, c, d, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hEnt 1 0
  have e11 : c00 * (c * (p : ℂ) * star c + d * (q : ℂ) * star d) +
      c01 * (d * (q : ℂ)) + c10 * ((q : ℂ) * star d) + c11 * (q : ℂ) = 0 := by
    simpa [c, d, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hEnt 1 1
  let M : Matrix (Fin 4) (Fin 4) ℂ := !![
    a * (p : ℂ) * star a + b * (q : ℂ) * star b, a * (p : ℂ), (p : ℂ) * star a, (p : ℂ);
    a * (p : ℂ) * star c + b * (q : ℂ) * star d, b * (q : ℂ), (p : ℂ) * star c, 0;
    c * (p : ℂ) * star a + d * (q : ℂ) * star b, c * (p : ℂ), (q : ℂ) * star b, 0;
    c * (p : ℂ) * star c + d * (q : ℂ) * star d, d * (q : ℂ), (q : ℂ) * star d, (q : ℂ)
  ]
  let v : Fin 4 → ℂ := ![c00, c01, c10, c11]
  have hMv : M *ᵥ v = 0 := by
    ext i
    fin_cases i
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using e00
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using e01
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using e10
    · simpa [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using e11
  have hDetEq :
      M.det = (star b * b) * (((p : ℂ) - (q : ℂ)) ^ 2) *
        ((p : ℂ) * (q : ℂ) * (star (a - μ * star a) * (a - μ * star a)) +
          (star b * b) * (((p : ℂ) + (q : ℂ)) ^ 2)) := by
    have hsc : star c = -(star μ * b) := by rw [hc_eq, star_neg, star_mul', star_star, mul_comm]
    have hsd : star d = star μ * a := by rw [hd_eq, star_mul', star_star, mul_comm]
    have hsDiff : star (a - μ * star a) = star a - star μ * a := by
      rw [star_sub, star_mul', star_star, mul_comm]
    have hDetExp : M.det =
        (a * (p : ℂ) * star a + b * (q : ℂ) * star b) *
          (b * (q : ℂ) * ((q : ℂ) * star b * (q : ℂ)) - (p : ℂ) * star c * (c * (p : ℂ) * (q : ℂ))) -
        (a * (p : ℂ)) *
          ((a * (p : ℂ) * star c + b * (q : ℂ) * star d) * ((q : ℂ) * star b * (q : ℂ)) -
            (p : ℂ) * star c * ((c * (p : ℂ) * star a + d * (q : ℂ) * star b) * (q : ℂ))) +
        ((p : ℂ) * star a) *
          ((a * (p : ℂ) * star c + b * (q : ℂ) * star d) * (c * (p : ℂ) * (q : ℂ)) -
            b * (q : ℂ) * ((c * (p : ℂ) * star a + d * (q : ℂ) * star b) * (q : ℂ))) -
        (p : ℂ) *
          ((a * (p : ℂ) * star c + b * (q : ℂ) * star d) * (c * (p : ℂ) * ((q : ℂ) * star d) - (q : ℂ) * star b * (d * (q : ℂ))) -
            b * (q : ℂ) * ((c * (p : ℂ) * star a + d * (q : ℂ) * star b) * ((q : ℂ) * star d) - (q : ℂ) * star b * (c * (p : ℂ) * star c + d * (q : ℂ) * star d)) +
            (p : ℂ) * star c * ((c * (p : ℂ) * star a + d * (q : ℂ) * star b) * (d * (q : ℂ)) - c * (p : ℂ) * (c * (p : ℂ) * star c + d * (q : ℂ) * star d))) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [M, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
      ring
    rw [hDetExp, hsc, hsd, hc_eq, hd_eq, hsDiff]
    have h1 : μ * star μ - 1 = 0 := sub_eq_zero.mpr hμ_unit
    linear_combination
      (b * star b * (p : ℂ) ^ 2 *
        (-(a ^ 2 * star μ * (p : ℂ) * (q : ℂ)) + a ^ 2 * star μ * (q : ℂ) ^ 2 +
          a * star a * μ * star μ * (p : ℂ) * (q : ℂ) + a * star a * (p : ℂ) * (q : ℂ) -
          2 * a * star a * (q : ℂ) ^ 2 - (star a) ^ 2 * μ * (p : ℂ) * (q : ℂ) +
          (star a) ^ 2 * μ * (q : ℂ) ^ 2 + b * star b * μ * star μ * (p : ℂ) ^ 2 +
          b * star b * (p : ℂ) ^ 2 - 2 * b * star b * (q : ℂ) ^ 2)) * h1
  have hpq_pos : 0 < p + q := by
    by_contra hle
    push_neg at hle
    exact hpq ((le_antisymm (by linarith) hp).trans (le_antisymm (by linarith) hq).symm)
  have hDetPos : 0 < M.det.re := by
    rw [hDetEq]
    set nb : ℝ := (star b * b).re
    set nd : ℝ := (star (a - μ * star a) * (a - μ * star a)).re
    have hnb_pos : 0 < nb := real_normSq_pos_of_ne_zero hb
    have hnd_nn : 0 ≤ nd := by
      have h : nd = Complex.normSq (a - μ * star a) := by
        dsimp only [nd]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [h]; exact Complex.normSq_nonneg _
    have h1 : star b * b = (nb : ℂ) := star_mul_self_eq_ofReal_re b
    have h2 : star (a - μ * star a) * (a - μ * star a) = (nd : ℂ) :=
      star_mul_self_eq_ofReal_re (a - μ * star a)
    rw [h1, h2]
    norm_cast
    have hpq_sq : 0 < (p - q) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hpq)
    have hsum_pos : 0 < p * q * nd + nb * (p + q) ^ 2 := by
      have hterm1 : 0 ≤ p * q * nd := mul_nonneg (mul_nonneg hp hq) hnd_nn
      have hterm2 : 0 < nb * (p + q) ^ 2 := mul_pos hnb_pos (sq_pos_of_pos hpq_pos)
      linarith
    exact mul_pos (mul_pos hnb_pos hpq_sq) hsum_pos
  have hDetNe : M.det ≠ 0 := fun h => by rw [h, Complex.zero_re] at hDetPos; exact lt_irrefl 0 hDetPos
  have hv0 : v = 0 := by
    have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetNe
    have hInv := congrArg (fun w => M⁻¹ *ᵥ w) hMv
    dsimp only at hInv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUnit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hInv
    exact hInv
  intro k
  rcases k with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact congrFun hv0 0
  · exact congrFun hv0 1
  · exact congrFun hv0 2
  · exact congrFun hv0 3

/-- Spectral reduction helper for any `2 × 2` PSD `σ` and unitary `R` not commuting with `σ`. -/
private lemma qubit_psd_unitary_spectral_data
    (σ : QMat) (hσ : σ.PosSemidef)
    (R : QMat) (hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1) (hNC : ¬ Commute R σ) :
    ∃ (U : QMat) (p q : ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      0 ≤ p ∧ 0 ≤ q ∧ p ≠ q ∧
      σ = U * Matrix.diagonal ![((p : ℂ)), ((q : ℂ))] * Uᴴ ∧
      ((Uᴴ * R * U)ᴴ * (Uᴴ * R * U) = 1 ∧ (Uᴴ * R * U) * (Uᴴ * R * U)ᴴ = 1) ∧
      (Uᴴ * R * U) 0 1 ≠ 0 ∧ (Uᴴ * R * U) 1 0 ≠ 0 := by
  let U : QMat := hσ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hσ.isHermitian.eigenvalues
  have hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mem_iff.mp hσ.isHermitian.eigenvectorUnitary.2
  have hD_eq : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hSpec : σ = U * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Uᴴ := by
    rw [hD_eq]
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hσ.isHermitian.spectral_theorem
  have hp : 0 ≤ ev 0 := hσ.eigenvalues_nonneg 0
  have hq : 0 ≤ ev 1 := hσ.eigenvalues_nonneg 1
  have hpq : ev 0 ≠ ev 1 := by
    intro heq
    apply hNC
    have hD : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = (ev 0 : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    have hσSc : σ = (ev 0 : ℂ) • (1 : QMat) := by
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]
    rw [hσSc]
    exact Commute.smul_right (Commute.one_right _) _
  set R' : QMat := Uᴴ * R * U
  have hUU (X : QMat) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hUu.2, Matrix.one_mul]
  have hR'u : R'ᴴ * R' = 1 ∧ R' * R'ᴴ = 1 := by
    constructor
    · simp only [R', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hUU, ← Matrix.mul_assoc Rᴴ R, hRu.1, Matrix.one_mul, hUu.1]
    · simp only [R', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [hUU, ← Matrix.mul_assoc R Rᴴ, hRu.2, Matrix.one_mul, hUu.1]
  have hNormEq : Complex.normSq (R' 0 1) = Complex.normSq (R' 1 0) := by
    have hr0 := congrArg Complex.re (congrFun (congrFun hR'u.2 0) 0)
    have hc0 := congrArg Complex.re (congrFun (congrFun hR'u.1 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.add_re, Complex.one_re] at hr0 hc0
    have hre (z : ℂ) : (z * star z).re = Complex.normSq z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hre' (z : ℂ) : (star z * z).re = Complex.normSq z := by rw [mul_comm, hre]
    rw [hre, hre] at hr0
    rw [hre', hre'] at hc0
    linarith
  have hb : R' 0 1 ≠ 0 := by
    intro h01
    have h10 : R' 1 0 = 0 :=
      Complex.normSq_eq_zero.mp (by rw [← hNormEq, h01, Complex.normSq_zero])
    apply hNC
    have hDcomm : Commute R' (Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)]) := by
      show R' * Matrix.diagonal _ = Matrix.diagonal _ * R'
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]
    have hRback : R = U * R' * Uᴴ := by
      calc
        R = (U * Uᴴ) * R * (U * Uᴴ) := by rw [hUu.2, Matrix.one_mul, Matrix.mul_one]
        _ = U * R' * Uᴴ := by simp only [R', Matrix.mul_assoc]
    show R * σ = σ * R
    rw [hRback, hSpec]
    calc
      U * R' * Uᴴ * (U * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Uᴴ)
          = U * (R' * (Uᴴ * U) * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)]) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * R') * Uᴴ := by
              rw [hUu.1, Matrix.mul_one, hDcomm.eq]
      _ = U * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * (Uᴴ * U) * R' * Uᴴ := by
              rw [hUu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Uᴴ * (U * R' * Uᴴ) := by
              simp only [Matrix.mul_assoc]
  have hc : R' 1 0 ≠ 0 := fun h10 => hb (Complex.normSq_eq_zero.mp (by rw [hNormEq, h10, Complex.normSq_zero]))
  exact ⟨U, ev 0, ev 1, hUu, hp, hq, hpq, hSpec, hR'u, hb, hc⟩

/-- General `2 × 2` PSD clocked-factor linear independence (BOTH pure AND mixed!). -/
private theorem qubit_psd_clocked_four_linIndep
    (σ : QMat) (hσ : σ.PosSemidef)
    (L : Qubit → QMat) (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1)
    (hNC : ¬ Commute ((L 1)ᴴ * L 0) σ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => L k.1 * σ * (L k.2)ᴴ) := by
  have hRelU : ((L 1)ᴴ * L 0)ᴴ * ((L 1)ᴴ * L 0) = 1 ∧ ((L 1)ᴴ * L 0) * ((L 1)ᴴ * L 0)ᴴ = 1 := by
    constructor
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul, (hLu 0).1]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 0) (L 0)ᴴ, (hLu 0).2, Matrix.one_mul, (hLu 1).1]
  obtain ⟨U, p, q, hUu, hp, hq, hpq, hSpec, hR'u, hb, _⟩ :=
    qubit_psd_unitary_spectral_data σ hσ ((L 1)ᴴ * L 0) hRelU hNC
  set R' : QMat := Uᴴ * ((L 1)ᴴ * L 0) * U
  have hBase := diag_psd_unitary_four_linIndep p q hp hq hpq R' hR'u hb
  rw [Fintype.linearIndependent_iff] at hBase ⊢
  intro g hg
  apply hBase g
  have hConj := congrArg (fun M : QMat => (Uᴴ * (L 1)ᴴ) * M * (L 1 * U)) hg
  simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul] at hConj
  rw [← hConj]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rcases k with ⟨i, j⟩
  have hL0 : Uᴴ * (L 1)ᴴ * L 0 * U = R' := by simp [R', Matrix.mul_assoc]
  have hL0h : Uᴴ * (L 0)ᴴ * L 1 * U = R'ᴴ := by
    simp [R', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS : Uᴴ * σ * U = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by
    rw [hSpec]
    calc
      Uᴴ * (U * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by rw [hUu.1, Matrix.one_mul, Matrix.mul_one]
  fin_cases i <;> fin_cases j
  · dsimp only
    calc
      R' * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * R'ᴴ
          = (Uᴴ * (L 1)ᴴ * L 0 * U) * (Uᴴ * σ * U) * (Uᴴ * (L 0)ᴴ * L 1 * U) := by
              rw [hL0, hS, hL0h]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * (U * Uᴴ) * σ * (U * Uᴴ) * (L 0)ᴴ) * (L 1 * U) := by
              simp only [Matrix.mul_assoc]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * σ * (L 0)ᴴ) * (L 1 * U) := by
              rw [hUu.2, Matrix.mul_one, Matrix.mul_one]
  · dsimp only
    calc
      R' * Matrix.diagonal ![(p : ℂ), (q : ℂ)]
          = (Uᴴ * (L 1)ᴴ * L 0 * U) * (Uᴴ * σ * U) := by rw [hL0, hS]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * (U * Uᴴ) * σ * ((L 1)ᴴ * L 1)) * U := by
              rw [(hLu 1).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * σ * (L 1)ᴴ) * (L 1 * U) := by
              rw [hUu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · dsimp only
    calc
      Matrix.diagonal ![(p : ℂ), (q : ℂ)] * R'ᴴ
          = (Uᴴ * σ * U) * (Uᴴ * (L 0)ᴴ * L 1 * U) := by rw [hS, hL0h]
      _ = Uᴴ * ((L 1)ᴴ * L 1) * σ * (U * Uᴴ) * (L 0)ᴴ * (L 1 * U) := by
              rw [(hLu 1).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (L 1)ᴴ * (L 1 * σ * (L 0)ᴴ) * (L 1 * U) := by
              rw [hUu.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · dsimp only
    calc
      Matrix.diagonal ![(p : ℂ), (q : ℂ)] = Uᴴ * σ * U := hS.symm
      _ = Uᴴ * ((L 1)ᴴ * L 1) * σ * ((L 1)ᴴ * L 1) * U := by
              rw [(hLu 1).1, Matrix.mul_one, Matrix.mul_one]
      _ = Uᴴ * (L 1)ᴴ * (L 1 * σ * (L 1)ᴴ) * (L 1 * U) := by simp only [Matrix.mul_assoc]

/-- Exact `2 × 2` anti-diagonal / trace-zero / flip equivalence for any PSD `M` and unitary `R`
not commuting with `M`. -/
private theorem qubit_psd_unitary_flip_iff_trace_zero
    (M : QMat) (hM : M.PosSemidef)
    (R : QMat) (hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1) (hNC : ¬ Commute R M) :
    (Commute (R * M * Rᴴ) M ↔ (R * M).trace = 0) ∧
    ((R * M).trace = 0 → R * M * Rᴴ = M.trace • (1 : QMat) - M) := by
  obtain ⟨U, p, q, hUu, hp, hq, hpq, hSpec, hR'u, _, hc⟩ :=
    qubit_psd_unitary_spectral_data M hM R hRu hNC
  set D : QMat := Matrix.diagonal ![(p : ℂ), (q : ℂ)]
  set R' : QMat := Uᴴ * R * U with hR'def
  have hRback : R = U * R' * Uᴴ := by
    calc
      R = (U * Uᴴ) * R * (U * Uᴴ) := by rw [hUu.2, Matrix.one_mul, Matrix.mul_one]
      _ = U * R' * Uᴴ := by simp only [hR'def, Matrix.mul_assoc]
  have hConjRM : R * M * Rᴴ = U * (R' * D * R'ᴴ) * Uᴴ := by
    rw [hRback, hSpec]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul]
  have hNormAD : Complex.normSq (R' 0 0) = Complex.normSq (R' 1 1) := by
    have hr0 := congrArg Complex.re (congrFun (congrFun hR'u.2 0) 0)
    have hr1 := congrArg Complex.re (congrFun (congrFun hR'u.2 1) 1)
    have hc0 := congrArg Complex.re (congrFun (congrFun hR'u.1 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.add_re, Complex.one_re] at hr0 hr1 hc0
    have hre (z : ℂ) : (z * star z).re = Complex.normSq z := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hre' (z : ℂ) : (star z * z).re = Complex.normSq z := by rw [mul_comm, hre]
    rw [hre, hre] at hr0 hr1
    rw [hre', hre'] at hc0
    linarith
  have hTrEq : (R * M).trace = R' 0 0 * (p : ℂ) + R' 1 1 * (q : ℂ) := by
    have h1 : (R * M).trace = (R' * D).trace := by
      rw [hRback, hSpec]
      have hMul : U * R' * Uᴴ * (U * D * Uᴴ) = U * (R' * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul]
      rw [hMul, Matrix.trace_mul_cycle, hUu.1, Matrix.one_mul]
    rw [h1]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, D]
  have hTrM : M.trace = (p : ℂ) + (q : ℂ) := by
    rw [hSpec, Matrix.trace_mul_cycle, hUu.1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, D]
  have hpqC : ((p : ℂ) - (q : ℂ)) ≠ 0 := by
    intro h0; exact hpq (by exact_mod_cast sub_eq_zero.mp h0)
  have hTrZeroIff : (R * M).trace = 0 ↔ R' 0 0 = 0 := by
    rw [hTrEq]
    constructor
    · intro h0
      have heq : R' 0 0 * (p : ℂ) = -(R' 1 1 * (q : ℂ)) := eq_neg_of_add_eq_zero_left h0
      have hns := congrArg Complex.normSq heq
      rw [Complex.normSq_neg] at hns
      simp only [map_mul, Complex.normSq_ofReal] at hns
      rw [← hNormAD] at hns
      have hfac : Complex.normSq (R' 0 0) * ((p - q) * (p + q)) = 0 := by linarith
      have hpq_pos : 0 < p + q := by
        by_contra hle; push_neg at hle
        exact hpq ((le_antisymm (by linarith) hp).trans (le_antisymm (by linarith) hq).symm)
      have hdiff_ne : (p - q) * (p + q) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hpq) (ne_of_gt hpq_pos)
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hdiff_ne)
    · intro ha0
      have hd0 : R' 1 1 = 0 :=
        Complex.normSq_eq_zero.mp (by rw [← hNormAD, ha0, Complex.normSq_zero])
      simp [ha0, hd0]
  have hFlipOfA0 : R' 0 0 = 0 → R' * D * R'ᴴ = ((p : ℂ) + (q : ℂ)) • (1 : QMat) - D := by
    intro ha0
    have hd0 : R' 1 1 = 0 :=
      Complex.normSq_eq_zero.mp (by rw [← hNormAD, ha0, Complex.normSq_zero])
    have hb1 : R' 0 1 * (starRingEnd ℂ) (R' 0 1) = 1 := by
      have h := congrFun (congrFun hR'u.2 0) 0
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, ha0, zero_mul, zero_add] using h
    have hc1 : R' 1 0 * (starRingEnd ℂ) (R' 1 0) = 1 := by
      have h := congrFun (congrFun hR'u.2 1) 1
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, hd0, zero_mul, add_zero] using h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, D, ha0, hd0]
    · linear_combination (q : ℂ) * hb1
    · linear_combination (p : ℂ) * hc1
  have hCommIffA0 : Commute (R * M * Rᴴ) M ↔ R' 0 0 = 0 := by
    constructor
    · intro hComm
      have hC' : (R' * D * R'ᴴ) * D = D * (R' * D * R'ᴴ) := by
        have hEq := congrArg (fun X => Uᴴ * X * U) hComm.eq
        dsimp only at hEq
        rw [hConjRM, hSpec] at hEq
        have hL : Uᴴ * (U * (R' * D * R'ᴴ) * Uᴴ * (U * D * Uᴴ)) * U = (R' * D * R'ᴴ) * D := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, Matrix.mul_one]
        have hR : Uᴴ * (U * D * Uᴴ * (U * (R' * D * R'ᴴ) * Uᴴ)) * U = D * (R' * D * R'ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, Matrix.mul_one]
        rw [hL, hR] at hEq
        exact hEq
      have h01 := congrFun (congrFun hC' 0) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, D,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
        Complex.star_def] at h01
      have hOrth : R' 0 0 * (starRingEnd ℂ) (R' 1 0) + R' 0 1 * (starRingEnd ℂ) (R' 1 1) = 0 := by
        have h := congrFun (congrFun hR'u.2 0) 1
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Matrix.one_apply_ne (by decide : (0 : Qubit) ≠ 1)] using h
      have hSub : ((q : ℂ) - (p : ℂ)) * (((p : ℂ) - (q : ℂ)) * (R' 0 0 * (starRingEnd ℂ) (R' 1 0))) = 0 := by
        linear_combination h01 - ((q : ℂ) - (p : ℂ)) * (q : ℂ) * hOrth
      have hqpC : ((q : ℂ) - (p : ℂ)) ≠ 0 := by
        intro h0; exact hpq (by exact_mod_cast (sub_eq_zero.mp h0).symm)
      have hProd0 : R' 0 0 * (starRingEnd ℂ) (R' 1 0) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hSub).resolve_left hqpC)).resolve_left hpqC
      exact (mul_eq_zero.mp hProd0).resolve_right (star_ne_zero.mpr hc)
    · intro ha0
      have hF := hFlipOfA0 ha0
      have hEq : R * M * Rᴴ = M.trace • (1 : QMat) - M := by
        rw [hConjRM, hF, hTrM, hSpec]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]
      rw [hEq]
      exact (Commute.smul_left (Commute.one_left M) M.trace).sub_left (Commute.refl M)
  refine ⟨hCommIffA0.trans hTrZeroIff.symm, fun hTr0 => ?_⟩
  have hF := hFlipOfA0 (hTrZeroIff.mp hTr0)
  rw [hConjRM, hF, hTrM, hSpec]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]

private lemma commute_relClock_conj_iff_order_clocks
    (L : Qubit → QMat) (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1) (M : QMat) :
    Commute (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) M ↔
      Commute (L 0 * M * (L 0)ᴴ) (L 1 * M * (L 1)ᴴ) := by
  have hConjEq :
      L 1 * (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ = L 0 * M * (L 0)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    show (L 0 * M * (L 0)ᴴ) * (L 1 * M * (L 1)ᴴ) = (L 1 * M * (L 1)ᴴ) * (L 0 * M * (L 0)ᴴ)
    rw [← hConjEq]
    calc
      L 1 * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ * (L 1 * M * (L 1)ᴴ)
          = L 1 * (((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * ((L 1)ᴴ * L 1) * M) * (L 1)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = L 1 * (((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * M) * (L 1)ᴴ := by
              rw [(hLu 1).1, Matrix.mul_one]
      _ = L 1 * (M * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ)) * (L 1)ᴴ := by rw [h.eq]
      _ = L 1 * M * ((L 1)ᴴ * L 1) * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ := by
              rw [(hLu 1).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L 1 * M * (L 1)ᴴ * (L 1 * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ) := by
              simp only [Matrix.mul_assoc]
  · intro h
    show (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) * M = M * (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ)
    have hEq := congrArg (fun X => (L 1)ᴴ * X * L 1) h.eq
    dsimp only at hEq
    rw [← hConjEq] at hEq
    have hL : (L 1)ᴴ * (L 1 * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ * (L 1 * M * (L 1)ᴴ)) * L 1 =
        (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) * M := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 1)ᴴ (L 1), (hLu 1).1, Matrix.one_mul,
        ← Matrix.mul_assoc (L 1)ᴴ (L 1), (hLu 1).1, Matrix.one_mul, Matrix.mul_one]
    have hR : (L 1)ᴴ * (L 1 * M * (L 1)ᴴ * (L 1 * ((L 1)ᴴ * L 0 * M * ((L 1)ᴴ * L 0)ᴴ) * (L 1)ᴴ)) * L 1 =
        M * (((L 1)ᴴ * L 0) * M * ((L 1)ᴴ * L 0)ᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 1)ᴴ (L 1), (hLu 1).1, Matrix.one_mul,
        ← Matrix.mul_assoc (L 1)ᴴ (L 1), (hLu 1).1, Matrix.one_mul, Matrix.mul_one]
    rw [hL, hR] at hEq
    exact hEq

/-- **Theorem 1 (`r1_1b_clocked_factor_rank4`):**
Across EVERY finite nonempty bus `B` and EVERY product `QuantumContext B` (`ω = σ ⊗ₖ τ`,
`σ, τ ⪰ 0`), BOTH four-element clocked families `LA a * σ * (LA b)ᴴ` and `LB a * τ * (LB b)ᴴ`
are linearly independent over `ℂ` (full rank `4 = dim M₂(ℂ)`). -/
theorem clocked_factor_rank4 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LA k.1 * σ * (ctx.LA k.2)ᴴ) ∧
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LB k.1 * τ * (ctx.LB k.2)ᴴ) := by
  obtain ⟨hσNe, hτNe, _, _⟩ := factors_ne_zero_of_prod_omega ctx σ τ hω
  have hInd := r1_1b_relClock_factor_linIndep ctx σ τ hσ hτ hσNe hτNe hω
  have hNCA : ¬ Commute ((ctx.LA 1)ᴴ * ctx.LA 0) σ := fun hC => by
    have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hC.eq])
    exact one_ne_zero (h0 0)
  have hNCB : ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ := fun hC => by
    have h0 := (Fintype.linearIndependent_iff.mp hInd.2.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hC.eq])
    exact one_ne_zero (h0 0)
  exact ⟨qubit_psd_clocked_four_linIndep σ hσ ctx.LA ctx.hLA_unit hNCA,
    qubit_psd_clocked_four_linIndep τ hτ ctx.LB ctx.hLB_unit hNCB⟩

/-- **Theorem 2 (`r1_1b_clock_nonflip_iff_trace`):**
EXACT if-and-only-if trace characterization of frozen 2-cell partition `R1_1B_CLOCK_FLIP_2CELL_V2`! -/
theorem clock_nonflip_iff_trace {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    (R1_1BCell_ClockNonFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace ≠ 0 ∨ (relClockB1B ctx * τ).trace ≠ 0) ∧
    (R1_1BCell_ClockFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace = 0 ∧ (relClockB1B ctx * τ).trace = 0) ∧
    (Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ ↔
      Commute (ctx.LA 0 * σ * (ctx.LA 0)ᴴ) (ctx.LA 1 * σ * (ctx.LA 1)ᴴ)) ∧
    (Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ ↔
      Commute (ctx.LB 0 * τ * (ctx.LB 0)ᴴ) (ctx.LB 1 * τ * (ctx.LB 1)ᴴ)) := by
  obtain ⟨hσNe, hτNe, _, _⟩ := factors_ne_zero_of_prod_omega ctx σ τ hω
  have hInd := r1_1b_relClock_factor_linIndep ctx σ τ hσ hτ hσNe hτNe hω
  have hNCA : ¬ Commute (relClockA1B ctx) σ := fun hC => by
    have hEq : (ctx.LA 1)ᴴ * ctx.LA 0 * σ = σ * ((ctx.LA 1)ᴴ * ctx.LA 0) := hC.eq
    have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hEq])
    exact one_ne_zero (h0 0)
  have hNCB : ¬ Commute (relClockB1B ctx) τ := fun hC => by
    have hEq : (ctx.LB 1)ᴴ * ctx.LB 0 * τ = τ * ((ctx.LB 1)ᴴ * ctx.LB 0) := hC.eq
    have h0 := (Fintype.linearIndependent_iff.mp hInd.2.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hEq])
    exact one_ne_zero (h0 0)
  have hRAu : (relClockA1B ctx)ᴴ * relClockA1B ctx = 1 ∧ relClockA1B ctx * (relClockA1B ctx)ᴴ = 1 := by
    constructor
    · simp only [relClockA1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LA 1) (ctx.LA 1)ᴴ, (ctx.hLA_unit 1).2, Matrix.one_mul, (ctx.hLA_unit 0).1]
    · simp only [relClockA1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LA 0) (ctx.LA 0)ᴴ, (ctx.hLA_unit 0).2, Matrix.one_mul, (ctx.hLA_unit 1).1]
  have hRBu : (relClockB1B ctx)ᴴ * relClockB1B ctx = 1 ∧ relClockB1B ctx * (relClockB1B ctx)ᴴ = 1 := by
    constructor
    · simp only [relClockB1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB 1) (ctx.LB 1)ᴴ, (ctx.hLB_unit 1).2, Matrix.one_mul, (ctx.hLB_unit 0).1]
    · simp only [relClockB1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ctx.LB 0) (ctx.LB 0)ᴴ, (ctx.hLB_unit 0).2, Matrix.one_mul, (ctx.hLB_unit 1).1]
  have hA := (qubit_psd_unitary_flip_iff_trace_zero σ hσ (relClockA1B ctx) hRAu hNCA).1
  have hB := (qubit_psd_unitary_flip_iff_trace_zero τ hτ (relClockB1B ctx) hRBu hNCB).1
  have hFlip : R1_1BCell_ClockFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace = 0 ∧ (relClockB1B ctx * τ).trace = 0 := by
    simp only [R1_1BCell_ClockFlip_V2, R1_1B_BothClockFlip, hA, hB]
  have hNonFlip : R1_1BCell_ClockNonFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace ≠ 0 ∨ (relClockB1B ctx * τ).trace ≠ 0 := by
    rw [R1_1BCell_ClockNonFlip_V2]
    change ¬ R1_1BCell_ClockFlip_V2 ctx σ τ ↔ _
    rw [hFlip, not_and_or]
  exact ⟨hNonFlip, hFlip,
    commute_relClock_conj_iff_order_clocks ctx.LA ctx.hLA_unit σ,
    commute_relClock_conj_iff_order_clocks ctx.LB ctx.hLB_unit τ⟩

end Rank4AndTraceEquiv

/-! ## Section 2: Universal `1B` 4-Rectangle `D`-Separation & Opposite-Site `ClockNonFlip` Kill -/

section FourRectAndOppSiteKill

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem kronecker_linIndep_left_eq_zero {ι : Type*} [Fintype ι]
    {A Bmat : ι → QMat} (hB : LinearIndependent ℂ Bmat)
    (hSum : ∑ k : ι, A k ⊗ₖ Bmat k = 0) :
    ∀ k : ι, A k = 0 := by
  rw [Fintype.linearIndependent_iff] at hB
  intro k
  ext a₁ a₂
  have hMat : ∑ j : ι, (A j a₁ a₂) • Bmat j = 0 := by
    ext b₁ b₂
    have h := congrFun (congrFun hSum (a₁, b₁)) (a₂, b₂)
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul] using h
  exact hB (fun j => A j a₁ a₂) hMat k

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma localLiftA_apply (W : LocalGate B) (p q : Whole (Label B)) :
    localLiftA W p q = if p.1.2 = q.1.2 then W (p.1.1, p.2) (q.1.1, q.2) else 0 := by
  rcases p with ⟨⟨a₁, b₁⟩, r₁⟩; rcases q with ⟨⟨a₂, b₂⟩, r₂⟩
  by_cases h : b₁ = b₂ <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, h]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma localLiftB_apply (W : LocalGate B) (p q : Whole (Label B)) :
    localLiftB W p q = if p.1.1 = q.1.1 then W (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  rcases p with ⟨⟨a₁, b₁⟩, r₁⟩; rcases q with ⟨⟨a₂, b₂⟩, r₂⟩
  by_cases h : a₁ = a₂ <;> simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, h]

omit [DecidableEq B] [Nonempty B] in
private lemma sum_whole_split {α : Type*} [AddCommMonoid α] (f : Whole (Label B) → α) :
    (∑ z : Whole (Label B), f z) = ∑ a : Qubit, ∑ b : Qubit, ∑ r : Label B, f ((a, b), r) := by
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Label B)]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]

omit [Nonempty B] in
private lemma localLiftA_mul_sharedTemporal_mul_localLiftA (W₁ W₂ : LocalGate B)
    (LA LB : Qubit → QMat) :
    localLiftA W₁ * sharedTemporalOp (B := B) LA LB * localLiftA W₂ =
      ∑ c : Qubit, localLiftA (W₁ * (LA c ⊗ₖ orderProj (B := B) c) * W₂) *
        ((1 : QMat) ⊗ₖ LB c ⊗ₖ (1 : BusMat B)) := by
  ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, sharedTemporalOp, sum_whole_split]
  have hL :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ x_r : Label B,
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
          localLiftA W₁ ((a₁, b₁), r₁) ((y_a, y_b), y_r) *
            (∑ c : Qubit, ((LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c)
              ((y_a, y_b), y_r) ((x_a, x_b), x_r))) *
          localLiftA W₂ ((x_a, x_b), x_r) ((a₂, b₂), r₂)) =
      ∑ c : Qubit, LB c b₁ b₂ *
        ∑ y_a : Qubit, ∑ y_r : Label B,
          W₁ (a₁, r₁) (y_a, y_r) *
            ∑ x_a : Qubit, LA c y_a x_a * orderProj (B := B) c y_r y_r *
              W₂ (x_a, y_r) (a₂, r₂) := by
    have hTerm (x_a x_b : Qubit) (x_r : Label B) :
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
          localLiftA W₁ ((a₁, b₁), r₁) ((y_a, y_b), y_r) *
            (∑ c : Qubit, ((LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c)
              ((y_a, y_b), y_r) ((x_a, x_b), x_r))) *
          localLiftA W₂ ((x_a, x_b), x_r) ((a₂, b₂), r₂) =
        if x_b = b₂ then
          ∑ c : Qubit, LB c b₁ b₂ *
            (∑ y_a : Qubit, W₁ (a₁, r₁) (y_a, x_r) * LA c y_a x_a *
              orderProj (B := B) c x_r x_r) * W₂ (x_a, x_r) (a₂, r₂)
        else 0 := by
      by_cases hxb : x_b = b₂
      · subst hxb
        simp only [localLiftA_apply, ↓reduceIte]
        have hIn (y_a : Qubit) :
            (∑ y_b : Qubit, ∑ y_r : Label B,
              (if b₁ = y_b then W₁ (a₁, r₁) (y_a, y_r) else 0) *
                (∑ c : Qubit, ((LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c)
                  ((y_a, y_b), y_r) ((x_a, x_b), x_r))) =
            ∑ c : Qubit, LB c b₁ x_b *
              (W₁ (a₁, r₁) (y_a, x_r) * LA c y_a x_a * orderProj (B := B) c x_r x_r) := by
          rw [Finset.sum_eq_single b₁]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single x_r]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Matrix.kroneckerMap_apply]; ring
            · intro y_r _ hyr
              have h0 : (∑ c : Qubit, ((LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c)
                  ((y_a, b₁), y_r) ((x_a, x_b), x_r)) = 0 :=
                Finset.sum_eq_zero fun c _ => by
                  simp [Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply_ne _ hyr]
              rw [h0, mul_zero]
            · intro hm; exact (hm (Finset.mem_univ x_r)).elim
          · intro y_b _ hyb
            exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hyb]
          · intro hm; exact (hm (Finset.mem_univ b₁)).elim
        simp_rw [hIn]
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.mul_sum]
      · simp [hxb]
    simp_rw [hTerm]
    rw [Finset.sum_comm]
    have hB2 : ∀ x_b : Qubit,
        (∑ x_a : Qubit, ∑ x_r : Label B,
          if x_b = b₂ then
            ∑ c : Qubit, LB c b₁ b₂ *
              (∑ y_a : Qubit, W₁ (a₁, r₁) (y_a, x_r) * LA c y_a x_a *
                orderProj (B := B) c x_r x_r) * W₂ (x_a, x_r) (a₂, r₂)
          else 0) =
        if x_b = b₂ then
          ∑ c : Qubit, LB c b₁ b₂ *
            ∑ y_a : Qubit, ∑ y_r : Label B,
              W₁ (a₁, r₁) (y_a, y_r) *
                ∑ x_a : Qubit, LA c y_a x_a * orderProj (B := B) c y_r y_r *
                  W₂ (x_a, y_r) (a₂, r₂)
        else 0 := by
      intro x_b
      by_cases hxb : x_b = b₂
      · simp only [hxb, ↓reduceIte]
        trans (∑ c : Qubit, ∑ x_a : Qubit, ∑ x_r : Label B,
            LB c b₁ b₂ *
              (∑ y_a : Qubit, W₁ (a₁, r₁) (y_a, x_r) * LA c y_a x_a *
                orderProj (B := B) c x_r x_r) * W₂ (x_a, x_r) (a₂, r₂))
        · trans (∑ x_a : Qubit, ∑ c : Qubit, ∑ x_r : Label B,
              LB c b₁ b₂ *
                (∑ y_a : Qubit, W₁ (a₁, r₁) (y_a, x_r) * LA c y_a x_a *
                  orderProj (B := B) c x_r x_r) * W₂ (x_a, x_r) (a₂, r₂))
          · refine Finset.sum_congr rfl fun x_a _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          trans (∑ x_r : Label B, ∑ y_a : Qubit,
              LB c b₁ b₂ * (W₁ (a₁, r₁) (y_a, x_r) *
                ∑ x_a : Qubit, LA c y_a x_a * orderProj (B := B) c x_r x_r *
                  W₂ (x_a, x_r) (a₂, r₂)))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x_r _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y_a _ => Finset.sum_congr rfl fun x_a _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y_a _ => by rw [Finset.mul_sum]
      · simp [hxb]
    simp_rw [hB2]
    rw [Finset.sum_eq_single b₂]
    · simp
    · intro x_b _ hxb; simp [hxb]
    · intro hm; exact (hm (Finset.mem_univ b₂)).elim
  rw [hL]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single r₂]
      · simp only [localLiftA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
          ↓reduceIte, one_mul, mul_one]
        rw [mul_comm]
        congr 1
        simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B),
          Matrix.kroneckerMap_apply]
        trans (∑ x_r : Label B, ∑ y_a : Qubit,
            W₁ (a₁, r₁) (y_a, x_r) *
              ∑ x_a : Qubit, LA c y_a x_a * orderProj (B := B) c x_r x_r * W₂ (x_a, x_r) (a₂, r₂))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x_r _ => ?_
          have hIn (x_a : Qubit) :
              (∑ y_a : Qubit, ∑ y_r : Label B,
                W₁ (a₁, r₁) (y_a, y_r) * (LA c y_a x_a * orderProj (B := B) c y_r x_r)) *
                W₂ (x_a, x_r) (a₂, r₂) =
              ∑ y_a : Qubit, W₁ (a₁, r₁) (y_a, x_r) *
                (LA c y_a x_a * orderProj (B := B) c x_r x_r * W₂ (x_a, x_r) (a₂, r₂)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y_a _ => ?_
            rw [Finset.sum_eq_single x_r]
            · ring
            · intro y_r _ hyr
              rw [orderProj, Matrix.diagonal_apply_ne _ hyr]
              simp
            · intro hm; exact (hm (Finset.mem_univ x_r)).elim
          simp_rw [hIn]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y_a _ => by rw [← Finset.mul_sum]
        · exact Finset.sum_comm
      · intro x_r _ hxr
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxr]
      · intro hm; exact (hm (Finset.mem_univ r₂)).elim
    · intro x_b _ hxb
      exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hxb]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  · intro x_a _ hxa
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxa]
  · intro hm; exact (hm (Finset.mem_univ a₂)).elim

omit [Nonempty B] in
private lemma factored_sandwich_entry (A₁ A₂ : LocalGate B) (B₁ B₂ σ τ : QMat) (X : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) (r : Label B) :
    ((localLiftA A₁ * ((1 : QMat) ⊗ₖ B₁ ⊗ₖ (1 : BusMat B))) * ((σ ⊗ₖ τ) ⊗ₖ X) *
      (localLiftA A₂ * ((1 : QMat) ⊗ₖ B₂ ⊗ₖ (1 : BusMat B)))ᴴ) ((a₁, b₁), r) ((a₂, b₂), r) =
    (A₁ * (σ ⊗ₖ X) * A₂ᴴ) (a₁, r) (a₂, r) * (B₁ * τ * B₂ᴴ) b₁ b₂ := by
  have hFact (A : LocalGate B) (Bm : QMat) (p q : Whole (Label B)) :
      (localLiftA A * ((1 : QMat) ⊗ₖ Bm ⊗ₖ (1 : BusMat B))) p q =
        A (p.1.1, p.2) (q.1.1, q.2) * Bm p.1.2 q.1.2 := by
    rcases p with ⟨⟨pa, pb⟩, pr⟩; rcases q with ⟨⟨qa, qb⟩, qr⟩
    simp only [Matrix.mul_apply, sum_whole_split]
    rw [Finset.sum_eq_single qa]
    · rw [Finset.sum_eq_single pb]
      · rw [Finset.sum_eq_single qr]
        · simp [Matrix.kroneckerMap_apply]
        · intro xr _ hxr; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxr]
        · intro hm; exact (hm (Finset.mem_univ qr)).elim
      · intro xb _ hxb; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hxb]
      · intro hm; exact (hm (Finset.mem_univ pb)).elim
    · intro xa _ hxa
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hxa]
    · intro hm; exact (hm (Finset.mem_univ qa)).elim
  have hRHS :
      (A₁ * (σ ⊗ₖ X) * A₂ᴴ) (a₁, r) (a₂, r) * (B₁ * τ * B₂ᴴ) b₁ b₂ =
      (∑ xa : Qubit, ∑ xr : Label B,
        (∑ ya : Qubit, ∑ yr : Label B, A₁ (a₁, r) (ya, yr) * (σ ya xa * X yr xr)) *
          star (A₂ (a₂, r) (xa, xr))) *
      (∑ xb : Qubit, (∑ yb : Qubit, B₁ b₁ yb * τ yb xb) * star (B₂ b₂ xb)) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Matrix.kroneckerMap_apply]
  rw [hRHS]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_whole_split, hFact,
    Matrix.kroneckerMap_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun xa _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xb _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun xr _ => ?_
  have hIn :
      (∑ ya : Qubit, ∑ yb : Qubit, ∑ yr : Label B,
        A₁ (a₁, r) (ya, yr) * B₁ b₁ yb * (σ ya xa * τ yb xb * X yr xr)) =
      (∑ ya : Qubit, ∑ yr : Label B, A₁ (a₁, r) (ya, yr) * (σ ya xa * X yr xr)) *
        (∑ yb : Qubit, B₁ b₁ yb * τ yb xb) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ya _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yb _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun yr _ => by ring
  rw [hIn]; ring

omit [Nonempty B] in
private lemma localLiftA_clocked_sandwich_partialTraceRight
    (W₁ W₂ : LocalGate B) (LA LB : Qubit → QMat) (σ τ : QMat) (X : BusMat B) :
    partialTraceRight
      ((localLiftA W₁ * sharedTemporalOp (B := B) LA LB * localLiftA W₂) *
        ((σ ⊗ₖ τ) ⊗ₖ X) *
        (localLiftA W₁ * sharedTemporalOp (B := B) LA LB * localLiftA W₂)ᴴ) =
    ∑ k : Qubit × Qubit,
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ r : Label B,
          (W₁ * (LA k.1 ⊗ₖ orderProj (B := B) k.1) * W₂ * (σ ⊗ₖ X) *
            W₂ᴴ * ((LA k.2)ᴴ ⊗ₖ orderProj (B := B) k.2) * W₁ᴴ) (a₁, r) (a₂, r)) ⊗ₖ
      (LB k.1 * τ * (LB k.2)ᴴ) := by
  let S : Qubit → LocalGate B := fun c => W₁ * (LA c ⊗ₖ orderProj (B := B) c) * W₂
  let M : Qubit → Gate B := fun c => localLiftA (S c) * ((1 : QMat) ⊗ₖ LB c ⊗ₖ (1 : BusMat B))
  have hSplit : localLiftA W₁ * sharedTemporalOp (B := B) LA LB * localLiftA W₂ = ∑ c : Qubit, M c :=
    localLiftA_mul_sharedTemporal_mul_localLiftA W₁ W₂ LA LB
  rw [hSplit]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_sum]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  trans (∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ r : Label B,
      (M c₁ * ((σ ⊗ₖ τ) ⊗ₖ X) * (M c₂)ᴴ) ((a₁, b₁), r) ((a₂, b₂), r))
  · rw [Finset.sum_comm]
    trans (∑ c₂ : Qubit, ∑ c₁ : Qubit, ∑ r : Label B,
        (M c₁ * ((σ ⊗ₖ τ) ⊗ₖ X) * (M c₂)ᴴ) ((a₁, b₁), r) ((a₂, b₂), r))
    · refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_comm
    · exact Finset.sum_comm
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  have hOrdH : (orderProj (B := B) c₂)ᴴ = orderProj (B := B) c₂ := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i.1 = c₂ <;> simp [orderProj, Matrix.conjTranspose_apply, h]
    · simp [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hAdjEq :
      W₁ * (LA c₁ ⊗ₖ orderProj (B := B) c₁) * W₂ * (σ ⊗ₖ X) *
        W₂ᴴ * ((LA c₂)ᴴ ⊗ₖ orderProj (B := B) c₂) * W₁ᴴ =
      S c₁ * (σ ⊗ₖ X) * (S c₂)ᴴ := by
    dsimp only [S]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hOrdH]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hAdjEq]
  exact factored_sandwich_entry (S c₁) (S c₂) (LB c₁) (LB c₂) σ τ X a₁ b₁ a₂ b₂ r

/-- **Theorem 3 (`r1_1b_letter_four_rect_sep`):**
Universal `1B` 4-rectangle `D`-separation across EVERY finite nonempty bus `B`, BOTH orientations,
EVERY pair of admitted `.siteA` (resp. `.siteB`) gates `W₁, W₂`, EVERY `X ∈ ker_T`, and EVERY
order pair `(a, b) : Qubit × Qubit`. -/
theorem letter_four_rect_sep (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    (∀ (W₁ W₂ : LocalGate B), localLiftA W₁ ∈ ctx.G → localLiftA W₂ ∈ ctx.G →
      ∀ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X → ∀ (a b : Qubit),
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ r : Label B,
          (W₁ * (ctx.LA a ⊗ₖ orderProj (B := B) a) * W₂ * (σ ⊗ₖ X) *
            W₂ᴴ * ((ctx.LA b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (a₁, r) (a₂, r)) = 0) ∧
    (∀ (W₁ W₂ : LocalGate B), localLiftB W₁ ∈ ctx.G → localLiftB W₂ ∈ ctx.G →
      ∀ (X : BusMat B), InQuantumShadowKernel ctx.ω.matrix ctx.T X → ∀ (a b : Qubit),
      (Matrix.of fun b₁ b₂ : Qubit =>
        ∑ r : Label B,
          (W₁ * (ctx.LB a ⊗ₖ orderProj (B := B) a) * W₂ * (τ ⊗ₖ X) *
            W₂ᴴ * ((ctx.LB b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (b₁, r) (b₂, r)) = 0) := by
  have hSiteA (ctx' : QuantumContext B) (σ' τ' : QMat)
      (hσ' : σ'.PosSemidef) (hτ' : τ'.PosSemidef) (hω' : ctx'.ω.matrix = σ' ⊗ₖ τ')
      (W₁ W₂ : LocalGate B) (hW₁ : localLiftA W₁ ∈ ctx'.G) (hW₂ : localLiftA W₂ ∈ ctx'.G)
      (X : BusMat B) (hX : InQuantumShadowKernel ctx'.ω.matrix ctx'.T X) (a b : Qubit) :
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ r : Label B,
          (W₁ * (ctx'.LA a ⊗ₖ orderProj (B := B) a) * W₂ * (σ' ⊗ₖ X) *
            W₂ᴴ * ((ctx'.LA b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (a₁, r) (a₂, r)) = 0 := by
    have hMem : localLiftA W₁ * sharedTemporalOp ctx'.LA ctx'.LB * localLiftA W₂ ∈ ctx'.G :=
      ctx'.hG_mul _ (ctx'.hG_mul _ hW₁ _ ctx'.hD_mem) _ hW₂
    have hAnn := (ctx'.hAnn _ hMem X hX).1
    rw [hω', localLiftA_clocked_sandwich_partialTraceRight] at hAnn
    have hIndB := (clocked_factor_rank4 ctx' σ' τ' hσ' hτ' hω').2
    exact kronecker_linIndep_left_eq_zero hIndB hAnn (a, b)
  refine ⟨hSiteA ctx σ τ hσ hτ hω, fun W₁ W₂ hW₁ hW₂ X hX a b => ?_⟩
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩; simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  have hSwapWhole (W : LocalGate B) : swapWholeMatrix (localLiftA W) = localLiftB W := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp [swapWholeMatrix, swapWholeEquiv]
  have hW₁' : localLiftA W₁ ∈ ctx.swap.G := by change swapWholeMatrix (localLiftA W₁) ∈ ctx.G; rwa [hSwapWhole]
  have hW₂' : localLiftA W₂ ∈ ctx.swap.G := by change swapWholeMatrix (localLiftA W₂) ∈ ctx.G; rwa [hSwapWhole]
  have hX' : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X := by
    have hTrEq (j : Label B) :
        (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X).trace =
          (compressedEffect ctx.ω.matrix ctx.T j * X).trace := by
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
          swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
        change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ = _
        have hK : swapPathMatrix ctx.ω.matrix ⊗ₖ X = swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) := by
          ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
        rw [hK, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      rw [hConj]
      exact (Equiv.prodComm Qubit Qubit).sum_comp
        (fun q : Path => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, j) (q, j))
    exact ⟨fun j => by rw [hTrEq j]; exact hX.1 j, hX.2⟩
  exact hSiteA ctx.swap τ σ hτ hσ hωSwap W₁ W₂ hW₁' hW₂' X hX' a b

omit [Nonempty B] in
private lemma population_localLiftB_matUnit (h : LocalGate B) (σ τ : QMat) (i j k : Label B) :
    (∑ p : Path, (localLiftB h * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) * (localLiftB h)ᴴ) (p, k) (p, k)) =
      σ.trace * ((localBlock h k j)ᴴ * localBlock h k i * τ).trace := by
  have hEntry (a b : Qubit) :
      (localLiftB h * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) * (localLiftB h)ᴴ) ((a, b), k) ((a, b), k) =
        σ a a * ∑ b₁ : Qubit, ∑ b₂ : Qubit,
          h (b, k) (b₁, i) * τ b₁ b₂ * star (h (b, k) (b₂, j)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_whole_split, localLiftB_apply,
      Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · trans (∑ b₂ : Qubit, σ a a * ∑ b₁ : Qubit,
            h (b, k) (b₁, i) * τ b₁ b₂ * star (h (b, k) (b₂, j)))
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          have hIn :
              (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
                (if a = y_a then h (b, k) (y_b, y_r) else 0) *
                  (σ y_a a * τ y_b b₂ * matUnit i j y_r j)) =
              σ a a * ∑ b₁ : Qubit, h (b, k) (b₁, i) * τ b₁ b₂ := by
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              rw [Finset.sum_eq_single i]
              · simp [matUnit]; ring
              · intro y_r _ hyr; simp [matUnit, hyr]
              · intro hm; exact (hm (Finset.mem_univ i)).elim
            · intro y_a _ hya
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hya]
            · intro hm; exact (hm (Finset.mem_univ a)).elim
          rw [hIn, mul_assoc, Finset.sum_mul]
        · rw [← Finset.mul_sum, Finset.sum_comm]
      · intro x_r _ hxr
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        have hz : (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
            (if a = y_a then h (b, k) (y_b, y_r) else 0) *
              (σ y_a a * τ y_b b₂ * matUnit i j y_r x_r)) = 0 := by
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [matUnit, hxr]
        rw [hz, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · intro x_a _ hxa
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hxa]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp_rw [hEntry, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, localBlock,
    Matrix.of_apply]
  trans (∑ b : Qubit, ∑ b₁ : Qubit, ∑ b₂ : Qubit,
      star (h (b, k) (b₂, j)) * h (b, k) (b₁, i) * τ b₁ b₂)
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => by ring
  · rw [Finset.sum_comm]
    trans (∑ b₁ : Qubit, ∑ b₂ : Qubit, ∑ b : Qubit,
        star (h (b, k) (b₂, j)) * h (b, k) (b₁, i) * τ b₁ b₂)
    · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_mul]

omit [Nonempty B] in
private lemma sharedTemporalOp_conj_matUnit (LA LB : Qubit → QMat) (σ τ : QMat) (i j : Label B) :
    sharedTemporalOp (B := B) LA LB * ((σ ⊗ₖ τ) ⊗ₖ matUnit i j) *
      (sharedTemporalOp (B := B) LA LB)ᴴ =
    ((LA i.1 * σ * (LA j.1)ᴴ) ⊗ₖ (LB i.1 * τ * (LB j.1)ᴴ)) ⊗ₖ matUnit i j := by
  ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
  have hD (p q : Whole (Label B)) :
      sharedTemporalOp (B := B) LA LB p q =
        if p.2 = q.2 then LA p.2.1 p.1.1 q.1.1 * LB p.2.1 p.1.2 q.1.2 else 0 := by
    rcases p with ⟨⟨pa, pb⟩, pr⟩; rcases q with ⟨⟨qa, qb⟩, qr⟩
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    by_cases hr : pr = qr
    · subst hr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single pr.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact (hm (Finset.mem_univ pr.1)).elim
    · simp only [hr, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_whole_split, hD,
    Matrix.kroneckerMap_apply]
  by_cases hr1 : r₁ = i
  · subst hr1
    by_cases hr2 : r₂ = j
    · subst hr2
      simp only [matUnit]
      have hL :
          (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ x_r : Label B,
            (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
              (if r₁ = y_r then LA r₁.1 a₁ y_a * LB r₁.1 b₁ y_b else 0) *
                (σ y_a x_a * τ y_b x_b * (if y_r = r₁ ∧ x_r = r₂ then 1 else 0))) *
              star (if r₂ = x_r then LA r₂.1 a₂ x_a * LB r₂.1 b₂ x_b else 0)) =
          (∑ x_a : Qubit, (∑ y_a : Qubit, LA r₁.1 a₁ y_a * σ y_a x_a) * star (LA r₂.1 a₂ x_a)) *
          (∑ x_b : Qubit, (∑ y_b : Qubit, LB r₁.1 b₁ y_b * τ y_b x_b) * star (LB r₂.1 b₂ x_b)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x_a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_b _ => ?_
        rw [Finset.sum_eq_single r₂]
        · simp only [↓reduceIte, star_mul']
          have hY :
              (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
                (if r₁ = y_r then LA r₁.1 a₁ y_a * LB r₁.1 b₁ y_b else 0) *
                  (σ y_a x_a * τ y_b x_b * (if y_r = r₁ ∧ True then 1 else 0))) =
              (∑ y_a : Qubit, LA r₁.1 a₁ y_a * σ y_a x_a) *
              (∑ y_b : Qubit, LB r₁.1 b₁ y_b * τ y_b x_b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y_a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y_b _ => ?_
            rw [Finset.sum_eq_single r₁]
            · simp; ring
            · intro y_r _ hyr; simp [Ne.symm hyr]
            · intro hm; exact (hm (Finset.mem_univ r₁)).elim
          rw [hY]; ring
        · intro x_r _ hxr; simp [Ne.symm hxr]
        · intro hm; exact (hm (Finset.mem_univ r₂)).elim
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, and_self, ↓reduceIte, mul_one] using hL
    · simp only [matUnit, hr2, and_false, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun x_a _ => Finset.sum_eq_zero fun x_b _ =>
        Finset.sum_eq_zero fun x_r _ => ?_
      by_cases hxr : r₂ = x_r
      · subst hxr
        have hz : (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
            (if r₁ = y_r then LA r₁.1 a₁ y_a * LB r₁.1 b₁ y_b else 0) *
              (σ y_a x_a * τ y_b x_b * (if y_r = r₁ ∧ r₂ = j then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [hr2]
        rw [hz, zero_mul]
      · simp [hxr]
  · simp only [matUnit, hr1, false_and, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x_a _ => Finset.sum_eq_zero fun x_b _ =>
      Finset.sum_eq_zero fun x_r _ => ?_
    have hz : (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ y_r : Label B,
        (if r₁ = y_r then LA r₁.1 a₁ y_a * LB r₁.1 b₁ y_b else 0) *
          (σ y_a x_a * τ y_b x_b * (if y_r = i ∧ x_r = j then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun y_r _ => ?_
      by_cases hy : r₁ = y_r
      · subst hy; simp [hr1]
      · simp [hy]
    rw [hz, zero_mul]

/-- **Theorem 4 (`r1_1b_nonflip_opp_cross_pop`):**
`ClockNonFlip`-exclusive opposite-site cross-order population annihilation! -/
theorem nonflip_opp_cross_pop (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (i j k : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)) :
    (¬ Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ →
      ∀ h : LocalGate B, localLiftB h ∈ ctx.G →
        ((localBlock h k j)ᴴ * localBlock h k i * τ).trace = 0 ∧
        ((localBlock h k j)ᴴ * localBlock h k i * (ctx.LB 0 * τ * (ctx.LB 1)ᴴ)).trace = 0) ∧
    (¬ Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ →
      ∀ g : LocalGate B, localLiftA g ∈ ctx.G →
        ((localBlock g k j)ᴴ * localBlock g k i * σ).trace = 0 ∧
        ((localBlock g k j)ᴴ * localBlock g k i * (ctx.LA 0 * σ * (ctx.LA 1)ᴴ)).trace = 0) := by
  have hSiteB (ctx' : QuantumContext B) (σ' τ' : QMat)
      (hσ' : σ'.PosSemidef) (hτ' : τ'.PosSemidef) (hω' : ctx'.ω.matrix = σ' ⊗ₖ τ')
      (hKer' : InQuantumShadowKernel ctx'.ω.matrix ctx'.T (matUnit i j))
      (hNFA : ¬ Commute (relClockA1B ctx' * σ' * (relClockA1B ctx')ᴴ) σ')
      (h : LocalGate B) (hh : localLiftB h ∈ ctx'.G) :
      ((localBlock h k j)ᴴ * localBlock h k i * τ').trace = 0 ∧
      ((localBlock h k j)ᴴ * localBlock h k i * (ctx'.LB 0 * τ' * (ctx'.LB 1)ᴴ)).trace = 0 := by
    obtain ⟨hσNe, hτNe, hTrσ, _⟩ := factors_ne_zero_of_prod_omega ctx' σ' τ' hω'
    have hPop0 : (∑ p : Path, (localLiftB h * ((σ' ⊗ₖ τ') ⊗ₖ matUnit i j) * (localLiftB h)ᴴ) (p, k) (p, k)) = 0 := by
      have hAnn := (ctx'.hAnn _ hh _ hKer').2 k
      rw [compressedEffect_trace_eq_diag_sum, hω'] at hAnn
      exact hAnn
    rw [population_localLiftB_matUnit] at hPop0
    have h1 : ((localBlock h k j)ᴴ * localBlock h k i * τ').trace = 0 :=
      (mul_eq_zero.mp hPop0).resolve_left hTrσ
    have hMemD : localLiftB h * sharedTemporalOp ctx'.LA ctx'.LB ∈ ctx'.G :=
      ctx'.hG_mul _ hh _ ctx'.hD_mem
    have hPopD : (∑ p : Path,
        (((localLiftB h * sharedTemporalOp ctx'.LA ctx'.LB) * ((σ' ⊗ₖ τ') ⊗ₖ matUnit i j) *
          (localLiftB h * sharedTemporalOp ctx'.LA ctx'.LB)ᴴ) : Gate B) (p, k) (p, k)) = 0 := by
      have hAnn := (ctx'.hAnn _ hMemD _ hKer').2 k
      rw [compressedEffect_trace_eq_diag_sum, hω'] at hAnn
      exact hAnn
    have hAssoc :
        (localLiftB h * sharedTemporalOp ctx'.LA ctx'.LB) * ((σ' ⊗ₖ τ') ⊗ₖ matUnit i j) *
          (localLiftB h * sharedTemporalOp ctx'.LA ctx'.LB)ᴴ =
        localLiftB h * (sharedTemporalOp ctx'.LA ctx'.LB * ((σ' ⊗ₖ τ') ⊗ₖ matUnit i j) *
          (sharedTemporalOp ctx'.LA ctx'.LB)ᴴ) * (localLiftB h)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hAssoc, sharedTemporalOp_conj_matUnit, hi, hj, population_localLiftB_matUnit] at hPopD
    have hTrClock : (ctx'.LA 0 * σ' * (ctx'.LA 1)ᴴ).trace = (relClockA1B ctx' * σ').trace := by
      rw [relClockA1B, Matrix.mul_assoc, ← Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hTrNe : (relClockA1B ctx' * σ').trace ≠ 0 := by
      have hInd := r1_1b_relClock_factor_linIndep ctx' σ' τ' hσ' hτ' hσNe hτNe hω'
      have hNCA : ¬ Commute (relClockA1B ctx') σ' := fun hC => by
        have hEq : (ctx'.LA 1)ᴴ * ctx'.LA 0 * σ' = σ' * ((ctx'.LA 1)ᴴ * ctx'.LA 0) := hC.eq
        have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by
          simp [Fin.sum_univ_two, hEq])
        exact one_ne_zero (h0 0)
      have hRAu : (relClockA1B ctx')ᴴ * relClockA1B ctx' = 1 ∧ relClockA1B ctx' * (relClockA1B ctx')ᴴ = 1 := by
        constructor
        · simp only [relClockA1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ctx'.LA 1) (ctx'.LA 1)ᴴ, (ctx'.hLA_unit 1).2, Matrix.one_mul, (ctx'.hLA_unit 0).1]
        · simp only [relClockA1B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (ctx'.LA 0) (ctx'.LA 0)ᴴ, (ctx'.hLA_unit 0).2, Matrix.one_mul, (ctx'.hLA_unit 1).1]
      exact fun h0 => hNFA ((qubit_psd_unitary_flip_iff_trace_zero σ' hσ' (relClockA1B ctx') hRAu hNCA).1.mpr h0)
    rw [hTrClock] at hPopD
    exact ⟨h1, (mul_eq_zero.mp hPopD).resolve_left hTrNe⟩
  refine ⟨hSiteB ctx σ τ hσ hτ hω hKer, fun hNFB g hg => ?_⟩
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω]; ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩; simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  have hSwapWhole : swapWholeMatrix (localLiftB g) = localLiftA g := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp [swapWholeMatrix, swapWholeEquiv]
  have hg' : localLiftB g ∈ ctx.swap.G := by change swapWholeMatrix (localLiftB g) ∈ ctx.G; rwa [hSwapWhole]
  have hKer' : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T (matUnit i j) := by
    have hTrEq (r : Label B) :
        (compressedEffect ctx.swap.ω.matrix ctx.swap.T r * matUnit i j).trace =
          (compressedEffect ctx.ω.matrix ctx.T r * matUnit i j).trace := by
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ matUnit i j) * ctx.swap.Tᴴ =
          swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) := by
        change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ matUnit i j) *
          (swapWholeMatrix ctx.T)ᴴ = _
        have hK : swapPathMatrix ctx.ω.matrix ⊗ₖ matUnit i j =
            swapWholeMatrix (ctx.ω.matrix ⊗ₖ matUnit i j) := by
          ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
        rw [hK, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      rw [hConj]
      exact (Equiv.prodComm Qubit Qubit).sum_comp
        (fun q : Path => (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) (q, r) (q, r))
    exact ⟨fun r => by rw [hTrEq r]; exact hKer.1 r, hKer.2⟩
  exact hSiteB ctx.swap τ σ hτ hσ hωSwap hKer' hNFB g hg'

/-- Helper: a unitary `U` commuting with non-scalar PSD `M` (`p ≠ q`) cannot satisfy `(U * M).trace = 0`. -/
private lemma qubit_unitary_commute_trace_ne_zero
    (M : QMat) (hM : M.PosSemidef)
    (R0 : QMat) (hR0u : R0ᴴ * R0 = 1 ∧ R0 * R0ᴴ = 1) (hNC0 : ¬ Commute R0 M)
    (U : QMat) (hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hC : Commute U M) (hT0 : (U * M).trace = 0) : False := by
  obtain ⟨W, p, q, hWu, hp, hq, hpq, hSpec, _, _, _⟩ :=
    qubit_psd_unitary_spectral_data M hM R0 hR0u hNC0
  set U' : QMat := Wᴴ * U * W with hU'def
  have hU'u : U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 := by
    constructor
    · simp only [hU'def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUu.1,
        Matrix.one_mul, hWu.1]
    · simp only [hU'def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hWu.2, Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hUu.2,
        Matrix.one_mul, hWu.1]
  have hU'comm : U' * Matrix.diagonal ![(p : ℂ), (q : ℂ)] =
      Matrix.diagonal ![(p : ℂ), (q : ℂ)] * U' := by
    have hEq := congrArg (fun X => Wᴴ * X * W) hC.eq
    dsimp only at hEq
    rw [hSpec] at hEq
    have hL : Wᴴ * (U * (W * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * Wᴴ)) * W =
        U' * Matrix.diagonal ![(p : ℂ), (q : ℂ)] := by
      simp only [hU'def, Matrix.mul_assoc]; rw [hWu.1, Matrix.mul_one]
    have hR : Wᴴ * (W * Matrix.diagonal ![(p : ℂ), (q : ℂ)] * Wᴴ * U) * W =
        Matrix.diagonal ![(p : ℂ), (q : ℂ)] * U' := by
      simp only [hU'def, Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWu.1, Matrix.one_mul]
    rw [hL, hR] at hEq; exact hEq
  have h01 : U' 0 1 = 0 := by
    have h := congrFun (congrFun hU'comm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one,
      mul_zero, zero_mul, add_zero, zero_add] at h
    have hsub : U' 0 1 * ((q : ℂ) - (p : ℂ)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_right (by intro h0; exact hpq (by exact_mod_cast (sub_eq_zero.mp h0).symm))
  have h10 : U' 1 0 = 0 := by
    have h := congrFun (congrFun hU'comm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
      mul_zero, zero_mul, add_zero, zero_add] at h
    have hsub : U' 1 0 * ((p : ℂ) - (q : ℂ)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_right (by intro h0; exact hpq (by exact_mod_cast sub_eq_zero.mp h0))
  have hns0 : Complex.normSq (U' 0 0) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hU'u.2 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      h01, zero_mul, add_zero, Complex.one_re] at h
    rwa [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h
  have hns1 : Complex.normSq (U' 1 1) = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hU'u.2 1) 1)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      h10, zero_mul, zero_add, Complex.one_re] at h
    rwa [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h
  have hTrEq : (U * M).trace = U' 0 0 * (p : ℂ) + U' 1 1 * (q : ℂ) := by
    have hUback : U = W * U' * Wᴴ := by
      calc U = (W * Wᴴ) * U * (W * Wᴴ) := by rw [hWu.2, Matrix.one_mul, Matrix.mul_one]
        _ = W * U' * Wᴴ := by simp only [hU'def, Matrix.mul_assoc]
    have hMul : U * M = W * (U' * Matrix.diagonal ![(p : ℂ), (q : ℂ)]) * Wᴴ := by
      rw [hUback, hSpec]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWu.1, Matrix.one_mul]
    rw [hMul, Matrix.trace_mul_cycle, hWu.1, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hTrEq] at hT0
  have heq := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left hT0)
  rw [Complex.normSq_neg] at heq
  simp only [map_mul, Complex.normSq_ofReal, hns0, hns1, one_mul] at heq
  have hfac : (p - q) * (p + q) = 0 := by linarith
  have hpq_pos : 0 < p + q := by
    by_contra hle; push_neg at hle
    exact hpq ((le_antisymm (by linarith) hp).trans (le_antisymm (by linarith) hq).symm)
  exact hpq (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpq_pos)))

/-- Core `2 × 2` unitary-block kill lemma: if `M ⪰ 0`, `M` is non-scalar (`¬ Commute (L₁ᴴ L₀) M`),
and either `L₀` or `L₁` commutes with `M`, then NO `2 × 2` unitary `U` can satisfy BOTH
`(U * M).trace = 0` AND `(U * (L₀ * M * L₁ᴴ)).trace = 0`! -/
private theorem qubit_unitary_block_no_double_trace_zero
    (M : QMat) (hM : M.PosSemidef)
    (L : Qubit → QMat) (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1)
    (hNC : ¬ Commute ((L 1)ᴴ * L 0) M)
    (hCommOne : Commute (L 0) M ∨ Commute (L 1) M)
    (U : QMat) (hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hT0 : (U * M).trace = 0)
    (hT1 : (U * (L 0 * M * (L 1)ᴴ)).trace = 0) : False := by
  have hRelU : ((L 1)ᴴ * L 0)ᴴ * ((L 1)ᴴ * L 0) = 1 ∧ ((L 1)ᴴ * L 0) * ((L 1)ᴴ * L 0)ᴴ = 1 := by
    constructor
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul, (hLu 0).1]
    · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 0) (L 0)ᴴ, (hLu 0).2, Matrix.one_mul, (hLu 1).1]
  have hU_not_comm : ¬ Commute U M :=
    fun hC => qubit_unitary_commute_trace_ne_zero M hM _ hRelU hNC U hUu hC hT0
  have hUFlip : U * M * Uᴴ = M.trace • (1 : QMat) - M :=
    (qubit_psd_unitary_flip_iff_trace_zero M hM U hUu hU_not_comm).2 hT0
  let V : QMat := (L 1)ᴴ * U * L 0
  have hVu : Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
    constructor
    · simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul,
        ← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, (hLu 0).1]
    · simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (L 0) (L 0)ᴴ, (hLu 0).2, Matrix.one_mul,
        ← Matrix.mul_assoc U Uᴴ, hUu.2, Matrix.one_mul, (hLu 1).1]
  have hVT0 : (V * M).trace = 0 := by
    have hEq : (V * M).trace = (U * (L 0 * M * (L 1)ᴴ)).trace := by
      calc
        (V * M).trace = ((L 1)ᴴ * (U * L 0 * M)).trace := by simp only [V, Matrix.mul_assoc]
        _ = ((U * L 0 * M) * (L 1)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (U * (L 0 * M * (L 1)ᴴ)).trace := by simp only [Matrix.mul_assoc]
    rwa [hEq]
  have hV_not_comm : ¬ Commute V M :=
    fun hCV => qubit_unitary_commute_trace_ne_zero M hM _ hRelU hNC V hVu hCV hVT0
  have hVFlip : V * M * Vᴴ = M.trace • (1 : QMat) - M :=
    (qubit_psd_unitary_flip_iff_trace_zero M hM V hVu hV_not_comm).2 hVT0
  have hConjV : L 1 * (V * M * Vᴴ) * (L 1)ᴴ = U * (L 0 * M * (L 0)ᴴ) * Uᴴ := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L 1) (L 1)ᴴ, (hLu 1).2, Matrix.one_mul, Matrix.mul_one]
  set Mf : QMat := M.trace • (1 : QMat) - M
  have hCommL1_of_L1Flip (hEq : L 1 * Mf * (L 1)ᴴ = Mf) : Commute (L 1) M := by
    have h1 : L 1 * Mf = Mf * L 1 := by
      calc
        L 1 * Mf = (L 1 * Mf * (L 1)ᴴ) * L 1 := by rw [Matrix.mul_assoc, (hLu 1).1, Matrix.mul_one]
        _ = Mf * L 1 := by rw [hEq]
    show L 1 * M = M * L 1
    have h2 : M.trace • L 1 - L 1 * M = M.trace • L 1 - M * L 1 := by
      simpa [Mf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h1
    exact sub_right_inj.mp h2
  have hCommL0_of_L0Fix (hEq : L 0 * M * (L 0)ᴴ = M) : Commute (L 0) M := by
    show L 0 * M = M * L 0
    calc
      L 0 * M = (L 0 * M * (L 0)ᴴ) * L 0 := by rw [Matrix.mul_assoc, (hLu 0).1, Matrix.mul_one]
      _ = M * L 0 := by rw [hEq]
  have hCommRel (hC0 : Commute (L 0) M) (hC1 : Commute (L 1) M) : Commute ((L 1)ᴴ * L 0) M := by
    have hC1h : Commute (L 1)ᴴ M := by
      show (L 1)ᴴ * M = M * (L 1)ᴴ
      calc
        (L 1)ᴴ * M = (L 1)ᴴ * (M * L 1) * (L 1)ᴴ := by
            simp only [Matrix.mul_assoc]; rw [(hLu 1).2, Matrix.mul_one]
        _ = (L 1)ᴴ * (L 1 * M) * (L 1)ᴴ := by rw [hC1.eq]
        _ = ((L 1)ᴴ * L 1) * M * (L 1)ᴴ := by simp only [Matrix.mul_assoc]
        _ = M * (L 1)ᴴ := by rw [(hLu 1).1, Matrix.one_mul]
    exact hC1h.mul_left hC0
  rcases hCommOne with hC0 | hC1
  · have hL0Fix : L 0 * M * (L 0)ᴴ = M := by
      rw [hC0.eq, Matrix.mul_assoc, (hLu 0).2, Matrix.mul_one]
    have hL1Mf : L 1 * Mf * (L 1)ᴴ = Mf := by
      calc
        L 1 * Mf * (L 1)ᴴ = L 1 * (V * M * Vᴴ) * (L 1)ᴴ := by rw [hVFlip]
        _ = U * (L 0 * M * (L 0)ᴴ) * Uᴴ := hConjV
        _ = U * M * Uᴴ := by rw [hL0Fix]
        _ = Mf := hUFlip
    exact hNC (hCommRel hC0 (hCommL1_of_L1Flip hL1Mf))
  · have hL1Mf : L 1 * Mf * (L 1)ᴴ = Mf := by
      have hC1Mf : Commute (L 1) Mf :=
        (Commute.smul_right (Commute.one_right (L 1)) M.trace).sub_right hC1
      rw [hC1Mf.eq, Matrix.mul_assoc, (hLu 1).2, Matrix.mul_one]
    have hUMU : U * (L 0 * M * (L 0)ᴴ) * Uᴴ = U * M * Uᴴ := by
      calc
        U * (L 0 * M * (L 0)ᴴ) * Uᴴ = L 1 * (V * M * Vᴴ) * (L 1)ᴴ := hConjV.symm
        _ = L 1 * Mf * (L 1)ᴴ := by rw [hVFlip]
        _ = Mf := hL1Mf
        _ = U * M * Uᴴ := hUFlip.symm
    have hL0Fix : L 0 * M * (L 0)ᴴ = M := by
      have hEq := congrArg (fun X => Uᴴ * X * U) hUMU
      dsimp only at hEq
      have hL : Uᴴ * (U * (L 0 * M * (L 0)ᴴ) * Uᴴ) * U = L 0 * M * (L 0)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, Matrix.mul_one]
      have hR : Uᴴ * (U * M * Uᴴ) * U = M := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUu.1, Matrix.one_mul, Matrix.mul_one]
      rwa [hL, hR] at hEq
    exact hNC (hCommRel (hCommL0_of_L0Fix hL0Fix) hC1)

/-- **Theorem 5 (`r1_1b_nonflip_unitary_col_kill`):**
Opposite-site scalar-unitary cross-order collision kill on `ClockNonFlip`! -/
theorem nonflip_unitary_col_kill (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (i j k : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)) :
    (¬ Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ →
      (Commute (ctx.LB 0) τ ∨ Commute (ctx.LB 1) τ) →
      ∀ (h : LocalGate B), localLiftB h ∈ ctx.G →
      ∀ (c : ℂ) (U : QMat), c ≠ 0 → (Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
        (localBlock h k j)ᴴ * localBlock h k i ≠ c • U) ∧
    (¬ Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ →
      (Commute (ctx.LA 0) σ ∨ Commute (ctx.LA 1) σ) →
      ∀ (g : LocalGate B), localLiftA g ∈ ctx.G →
      ∀ (c : ℂ) (U : QMat), c ≠ 0 → (Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
        (localBlock g k j)ᴴ * localBlock g k i ≠ c • U) := by
  obtain ⟨hσNe, hτNe, _, _⟩ := factors_ne_zero_of_prod_omega ctx σ τ hω
  have hInd := r1_1b_relClock_factor_linIndep ctx σ τ hσ hτ hσNe hτNe hω
  have hNCA : ¬ Commute ((ctx.LA 1)ᴴ * ctx.LA 0) σ := fun hC => by
    have h0 := (Fintype.linearIndependent_iff.mp hInd.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hC.eq])
    exact one_ne_zero (h0 0)
  have hNCB : ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ := fun hC => by
    have h0 := (Fintype.linearIndependent_iff.mp hInd.2.1) ![1, -1] (by
      simp [Fin.sum_univ_two, hC.eq])
    exact one_ne_zero (h0 0)
  have hOpp := nonflip_opp_cross_pop ctx σ τ hσ hτ hω i j k hi hj hKer
  refine ⟨fun hNFA hCommB h hh c U hc hUu hEq => ?_, fun hNFB hCommA g hg c U hc hUu hEq => ?_⟩
  · obtain ⟨hT0, hT1⟩ := hOpp.1 hNFA h hh
    rw [hEq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hT0 hT1
    exact qubit_unitary_block_no_double_trace_zero τ hτ ctx.LB ctx.hLB_unit hNCB hCommB U hUu
      ((mul_eq_zero.mp hT0).resolve_left hc) ((mul_eq_zero.mp hT1).resolve_left hc)
  · obtain ⟨hT0, hT1⟩ := hOpp.2 hNFB g hg
    rw [hEq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hT0 hT1
    exact qubit_unitary_block_no_double_trace_zero σ hσ ctx.LA ctx.hLA_unit hNCA hCommA U hUu
      ((mul_eq_zero.mp hT0).resolve_left hc) ((mul_eq_zero.mp hT1).resolve_left hc)

end FourRectAndOppSiteKill

/-! ## Section 3: Exact `ℚ(i)` Sharp Single-Letter Obstruction Inside `R1_1B_C1_CLOCK_NONFLIP_V2` (`TiltNF`) -/

section TiltNFObstruction

private abbrev L2 := Label (Fin 2)
private abbrev B2Q := Matrix L2 L2 ℚ
private abbrev M2Q := Matrix Path Path ℚ
private abbrev Q2Q := Matrix Qubit Qubit ℚ
private abbrev G2Q := Matrix (Whole L2) (Whole L2) ℚ
private abbrev Loc2Q := Matrix (Qubit × L2) (Qubit × L2) ℚ

private def castQ {I J : Type} (A : Matrix I J ℚ) : CMatrix I J := A.map (Rat.castHom ℂ)

private lemma castQ_mul {I J K : Type} [Fintype J] (A : Matrix I J ℚ) (B : Matrix J K ℚ) :
    castQ (A * B) = castQ A * castQ B := Matrix.map_mul

private lemma castQ_conjTranspose {I J : Type} (A : Matrix I J ℚ) :
    (castQ A)ᴴ = castQ Aᵀ := by
  ext i j; simp [castQ]

private lemma castQ_kronecker {I₁ J₁ I₂ J₂ : Type} (A : Matrix I₁ J₁ ℚ) (B : Matrix I₂ J₂ ℚ) :
    castQ (A ⊗ₖ B) = castQ A ⊗ₖ castQ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [castQ, Matrix.kroneckerMap_apply]

private def l2Idx (r : L2) : Fin 4 :=
  match r.1, r.2 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 3

private def l2List : List L2 := [(0, 0), (0, 1), (1, 0), (1, 1)]

private lemma sumL2Q_eq {α : Type} [AddCommMonoid α] (f : L2 → α) :
    (∑ r : L2, f r) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 2), Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  abel

private lemma sumPath_eq {α : Type} [AddCommMonoid α] (f : Path → α) :
    (∑ p : Path, f p) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  abel

private def zQ : Q2Q := Matrix.of ![![1, 0], ![0, -1]]
private def xQ : Q2Q := Matrix.of ![![0, 1], ![1, 0]]
private def i2Q : Q2Q := Matrix.of ![![1, 0], ![0, 1]]

private def sigReQ : Q2Q := Matrix.of ![![9 / 25, 0], ![0, 16 / 25]]
private def sigImQ : Q2Q := Matrix.of ![![0, -(12 / 25)], ![12 / 25, 0]]
private def tauQ : Q2Q := Matrix.of ![![25 / 57, 0], ![0, 32 / 57]]

private def tiltSigma : QMat := castQ sigReQ + Complex.I • castQ sigImQ
private def tiltTau : QMat := castQ tauQ
private def tiltOmega : Matter := tiltSigma ⊗ₖ tiltTau

private def omReQ : M2Q := sigReQ ⊗ₖ tauQ
private def omImQ : M2Q := sigImQ ⊗ₖ tauQ

private lemma tiltOmega_split : tiltOmega = castQ omReQ + Complex.I • castQ omImQ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [tiltOmega, tiltSigma, tiltTau, omReQ, omImQ, castQ, Matrix.kroneckerMap_apply]
  ring

private def liftAQ (g : Loc2Q) : G2Q :=
  fun p q => if p.1.2 = q.1.2 then g (p.1.1, p.2) (q.1.1, q.2) else 0

private def liftBQ (h : Loc2Q) : G2Q :=
  fun p q => if p.1.1 = q.1.1 then h (p.1.2, p.2) (q.1.2, q.2) else 0

private lemma castQ_liftAQ (g : Loc2Q) : castQ (liftAQ g) = localLiftA (castQ g) := by
  ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
  by_cases h : b₁ = b₂ <;> simp [castQ, liftAQ, localLiftA, agLayout, Matrix.kroneckerMap_apply, h]

private lemma castQ_liftBQ (h : Loc2Q) : castQ (liftBQ h) = localLiftB (castQ h) := by
  ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
  by_cases ha : a₁ = a₂ <;> simp [castQ, liftBQ, localLiftB, bgLayout, Matrix.kroneckerMap_apply, ha]

private def p0Q : B2Q := fun i j => if i = j ∧ i.1 = 0 then 1 else 0
private def p1Q : B2Q := fun i j => if i = j ∧ i.1 = 1 then 1 else 0

private def dQ : G2Q := (zQ ⊗ₖ zQ) ⊗ₖ p0Q + (xQ ⊗ₖ xQ) ⊗ₖ p1Q
private def daLocQ : Loc2Q := zQ ⊗ₖ p0Q + xQ ⊗ₖ p1Q
private def daQ : G2Q := liftAQ daLocQ

private def vpQ : L2 → ℚ := fun r =>
  match l2Idx r with
  | 0 => 3 / 5
  | 1 => 4 / 5
  | _ => 0

private def vmQ : L2 → ℚ := fun r =>
  match l2Idx r with
  | 0 => 4 / 5
  | 1 => -(3 / 5)
  | _ => 0

private def e2Q : L2 → ℚ := fun r => if l2Idx r = 2 then 1 else 0
private def e3Q : L2 → ℚ := fun r => if l2Idx r = 3 then 1 else 0

private def uaLocQ : Loc2Q :=
  fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ =>
    i2Q a₁ a₂ * (vpQ r₁ * vpQ r₂ + e3Q r₁ * e3Q r₂) +
    xQ a₁ a₂ * (vmQ r₁ * e2Q r₂ + e2Q r₁ * vmQ r₂)

private def uaQ : G2Q := liftAQ uaLocQ
private def ubQ : G2Q := liftBQ uaLocQ

/-- The 8-element dihedral group `D₄ = ⟨U_A, D⟩` (`Fin 8 → G2Q`). -/
private def d4Q (k : Fin 8) : G2Q :=
  match k with
  | 0 => 1
  | 1 => uaQ
  | 2 => dQ
  | 3 => uaQ * dQ
  | 4 => dQ * uaQ
  | 5 => uaQ * dQ * uaQ
  | 6 => dQ * uaQ * dQ
  | 7 => uaQ * dQ * uaQ * dQ

private def d4MulIdx (a b : Fin 8) : Fin 8 :=
  match a, b with
  | 0, x => x
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 6 | 2, 4 => 1 | 2, 5 => 7 | 2, 6 => 3 | 2, 7 => 5
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 7 | 3, 4 => 0 | 3, 5 => 6 | 3, 6 => 2 | 3, 7 => 4
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 6 | 4, 3 => 0 | 4, 4 => 7 | 4, 5 => 1 | 4, 6 => 5 | 4, 7 => 3
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 7 | 5, 3 => 1 | 5, 4 => 6 | 5, 5 => 0 | 5, 6 => 4 | 5, 7 => 2
  | 6, 0 => 6 | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 0 => 7 | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0

private def d4InvIdx (a : Fin 8) : Fin 8 :=
  match a with
  | 3 => 4
  | 4 => 3
  | x => x

private def idxW (p : Whole L2) : Fin 16 :=
  ⟨p.1.1.val * 8 + p.1.2.val * 4 + (l2Idx p.2).val, by
    have h1 := p.1.1.isLt; have h2 := p.1.2.isLt; have h3 := (l2Idx p.2).isLt; omega⟩

private def wFromIdx (n : Fin 16) : Whole L2 :=
  let a : Qubit := ⟨n.val / 8, by omega⟩
  let b : Qubit := ⟨(n.val / 4) % 2, by omega⟩
  let r : L2 := match n.val % 4 with
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | _ => (1, 1)
  ((a, b), r)

private lemma wFromIdx_idxW (p : Whole L2) : wFromIdx (idxW p) = p := by
  rcases p with ⟨⟨a, b⟩, ⟨r1, r2⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases r1 <;> fin_cases r2 <;> rfl

private lemma idxW_wFromIdx (n : Fin 16) : idxW (wFromIdx n) = n := by
  fin_cases n <;> rfl

private def wholeEquiv16 : Whole L2 ≃ Fin 16 :=
  ⟨idxW, wFromIdx, wFromIdx_idxW, idxW_wFromIdx⟩

private def ua16 : Matrix (Fin 16) (Fin 16) ℚ := fun i j => uaQ (wFromIdx i) (wFromIdx j)
private def d16 : Matrix (Fin 16) (Fin 16) ℚ := fun i j => dQ (wFromIdx i) (wFromIdx j)

private def d4_16 (k : Fin 8) : Matrix (Fin 16) (Fin 16) ℚ :=
  match k with
  | 0 => 1
  | 1 => ua16
  | 2 => d16
  | 3 => ua16 * d16
  | 4 => d16 * ua16
  | 5 => ua16 * d16 * ua16
  | 6 => d16 * ua16 * d16
  | 7 => ua16 * d16 * ua16 * d16

private def dPerm (n : Fin 16) : Fin 16 :=
  let p := wFromIdx n
  if p.2.1 = 0 then n
  else idxW ((if p.1.1 = 0 then 1 else 0, if p.1.2 = 0 then 1 else 0), p.2)

private def dSign (n : Fin 16) : ℤ :=
  let p := wFromIdx n
  if p.2.1 = 0 then (if p.1.1 = 0 then 1 else -1) * (if p.1.2 = 0 then 1 else -1) else 1

private def daPerm (n : Fin 16) : Fin 16 :=
  let p := wFromIdx n
  if p.2.1 = 0 then n
  else idxW ((if p.1.1 = 0 then 1 else 0, p.1.2), p.2)

private def daSign (n : Fin 16) : ℤ :=
  let p := wFromIdx n
  if p.2.1 = 0 then (if p.1.1 = 0 then 1 else -1) else 1

private def uaZ (i j : Fin 16) : ℤ :=
  let p := wFromIdx i; let q := wFromIdx j
  if p.1.2 ≠ q.1.2 then 0
  else
    let a1 := p.1.1; let a2 := q.1.1
    let r1 := l2Idx p.2; let r2 := l2Idx q.2
    let vp (r : Fin 4) : ℤ := if r = 0 then 3 else if r = 1 then 4 else 0
    let vm (r : Fin 4) : ℤ := if r = 0 then 4 else if r = 1 then -3 else 0
    let e2 (r : Fin 4) : ℤ := if r = 2 then 5 else 0
    let e3 (r : Fin 4) : ℤ := if r = 3 then 5 else 0
    (if a1 = a2 then vp r1 * vp r2 + e3 r1 * e3 r2 else 0) +
    (if a1 ≠ a2 then vm r1 * e2 r2 + e2 r1 * vm r2 else 0)

private def ubZ (i j : Fin 16) : ℤ :=
  let p := wFromIdx i; let q := wFromIdx j
  if p.1.1 ≠ q.1.1 then 0
  else
    let b1 := p.1.2; let b2 := q.1.2
    let r1 := l2Idx p.2; let r2 := l2Idx q.2
    let vp (r : Fin 4) : ℤ := if r = 0 then 3 else if r = 1 then 4 else 0
    let vm (r : Fin 4) : ℤ := if r = 0 then 4 else if r = 1 then -3 else 0
    let e2 (r : Fin 4) : ℤ := if r = 2 then 5 else 0
    let e3 (r : Fin 4) : ℤ := if r = 3 then 5 else 0
    (if b1 = b2 then vp r1 * vp r2 + e3 r1 * e3 r2 else 0) +
    (if b1 ≠ b2 then vm r1 * e2 r2 + e2 r1 * vm r2 else 0)

private def dZ (i j : Fin 16) : ℤ :=
  if j = dPerm i then dSign i else 0

private def daZ (i j : Fin 16) : ℤ :=
  if j = daPerm i then daSign i else 0

private def uduZ (i j : Fin 16) : ℤ :=
  let p := wFromIdx i; let q := wFromIdx j
  let s : ℤ := (if p.1.1 = 0 then 1 else -1) * (if p.1.2 = 0 then 1 else -1)
  if p.2.1 = 1 then
    if p.2.2 = 0 then if i = j then -25 * s else 0
    else if q.2.1 = 1 ∧ q.2.2 = 1 ∧ p.1.1 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 then 25 else 0
  else
    if q.2.1 ≠ 0 then 0
    else
      let vp (r : Fin 2) : ℤ := if r = 0 then 3 else 4
      let vm (r : Fin 2) : ℤ := if r = 0 then 4 else -3
      if p.1 = q.1 then s * vp p.2.2 * vp q.2.2
      else if p.1.1 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2 then vm p.2.2 * vm q.2.2
      else 0

private def mulZ16 (A B : Matrix (Fin 16) (Fin 16) ℤ) (i j : Fin 16) : ℤ :=
  (List.finRange 16).foldl (fun acc k => acc + A i k * B k j) 0

private lemma foldl_add_eq_sum_map {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp [ih, add_assoc]

private lemma mulZ16_eq_sum (A B : Matrix (Fin 16) (Fin 16) ℤ) (i j : Fin 16) :
    mulZ16 A B i j = ∑ k : Fin 16, A i k * B k j := by
  rw [mulZ16, foldl_add_eq_sum_map, zero_add, Fin.sum_univ_def]

/-- O(1) closed-form integer representation of all 8 elements of `D₄ = ⟨U_A, D⟩`. -/
private def d4Z (k : Fin 8) (i j : Fin 16) : ℤ :=
  match k with
  | 0 => if i = j then 1 else 0
  | 1 => uaZ i j
  | 2 => dZ i j
  | 3 => uaZ i (dPerm j) * dSign j
  | 4 => dSign i * uaZ (dPerm i) j
  | 5 => uduZ i j
  | 6 => dSign i * uaZ (dPerm i) (dPerm j) * dSign j
  | 7 => uduZ i (dPerm j) * dSign j

private def d4Scale (k : Fin 8) : ℚ :=
  match k with
  | 0 => 1 | 2 => 1 | _ => 25

private def ub16 : Matrix (Fin 16) (Fin 16) ℚ := fun i j => ubQ (wFromIdx i) (wFromIdx j)
private def da16 : Matrix (Fin 16) (Fin 16) ℚ := fun i j => daQ (wFromIdx i) (wFromIdx j)

-- Instant O(1)-backed Bool kernel checks for `D₄` defining relations AND `d4Z` product identities!
private def checkRelZ : Bool :=
  let f16 := List.finRange 16
  let uSq := f16.all fun i => f16.all fun j =>
    mulZ16 uaZ uaZ i j == (if i = j then 625 else 0)
  let dSq := f16.all fun i => f16.all fun j =>
    mulZ16 dZ dZ i j == (if i = j then 1 else 0)
  let c4 := f16.all fun i => f16.all fun j =>
    mulZ16 (d4Z 4) (d4Z 4) i j == mulZ16 (d4Z 3) (d4Z 3) i j
  let uSym := f16.all fun i => f16.all fun j => uaZ j i == uaZ i j
  let dSym := f16.all fun i => f16.all fun j => dZ j i == dZ i j
  let k3 := f16.all fun i => f16.all fun j => mulZ16 uaZ dZ i j == d4Z 3 i j
  let k4 := f16.all fun i => f16.all fun j => mulZ16 dZ uaZ i j == d4Z 4 i j
  let k5 := f16.all fun i => f16.all fun j => mulZ16 (d4Z 3) uaZ i j == 25 * d4Z 5 i j
  let k6 := f16.all fun i => f16.all fun j => mulZ16 (d4Z 4) dZ i j == d4Z 6 i j
  let k7 := f16.all fun i => f16.all fun j => mulZ16 (d4Z 5) dZ i j == d4Z 7 i j
  uSq && dSq && c4 && uSym && dSym && k3 && k4 && k5 && k6 && k7

private theorem checkRelZ_ok : checkRelZ = true := by decide +kernel

private def checkCast16 : Bool :=
  let f16 := List.finRange 16
  (f16.all fun i => f16.all fun j => ua16 i j == (uaZ i j : ℚ) / 25) &&
  (f16.all fun i => f16.all fun j => d16 i j == (dZ i j : ℚ)) &&
  (f16.all fun i => f16.all fun j => ub16 i j == (ubZ i j : ℚ) / 25) &&
  (f16.all fun i => f16.all fun j => da16 i j == (daZ i j : ℚ))

private theorem checkCast16_ok : checkCast16 = true := by decide +kernel

private lemma ua16_eq_uaZ (i j : Fin 16) : ua16 i j = (uaZ i j : ℚ) / 25 := by
  have h := checkCast16_ok
  simp only [checkCast16, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact h.1.1.1 i j

private lemma d16_eq_dZ (i j : Fin 16) : d16 i j = (dZ i j : ℚ) := by
  have h := checkCast16_ok
  simp only [checkCast16, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact h.1.1.2 i j

private lemma ub16_eq_ubZ (i j : Fin 16) : ub16 i j = (ubZ i j : ℚ) / 25 := by
  have h := checkCast16_ok
  simp only [checkCast16, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact h.1.2 i j

private lemma da16_eq_daZ (i j : Fin 16) : da16 i j = (daZ i j : ℚ) := by
  have h := checkCast16_ok
  simp only [checkCast16, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  exact h.2 i j

private lemma d4Q_eq_d4_16 (k : Fin 8) (p q : Whole L2) :
    d4Q k p q = d4_16 k (idxW p) (idxW q) := by
  have hMul (A B : G2Q) (A' B' : Matrix (Fin 16) (Fin 16) ℚ)
      (hA : ∀ x y, A x y = A' (idxW x) (idxW y))
      (hB : ∀ x y, B x y = B' (idxW x) (idxW y)) (x y : Whole L2) :
      (A * B) x y = (A' * B') (idxW x) (idxW y) := by
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv wholeEquiv16 _ _ fun z => ?_
    simp [wholeEquiv16, hA x z, hB z y]
  have hUA : ∀ x y, uaQ x y = ua16 (idxW x) (idxW y) := fun x y => by
    simp [ua16, wFromIdx_idxW]
  have hD : ∀ x y, dQ x y = d16 (idxW x) (idxW y) := fun x y => by
    simp [d16, wFromIdx_idxW]
  have h1 : ∀ x y, (1 : G2Q) x y = (1 : Matrix (Fin 16) (Fin 16) ℚ) (idxW x) (idxW y) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · have hne : idxW x ≠ idxW y := fun heq => h (wholeEquiv16.injective heq)
      simp [Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
  fin_cases k
  · exact h1 p q
  · exact hUA p q
  · exact hD p q
  · exact hMul _ _ _ _ hUA hD p q
  · exact hMul _ _ _ _ hD hUA p q
  · exact hMul _ _ _ _ (hMul _ _ _ _ hUA hD) hUA p q
  · exact hMul _ _ _ _ (hMul _ _ _ _ hD hUA) hD p q
  · exact hMul _ _ _ _ (hMul _ _ _ _ (hMul _ _ _ _ hUA hD) hUA) hD p q

private lemma mul16_eq_mulZ16 (A B : Matrix (Fin 16) (Fin 16) ℚ) (AZ BZ : Matrix (Fin 16) (Fin 16) ℤ)
    (sA sB : ℚ) (hA : ∀ x y, A x y = (AZ x y : ℚ) / sA)
    (hB : ∀ x y, B x y = (BZ x y : ℚ) / sB) (x y : Fin 16) :
    (A * B) x y = (mulZ16 AZ BZ x y : ℚ) / (sA * sB) := by
  rw [mulZ16_eq_sum]
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hA x m, hB m y]; ring

private lemma d4_16_eq_d4Z (k : Fin 8) (i j : Fin 16) :
    d4_16 k i j = (d4Z k i j : ℚ) / d4Scale k := by
  have hR := checkRelZ_ok
  simp only [checkRelZ, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hk3⟩, hk4⟩, hk5⟩, hk6⟩, hk7⟩ := hR
  have hd1 : ∀ x y, d16 x y = (dZ x y : ℚ) / 1 := fun x y => by simpa using d16_eq_dZ x y
  have h3 : ∀ x y, (ua16 * d16) x y = (d4Z 3 x y : ℚ) / 25 := fun x y => by
    rw [mul16_eq_mulZ16 ua16 d16 uaZ dZ 25 1 ua16_eq_uaZ hd1, hk3]; ring
  have h4 : ∀ x y, (d16 * ua16) x y = (d4Z 4 x y : ℚ) / 25 := fun x y => by
    rw [mul16_eq_mulZ16 d16 ua16 dZ uaZ 1 25 hd1 ua16_eq_uaZ, hk4]; ring
  have h5 : ∀ x y, (ua16 * d16 * ua16) x y = (d4Z 5 x y : ℚ) / 25 := fun x y => by
    rw [mul16_eq_mulZ16 (ua16 * d16) ua16 (d4Z 3) uaZ 25 25 h3 ua16_eq_uaZ, hk5]
    push_cast; ring
  have h6 : ∀ x y, (d16 * ua16 * d16) x y = (d4Z 6 x y : ℚ) / 25 := fun x y => by
    rw [mul16_eq_mulZ16 (d16 * ua16) d16 (d4Z 4) dZ 25 1 h4 hd1, hk6]; ring
  have h7 : ∀ x y, (ua16 * d16 * ua16 * d16) x y = (d4Z 7 x y : ℚ) / 25 := fun x y => by
    rw [mul16_eq_mulZ16 (ua16 * d16 * ua16) d16 (d4Z 5) dZ 25 1 h5 hd1, hk7]; ring
  fin_cases k
  · by_cases h : i = j <;> simp [d4_16, d4Z, d4Scale, Matrix.one_apply, h]
  · simpa [d4_16, d4Z, d4Scale] using ua16_eq_uaZ i j
  · simpa [d4_16, d4Z, d4Scale] using d16_eq_dZ i j
  · simpa [d4_16, d4Scale] using h3 i j
  · simpa [d4_16, d4Scale] using h4 i j
  · simpa [d4_16, d4Scale] using h5 i j
  · simpa [d4_16, d4Scale] using h6 i j
  · simpa [d4_16, d4Scale] using h7 i j

private lemma d4Q_rel_core :
    uaQ * uaQ = 1 ∧ dQ * dQ = 1 ∧ dQ * uaQ * dQ * uaQ = uaQ * dQ * uaQ * dQ ∧
    uaQᵀ = uaQ ∧ dQᵀ = dQ := by
  have hR := checkRelZ_ok
  simp only [checkRelZ, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨huSq, hdSq⟩, hc4⟩, huSym⟩, hdSym⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hR
  have hMul16 (A B : G2Q) (A' B' : Matrix (Fin 16) (Fin 16) ℚ)
      (hA : ∀ x y, A x y = A' (idxW x) (idxW y))
      (hB : ∀ x y, B x y = B' (idxW x) (idxW y)) (x y : Whole L2) :
      (A * B) x y = (A' * B') (idxW x) (idxW y) := by
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv wholeEquiv16 _ _ fun z => ?_
    simp [wholeEquiv16, hA x z, hB z y]
  have hUA : ∀ x y, uaQ x y = ua16 (idxW x) (idxW y) := fun x y => by simp [ua16, wFromIdx_idxW]
  have hD : ∀ x y, dQ x y = d16 (idxW x) (idxW y) := fun x y => by simp [d16, wFromIdx_idxW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext p q
    rw [hMul16 _ _ _ _ hUA hUA p q, mul16_eq_mulZ16 _ _ _ _ 25 25 ua16_eq_uaZ ua16_eq_uaZ, huSq]
    by_cases h : p = q
    · subst h; simp; norm_num
    · have hne : idxW p ≠ idxW q := fun heq => h (wholeEquiv16.injective heq)
      simp [Matrix.one_apply_ne h, hne]
  · ext p q
    rw [hMul16 _ _ _ _ hD hD p q,
      mul16_eq_mulZ16 _ _ _ _ 1 1 (by intro x y; simpa using d16_eq_dZ x y)
        (by intro x y; simpa using d16_eq_dZ x y), hdSq]
    by_cases h : p = q
    · subst h; simp
    · have hne : idxW p ≠ idxW q := fun heq => h (wholeEquiv16.injective heq)
      simp [Matrix.one_apply_ne h, hne]
  · ext p q
    have hDU : ∀ x y, (d16 * ua16) x y = (d4Z 4 x y : ℚ) / 25 := fun x y => by
      simpa [d4_16, d4Scale] using d4_16_eq_d4Z 4 x y
    have hUD : ∀ x y, (ua16 * d16) x y = (d4Z 3 x y : ℚ) / 25 := fun x y => by
      simpa [d4_16, d4Scale] using d4_16_eq_d4Z 3 x y
    have hL : (dQ * uaQ * dQ * uaQ) p q =
        ((d16 * ua16) * (d16 * ua16)) (idxW p) (idxW q) := by
      have h1 : dQ * uaQ * dQ * uaQ = (dQ * uaQ) * (dQ * uaQ) := by simp only [Matrix.mul_assoc]
      rw [h1]
      exact hMul16 _ _ _ _ (hMul16 _ _ _ _ hD hUA) (hMul16 _ _ _ _ hD hUA) p q
    have hR' : (uaQ * dQ * uaQ * dQ) p q =
        ((ua16 * d16) * (ua16 * d16)) (idxW p) (idxW q) := by
      have h1 : uaQ * dQ * uaQ * dQ = (uaQ * dQ) * (uaQ * dQ) := by simp only [Matrix.mul_assoc]
      rw [h1]
      exact hMul16 _ _ _ _ (hMul16 _ _ _ _ hUA hD) (hMul16 _ _ _ _ hUA hD) p q
    rw [hL, hR', mul16_eq_mulZ16 _ _ _ _ 25 25 hDU hDU, mul16_eq_mulZ16 _ _ _ _ 25 25 hUD hUD, hc4]
  · ext p q
    rw [Matrix.transpose_apply, hUA q p, hUA p q, ua16_eq_uaZ, ua16_eq_uaZ, huSym]
  · ext p q
    rw [Matrix.transpose_apply, hD q p, hD p q, d16_eq_dZ, d16_eq_dZ, hdSym]

private lemma d4Q_mul (a b : Fin 8) : d4Q a * d4Q b = d4Q (d4MulIdx a b) := by
  obtain ⟨h1, h2, hComm4, _, _⟩ := d4Q_rel_core
  have hRightUA : ∀ x : Fin 8, d4Q x * uaQ = d4Q (d4MulIdx x 1) := fun x => by
    fin_cases x
    · simp [d4Q, d4MulIdx]
    · simpa [d4Q, d4MulIdx] using h1
    · rfl
    · rfl
    · simp only [d4Q, d4MulIdx, Matrix.mul_assoc, h1, Matrix.mul_one]
    · simp only [d4Q, d4MulIdx, Matrix.mul_assoc, h1, Matrix.mul_one]
    · simpa [d4Q, d4MulIdx, Matrix.mul_assoc] using hComm4
    · calc uaQ * dQ * uaQ * dQ * uaQ = (dQ * uaQ * dQ * uaQ) * uaQ := by rw [← hComm4]
        _ = dQ * uaQ * dQ * (uaQ * uaQ) := by simp only [Matrix.mul_assoc]
        _ = dQ * uaQ * dQ := by rw [h1, Matrix.mul_one]
  have hRightD : ∀ x : Fin 8, d4Q x * dQ = d4Q (d4MulIdx x 2) := fun x => by
    fin_cases x
    · simp [d4Q, d4MulIdx]
    · rfl
    · simpa [d4Q, d4MulIdx] using h2
    · simp only [d4Q, d4MulIdx, Matrix.mul_assoc, h2, Matrix.mul_one]
    · rfl
    · rfl
    · simp only [d4Q, d4MulIdx, Matrix.mul_assoc, h2, Matrix.mul_one]
    · simp only [d4Q, d4MulIdx, Matrix.mul_assoc, h2, Matrix.mul_one]
  fin_cases b
  · fin_cases a <;> simp [d4Q, d4MulIdx]
  · exact hRightUA a
  · exact hRightD a
  · change d4Q a * (uaQ * dQ) = _
    rw [← Matrix.mul_assoc, hRightUA, hRightD]; fin_cases a <;> rfl
  · change d4Q a * (dQ * uaQ) = _
    rw [← Matrix.mul_assoc, hRightD, hRightUA]; fin_cases a <;> rfl
  · change d4Q a * (uaQ * dQ * uaQ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRightUA, hRightD, hRightUA]; fin_cases a <;> rfl
  · change d4Q a * (dQ * uaQ * dQ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRightD, hRightUA, hRightD]; fin_cases a <;> rfl
  · change d4Q a * (uaQ * dQ * uaQ * dQ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRightUA, hRightD, hRightUA,
      hRightD]
    fin_cases a <;> rfl

private lemma d4Q_transpose (a : Fin 8) : (d4Q a)ᵀ = d4Q (d4InvIdx a) := by
  obtain ⟨_, _, hComm4, h1, h2⟩ := d4Q_rel_core
  fin_cases a <;> simp only [d4Q, d4InvIdx, Matrix.transpose_one, Matrix.transpose_mul, h1, h2,
    Matrix.mul_assoc]
  simpa [Matrix.mul_assoc] using hComm4

private lemma d4Q_orth (a : Fin 8) : (d4Q a)ᵀ * d4Q a = 1 ∧ d4Q a * (d4Q a)ᵀ = 1 := by
  rw [d4Q_transpose, d4Q_mul, d4Q_mul]
  fin_cases a <;> simp [d4InvIdx, d4MulIdx, d4Q]

/-- The `11` rational basis matrices of `ker(X_{01})` on `B = Fin 2` (`4 × 4`). -/
private def ker2BasisQ (t : Fin 11) : B2Q :=
  match t with
  | 0 => fun i j => if i = (0, 0) ∧ j = (1, 0) then 1 else 0
  | 1 => fun i j => if i = (0, 0) ∧ j = (1, 1) then 1 else 0
  | 2 => fun i j => if i = (0, 1) ∧ j = (1, 0) then 1 else 0
  | 3 => fun i j => if i = (0, 1) ∧ j = (1, 1) then 1 else 0
  | 4 => fun i j => if i = (1, 0) ∧ j = (0, 0) then 1 else 0
  | 5 => fun i j => if i = (1, 0) ∧ j = (0, 1) then 1 else 0
  | 6 => fun i j => if i = (1, 0) ∧ j = (1, 1) then 1 else 0
  | 7 => fun i j => if i = (1, 1) ∧ j = (0, 0) then 1 else 0
  | 8 => fun i j => if i = (1, 1) ∧ j = (0, 1) then 1 else 0
  | 9 => fun i j => if i = (1, 1) ∧ j = (1, 0) then 1 else 0
  | 10 => fun i j =>
      if i = (0, 0) ∧ j = (0, 1) then 1
      else if i = (0, 1) ∧ j = (0, 0) then -1 else 0

private def hX01Q : B2Q := fun i j =>
  if (i = (0, 0) ∧ j = (0, 1)) ∨ (i = (0, 1) ∧ j = (0, 0)) then 1 else 0

private def matReadoutQ (W : G2Q) (om : M2Q) (X : B2Q) (p q : Path) : ℚ :=
  ∑ r : L2, (W * (om ⊗ₖ X) * Wᵀ) (p, r) (q, r)

private def popReadoutQ (W : G2Q) (om : M2Q) (X : B2Q) (k : L2) : ℚ :=
  ∑ p : Path, (W * (om ⊗ₖ X) * Wᵀ) (p, k) (p, k)

private def conjDiagTermQ (W : G2Q) (om : M2Q) (i j : L2) (p q : Path) (r : L2) : ℚ :=
  ∑ pp : Path, ∑ qq : Path, W (p, r) (pp, i) * om pp qq * W (q, r) (qq, j)

private lemma conj_matUnit_entryQ (W : G2Q) (om : M2Q) (i j : L2) (p q : Path) (r : L2) :
    (W * (om ⊗ₖ (fun x y => if x = i ∧ y = j then (1 : ℚ) else 0)) * Wᵀ) (p, r) (q, r) =
      conjDiagTermQ W om i j p q r := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := L2),
    Matrix.kroneckerMap_apply, conjDiagTermQ]
  have hR (qq : Path) :
      (∑ x_r : L2,
        (∑ pp : Path, ∑ y_r : L2,
          W (p, r) (pp, y_r) * (om pp qq * (if y_r = i ∧ x_r = j then (1 : ℚ) else 0))) *
        W (q, r) (qq, x_r)) =
      (∑ pp : Path, W (p, r) (pp, i) * om pp qq) * W (q, r) (qq, j) := by
    rw [Finset.sum_eq_single j]
    · congr 1
      refine Finset.sum_congr rfl fun pp _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro yr _ hyr; simp [hyr]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    · intro xr _ hxr
      have hz : (∑ pp : Path, ∑ y_r : L2,
          W (p, r) (pp, y_r) * (om pp qq * (if y_r = i ∧ xr = j then (1 : ℚ) else 0))) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hxr]
      rw [hz, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  simp_rw [hR, Finset.sum_mul]
  rw [Finset.sum_comm]

private def kerPairs : Fin 10 → L2 × L2
  | 0 => ((0, 0), (1, 0))
  | 1 => ((0, 0), (1, 1))
  | 2 => ((0, 1), (1, 0))
  | 3 => ((0, 1), (1, 1))
  | 4 => ((1, 0), (0, 0))
  | 5 => ((1, 0), (0, 1))
  | 6 => ((1, 0), (1, 1))
  | 7 => ((1, 1), (0, 0))
  | 8 => ((1, 1), (0, 1))
  | 9 => ((1, 1), (1, 0))

private def pathList : List Path := [(0, 0), (0, 1), (1, 0), (1, 1)]

private lemma foldl_pathList_eq_sum (f : Path → ℤ) :
    pathList.foldl (fun acc p => acc + f p) 0 = ∑ p : Path, f p := by
  rw [sumPath_eq]; simp [pathList]

private lemma foldl_l2List_eq_sum (f : L2 → ℤ) :
    l2List.foldl (fun acc r => acc + f r) 0 = ∑ r : L2, f r := by
  rw [sumL2Q_eq]; simp [l2List]

private def omReZ (p q : Path) : ℤ :=
  if p = q then
    (if p.1 = 0 then 9 else 16) * (if p.2 = 0 then 25 else 32)
  else 0

private def omImZ (p q : Path) : ℤ :=
  if p.2 = q.2 ∧ p.1 ≠ q.1 then
    (if p.1 = 0 then -12 else 12) * (if p.2 = 0 then 25 else 32)
  else 0

private lemma omReQ_eq_Z (p q : Path) : omReQ p q = (omReZ p q : ℚ) / 1425 := by
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide +kernel

private lemma omImQ_eq_Z (p q : Path) : omImQ p q = (omImZ p q : ℚ) / 1425 := by
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide +kernel

private def fastTermZOf (W : Matrix (Fin 16) (Fin 16) ℤ) (omZ : Path → Path → ℤ)
    (i j : L2) (p q : Path) (r : L2) : ℤ :=
  pathList.foldl (fun acc pp =>
    acc + pathList.foldl (fun acc2 qq =>
      let c := omZ pp qq
      if c = 0 then acc2
      else acc2 + W (idxW (p, r)) (idxW (pp, i)) * c * W (idxW (q, r)) (idxW (qq, j))) 0) 0

private lemma fastTermZOf_eq_sum (W : Matrix (Fin 16) (Fin 16) ℤ) (omZ : Path → Path → ℤ)
    (i j : L2) (p q : Path) (r : L2) :
    fastTermZOf W omZ i j p q r =
      ∑ pp : Path, ∑ qq : Path,
        W (idxW (p, r)) (idxW (pp, i)) * omZ pp qq * W (idxW (q, r)) (idxW (qq, j)) := by
  have hInner (pp : Path) :
      pathList.foldl (fun acc2 qq =>
        let c := omZ pp qq
        if c = 0 then acc2
        else acc2 + W (idxW (p, r)) (idxW (pp, i)) * c * W (idxW (q, r)) (idxW (qq, j))) 0 =
      pathList.foldl (fun acc2 qq =>
        acc2 + W (idxW (p, r)) (idxW (pp, i)) * omZ pp qq * W (idxW (q, r)) (idxW (qq, j))) 0 := by
    have hEq : (fun (acc2 : ℤ) (qq : Path) =>
        let c := omZ pp qq
        if c = 0 then acc2
        else acc2 + W (idxW (p, r)) (idxW (pp, i)) * c * W (idxW (q, r)) (idxW (qq, j))) =
      (fun (acc2 : ℤ) (qq : Path) =>
        acc2 + W (idxW (p, r)) (idxW (pp, i)) * omZ pp qq * W (idxW (q, r)) (idxW (qq, j))) := by
      funext acc2 qq
      dsimp only
      split_ifs with hc
      · simp [hc]
      · rfl
    rw [hEq]
  simp only [fastTermZOf, hInner, foldl_pathList_eq_sum]

private lemma conjDiagTermQ_eq_ZOf (W : G2Q) (WZ : Matrix (Fin 16) (Fin 16) ℤ) (sW : ℚ)
    (hW : ∀ p q, W p q = (WZ (idxW p) (idxW q) : ℚ) / sW)
    (om : M2Q) (omZ : Path → Path → ℤ) (hOm : ∀ p q, om p q = (omZ p q : ℚ) / 1425)
    (i j : L2) (p q : Path) (r : L2) :
    conjDiagTermQ W om i j p q r =
      (fastTermZOf WZ omZ i j p q r : ℚ) / (sW * sW * 1425) := by
  rw [fastTermZOf_eq_sum]
  simp only [conjDiagTermQ, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun pp _ => Finset.sum_congr rfl fun qq _ => ?_
  rw [hW, hW, hOm]; ring

private lemma d4Q_eq_d4Z (k : Fin 8) (p q : Whole L2) :
    d4Q k p q = (d4Z k (idxW p) (idxW q) : ℚ) / d4Scale k := by
  rw [d4Q_eq_d4_16, d4_16_eq_d4Z]

private def checkAllD4Z (omZ : Path → Path → ℤ) : Bool :=
  (List.finRange 8).all fun k =>
    let W := d4Z k
    let term (i j : L2) (p q : Path) (r : L2) : ℤ := fastTermZOf W omZ i j p q r
    let checkPair (i j : L2) : Bool :=
      (pathList.all fun p => pathList.all fun q =>
        (l2List.foldl (fun acc r => acc + term i j p q r) 0) == 0) &&
      (l2List.all fun r =>
        (pathList.foldl (fun acc p => acc + term i j p p r) 0) == 0)
    let checkY01 : Bool :=
      (pathList.all fun p => pathList.all fun q =>
        (l2List.foldl (fun acc r => acc + (term (0, 0) (0, 1) p q r -
          term (0, 1) (0, 0) p q r)) 0) == 0) &&
      (l2List.all fun r =>
        (pathList.foldl (fun acc p => acc + (term (0, 0) (0, 1) p p r -
          term (0, 1) (0, 0) p p r)) 0) == 0)
    (List.finRange 10).all (fun t => checkPair (kerPairs t).1 (kerPairs t).2) && checkY01

private theorem checkAllD4Z_re : checkAllD4Z omReZ = true := by decide +kernel
private theorem checkAllD4Z_im : checkAllD4Z omImZ = true := by decide +kernel

private lemma mem_pathList (p : Path) : p ∈ pathList := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [pathList]

private lemma mem_l2List (r : L2) : r ∈ l2List := by
  rcases r with ⟨r1, r2⟩; fin_cases r1 <;> fin_cases r2 <;> simp [l2List]

private lemma d4Q_kerBasis_zero_of_check (om : M2Q) (omZ : Path → Path → ℤ)
    (hOm : ∀ p q, om p q = (omZ p q : ℚ) / 1425) (hChk : checkAllD4Z omZ = true)
    (k : Fin 8) (t : Fin 11) :
    (∀ p q : Path, matReadoutQ (d4Q k) om (ker2BasisQ t) p q = 0) ∧
    (∀ r : L2, popReadoutQ (d4Q k) om (ker2BasisQ t) r = 0) := by
  have hk := List.all_eq_true.mp hChk k (List.mem_finRange k)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    foldl_l2List_eq_sum, foldl_pathList_eq_sum, beq_iff_eq] at hk
  obtain ⟨hPairs, hY01_mat, hY01_pop⟩ := hk
  have hPairCase (idx : Fin 10) (hEq : ker2BasisQ t = fun x y =>
      if x = (kerPairs idx).1 ∧ y = (kerPairs idx).2 then (1 : ℚ) else 0) :
      (∀ p q : Path, matReadoutQ (d4Q k) om (ker2BasisQ t) p q = 0) ∧
      (∀ r : L2, popReadoutQ (d4Q k) om (ker2BasisQ t) r = 0) := by
    obtain ⟨hM, hP⟩ := hPairs idx
    rw [hEq]
    constructor
    · intro p q
      simp only [matReadoutQ, conj_matUnit_entryQ,
        conjDiagTermQ_eq_ZOf (d4Q k) (d4Z k) (d4Scale k) (d4Q_eq_d4Z k) om omZ hOm, ← Finset.sum_div]
      have h0 : ∑ r : L2, fastTermZOf (d4Z k) omZ (kerPairs idx).1 (kerPairs idx).2 p q r = 0 :=
        hM p (mem_pathList p) q (mem_pathList q)
      rw [← Int.cast_sum, h0, Int.cast_zero, zero_div]
    · intro r
      simp only [popReadoutQ, conj_matUnit_entryQ,
        conjDiagTermQ_eq_ZOf (d4Q k) (d4Z k) (d4Scale k) (d4Q_eq_d4Z k) om omZ hOm, ← Finset.sum_div]
      have h0 : ∑ p : Path, fastTermZOf (d4Z k) omZ (kerPairs idx).1 (kerPairs idx).2 p p r = 0 :=
        hP r (mem_l2List r)
      rw [← Int.cast_sum, h0, Int.cast_zero, zero_div]
  fin_cases t
  · exact hPairCase 0 rfl
  · exact hPairCase 1 rfl
  · exact hPairCase 2 rfl
  · exact hPairCase 3 rfl
  · exact hPairCase 4 rfl
  · exact hPairCase 5 rfl
  · exact hPairCase 6 rfl
  · exact hPairCase 7 rfl
  · exact hPairCase 8 rfl
  · exact hPairCase 9 rfl
  · change (∀ p q : Path, matReadoutQ (d4Q k) om (ker2BasisQ 10) p q = 0) ∧
        (∀ r : L2, popReadoutQ (d4Q k) om (ker2BasisQ 10) r = 0)
    have hEntry (p q : Path) (r : L2) :
        (d4Q k * (om ⊗ₖ ker2BasisQ 10) * (d4Q k)ᵀ) (p, r) (q, r) =
          conjDiagTermQ (d4Q k) om (0, 0) (0, 1) p q r -
          conjDiagTermQ (d4Q k) om (0, 1) (0, 0) p q r := by
      have hKSub : om ⊗ₖ ker2BasisQ 10 =
          om ⊗ₖ ((fun x y => if x = (0, 0) ∧ y = (0, 1) then (1 : ℚ) else 0) : B2Q) -
          om ⊗ₖ ((fun x y => if x = (0, 1) ∧ y = (0, 0) then (1 : ℚ) else 0) : B2Q) := by
        ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, ker2BasisQ]
        split_ifs with h1 h2
        · exfalso; have := h1.1.symm.trans h2.1; cases this
        · ring
        · ring
        · ring
      rw [hKSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply,
        conj_matUnit_entryQ, conj_matUnit_entryQ]
    constructor
    · intro p q
      simp only [matReadoutQ, hEntry,
        conjDiagTermQ_eq_ZOf (d4Q k) (d4Z k) (d4Scale k) (d4Q_eq_d4Z k) om omZ hOm,
        ← sub_div, ← Finset.sum_div]
      have h0 : ∑ r : L2, (fastTermZOf (d4Z k) omZ (0, 0) (0, 1) p q r -
          fastTermZOf (d4Z k) omZ (0, 1) (0, 0) p q r) = 0 :=
        hY01_mat p (mem_pathList p) q (mem_pathList q)
      have hcast : ∑ r : L2, ((fastTermZOf (d4Z k) omZ (0, 0) (0, 1) p q r : ℚ) -
          (fastTermZOf (d4Z k) omZ (0, 1) (0, 0) p q r : ℚ)) = 0 := by
        simpa [Int.cast_sum, Int.cast_sub] using congrArg (Int.cast : ℤ → ℚ) h0
      rw [hcast, zero_div]
    · intro r
      simp only [popReadoutQ, hEntry,
        conjDiagTermQ_eq_ZOf (d4Q k) (d4Z k) (d4Scale k) (d4Q_eq_d4Z k) om omZ hOm,
        ← sub_div, ← Finset.sum_div]
      have h0 : ∑ p : Path, (fastTermZOf (d4Z k) omZ (0, 0) (0, 1) p p r -
          fastTermZOf (d4Z k) omZ (0, 1) (0, 0) p p r) = 0 :=
        hY01_pop r (mem_l2List r)
      have hcast : ∑ p : Path, ((fastTermZOf (d4Z k) omZ (0, 0) (0, 1) p p r : ℚ) -
          (fastTermZOf (d4Z k) omZ (0, 1) (0, 0) p p r : ℚ)) = 0 := by
        simpa [Int.cast_sum, Int.cast_sub] using congrArg (Int.cast : ℤ → ℚ) h0
      rw [hcast, zero_div]

private lemma tilt_ker_decomp (X : BusMat (Fin 2))
    (hDiag : ∀ i, X i i = 0) (hTr : (castQ hX01Q * X).trace = 0) :
    X = ∑ t : Fin 11,
      (match t with
       | 0 => X (0, 0) (1, 0) | 1 => X (0, 0) (1, 1)
       | 2 => X (0, 1) (1, 0) | 3 => X (0, 1) (1, 1)
       | 4 => X (1, 0) (0, 0) | 5 => X (1, 0) (0, 1) | 6 => X (1, 0) (1, 1)
       | 7 => X (1, 1) (0, 0) | 8 => X (1, 1) (0, 1) | 9 => X (1, 1) (1, 0)
       | 10 => X (0, 0) (0, 1)) • castQ (ker2BasisQ t) := by
  have hSym : X (0, 1) (0, 0) = -X (0, 0) (0, 1) := by
    have hT : (castQ hX01Q * X).trace = X (0, 1) (0, 0) + X (0, 0) (0, 1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sumL2Q_eq, castQ, hX01Q,
        Matrix.map_apply]
      norm_num
    rw [hT] at hTr
    exact eq_neg_of_add_eq_zero_left hTr
  ext i j
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [Fin.sum_univ_succ, ker2BasisQ, castQ, hDiag, hSym]

private lemma castQ_conj_split (W : G2Q) (X : BusMat (Fin 2)) :
    castQ W * (tiltOmega ⊗ₖ X) * (castQ W)ᴴ =
      castQ W * (castQ omReQ ⊗ₖ X) * (castQ W)ᴴ +
      Complex.I • (castQ W * (castQ omImQ ⊗ₖ X) * (castQ W)ᴴ) := by
  have hKAdd : tiltOmega ⊗ₖ X = castQ omReQ ⊗ₖ X + Complex.I • (castQ omImQ ⊗ₖ X) := by
    rw [tiltOmega_split]
    ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
    simp [Matrix.kroneckerMap_apply]; ring
  rw [hKAdd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma tilt_d4_ann_all (k : Fin 8) (X : BusMat (Fin 2))
    (hDiag : ∀ i, X i i = 0) (hTr : (castQ hX01Q * X).trace = 0) :
    partialTraceRight (castQ (d4Q k) * (tiltOmega ⊗ₖ X) * (castQ (d4Q k))ᴴ) = 0 ∧
    ∀ r : L2, (∑ p : Path, (castQ (d4Q k) * (tiltOmega ⊗ₖ X) * (castQ (d4Q k))ᴴ) (p, r) (p, r)) = 0 := by
  have hBasis (t : Fin 11) :
      partialTraceRight (castQ (d4Q k) * (tiltOmega ⊗ₖ castQ (ker2BasisQ t)) * (castQ (d4Q k))ᴴ) = 0 ∧
      ∀ r : L2, (∑ p : Path, (castQ (d4Q k) * (tiltOmega ⊗ₖ castQ (ker2BasisQ t)) *
        (castQ (d4Q k))ᴴ) (p, r) (p, r)) = 0 := by
    have hRe := d4Q_kerBasis_zero_of_check omReQ omReZ omReQ_eq_Z checkAllD4Z_re k t
    have hIm := d4Q_kerBasis_zero_of_check omImQ omImZ omImQ_eq_Z checkAllD4Z_im k t
    have hPart (om : M2Q) (hM : ∀ p q, matReadoutQ (d4Q k) om (ker2BasisQ t) p q = 0)
        (hP : ∀ r, popReadoutQ (d4Q k) om (ker2BasisQ t) r = 0) :
        partialTraceRight (castQ (d4Q k) * (castQ om ⊗ₖ castQ (ker2BasisQ t)) * (castQ (d4Q k))ᴴ) = 0 ∧
        ∀ r : L2, (∑ p : Path, (castQ (d4Q k) * (castQ om ⊗ₖ castQ (ker2BasisQ t)) *
          (castQ (d4Q k))ᴴ) (p, r) (p, r)) = 0 := by
      have hEq : castQ (d4Q k) * (castQ om ⊗ₖ castQ (ker2BasisQ t)) * (castQ (d4Q k))ᴴ =
          castQ (d4Q k * (om ⊗ₖ ker2BasisQ t) * (d4Q k)ᵀ) := by
        rw [← castQ_kronecker, castQ_conjTranspose, ← castQ_mul, ← castQ_mul]
      rw [hEq]
      constructor
      · ext p q
        simp only [partialTraceRight, Matrix.zero_apply, castQ, Matrix.map_apply]
        have h0 := congrArg (Rat.cast : ℚ → ℂ) (hM p q)
        simpa [matReadoutQ] using h0
      · intro r
        simp only [castQ, Matrix.map_apply]
        have h0 := congrArg (Rat.cast : ℚ → ℂ) (hP r)
        simpa [popReadoutQ] using h0
    have h1 := hPart omReQ hRe.1 hRe.2
    have h2 := hPart omImQ hIm.1 hIm.2
    rw [castQ_conj_split]
    constructor
    · ext p q
      have hm1 := congrFun (congrFun h1.1 p) q
      have hm2 := congrFun (congrFun h2.1 p) q
      simp only [partialTraceRight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.zero_apply] at hm1 hm2 ⊢
      rw [hm1, hm2]; ring
    · intro r
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [h1.2 r, h2.2 r]; ring
  rw [tilt_ker_decomp X hDiag hTr]
  set c : Fin 11 → ℂ := fun t => match t with
    | 0 => X (0, 0) (1, 0) | 1 => X (0, 0) (1, 1)
    | 2 => X (0, 1) (1, 0) | 3 => X (0, 1) (1, 1)
    | 4 => X (1, 0) (0, 0) | 5 => X (1, 0) (0, 1) | 6 => X (1, 0) (1, 1)
    | 7 => X (1, 1) (0, 0) | 8 => X (1, 1) (0, 1) | 9 => X (1, 1) (1, 0)
    | 10 => X (0, 0) (0, 1)
  have hLin :
      castQ (d4Q k) * (tiltOmega ⊗ₖ ∑ t : Fin 11, c t • castQ (ker2BasisQ t)) * (castQ (d4Q k))ᴴ =
      ∑ t : Fin 11, c t • (castQ (d4Q k) * (tiltOmega ⊗ₖ castQ (ker2BasisQ t)) * (castQ (d4Q k))ᴴ) := by
    have hK : tiltOmega ⊗ₖ ∑ t : Fin 11, c t • castQ (ker2BasisQ t) =
        ∑ t : Fin 11, c t • (tiltOmega ⊗ₖ castQ (ker2BasisQ t)) := by
      ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
      simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hK, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hLin]
  constructor
  · ext p q
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.mul_sum]
    have h0 := congrFun (congrFun (hBasis t).1 p) q
    simp only [partialTraceRight, Matrix.zero_apply] at h0
    rw [h0, mul_zero]
  · intro r
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.mul_sum, (hBasis t).2 r, mul_zero]

private def ubDZ (i j : Fin 16) : ℤ := ubZ i (dPerm j) * dSign j
private def uaDaZ (i j : Fin 16) : ℤ := uaZ i (daPerm j) * daSign j

private def checkWitnessZ : Bool :=
  let f16 := List.finRange 16
  let kUBD := f16.all fun i => f16.all fun j => mulZ16 ubZ dZ i j == ubDZ i j
  let kUADA := f16.all fun i => f16.all fun j => mulZ16 uaZ daZ i j == uaDaZ i j
  let popSum (W : Matrix (Fin 16) (Fin 16) ℤ) (omZ : Path → Path → ℤ) (i j : L2) : ℤ :=
    pathList.foldl (fun acc p => acc + fastTermZOf W omZ i j p p (0, 0)) 0
  let v1 := popSum uaZ omReZ (0, 0) (0, 0) == 115425
  let v2 := popSum uaZ omImZ (0, 0) (0, 0) == 0
  let v3 := popSum uaZ omReZ (1, 0) (1, 0) == 570000
  let v4 := popSum uaZ omImZ (1, 0) (1, 0) == 0
  let v5 := popSum ubDZ omReZ (0, 0) (1, 0) == 0
  let v6 := popSum ubDZ omImZ (0, 0) (1, 0) == 30240
  let v7 := popSum uaDaZ omReZ (0, 0) (1, 0) == -71820
  let v8 := popSum uaDaZ omImZ (0, 0) (1, 0) == 0
  let v9 := (f16.foldl (fun acc k =>
    acc + uaZ k 0 * (if (wFromIdx k).2.1 = 0 then 1 else -1) * uaZ k 1) 0) == 600
  kUBD && kUADA && v1 && v2 && v3 && v4 && v5 && v6 && v7 && v8 && v9

private theorem checkWitnessZ_ok : checkWitnessZ = true := by decide +kernel

private lemma tilt_witness_values :
    popReadoutQ uaQ omReQ (fun i j => if i = (0, 0) ∧ j = (0, 0) then 1 else 0) (0, 0) = 81 / 625 ∧
    popReadoutQ uaQ omImQ (fun i j => if i = (0, 0) ∧ j = (0, 0) then 1 else 0) (0, 0) = 0 ∧
    popReadoutQ uaQ omReQ (fun i j => if i = (1, 0) ∧ j = (1, 0) then 1 else 0) (0, 0) = 16 / 25 ∧
    popReadoutQ uaQ omImQ (fun i j => if i = (1, 0) ∧ j = (1, 0) then 1 else 0) (0, 0) = 0 ∧
    popReadoutQ (ubQ * dQ) omReQ (ker2BasisQ 0) (0, 0) = 0 ∧
    popReadoutQ (ubQ * dQ) omImQ (ker2BasisQ 0) (0, 0) = 2016 / 59375 ∧
    popReadoutQ (uaQ * daQ) omReQ (ker2BasisQ 0) (0, 0) = -(252 / 3125) ∧
    popReadoutQ (uaQ * daQ) omImQ (ker2BasisQ 0) (0, 0) = 0 ∧
    (uaQᵀ * ((1 : M2Q) ⊗ₖ (p0Q - p1Q)) * uaQ) ((0, 0), (0, 0)) ((0, 0), (0, 1)) = 24 / 25 := by
  have hW := checkWitnessZ_ok
  simp only [checkWitnessZ, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    foldl_pathList_eq_sum, beq_iff_eq] at hW
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hUBD, hUADA⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hv7⟩, hv8⟩, hv9⟩ := hW
  have hUA : ∀ p q, uaQ p q = (uaZ (idxW p) (idxW q) : ℚ) / 25 := fun p q => by
    have := d4Q_eq_d4Z 1 p q; simpa [d4Q, d4Z, d4Scale] using this
  have hMul16 (A B : G2Q) (A' B' : Matrix (Fin 16) (Fin 16) ℚ)
      (hA : ∀ x y, A x y = A' (idxW x) (idxW y))
      (hB : ∀ x y, B x y = B' (idxW x) (idxW y)) (x y : Whole L2) :
      (A * B) x y = (A' * B') (idxW x) (idxW y) := by
    simp only [Matrix.mul_apply]
    refine Fintype.sum_equiv wholeEquiv16 _ _ fun z => ?_
    simp [wholeEquiv16, hA x z, hB z y]
  have hUBDeq : ∀ p q, (ubQ * dQ) p q = (ubDZ (idxW p) (idxW q) : ℚ) / 25 := fun p q => by
    rw [hMul16 ubQ dQ ub16 d16 (fun x y => by simp [ub16, wFromIdx_idxW])
      (fun x y => by simp [d16, wFromIdx_idxW]),
      mul16_eq_mulZ16 ub16 d16 ubZ dZ 25 1 ub16_eq_ubZ (fun x y => by simpa using d16_eq_dZ x y),
      hUBD]; ring
  have hUADAeq : ∀ p q, (uaQ * daQ) p q = (uaDaZ (idxW p) (idxW q) : ℚ) / 25 := fun p q => by
    rw [hMul16 uaQ daQ ua16 da16 (fun x y => by simp [ua16, wFromIdx_idxW])
      (fun x y => by simp [da16, wFromIdx_idxW]),
      mul16_eq_mulZ16 ua16 da16 uaZ daZ 25 1 ua16_eq_uaZ (fun x y => by simpa using da16_eq_daZ x y),
      hUADA]; ring
  have hPopZ (W : G2Q) (WZ : Matrix (Fin 16) (Fin 16) ℤ)
      (hW : ∀ p q, W p q = (WZ (idxW p) (idxW q) : ℚ) / 25)
      (om : M2Q) (omZ : Path → Path → ℤ) (hOm : ∀ p q, om p q = (omZ p q : ℚ) / 1425)
      (i j : L2) :
      popReadoutQ W om (fun x y => if x = i ∧ y = j then 1 else 0) (0, 0) =
        ((∑ p : Path, fastTermZOf WZ omZ i j p p (0, 0) : ℤ) : ℚ) / (25 * 25 * 1425) := by
    simp only [popReadoutQ, conj_matUnit_entryQ, conjDiagTermQ_eq_ZOf W WZ 25 hW om omZ hOm,
      ← Finset.sum_div, Int.cast_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPopZ uaQ uaZ hUA omReQ omReZ omReQ_eq_Z, hv1]; norm_num
  · rw [hPopZ uaQ uaZ hUA omImQ omImZ omImQ_eq_Z, hv2]; norm_num
  · rw [hPopZ uaQ uaZ hUA omReQ omReZ omReQ_eq_Z, hv3]; norm_num
  · rw [hPopZ uaQ uaZ hUA omImQ omImZ omImQ_eq_Z, hv4]; norm_num
  · change popReadoutQ (ubQ * dQ) omReQ (fun x y => if x = (0, 0) ∧ y = (1, 0) then 1 else 0) (0, 0) = 0
    rw [hPopZ (ubQ * dQ) ubDZ hUBDeq omReQ omReZ omReQ_eq_Z, hv5]; norm_num
  · change popReadoutQ (ubQ * dQ) omImQ (fun x y => if x = (0, 0) ∧ y = (1, 0) then 1 else 0) (0, 0) = 2016 / 59375
    rw [hPopZ (ubQ * dQ) ubDZ hUBDeq omImQ omImZ omImQ_eq_Z, hv6]; norm_num
  · change popReadoutQ (uaQ * daQ) omReQ (fun x y => if x = (0, 0) ∧ y = (1, 0) then 1 else 0) (0, 0) = -(252 / 3125)
    rw [hPopZ (uaQ * daQ) uaDaZ hUADAeq omReQ omReZ omReQ_eq_Z, hv7]; norm_num
  · change popReadoutQ (uaQ * daQ) omImQ (fun x y => if x = (0, 0) ∧ y = (1, 0) then 1 else 0) (0, 0) = 0
    rw [hPopZ (uaQ * daQ) uaDaZ hUADAeq omImQ omImZ omImQ_eq_Z, hv8]; norm_num
  · have hZDiag (x y : Whole L2) :
        ((1 : M2Q) ⊗ₖ (p0Q - p1Q)) x y =
          if x = y then (if x.2.1 = 0 then (1 : ℚ) else -1) else 0 := by
      rcases x with ⟨px, rx⟩; rcases y with ⟨py, ry⟩
      by_cases hp : px = py
      · subst hp
        by_cases hr : rx = ry
        · subst hr; rcases rx with ⟨rx1, rx2⟩
          fin_cases rx1 <;> simp [Matrix.kroneckerMap_apply, p0Q, p1Q]
        · simp [Matrix.kroneckerMap_apply, p0Q, p1Q, hr]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hp, hp]
    have hL : (uaQᵀ * ((1 : M2Q) ⊗ₖ (p0Q - p1Q)) * uaQ) ((0, 0), (0, 0)) ((0, 0), (0, 1)) =
        ∑ x : Whole L2, uaQ x ((0, 0), (0, 0)) * (if x.2.1 = 0 then (1 : ℚ) else -1) *
          uaQ x ((0, 0), (0, 1)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single y]
      · rw [hZDiag y y, if_pos rfl]
      · intro z _ hzy; rw [hZDiag z y, if_neg hzy, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ y)).elim
    rw [hL]
    have hEq16 : (∑ x : Whole L2, uaQ x ((0, 0), (0, 0)) *
          (if x.2.1 = 0 then (1 : ℚ) else -1) * uaQ x ((0, 0), (0, 1))) =
        ((∑ k : Fin 16, uaZ k 0 * (if (wFromIdx k).2.1 = 0 then (1 : ℤ) else -1) * uaZ k 1 : ℤ) : ℚ) / 625 := by
      rw [Fintype.sum_equiv wholeEquiv16 _ (fun k : Fin 16 =>
        (uaZ k 0 : ℚ) / 25 * (if (wFromIdx k).2.1 = 0 then (1 : ℚ) else -1) * ((uaZ k 1 : ℚ) / 25))]
      · simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      · intro x
        have hi0 : idxW ((0, 0), (0, 0)) = 0 := rfl
        have hi1 : idxW ((0, 0), (0, 1)) = 1 := rfl
        simp [wholeEquiv16, wFromIdx_idxW, hUA, hi0, hi1]
    rw [hEq16]
    rw [foldl_add_eq_sum_map, zero_add, ← Fin.sum_univ_def] at hv9
    rw [hv9]; norm_num

/-- **Theorem 6 (`r1_1b_tilt_nonflip_obstruction`):**
Exact `ℚ(i)` sharp single-letter obstruction strictly inside `R1_1B_C1_CLOCK_NONFLIP_V2` (`TiltNF`,
`B = Fin 2`, `H = X_{01}`, `LA = LB = (Z, X)`, `σ = |ψ⟩⟨ψ|` with `|ψ⟩ = (3/5)|0⟩ + (4i/5)|1⟩`,
`τ = diag(25/57, 32/57)`, exact `8`-element `D₄` group `⟨U_A, D⟩`), together with simultaneous
sharp kills by opposite-site `U_B * D`, same-site `U_A * D_A`, and `hCompare`! -/
theorem tilt_nonflip_obstruction :
    let LA : Qubit → QMat := fun c => if c = 0 then castQ zQ else castQ xQ
    let LB : Qubit → QMat := fun c => if c = 0 then castQ zQ else castQ xQ
    let D : Gate (Fin 2) := sharedTemporalOp LA LB
    let UA : Gate (Fin 2) := localLiftA (castQ uaLocQ)
    let UB : Gate (Fin 2) := localLiftB (castQ uaLocQ)
    let DA : Gate (Fin 2) := localLiftA (castQ daLocQ)
    let G : Set (Gate (Fin 2)) := Set.range (fun k : Fin 8 => castQ (d4Q k))
    tiltSigma.PosSemidef ∧ tiltTau.PosSemidef ∧
    tiltSigma.det = 0 ∧ tiltTau.det ≠ 0 ∧ tiltOmega.trace = 1 ∧
    ¬ Commute (((LA 1)ᴴ * LA 0) * tiltSigma * ((LA 1)ᴴ * LA 0)ᴴ) tiltSigma ∧
    (((LA 1)ᴴ * LA 0) * tiltSigma).trace = -((24 / 25 : ℂ) * Complex.I) ∧
    (1 : Gate (Fin 2)) ∈ G ∧ UA ∈ G ∧ D ∈ G ∧
    (∀ W ∈ G, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
    (∀ W₁ ∈ G, ∀ W₂ ∈ G, W₁ * W₂ ∈ G) ∧
    (∀ W ∈ G, Wᴴ ∈ G) ∧
    (∀ W ∈ G, ∀ X : BusMat (Fin 2), (∀ i, X i i = 0) → (castQ hX01Q * X).trace = 0 →
      partialTraceRight (W * (tiltOmega ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ k : L2, (compressedEffect tiltOmega W k * X).trace = 0) ∧
    compressedEffect tiltOmega UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
    compressedEffect tiltOmega UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ) ∧
    (compressedEffect tiltOmega (UB * D) (0, 0) * matUnit (0, 0) (1, 0)).trace =
      ((2016 / 59375 : ℂ) * Complex.I) ∧
    (compressedEffect tiltOmega (UA * DA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
      (-(252 / 3125 : ℂ)) ∧
    (UAᴴ * ((1 : Matter) ⊗ₖ (orderProj (B := Fin 2) 0 - orderProj (B := Fin 2) 1)) * UA)
      ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (24 / 25 : ℂ) := by
  dsimp only
  set LA : Qubit → QMat := fun c => if c = 0 then castQ zQ else castQ xQ
  set LB : Qubit → QMat := fun c => if c = 0 then castQ zQ else castQ xQ
  have hDEq : sharedTemporalOp (B := Fin 2) LA LB = castQ dQ := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases r₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> fin_cases r₂ <;>
      simp [sharedTemporalOp, LA, LB, dQ, castQ, zQ, xQ, p0Q, p1Q, orderProj, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply]
  have hUAEq : localLiftA (castQ uaLocQ) = castQ uaQ := (castQ_liftAQ uaLocQ).symm
  have hUBEq : localLiftB (castQ uaLocQ) = castQ ubQ := (castQ_liftBQ uaLocQ).symm
  have hDAEq : localLiftA (castQ daLocQ) = castQ daQ := (castQ_liftAQ daLocQ).symm
  have hSigPSD : tiltSigma.PosSemidef := by
    let ψ : Qubit → ℂ := ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
    have hEq : tiltSigma = Matrix.vecMulVec ψ (star ψ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tiltSigma, sigReQ, sigImQ, castQ, ψ, Matrix.vecMulVec_apply] <;>
        (ring_nf; try (rw [Complex.I_sq]; ring))
    rw [hEq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian]; ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hDot : star x ⬝ᵥ Matrix.vecMulVec ψ (star ψ) *ᵥ x =
          star (∑ i : Qubit, star (ψ i) * x i) * (∑ i : Qubit, star (ψ i) * x i) := by
        simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
        ring
      rw [hDot]
      exact star_mul_self_nonneg _
  have hTauPSD : tiltTau.PosSemidef := by
    have hDiag : tiltTau = Matrix.diagonal ![(25 / 57 : ℂ), (32 / 57 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [tiltTau, tauQ, castQ]
    rw [hDiag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [Complex.le_def] <;> norm_num
  have hSigDet : tiltSigma.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [tiltSigma, sigReQ, sigImQ, castQ]
    ring_nf
    simp [Complex.I_sq]
  have hTauDet : tiltTau.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [tiltTau, tauQ, castQ]
  have hOmTr : tiltOmega.trace = 1 := by
    rw [tiltOmega, trace_kronecker_eq]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, tiltSigma, tiltTau, sigReQ, sigImQ, tauQ, castQ]
    norm_num
  have hTrRA : (((LA 1)ᴴ * LA 0) * tiltSigma).trace = -((24 / 25 : ℂ) * Complex.I) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, LA, tiltSigma, sigReQ, sigImQ, zQ, xQ, castQ, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, one_ne_zero]
    norm_num
    ring
  have hNonFlip : ¬ Commute (((LA 1)ᴴ * LA 0) * tiltSigma * ((LA 1)ᴴ * LA 0)ᴴ) tiltSigma := by
    intro hC
    have h01 := congrFun (congrFun hC.eq 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, LA, tiltSigma,
      sigReQ, sigImQ, zQ, xQ, castQ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ↓reduceIte, one_ne_zero] at h01
    have hIm := congrArg Complex.im h01
    norm_num at hIm
  have hPopCast (W : G2Q) (X : B2Q) :
      (compressedEffect tiltOmega (castQ W) (0, 0) * castQ X).trace =
        (popReadoutQ W omReQ X (0, 0) : ℂ) + Complex.I * (popReadoutQ W omImQ X (0, 0) : ℂ) := by
    rw [compressedEffect_trace_eq_diag_sum, castQ_conj_split]
    have hRe : castQ W * (castQ omReQ ⊗ₖ castQ X) * (castQ W)ᴴ = castQ (W * (omReQ ⊗ₖ X) * Wᵀ) := by
      rw [← castQ_kronecker, castQ_conjTranspose, ← castQ_mul, ← castQ_mul]
    have hIm : castQ W * (castQ omImQ ⊗ₖ castQ X) * (castQ W)ᴴ = castQ (W * (omImQ ⊗ₖ X) * Wᵀ) := by
      rw [← castQ_kronecker, castQ_conjTranspose, ← castQ_mul, ← castQ_mul]
    rw [hRe, hIm]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, castQ, Matrix.map_apply, popReadoutQ, Rat.cast_sum]
    rfl
  obtain ⟨hW1, hW2, hW3, hW4, hW5, hW6, hW7, hW8, hW9⟩ := tilt_witness_values
  refine ⟨hSigPSD, hTauPSD, hSigDet, hTauDet, hOmTr, hNonFlip, hTrRA,
    ⟨0, by ext p q; by_cases h : p = q <;> simp [d4Q, castQ, Matrix.one_apply, h]⟩,
    ⟨1, hUAEq.symm⟩,
    ⟨2, hDEq.symm⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro W ⟨k, rfl⟩
    rw [castQ_conjTranspose, ← castQ_mul, ← castQ_mul, (d4Q_orth k).1, (d4Q_orth k).2]
    have h1 : castQ (1 : G2Q) = (1 : Gate (Fin 2)) := by
      ext p q; by_cases h : p = q <;> simp [castQ, Matrix.one_apply, h]
    exact ⟨h1, h1⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨d4MulIdx a b, by rw [← castQ_mul, d4Q_mul]⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨d4InvIdx a, by rw [castQ_conjTranspose, d4Q_transpose]⟩
  · rintro _ ⟨k, rfl⟩ X hDiag hTr
    have hA := tilt_d4_ann_all k X hDiag hTr
    refine ⟨hA.1, fun r => ?_⟩
    rw [compressedEffect_trace_eq_diag_sum]
    exact hA.2 r
  · have hE00 : compressedEffect tiltOmega (localLiftA (castQ uaLocQ)) (0, 0) (0, 0) (0, 0) =
        (compressedEffect tiltOmega (castQ uaQ) (0, 0) *
          castQ (fun i j => if i = (0, 0) ∧ j = (0, 0) then (1 : ℚ) else 0)).trace := by
      rw [hUAEq]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sumL2Q_eq, castQ]
    rw [hE00, hPopCast, hW1, hW2]; norm_num
  · have hE22 : compressedEffect tiltOmega (localLiftA (castQ uaLocQ)) (0, 0) (1, 0) (1, 0) =
        (compressedEffect tiltOmega (castQ uaQ) (0, 0) *
          castQ (fun i j => if i = (1, 0) ∧ j = (1, 0) then (1 : ℚ) else 0)).trace := by
      rw [hUAEq]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sumL2Q_eq, castQ]
    rw [hE22, hPopCast, hW3, hW4]; norm_num
  · have hM0 : matUnit (0, 0) (1, 0) = castQ (ker2BasisQ 0) := by
      ext i j; simp [matUnit, ker2BasisQ, castQ]; split_ifs <;> simp
    rw [hUBEq, hDEq, ← castQ_mul, hM0, hPopCast, hW5, hW6]; norm_num; ring
  · have hM0 : matUnit (0, 0) (1, 0) = castQ (ker2BasisQ 0) := by
      ext i j; simp [matUnit, ker2BasisQ, castQ]; split_ifs <;> simp
    rw [hUAEq, hDAEq, ← castQ_mul, hM0, hPopCast, hW7, hW8]; norm_num
  · have hZeq : ((1 : Matter) ⊗ₖ (orderProj (B := Fin 2) 0 - orderProj (B := Fin 2) 1)) =
        castQ ((1 : M2Q) ⊗ₖ (p0Q - p1Q)) := by
      ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases r₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> fin_cases r₂ <;>
        simp [orderProj, p0Q, p1Q, castQ, Matrix.kroneckerMap_apply]
    rw [hUAEq, hZeq, castQ_conjTranspose, ← castQ_mul, ← castQ_mul]
    simp only [castQ, Matrix.map_apply, hW9]; norm_num

end TiltNFObstruction

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

/-! ## Top-Level Short-Name Exports (`< 55` chars for single-line `#print axioms`) -/

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1BFinitePartition
open HeadlineShadowGQuantumB2NativeR1BClockNonFlipClose

/-- **Export 1 (`47` chars):** Universal `1B` Rank-4 clocked factor basis on BOTH pure and mixed
sites (both `ClockFlip` and `ClockNonFlip`). -/
theorem r1_1b_clocked_factor_rank4 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LA k.1 * σ * (ctx.LA k.2)ᴴ) ∧
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LB k.1 * τ * (ctx.LB k.2)ᴴ) :=
  clocked_factor_rank4 ctx σ τ hσ hτ hω

/-- **Export 2 (`50` chars):** Exact if-and-only-if trace characterization of the entire frozen
2-cell partition `R1_1B_CLOCK_FLIP_2CELL_V2`. -/
theorem r1_1b_clock_nonflip_iff_trace {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    (R1_1BCell_ClockNonFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace ≠ 0 ∨ (relClockB1B ctx * τ).trace ≠ 0) ∧
    (R1_1BCell_ClockFlip_V2 ctx σ τ ↔
      (relClockA1B ctx * σ).trace = 0 ∧ (relClockB1B ctx * τ).trace = 0) ∧
    (Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ ↔
      Commute (ctx.LA 0 * σ * (ctx.LA 0)ᴴ) (ctx.LA 1 * σ * (ctx.LA 1)ᴴ)) ∧
    (Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ ↔
      Commute (ctx.LB 0 * τ * (ctx.LB 0)ᴴ) (ctx.LB 1 * τ * (ctx.LB 1)ᴴ)) :=
  clock_nonflip_iff_trace ctx σ τ hσ hτ hω

/-- **Export 3 (`47` chars):** Universal `1B` 4-rectangle `D`-separation on both `.siteA` and
`.siteB` local letters across arbitrary finite nonempty `B`. -/
theorem r1_1b_letter_four_rect_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    (∀ (W₁ W₂ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA W₁ ∈ ctx.G → localLiftA W₂ ∈ ctx.G →
      ∀ (X : CMatrix (Qubit × B) (Qubit × B)), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      ∀ (a b : Qubit),
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ r : Qubit × B,
          (W₁ * (ctx.LA a ⊗ₖ orderProj (B := B) a) * W₂ * (σ ⊗ₖ X) *
            W₂ᴴ * ((ctx.LA b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (a₁, r) (a₂, r)) = 0) ∧
    (∀ (W₁ W₂ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB W₁ ∈ ctx.G → localLiftB W₂ ∈ ctx.G →
      ∀ (X : CMatrix (Qubit × B) (Qubit × B)), InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      ∀ (a b : Qubit),
      (Matrix.of fun b₁ b₂ : Qubit =>
        ∑ r : Qubit × B,
          (W₁ * (ctx.LB a ⊗ₖ orderProj (B := B) a) * W₂ * (τ ⊗ₖ X) *
            W₂ᴴ * ((ctx.LB b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (b₁, r) (b₂, r)) = 0) :=
  letter_four_rect_sep ctx σ τ hσ hτ hω

/-- **Export 4 (`48` chars):** `ClockNonFlip`-exclusive opposite-site cross-order population
annihilation on arbitrary finite nonempty `B`. -/
theorem r1_1b_nonflip_opp_cross_pop {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (i j k : Qubit × B) (hi : i.1 = 0) (hj : j.1 = 1)
    (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)) :
    (¬ Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ →
      ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftB h ∈ ctx.G →
        ((localBlock h k j)ᴴ * localBlock h k i * τ).trace = 0 ∧
        ((localBlock h k j)ᴴ * localBlock h k i * (ctx.LB 0 * τ * (ctx.LB 1)ᴴ)).trace = 0) ∧
    (¬ Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ →
      ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
        ((localBlock g k j)ᴴ * localBlock g k i * σ).trace = 0 ∧
        ((localBlock g k j)ᴴ * localBlock g k i * (ctx.LA 0 * σ * (ctx.LA 1)ᴴ)).trace = 0) :=
  nonflip_opp_cross_pop ctx σ τ hσ hτ hω i j k hi hj hKer

/-- **Export 5 (`51` chars):** Universal `ClockNonFlip` opposite-site unitary-block cross-order
collision kill when either opposite clock commutes with the opposite factor. -/
theorem r1_1b_nonflip_unitary_col_kill {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : CMatrix Qubit Qubit)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (i j k : Qubit × B) (hi : i.1 = 0) (hj : j.1 = 1)
    (hKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j)) :
    (¬ Commute (relClockA1B ctx * σ * (relClockA1B ctx)ᴴ) σ →
      (Commute (ctx.LB 0) τ ∨ Commute (ctx.LB 1) τ) →
      ∀ h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftB h ∈ ctx.G →
      ∀ (c : ℂ) (U : CMatrix Qubit Qubit), c ≠ 0 → (Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
        (localBlock h k j)ᴴ * localBlock h k i ≠ c • U) ∧
    (¬ Commute (relClockB1B ctx * τ * (relClockB1B ctx)ᴴ) τ →
      (Commute (ctx.LA 0) σ ∨ Commute (ctx.LA 1) σ) →
      ∀ g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)), localLiftA g ∈ ctx.G →
      ∀ (c : ℂ) (U : CMatrix Qubit Qubit), c ≠ 0 → (Uᴴ * U = 1 ∧ U * Uᴴ = 1) →
        (localBlock g k j)ᴴ * localBlock g k i ≠ c • U) :=
  nonflip_unitary_col_kill ctx σ τ hσ hτ hω i j k hi hj hKer

/-- **Export 6 (`51` chars):** Exact `ℚ(i)` sharp single-letter obstruction strictly inside
`R1_1B_C1_CLOCK_NONFLIP_V2` (`TiltNF`, `8`-element `D₄` group `⟨U_A, D⟩`), with simultaneous sharp
kills by opposite-site `U_B * D`, same-site `U_A * D_A`, and `hCompare`. -/
theorem r1_1b_tilt_nonflip_obstruction :
    let LA : Qubit → CMatrix Qubit Qubit := fun c => if c = 0 then castQ zQ else castQ xQ
    let LB : Qubit → CMatrix Qubit Qubit := fun c => if c = 0 then castQ zQ else castQ xQ
    let D : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)) := sharedTemporalOp LA LB
    let UA : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)) := localLiftA (castQ uaLocQ)
    let UB : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)) := localLiftB (castQ uaLocQ)
    let DA : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)) := localLiftA (castQ daLocQ)
    let G : Set (CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2))) :=
      Set.range (fun k : Fin 8 => castQ (d4Q k))
    tiltSigma.PosSemidef ∧ tiltTau.PosSemidef ∧
    tiltSigma.det = 0 ∧ tiltTau.det ≠ 0 ∧ tiltOmega.trace = 1 ∧
    ¬ Commute (((LA 1)ᴴ * LA 0) * tiltSigma * ((LA 1)ᴴ * LA 0)ᴴ) tiltSigma ∧
    (((LA 1)ᴴ * LA 0) * tiltSigma).trace = -((24 / 25 : ℂ) * Complex.I) ∧
    (1 : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2))) ∈ G ∧ UA ∈ G ∧ D ∈ G ∧
    (∀ W ∈ G, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
    (∀ W₁ ∈ G, ∀ W₂ ∈ G, W₁ * W₂ ∈ G) ∧
    (∀ W ∈ G, Wᴴ ∈ G) ∧
    (∀ W ∈ G, ∀ X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2),
      (∀ i, X i i = 0) → (castQ hX01Q * X).trace = 0 →
      partialTraceRight (W * (tiltOmega ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ k : Qubit × Fin 2, (compressedEffect tiltOmega W k * X).trace = 0) ∧
    compressedEffect tiltOmega UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
    compressedEffect tiltOmega UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ) ∧
    (compressedEffect tiltOmega (UB * D) (0, 0) * matUnit (0, 0) (1, 0)).trace =
      ((2016 / 59375 : ℂ) * Complex.I) ∧
    (compressedEffect tiltOmega (UA * DA) (0, 0) * matUnit (0, 0) (1, 0)).trace =
      (-(252 / 3125 : ℂ)) ∧
    (UAᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj (B := Fin 2) 0 - orderProj (B := Fin 2) 1)) * UA)
      ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (24 / 25 : ℂ) :=
  tilt_nonflip_obstruction

end SixBirdsQGGR.Verdict
