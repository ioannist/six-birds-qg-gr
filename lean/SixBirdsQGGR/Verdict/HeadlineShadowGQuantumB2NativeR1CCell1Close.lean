import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CFinitePartition

/-!
# Literal-Circuit Structural Laws, Rank-4 Clocked-Factor Separation, Strict-B2 Collision Necessity,
2-Round Gauge-Real Exact PPT Closure, and Exact `ℚ` Single-Letter Collision Obstruction for
`V2.V.ROWS.Q.1C` Cell `C1`

Strictly additive Lean 4 module under
`WAVE-20261204A-R1-1C-CELL1-DIAG-PPT-LITERAL-CLOSE-NEON`
(`V2.V.ROWS.Q.1C`, route `ROUTE-R1-1C-SIGNED-WITNESS`), importing ONLY frozen verified
`SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CFinitePartition` with ZERO edits to any
frozen upstream file and ZERO extra axioms.

Establishes five uniform / exact-`ℚ` theorems on `V2.V.ROWS.Q.1C`:

1. **Universal Rank-4 Clocked-Factor Basis (`r1_1c_clocked_factor_rank4`):**
   Across EVERY finite nonempty bus `B` and EVERY `QuantumContext B` with faithful mixed–mixed
   product matter `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`, `σ.det ≠ 0`, `τ.det ≠ 0`), BOTH four-element families
   `fun p : Qubit × Qubit => ctx.LA p.1 * σ * (ctx.LA p.2)ᴴ` and
   `fun p : Qubit × Qubit => ctx.LB p.1 * τ * (ctx.LB p.2)ᴴ` are linearly independent over `ℂ`
   (full rank `4 = dim M_2(ℂ)`), via the exact `U(2)` determinant identity
   `det M = |b|² (p - q)² (p q |a - μ a*|² + |b|² (p + q)²) > 0`.

2. **Exact 4-Rectangle `D`-Separation & Universal Cross-Order Annihilation
   (`r1_1c_local_letter_four_rect_sep`, `r1_1c_local_letter_cross_order_zero`):**
   Combining `r1_1c_clocked_factor_rank4` with `W₁ * D * W₂ ∈ ctx.G` separates all four order
   rectangles `(a, b) ∈ Qubit × Qubit` individually on `G_A` and `G_B`, forcing universal
   cross-order annihilation `activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (matUnit i j) = 0`
   (and mirror on `.siteB`) for EVERY cross-order pair `i.1 ≠ j.1` (edge OR non-edge!).

3. **Universal Strict-B2 Cross-Order Collision Necessity
   (`r1_1c_strictB2_needs_crossOrder_collision`):**
   Across EVERY finite nonempty bus `B` and EVERY Strict-B2 `QuantumContext B`
   (`InQuantumShadowKernel ω T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0`, `H ≠ 0`), there MUST
   exist an output label `j` and opposite-order input labels `u, v` (`u.1 = 0 ∧ v.1 = 1`) with
   `compressedEffect ω T j u u ≠ 0 ∧ compressedEffect ω T j v v ≠ 0` (and in particular
   `ctx.T * (1 ⊗ₖ orderProj 0) * ctx.Tᴴ ≠ 1 ⊗ₖ Matrix.diagonal (fun k => if k ∈ S then 1 else 0)`
   for every subset `S`). Otherwise `orderProj 0 ∈ span{D_j(T)}` caps observable-span rank at
   `≤ 2|B|`, contradicting Strict B2.

4. **Universal 2-Round Gauge-Real `H` Exact PPT Closure for `1C`
   (`r1_1c_twoRound_gaugeReal_not_gie`):**
   For EVERY `rest > 0`, EVERY faithful mixed–mixed `1C` model, EVERY gauge-real `H` (including
   every real-symmetric, single-edge, or tree/forest `H`), and EVERY 2-round local circuit
   `wordLetters = l₁ ++ l₂` (`AB` or `BA`), `terminalMatter ctx ρ` is unconditionally exact PPT,
   discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`.

5. **Exact `ℚ` Single-Letter Cross-Order Collision Obstruction & `D_A` / `hCompare` Kill
   (`r1_1c_single_letter_col_counter_and_DA_kill`):**
   Constructs the exact 16-element rational group `⟨U_A, U_B, D⟩` on `B = Fin 2` (`H = X_{01}`)
   where `U_A = I_A ⊗ |v_+⟩⟨v_+| + X_A ⊗ (|v_-⟩⟨2| + |2⟩⟨v_-|) + I_A ⊗ |3⟩⟨3|` (`|v_+⟩ = (3/5, 4/5, 0, 0)`)
   satisfies 100% of `hAnn` on `ker(X_{01})` across all 16 elements with nonzero cross-order
   collision (`D_0(U_A)[(0,0),(0,0)] = 81/625 ≠ 0 ∧ D_0(U_A)[(1,0),(1,0)] = 16/25 ≠ 0`), yet
   `U_A * D_A` fails `hAnn` at exact population `108/625 ≠ 0` on `matUnit (0,0) (1,0) ∈ ker(X_{01})`
   and `U_A` fails `hCompare` at entry `24/25 ≠ 0`, proving that single-letter `⟨g, D⟩` alone cannot
   force `col(g) = 0` without `temporalLetters`/`D_A` and/or `hCompare`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CCell1Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossUniformPPT
open HeadlineShadowGQuantumB2NativeR1PositiveCone
open HeadlineShadowGQuantumB2NativeR1SepClockBoundary
open HeadlineShadowGQuantumB2NativeR1LiteralPolytope
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2R3

open private qubit_nonscalar_unitary_eigenbasis
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

private abbrev Label (B : Type) := Qubit × B
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)

/-! ## Section 1: Universal Rank-4 Clocked-Factor Linear Independence -/

section Rank4ClockedFactor

private lemma real_normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    0 < (star z * z).re := by
  have h : (star z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [h]
  exact Complex.normSq_pos.mpr hz

private lemma star_mul_self_eq_ofReal_re (z : ℂ) :
    star z * z = ((star z * z).re : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- For a diagonal positive-definite `2 × 2` matrix `D = diag(p, q)` (`p > 0, q > 0, p ≠ q`)
and any `2 × 2` unitary `R` with `R 0 1 ≠ 0`, the four matrices
`R * D * Rᴴ`, `R * D`, `D * Rᴴ`, `D` are linearly independent over `ℂ`. -/
private theorem diag_unitary_four_linIndep
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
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
  let μ : ℂ := a * d - b * c
  have hrr00 : a * star a + b * star b = 1 := by
    simpa [a, b, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hRu.2 0) 0
  have hrr10 : c * star a + d * star b = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun hRu.2 1) 0
  have hd_eq : d = μ * star a := by
    have h1 : μ * star a = a * star a * d - b * (c * star a) := by dsimp [μ]; ring
    rw [h1, show c * star a = -(d * star b) from eq_neg_of_add_eq_zero_left hrr10]
    linear_combination -d * hrr00
  have hc_eq : c = -(μ * star b) := by
    have h1 : -(μ * star b) = b * star b * c - a * (d * star b) := by dsimp [μ]; ring
    rw [h1, show d * star b = -(c * star a) from eq_neg_of_add_eq_zero_right hrr10]
    linear_combination -c * hrr00
  have hμ_unit : μ * star μ = 1 := by
    have hdet : μ = R.det := by simp [μ, a, b, c, d, Matrix.det_fin_two]
    have h1 : (R * Rᴴ).det = 1 := by rw [hRu.2, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, ← hdet] at h1
    exact h1
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set c00 : ℂ := g (0, 0)
  set c01 : ℂ := g (0, 1)
  set c10 : ℂ := g (1, 0)
  set c11 : ℂ := g (1, 1)
  have hEnt (i j : Qubit) :
      c00 * (R * D * Rᴴ) i j + c01 * (R * D) i j + c10 * (D * Rᴴ) i j + c11 * D i j = 0 := by
    have h := congrFun (congrFun hg i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.zero_apply] at h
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
      have hterm1 : 0 ≤ p * q * nd := mul_nonneg (mul_nonneg hp.le hq.le) hnd_nn
      have hterm2 : 0 < nb * (p + q) ^ 2 := mul_pos hnb_pos (sq_pos_of_pos (add_pos hp hq))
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

/-- General `2 × 2` faithful clocked-factor linear independence: if `σ ⪰ 0`, `σ.det ≠ 0`, and
unitaries `L 0, L 1` satisfy `¬ Commute ((L 1)ᴴ * L 0) σ`, then the four matrices
`L a * σ * (L b)ᴴ` (`(a, b) : Qubit × Qubit`) are linearly independent over `ℂ`. -/
theorem qubit_clocked_four_linIndep
    (σ : QMat) (hσ : σ.PosSemidef) (hDetσ : σ.det ≠ 0)
    (L : Qubit → QMat) (hLu : ∀ c, (L c)ᴴ * L c = 1 ∧ L c * (L c)ᴴ = 1)
    (hNC : ¬ Commute ((L 1)ᴴ * L 0) σ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => L k.1 * σ * (L k.2)ᴴ) := by
  let U : QMat := hσ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hσ.isHermitian.eigenvalues
  have hUu : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mem_iff.mp hσ.isHermitian.eigenvectorUnitary.2
  have hSpec : σ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hσ.isHermitian.spectral_theorem
  have hDetEv : (ev 0 : ℂ) * (ev 1 : ℂ) ≠ 0 := by
    intro h0
    apply hDetσ
    rw [hSpec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, h0]
    simp
  have hp : 0 < ev 0 := lt_of_le_of_ne (hσ.eigenvalues_nonneg 0)
    (fun h => hDetEv (by simp [← h]))
  have hq : 0 < ev 1 := lt_of_le_of_ne (hσ.eigenvalues_nonneg 1)
    (fun h => hDetEv (by simp [← h]))
  have hpq : ev 0 ≠ ev 1 := by
    intro heq
    apply hNC
    have hD : Matrix.diagonal (fun i => (ev i : ℂ)) = (ev 0 : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    have hσSc : σ = (ev 0 : ℂ) • (1 : QMat) := by
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUu.2]
    rw [hσSc]
    exact Commute.smul_right (Commute.one_right _) _
  let R : QMat := Uᴴ * ((L 1)ᴴ * L 0) * U
  have hUU (X : QMat) : U * (Uᴴ * X) = X := by rw [← Matrix.mul_assoc, hUu.2, Matrix.one_mul]
  have hL1r (X : QMat) : L 1 * ((L 1)ᴴ * X) = X := by rw [← Matrix.mul_assoc, (hLu 1).2, Matrix.one_mul]
  have hL0r (X : QMat) : L 0 * ((L 0)ᴴ * X) = X := by rw [← Matrix.mul_assoc, (hLu 0).2, Matrix.one_mul]
  have hL1l (X : QMat) : (L 1)ᴴ * (L 1 * X) = X := by rw [← Matrix.mul_assoc, (hLu 1).1, Matrix.one_mul]
  have hL0l (X : QMat) : (L 0)ᴴ * (L 0 * X) = X := by rw [← Matrix.mul_assoc, (hLu 0).1, Matrix.one_mul]
  have hRu : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
    constructor
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU, hL1r, hL0l, hUu.1]
    · simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        hUU, hL0r, hL1l, hUu.1]
  have hb : R 0 1 ≠ 0 := by
    intro h01
    have h00 : R 0 0 * star (R 0 0) = 1 := by
      have h := congrFun (congrFun hRu.2 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h01] using h
    have h10 : R 1 0 = 0 := by
      have h := congrFun (congrFun hRu.1 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
      have hsub : star (R 1 0) * R 1 0 = 0 := by linear_combination h - h00
      have hre : Complex.normSq (R 1 0) = 0 := by
        have h1 := congrArg Complex.re hsub
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at h1
        exact h1
      exact Complex.normSq_eq_zero.mp hre
    apply hNC
    have hDcomm : Commute R (Matrix.diagonal (fun i => (ev i : ℂ))) := by
      show R * Matrix.diagonal _ = Matrix.diagonal _ * R
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, mul_comm]
    show ((L 1)ᴴ * L 0) * σ = σ * ((L 1)ᴴ * L 0)
    have hRback : (L 1)ᴴ * L 0 = U * R * Uᴴ := by
      calc
        (L 1)ᴴ * L 0 = (U * Uᴴ) * ((L 1)ᴴ * L 0) * (U * Uᴴ) := by rw [hUu.2, Matrix.one_mul, Matrix.mul_one]
        _ = U * R * Uᴴ := by simp only [R, Matrix.mul_assoc]
    rw [hRback, hSpec]
    calc
      U * R * Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
          = U * (R * (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * R) * Uᴴ := by
              rw [hUu.1, Matrix.mul_one, hDcomm.eq]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) * R * Uᴴ := by
              rw [hUu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ * (U * R * Uᴴ) := by
              simp only [Matrix.mul_assoc]
  have hBase := diag_unitary_four_linIndep (ev 0) (ev 1) hp hq hpq R hRu hb
  -- Transport along the invertible linear map `M ↦ (Uᴴ * (L 1)ᴴ) * M * (L 1 * U)`:
  have hD_eq : Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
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
  have hL0 : Uᴴ * (L 1)ᴴ * L 0 * U = R := by simp [R, Matrix.mul_assoc]
  have hL0h : Uᴴ * (L 0)ᴴ * L 1 * U = Rᴴ := by
    simp [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS : Uᴴ * σ * U = Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] := by
    rw [hD_eq, hSpec]
    calc
      Uᴴ * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (ev i : ℂ)) := by rw [hUu.1, Matrix.one_mul, Matrix.mul_one]
  fin_cases i <;> fin_cases j
  · dsimp only
    calc
      R * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Rᴴ
          = (Uᴴ * (L 1)ᴴ * L 0 * U) * (Uᴴ * σ * U) * (Uᴴ * (L 0)ᴴ * L 1 * U) := by
              rw [hL0, hL0h, hS]
      _ = Uᴴ * (L 1)ᴴ * L 0 * (U * Uᴴ) * σ * (U * Uᴴ) * (L 0)ᴴ * L 1 * U := by
              simp only [Matrix.mul_assoc]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * σ * (L 0)ᴴ) * (L 1 * U) := by
              have hu1 : U * Uᴴ * σ = σ := by rw [hUu.2, Matrix.one_mul]
              have hu2 : σ * (U * Uᴴ) = σ := by rw [hUu.2, Matrix.mul_one]
              calc
                Uᴴ * (L 1)ᴴ * L 0 * (U * Uᴴ) * σ * (U * Uᴴ) * (L 0)ᴴ * L 1 * U
                    = Uᴴ * (L 1)ᴴ * L 0 * (U * Uᴴ * σ) * (U * Uᴴ) * (L 0)ᴴ * L 1 * U := by simp only [Matrix.mul_assoc]
                _ = Uᴴ * (L 1)ᴴ * L 0 * (σ * (U * Uᴴ)) * (L 0)ᴴ * L 1 * U := by rw [hu1]; simp only [Matrix.mul_assoc]
                _ = Uᴴ * (L 1)ᴴ * (L 0 * σ * (L 0)ᴴ) * (L 1 * U) := by rw [hu2]; simp only [Matrix.mul_assoc]
  · dsimp only
    calc
      R * Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)]
          = (Uᴴ * (L 1)ᴴ * L 0 * U) * (Uᴴ * σ * U) := by rw [hL0, hS]
      _ = Uᴴ * (L 1)ᴴ * (L 0 * σ * (L 1)ᴴ) * (L 1 * U) := by
              simp only [Matrix.mul_assoc, hUU, hL1l]
  · dsimp only
    calc
      Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)] * Rᴴ
          = (Uᴴ * σ * U) * (Uᴴ * (L 0)ᴴ * L 1 * U) := by rw [hL0h, hS]
      _ = Uᴴ * (L 1)ᴴ * (L 1 * σ * (L 0)ᴴ) * (L 1 * U) := by
              simp only [Matrix.mul_assoc, hUU, hL1l]
  · dsimp only
    calc
      Matrix.diagonal ![(ev 0 : ℂ), (ev 1 : ℂ)]
          = Uᴴ * σ * U := hS.symm
      _ = Uᴴ * ((L 1)ᴴ * L 1) * σ * ((L 1)ᴴ * L 1) * U := by
              rw [(hLu 1).1, Matrix.mul_one, Matrix.mul_one]
      _ = Uᴴ * (L 1)ᴴ * (L 1 * σ * (L 1)ᴴ) * (L 1 * U) := by
              simp only [Matrix.mul_assoc]

/-- Non-commutation of the relative Bob clock `RB = (LB 1)ᴴ * LB 0` with `τ` in any product
`QuantumContext B` (`ω = σ ⊗ₖ τ`, `σ, τ ⪰ 0`, `σ.det ≠ 0, τ.det ≠ 0`). -/
private theorem relClockB_not_commute_tau {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B) (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ := by
  intro hComm
  let RB : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
  have hRB_unit : RBᴴ * RB = 1 := by
    simp only [RB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ctx.LB 1), (ctx.hLB_unit 1).2, Matrix.one_mul, (ctx.hLB_unit 0).1]
  have hRB_nonscalar : ∀ s : ℂ, RB ≠ s • (1 : QMat) := by
    intro s hEq
    apply ctx.hTO_not_prop.2 s
    calc
      ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [(ctx.hLB_unit 1).2, Matrix.one_mul]
      _ = ctx.LB 1 * RB := by simp only [RB, Matrix.mul_assoc]
      _ = s • ctx.LB 1 := by rw [hEq, Matrix.mul_smul, Matrix.mul_one]
  let U : QMat := hτ.isHermitian.eigenvectorUnitary
  let ev : Qubit → ℝ := hτ.isHermitian.eigenvalues
  have hU_unit : Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.mem_iff.mp hτ.isHermitian.eigenvectorUnitary.2
  have hSpec : τ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hτ.isHermitian.spectral_theorem
  by_cases hEqEv : ev 0 = ev 1
  · have hτScalar : τ = (ev 0 : ℂ) • (1 : QMat) := by
      have hD : Matrix.diagonal (fun k => (ev k : ℂ)) = (ev 0 : ℂ) • (1 : QMat) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hEqEv]
      rw [hSpec, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_unit.2]
    obtain ⟨v, μ, hSum, hEig⟩ := qubit_nonscalar_unitary_eigenbasis RB hRB_unit hRB_nonscalar
    apply ctx.hTO_not_same_ray_B (fun _ => (ev 0 : ℂ) • σ) v
      (fun _ => hσ.smul (Complex.le_def.mpr ⟨hτ.eigenvalues_nonneg 0, rfl⟩))
    · rw [hω, hτScalar, ← hSum, Matrix.kronecker_smul, Fin.sum_univ_two, Fin.sum_univ_two,
        Matrix.kronecker_add, smul_add, Matrix.smul_kronecker, Matrix.smul_kronecker]
    · intro i
      refine ⟨μ i, ?_⟩
      have he := congrArg (fun w => ctx.LB 1 *ᵥ w) (hEig i)
      dsimp only [RB] at he
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul,
        Matrix.mulVec_smul] at he
  · -- `ev 0 ≠ ev 1`: `Uᴴ * RB * U` commutes with `diag(ev 0, ev 1)`, so it is diagonal!
    let R' : QMat := Uᴴ * RB * U
    have hR'comm : R' * Matrix.diagonal (fun k => (ev k : ℂ)) =
        Matrix.diagonal (fun k => (ev k : ℂ)) * R' := by
      calc
        R' * Matrix.diagonal (fun k => (ev k : ℂ))
            = Uᴴ * RB * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ) * U := by
                simp only [R', Matrix.mul_assoc]; rw [hU_unit.1, Matrix.mul_one]
        _ = Uᴴ * (RB * τ) * U := by rw [← hSpec]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (τ * RB) * U := by rw [hComm.eq]
        _ = (Uᴴ * U) * Matrix.diagonal (fun k => (ev k : ℂ)) * (Uᴴ * RB * U) := by
              rw [hSpec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (ev k : ℂ)) * R' := by rw [hU_unit.1, Matrix.one_mul]
    have h01 : R' 0 1 = 0 := by
      have h := congrFun (congrFun hR'comm 0) 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hsub : R' 0 1 * ((ev 1 : ℂ) - (ev 0 : ℂ)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_right
        (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hEqEv))
    have h10 : R' 1 0 = 0 := by
      have h := congrFun (congrFun hR'comm 1) 0
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hsub : R' 1 0 * ((ev 0 : ℂ) - (ev 1 : ℂ)) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_right
        (sub_ne_zero.mpr (by exact_mod_cast hEqEv))
    let v : Qubit → (Qubit → ℂ) := fun k j => U j k
    have hτSum : τ = ∑ k : Qubit, (ev k : ℂ) • Matrix.vecMulVec (v k) (star (v k)) := by
      rw [hSpec]
      ext a b
      simp [v, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Matrix.sum_apply, Fin.sum_univ_two]
      ring
    apply ctx.hTO_not_same_ray_B (fun k => (ev k : ℂ) • σ) v
      (fun k => hσ.smul (Complex.le_def.mpr ⟨hτ.eigenvalues_nonneg k, rfl⟩))
    · rw [hω, hτSum, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.kronecker_add,
        Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.smul_kronecker]
    · intro k
      refine ⟨R' k k, ?_⟩
      have hEigR : RB *ᵥ (v k) = R' k k • (v k) := by
        have hUR : RB * U = U * R' := by
          simp only [R', Matrix.mul_assoc]; rw [← Matrix.mul_assoc U, hU_unit.2, Matrix.one_mul]
        ext a
        have h := congrFun (congrFun hUR a) k
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
        fin_cases k
        · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          change RB a 0 * U 0 0 + RB a 1 * U 1 0 = R' 0 0 * U a 0
          change RB a 0 * U 0 0 + RB a 1 * U 1 0 = U a 0 * R' 0 0 + U a 1 * R' 1 0 at h
          linear_combination h + U a 1 * h10
        · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
          change RB a 0 * U 0 1 + RB a 1 * U 1 1 = R' 1 1 * U a 1
          change RB a 0 * U 0 1 + RB a 1 * U 1 1 = U a 0 * R' 0 1 + U a 1 * R' 1 1 at h
          linear_combination h + U a 0 * h01
      have he := congrArg (fun w => ctx.LB 1 *ᵥ w) hEigR
      dsimp only [RB] at he
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul,
        Matrix.mulVec_smul] at he

/-- **UNIVERSAL THEOREM 1 (`faithful_clocked_factor_rank4`):**
In EVERY `QuantumContext B` with faithful mixed–mixed product matter `ω = σ ⊗ₖ τ`
(`σ, τ ⪰ 0`, `σ.det ≠ 0`, `τ.det ≠ 0`), BOTH four-element clocked-factor families
`{ctx.LA a * σ * (ctx.LA b)ᴴ}` and `{ctx.LB a * τ * (ctx.LB b)ᴴ}` are linearly independent over `ℂ`
(rank `4 = dim M_2(ℂ)`). -/
theorem faithful_clocked_factor_rank4 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LA k.1 * σ * (ctx.LA k.2)ᴴ) ∧
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LB k.1 * τ * (ctx.LB k.2)ᴴ) := by
  have hNCB : ¬ Commute ((ctx.LB 1)ᴴ * ctx.LB 0) τ :=
    relClockB_not_commute_tau ctx σ τ hσ hτ hω
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = τ ⊗ₖ σ
    rw [hω]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  have hNCA : ¬ Commute ((ctx.LA 1)ᴴ * ctx.LA 0) σ :=
    relClockB_not_commute_tau ctx.swap τ σ hτ hσ hωSwap
  exact ⟨qubit_clocked_four_linIndep σ hσ hDetσ ctx.LA ctx.hLA_unit hNCA,
         qubit_clocked_four_linIndep τ hτ hDetτ ctx.LB ctx.hLB_unit hNCB⟩

end Rank4ClockedFactor

/-! ## Section 2: Exact 4-Rectangle `D`-Separation & Universal Cross-Order Annihilation -/

section FourRectSeparation

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- If `f : ι → QMat` is linearly independent over `ℂ` and `∑ k, (A k) ⊗ₖ (f k) = 0`,
then `A k = 0` for every `k : ι`. -/
private theorem kronecker_linIndep_left_eq_zero {ι : Type*} [Fintype ι]
    {f : ι → QMat} (hf : LinearIndependent ℂ f)
    {A : ι → QMat} (hSum : ∑ k : ι, A k ⊗ₖ f k = 0) :
    ∀ k : ι, A k = 0 := by
  rw [Fintype.linearIndependent_iff] at hf
  intro k
  ext a₁ a₂
  have hComb : ∑ r : ι, (A r a₁ a₂) • f r = 0 := by
    ext b₁ b₂
    have h := congrFun (congrFun hSum (a₁, b₁)) (a₂, b₂)
    simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul] using h
  exact hf (fun r => A r a₁ a₂) hComb k

omit [Fintype B] [Nonempty B] in
/-- Entrywise expansion of `sharedTemporalOp LA LB = ∑ c, (LA c ⊗ₖ LB c) ⊗ₖ orderProj c`. -/
private lemma sharedTemporalOp_eq_sum (LA LB : Qubit → QMat) :
    sharedTemporalOp LA LB =
      ∑ c : Qubit, (LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c := rfl

omit [DecidableEq B] [Nonempty B] in
private lemma factored_sandwich_entry (A₁ A₂ : LocalGate B) (B₁ B₂ σ τ : QMat) (X : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) (r : Label B) :
    ((Matrix.of fun x y : Whole (Label B) => A₁ (x.1.1, x.2) (y.1.1, y.2) * B₁ x.1.2 y.1.2) *
      ((σ ⊗ₖ τ) ⊗ₖ X) *
      (Matrix.of fun x y : Whole (Label B) => A₂ (x.1.1, x.2) (y.1.1, y.2) * B₂ x.1.2 y.1.2)ᴴ)
      ((a₁, b₁), r) ((a₂, b₂), r) =
    (A₁ * (σ ⊗ₖ X) * A₂ᴴ) (a₁, r) (a₂, r) * (B₁ * τ * B₂ᴴ) b₁ b₂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), star_mul']
  have hLHS_exp :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ i : Label B,
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ j : Label B,
          (A₁ (a₁, r) (y_a, j) * B₁ b₁ y_b) * (σ y_a x_a * τ y_b x_b * X j i)) *
          (star (A₂ (a₂, r) (x_a, i)) * star (B₂ b₂ x_b))) =
      ∑ x_a : Qubit, ∑ x_b : Qubit, ∑ i : Label B, ∑ y_a : Qubit, ∑ y_b : Qubit, ∑ j : Label B,
        (A₁ (a₁, r) (y_a, j) * B₁ b₁ y_b) * (σ y_a x_a * τ y_b x_b * X j i) *
          (star (A₂ (a₂, r) (x_a, i)) * star (B₂ b₂ x_b)) := by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.sum_mul]
  have hRHS1 :
      (∑ x_a : Qubit, ∑ i : Label B,
        (∑ y_a : Qubit, ∑ j : Label B, A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i)) *
          star (A₂ (a₂, r) (x_a, i))) =
      ∑ x_a : Qubit, ∑ i : Label B, ∑ y_a : Qubit, ∑ j : Label B,
        A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i) * star (A₂ (a₂, r) (x_a, i)) := by
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.sum_mul]
  have hRHS2 :
      (∑ x_b : Qubit, (∑ y_b : Qubit, B₁ b₁ y_b * τ y_b x_b) * star (B₂ b₂ x_b)) =
      ∑ x_b : Qubit, ∑ y_b : Qubit, B₁ b₁ y_b * τ y_b x_b * star (B₂ b₂ x_b) := by
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Finset.sum_mul]
  rw [hLHS_exp, hRHS1, hRHS2]
  calc
    ∑ x_a, ∑ x_b, ∑ i, ∑ y_a, ∑ y_b, ∑ j,
        (A₁ (a₁, r) (y_a, j) * B₁ b₁ y_b) * (σ y_a x_a * τ y_b x_b * X j i) *
          (star (A₂ (a₂, r) (x_a, i)) * star (B₂ b₂ x_b))
        = ∑ x_a, ∑ i, ∑ y_a, ∑ j, ∑ x_b, ∑ y_b,
            (A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i) * star (A₂ (a₂, r) (x_a, i))) *
              (B₁ b₁ y_b * τ y_b x_b * star (B₂ b₂ x_b)) := by
          refine Finset.sum_congr rfl fun x_a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y_a _ => ?_
          calc
            ∑ x_b, ∑ y_b, ∑ j,
                (A₁ (a₁, r) (y_a, j) * B₁ b₁ y_b) * (σ y_a x_a * τ y_b x_b * X j i) *
                  (star (A₂ (a₂, r) (x_a, i)) * star (B₂ b₂ x_b))
                = ∑ x_b, ∑ j, ∑ y_b,
                    (A₁ (a₁, r) (y_a, j) * B₁ b₁ y_b) * (σ y_a x_a * τ y_b x_b * X j i) *
                      (star (A₂ (a₂, r) (x_a, i)) * star (B₂ b₂ x_b)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j, ∑ x_b, ∑ y_b,
                  (A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i) * star (A₂ (a₂, r) (x_a, i))) *
                    (B₁ b₁ y_b * τ y_b x_b * star (B₂ b₂ x_b)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x_b _ =>
                    Finset.sum_congr rfl fun y_b _ => by ring
    _ = ∑ x_a, ∑ i, ∑ y_a, ∑ j,
          (A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i) * star (A₂ (a₂, r) (x_a, i))) *
            ∑ x_b, ∑ y_b, B₁ b₁ y_b * τ y_b x_b * star (B₂ b₂ x_b) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              simp_rw [← Finset.mul_sum]
    _ = (∑ x_a, ∑ i, ∑ y_a, ∑ j,
          A₁ (a₁, r) (y_a, j) * (σ y_a x_a * X j i) * star (A₂ (a₂, r) (x_a, i))) *
          (∑ x_b, ∑ y_b, B₁ b₁ y_b * τ y_b x_b * star (B₂ b₂ x_b)) := by
          simp_rw [← Finset.sum_mul]

omit [Nonempty B] in
/-- Action of `localLiftA W₁ * ((LA a ⊗ₖ LB a) ⊗ₖ orderProj a) * localLiftA W₂` on
`((σ ⊗ₖ τ) ⊗ₖ X)` factors cleanly across `A ⊗ Bus` and `B`. -/
private lemma localLiftA_clocked_sandwich_partialTraceRight
    (W₁ W₂ : LocalGate B) (LA LB : Qubit → QMat) (σ τ : QMat) (X : BusMat B) :
    partialTraceRight
      ((localLiftA W₁ * sharedTemporalOp LA LB * localLiftA W₂) *
        ((σ ⊗ₖ τ) ⊗ₖ X) *
        (localLiftA W₁ * sharedTemporalOp LA LB * localLiftA W₂)ᴴ) =
    ∑ k : Qubit × Qubit,
      (Matrix.of fun a₁ a₂ : Qubit =>
        ∑ r : Label B,
          (W₁ * (LA k.1 ⊗ₖ orderProj (B := B) k.1) * W₂ * (σ ⊗ₖ X) *
            W₂ᴴ * ((LA k.2)ᴴ ⊗ₖ orderProj (B := B) k.2) * W₁ᴴ) (a₁, r) (a₂, r)) ⊗ₖ
      (LB k.1 * τ * (LB k.2)ᴴ) := by
  let F : Qubit → Gate B := fun c =>
    Matrix.of fun x y : Whole (Label B) =>
      (W₁ * (LA c ⊗ₖ orderProj (B := B) c) * W₂) (x.1.1, x.2) (y.1.1, y.2) * LB c x.1.2 y.1.2
  have hOp (c : Qubit) :
      localLiftA W₁ * ((LA c ⊗ₖ LB c) ⊗ₖ orderProj (B := B) c) * localLiftA W₂ = F c := by
    ext ⟨⟨a₁, b₁⟩, i₁⟩ ⟨⟨a₂, b₂⟩, i₂⟩
    simp only [F, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type (α₁ := Path),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply,
      Matrix.kroneckerMap_apply]
    have hL (x_a x_b : Qubit) (m : Label B) :
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ j : Label B,
          ((if b₁ = y_b then (1 : ℂ) else 0) * W₁ (a₁, i₁) (y_a, j)) *
            (LA c y_a x_a * LB c y_b x_b * orderProj (B := B) c j m)) =
        ∑ y_a : Qubit, ∑ j : Label B,
          W₁ (a₁, i₁) (y_a, j) * (LA c y_a x_a * LB c b₁ x_b * orderProj (B := B) c j m) := by
      refine Finset.sum_congr rfl fun y_a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · refine Finset.sum_congr rfl fun j _ => by simp
      · intro y_b _ hy; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    simp_rw [hL]
    have hR (x_a : Qubit) :
        (∑ x_b : Qubit, ∑ m : Label B,
          (∑ y_a : Qubit, ∑ j : Label B,
            W₁ (a₁, i₁) (y_a, j) * (LA c y_a x_a * LB c b₁ x_b * orderProj (B := B) c j m)) *
            ((if x_b = b₂ then (1 : ℂ) else 0) * W₂ (x_a, m) (a₂, i₂))) =
        (∑ m : Label B,
          (∑ y_a : Qubit, ∑ j : Label B,
            W₁ (a₁, i₁) (y_a, j) * (LA c y_a x_a * orderProj (B := B) c j m)) *
            W₂ (x_a, m) (a₂, i₂)) * LB c b₁ b₂ := by
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y_a _ =>
          Finset.sum_congr rfl fun j _ => by ring
      · intro x_b _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    simp_rw [hR, ← Finset.sum_mul]
    congr 1
    simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
  have hFull : localLiftA W₁ * sharedTemporalOp LA LB * localLiftA W₂ = ∑ c : Qubit, F c := by
    rw [sharedTemporalOp_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun c _ => hOp c
  rw [hFull, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hPush (r : Label B) :
      (∑ c₂ : Qubit, ((∑ c₁ : Qubit, F c₁ * ((σ ⊗ₖ τ) ⊗ₖ X)) * (F c₂)ᴴ) ((a₁, b₁), r) ((a₂, b₂), r)) =
      ∑ c₁ : Qubit, ∑ c₂ : Qubit, (F c₁ * ((σ ⊗ₖ τ) ⊗ₖ X) * (F c₂)ᴴ) ((a₁, b₁), r) ((a₂, b₂), r) := by
    simp_rw [Matrix.sum_mul, Matrix.sum_apply]
    exact Finset.sum_comm
  simp_rw [hPush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  have hOrdH : (orderProj (B := B) c₂)ᴴ = orderProj (B := B) c₂ := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h : i.1 = c₂ <;> simp [orderProj, Matrix.conjTranspose_apply, h]
    · simp [orderProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hAdjEq :
      W₁ * (LA c₁ ⊗ₖ orderProj (B := B) c₁) * W₂ * (σ ⊗ₖ X) *
        W₂ᴴ * ((LA c₂)ᴴ ⊗ₖ orderProj (B := B) c₂) * W₁ᴴ =
      (W₁ * (LA c₁ ⊗ₖ orderProj (B := B) c₁) * W₂) * (σ ⊗ₖ X) *
        (W₁ * (LA c₂ ⊗ₖ orderProj (B := B) c₂) * W₂)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hOrdH]
    simp only [Matrix.mul_assoc]
  rw [hAdjEq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ =>
    factored_sandwich_entry _ _ (LB c₁) (LB c₂) σ τ X a₁ b₁ a₂ b₂ r

/-- **UNIVERSAL THEOREM 2A (`local_letter_four_rect_sep`):**
For EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed `QuantumContext B` (`ω = σ ⊗ₖ τ`,
`σ.det ≠ 0, τ.det ≠ 0`), EVERY pair of admitted Alice gates `W₁, W₂` (`localLiftA W₁, localLiftA W₂ ∈ ctx.G`),
EVERY kernel probe `X ∈ InQuantumShadowKernel`, and EVERY order pair `(a, b) ∈ Qubit × Qubit`,
the `(a, b)` order-clocked sandwich readout vanishes individually! (Symmetrically for `.siteB` via `ctx.swap`.) -/
theorem local_letter_four_rect_sep (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (W₁ W₂ : LocalGate B) (hW₁ : localLiftA W₁ ∈ ctx.G) (hW₂ : localLiftA W₂ ∈ ctx.G)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) :
    (Matrix.of fun a₁ a₂ : Qubit =>
      ∑ r : Label B,
        (W₁ * (ctx.LA a ⊗ₖ orderProj (B := B) a) * W₂ * (σ ⊗ₖ X) *
          W₂ᴴ * ((ctx.LA b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (a₁, r) (a₂, r)) = 0 := by
  have hMem : localLiftA W₁ * sharedTemporalOp ctx.LA ctx.LB * localLiftA W₂ ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ hW₁ _ ctx.hD_mem) _ hW₂
  have hAnn := (ctx.hAnn _ hMem X hX).1
  rw [hω, localLiftA_clocked_sandwich_partialTraceRight] at hAnn
  have hIndB := (faithful_clocked_factor_rank4 ctx σ τ hσ hτ hDetσ hDetτ hω).2
  exact kronecker_linIndep_left_eq_zero hIndB hAnn (a, b)

/-- **UNIVERSAL THEOREM 2B (`local_letter_cross_order_zero`):**
For EVERY finite nonempty bus `B`, EVERY faithful mixed–mixed Strict-B2 `QuantumContext B`,
EVERY admitted `.siteA` letter `g` (`localLiftA g ∈ ctx.G`), and EVERY cross-order pair
`(i, j)` (`i.1 ≠ j.1`, EDGE OR NON-EDGE of `H`!), the clocked cross-order matter readout vanishes:
`activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (matUnit i j) = 0`.
(And symmetrically for EVERY `.siteB` letter `h` via `ctx.swap`.) -/
theorem local_letter_cross_order_zero (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hCross : i.1 ≠ j.1) :
    activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (matUnit i j) = 0 := by
  have hOneMem : localLiftA (1 : LocalGate B) ∈ ctx.G := by
    have h1 : localLiftA (1 : LocalGate B) = (localLiftA g)ᴴ * localLiftA g := by
      rw [(ctx.hG_unit _ hg).1]
      ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;>
        simp [localLiftA_apply, Matrix.one_apply, ha, hb, hr]
    rw [h1]
    exact ctx.hG_mul _ (ctx.hG_adj _ hg) _ hg
  have hSep (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (orderProj i.1 * X * orderProj j.1) = 0 := by
    have h0 := local_letter_four_rect_sep ctx σ τ hσ hτ hDetσ hDetτ hω g 1 hg hOneMem X hX i.1 j.1
    have hEq :
        (Matrix.of fun a₁ a₂ : Qubit =>
          ∑ r : Label B,
            (g * (ctx.LA i.1 ⊗ₖ orderProj (B := B) i.1) * 1 * (σ ⊗ₖ X) *
              (1 : LocalGate B)ᴴ * ((ctx.LA j.1)ᴴ ⊗ₖ orderProj (B := B) j.1) * gᴴ) (a₁, r) (a₂, r)) =
        activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (orderProj (B := B) i.1 * X * orderProj (B := B) j.1) := by
      ext a₁ a₂
      simp only [Matrix.of_apply, activeMatterReadout, partialTraceRight, Matrix.mul_one,
        Matrix.conjTranspose_one]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hMid :
          g * (ctx.LA i.1 ⊗ₖ orderProj (B := B) i.1) * (σ ⊗ₖ X) * ((ctx.LA j.1)ᴴ ⊗ₖ orderProj (B := B) j.1) * gᴴ =
            g * ((ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ (orderProj (B := B) i.1 * X * orderProj (B := B) j.1)) * gᴴ := by
        have hK : (ctx.LA i.1 ⊗ₖ orderProj (B := B) i.1) * (σ ⊗ₖ X) * ((ctx.LA j.1)ᴴ ⊗ₖ orderProj (B := B) j.1) =
            (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ (orderProj (B := B) i.1 * X * orderProj (B := B) j.1) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        calc
          g * (ctx.LA i.1 ⊗ₖ orderProj (B := B) i.1) * (σ ⊗ₖ X) * ((ctx.LA j.1)ᴴ ⊗ₖ orderProj (B := B) j.1) * gᴴ
              = g * ((ctx.LA i.1 ⊗ₖ orderProj (B := B) i.1) * (σ ⊗ₖ X) * ((ctx.LA j.1)ᴴ ⊗ₖ orderProj (B := B) j.1)) * gᴴ := by
                  simp only [Matrix.mul_assoc]
          _ = g * ((ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ⊗ₖ (orderProj (B := B) i.1 * X * orderProj (B := B) j.1)) * gᴴ := by
                  rw [hK]
      rw [hMid]
    rwa [hEq] at h0
  have hij : i ≠ j := fun h => hCross (congrArg Prod.fst h)
  have hOrdMatUnit (u v : Label B) :
      orderProj i.1 * matUnit u v * orderProj j.1 =
        if u.1 = i.1 ∧ v.1 = j.1 then matUnit u v else 0 := by
    ext x y
    simp only [orderProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hxu : x = u <;> by_cases hyv : y = v
    · subst hxu; subst hyv
      by_cases hu : x.1 = i.1 <;> by_cases hv : y.1 = j.1 <;> simp [matUnit, hu, hv]
    · by_cases hu : u.1 = i.1 <;> by_cases hv : v.1 = j.1 <;> simp [matUnit, hxu, hyv, hu, hv]
    · by_cases hu : u.1 = i.1 <;> by_cases hv : v.1 = j.1 <;> simp [matUnit, hxu, hyv, hu, hv]
    · by_cases hu : u.1 = i.1 <;> by_cases hv : v.1 = j.1 <;> simp [matUnit, hxu, hyv, hu, hv]
  have hTrMatUnit (u v : Label B) : (H * matUnit u v).trace = H v u := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ u)).elim
    · intro y _ hy
      refine Finset.sum_eq_zero fun x _ => by simp [hy]
    · intro hm; exact (hm (Finset.mem_univ v)).elim
  by_cases hHji : H j i = 0
  · have hKerE : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
      rw [hKer]
      refine ⟨fun k => by
        simp only [matUnit]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki], ?_⟩
      rw [hTrMatUnit i j, hHji]
    have h0 := hSep (matUnit i j) hKerE
    simpa [hOrdMatUnit] using h0
  · have hHij : H i j ≠ 0 := by
      have hs : star (H j i) = H i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [← hs]; exact star_ne_zero.mpr hHji
    let X : BusMat B := H j i • matUnit j i - H i j • matUnit i j
    have hKerX : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hKer]
      refine ⟨fun k => ?_, ?_⟩
      · simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit]
        by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]
        · by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hkj, hki]
      · simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
        rw [hTrMatUnit j i, hTrMatUnit i j]; ring
    have hProjX : orderProj i.1 * X * orderProj j.1 = (-H i j) • matUnit i j := by
      dsimp only [X]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hOrdMatUnit j i, hOrdMatUnit i j]
      simp [Ne.symm hCross]
    have h0 := hSep X hKerX
    rw [hProjX] at h0
    have hSmul :
        activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) ((-H i j) • matUnit i j) =
          (-H i j) • activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (matUnit i j) := by
      ext a₁ a₂
      simp only [activeMatterReadout, partialTraceRight, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hSmul] at h0
    exact (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hHij)

end FourRectSeparation

/-! ## Section 3: Universal Strict-B2 Cross-Order Collision Necessity -/

section CrossOrderCollisionNecessity

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Clean PSD zero-diagonal row/column vanishing using `v = ((c : ℂ) * M i j) • e_i + e_j`
so `star (v i) * M i j = c * |M i j|²`. -/
private lemma posSemidef_zero_row_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) {i : ι} (hii : M i i = 0) :
    (∀ j : ι, M i j = 0) ∧ (∀ j : ι, M j i = 0) := by
  have hRow : ∀ j : ι, M i j = 0 := by
    intro j
    by_contra hne
    have hij : i ≠ j := fun h => hne (h ▸ hii)
    have hNormPos : 0 < Complex.normSq (M i j) := Complex.normSq_pos.mpr hne
    have hji : M j i = star (M i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq j) i).symm
    let c : ℝ := -((M j j).re + 1) / (2 * Complex.normSq (M i j))
    let v : ι → ℂ := ((c : ℂ) * M i j) • (Pi.single i (1 : ℂ) : ι → ℂ) + (Pi.single j (1 : ℂ) : ι → ℂ)
    have hNN := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
    have hv_i : v i = (c : ℂ) * M i j := by simp [v, hij.symm]
    have hv_j : v j = 1 := by simp [v, hij]
    have hv_other : ∀ k : ι, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj => by
      simp [v, hki, hkj]
    have hMulVec (k : ι) : (M *ᵥ v) k = M k i * ((c : ℂ) * M i j) + M k j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_add i j hij]
      · rw [hv_i, hv_j, mul_one]
      · intro x _ hx; rw [hv_other x hx.1 hx.2, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hEval : star v ⬝ᵥ M *ᵥ v = (2 * (c : ℂ)) * (M i j * star (M i j)) + M j j := by
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_add i j hij]
      · rw [hv_i, hv_j, hMulVec i, hMulVec j, hii, hji, star_mul', star_one, Complex.star_def,
          Complex.conj_ofReal]
        ring
      · intro x _ hx; rw [hv_other x hx.1 hx.2, star_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hRe : (star v ⬝ᵥ M *ᵥ v).re = -1 := by
      rw [hEval, Complex.star_def, Complex.mul_conj]
      have h1 : (2 * (c : ℂ) * (Complex.normSq (M i j) : ℂ) + M j j).re =
          2 * c * Complex.normSq (M i j) + (M j j).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [h1]
      dsimp only [c]
      field_simp [ne_of_gt hNormPos]
      ring
    have hGe : (0 : ℝ) ≤ (star v ⬝ᵥ M *ᵥ v).re := (Complex.le_def.mp hNN).1
    linarith
  exact ⟨hRow, fun j => by
    have h := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, hRow j] using h.symm⟩

/-- **UNIVERSAL THEOREM 3 (`strictB2_needs_crossOrder_collision`):**
Across EVERY finite nonempty bus `B` and EVERY Strict-B2 `QuantumContext B`
(`InQuantumShadowKernel ω T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0`, `H ≠ 0`),
there MUST exist an output label `j` and opposite-order input labels `u, v` (`u.1 = 0 ∧ v.1 = 1`)
such that `compressedEffect ctx.ω.matrix ctx.T j u u ≠ 0 ∧ compressedEffect ctx.ω.matrix ctx.T j v v ≠ 0`. -/
theorem strictB2_needs_crossOrder_collision (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (j u v : Label B), u.1 = 0 ∧ v.1 = 1 ∧
      compressedEffect ctx.ω.matrix ctx.T j u u ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T j v v ≠ 0 := by
  by_contra hNoCol
  push_neg at hNoCol
  -- Every `D_j = compressedEffect ω T j` is supported purely in `P_0` or purely in `P_1`:
  let D : Label B → BusMat B := fun j => compressedEffect ctx.ω.matrix ctx.T j
  let J₀ : Finset (Label B) := Finset.univ.filter fun j => ∀ v : Label B, v.1 = 1 → D j v v = 0
  have hSumOne : ∑ j : Label B, D j = 1 := by
    ext u v
    simp only [D, compressedEffect, Matrix.sum_apply, Matrix.one_apply]
    -- `∑ j, ((Tᴴ * (1 ⊗ₖ E_{jj}) * T) * (ω ⊗ₖ 1))` sums to `1 ⊗ₖ 1`:
    have hSumE : ∑ j : Label B, ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) = (1 : Gate B) := by
      ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hp : p₁ = p₂
      · subst hp
        by_cases hr : r₁ = r₂
        · subst hr; rw [Finset.sum_eq_single r₁]
          · simp
          · intro x _ hx; simp [hx]
          · intro hm; exact (hm (Finset.mem_univ r₁)).elim
        · simp only [Prod.mk.injEq, true_and, hr, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases h1 : x = r₁
          · subst h1; simp [hr]
          · simp [h1]
      · simp [hp]
    have hSwap :
        (∑ j : Label B, ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q *
            (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q, u) (p, v)) =
        ∑ p : Path, ∑ q : Path,
          ctx.ω.matrix p q *
            (ctx.Tᴴ * (∑ j : Label B, ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ))) * ctx.T)
              (q, u) (p, v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
    rw [hSwap, hSumE, Matrix.mul_one, (ctx.hG_unit _ ctx.hT_mem).1]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
      calc
        ∑ p : Path, ∑ q : Path,
            ctx.ω.matrix p q * (1 : Gate B) (q, u) (p, u)
            = ∑ p : Path, ctx.ω.matrix p p := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single p]
                · simp
                · intro q _ hqp; simp [hqp]
                · intro hm; exact (hm (Finset.mem_univ p)).elim
        _ = 1 := hTr
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      have hne : (q, u) ≠ (p, v) := fun h => huv (congrArg Prod.snd h)
      simp [Matrix.one_apply_ne hne]
  -- Show `∑ j ∈ J₀, D j = orderProj 0` and `∑ j ∈ J₀ᶜ, D j = orderProj 1`:
  have hJ0_supp : ∀ j ∈ J₀, ∀ u v : Label B, (u.1 = 1 ∨ v.1 = 1) → D j u v = 0 := by
    intro j hj u v huv
    have hMem : ∀ w : Label B, w.1 = 1 → D j w w = 0 := (Finset.mem_filter.mp hj).2
    have hPSD := compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T j
    rcases huv with hu | hv
    · exact (posSemidef_zero_row_col hPSD (hMem u hu)).1 v
    · exact (posSemidef_zero_row_col hPSD (hMem v hv)).2 u
  have hJ1_supp : ∀ j ∉ J₀, ∀ u v : Label B, (u.1 = 0 ∨ v.1 = 0) → D j u v = 0 := by
    intro j hj u v huv
    have hEx : ∃ w : Label B, w.1 = 1 ∧ D j w w ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall⟩)
    obtain ⟨w, hw1, hwnz⟩ := hEx
    have hZero0 : ∀ x : Label B, x.1 = 0 → D j x x = 0 := fun x hx0 => by
      by_contra hxnz
      exact hwnz (hNoCol j x w hx0 hw1 hxnz)
    have hPSD := compressedEffect_posSemidef ctx.ω.matrix ctx.ω.positive ctx.T j
    rcases huv with hu | hv
    · exact (posSemidef_zero_row_col hPSD (hZero0 u hu)).1 v
    · exact (posSemidef_zero_row_col hPSD (hZero0 v hv)).2 u
  have hP0_eq : ∑ j ∈ J₀, D j = orderProj (B := B) 0 := by
    ext u v
    have hTot := congrFun (congrFun hSumOne u) v
    rw [← Finset.sum_add_sum_compl J₀ D, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply] at hTot
    by_cases hu : u.1 = 0
    · by_cases hv : v.1 = 0
      · have hC0 : ∑ j ∈ J₀ᶜ, D j u v = 0 :=
          Finset.sum_eq_zero fun j hj => hJ1_supp j (Finset.mem_compl.mp hj) u v (Or.inl hu)
        rw [hC0, add_zero] at hTot
        by_cases huv : u = v
        · subst huv; simp [Matrix.sum_apply, orderProj, hu, hTot]
        · simp [Matrix.sum_apply, orderProj, huv, Matrix.one_apply_ne huv] at hTot ⊢; exact hTot
      · have hv1 : v.1 = 1 := by
          rcases v with ⟨qv, bv⟩
          fin_cases qv
          · exact (hv rfl).elim
          · rfl
        have h0 : ∑ j ∈ J₀, D j u v = 0 :=
          Finset.sum_eq_zero fun j hj => hJ0_supp j hj u v (Or.inr hv1)
        have huv : u ≠ v := fun h => hv (h ▸ hu)
        simp [Matrix.sum_apply, h0, orderProj, huv]
    · have hu1 : u.1 = 1 := by
        rcases u with ⟨qu, bu⟩
        fin_cases qu
        · exact (hu rfl).elim
        · rfl
      have h0 : ∑ j ∈ J₀, D j u v = 0 :=
        Finset.sum_eq_zero fun j hj => hJ0_supp j hj u v (Or.inl hu1)
      by_cases huv : u = v
      · subst huv; simp [Matrix.sum_apply, h0, orderProj, hu]
      · simp [Matrix.sum_apply, h0, orderProj, huv]
  have hP1_eq : ∑ j ∈ J₀ᶜ, D j = orderProj (B := B) 1 := by
    have hTot : ∑ j ∈ J₀, D j + ∑ j ∈ J₀ᶜ, D j = 1 := by
      rw [Finset.sum_add_sum_compl]; exact hSumOne
    rw [hP0_eq] at hTot
    ext u v
    have h := congrFun (congrFun hTot u) v
    simp only [Matrix.add_apply, orderProj, Matrix.one_apply, Matrix.diagonal_apply] at h ⊢
    by_cases huv : u = v
    · subst huv
      rcases u with ⟨qu, bu⟩
      fin_cases qu
      · simp at h ⊢; linear_combination h
      · simp at h ⊢; linear_combination h
    · simp [huv] at h ⊢; exact h
  -- Now construct the linear map `Φ : BusMat B →ₗ[ℂ] (Label B → ℂ)` given by `X ↦ fun j => (D j * X).trace`:
  let Φ : BusMat B →ₗ[ℂ] (Label B → ℂ) :=
    { toFun := fun X j => (D j * X).trace
      map_add' := fun X Y => funext fun j => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => funext fun j => by simp [Matrix.trace_smul] }
  -- Every `X ∈ ker Φ` lies in `InQuantumShadowKernel`:
  have hKerSub : ∀ X : BusMat B, Φ X = 0 → InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    intro X hX
    have hDj : ∀ j : Label B, (D j * X).trace = 0 := fun j => congrFun hX j
    refine ⟨hDj, fun c => ?_⟩
    fin_cases c
    · change (orderProj (B := B) 0 * X).trace = 0
      rw [← hP0_eq, Finset.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun j _ => hDj j
    · change (orderProj (B := B) 1 * X).trace = 0
      rw [← hP1_eq, Finset.sum_mul, Matrix.trace_sum]
      exact Finset.sum_eq_zero fun j _ => hDj j
  -- Build a `(2|B| + 1)`-element linearly independent family in `BusMat B` whose span intersects `ker Φ` trivially:
  let basisFam : Option (Label B) → BusMat B := fun o =>
    match o with
    | none => H
    | some i => Matrix.single i i (1 : ℂ)
  -- Wait: if `∑ o, c o • basisFam o ∈ ker Φ`, then every diagonal is `0` (`c (some i) = 0`)
  -- and `(H * (c none • H)).trace = c none * (H * H).trace = 0`, forcing `c none = 0`!
  have hHsqTr : (H * H).trace ≠ 0 := by
    intro h0
    have hRe : ((H * H).trace).re = 0 := by rw [h0, Complex.zero_re]
    have hExpand : ((H * H).trace).re = ∑ i : Label B, ∑ j : Label B, Complex.normSq (H i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : H j i = star (H i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
      rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hExpand] at hRe
    have hAll0 : ∀ i j : Label B, H i j = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (H x y)).mp hRe i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
        Complex.normSq_nonneg (H i y)).mp hi j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hij
    exact hNe (Matrix.ext hAll0)
  have hImageIndep : LinearIndependent ℂ (fun o : Option (Label B) => Φ (basisFam o)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hMemKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (∑ o : Option (Label B), c o • basisFam o) := by
      apply hKerSub
      rw [map_sum]
      simpa only [map_smul] using hc
    obtain ⟨hDiag0, hTrH0⟩ := (hKer _).mp hMemKer
    have hcSome : ∀ i : Label B, c (some i) = 0 := by
      intro i
      have hi := hDiag0 i
      rw [Fintype.sum_option] at hi
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, basisFam, hDiag i, mul_zero,
        zero_add, Matrix.sum_apply, Matrix.single_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro k _ hki; simp [hki]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    have hcNone : c none = 0 := by
      rw [Fintype.sum_option] at hTrH0
      have hRest : ∑ i : Label B, c (some i) • basisFam (some i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hcSome i, zero_smul]
      rw [hRest, add_zero] at hTrH0
      simp only [basisFam, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hTrH0
      exact (mul_eq_zero.mp hTrH0).resolve_right hHsqTr
    intro o
    cases o with
    | none => exact hcNone
    | some i => exact hcSome i
  -- Contradiction: `Fintype.card (Option (Label B)) ≤ finrank ℂ (Label B → ℂ) = Fintype.card (Label B)`!
  have hCardLe := hImageIndep.fintype_card_le_finrank
  rw [Module.finrank_pi ℂ, Fintype.card_option] at hCardLe
  omega

/-- Immediate corollary of `strictB2_needs_crossOrder_collision`: in any Strict-B2 `QuantumContext B`,
`ctx.T * (1 ⊗ₖ orderProj 0) * ctx.Tᴴ` can NEVER equal `1 ⊗ₖ Matrix.diagonal (fun k => if k ∈ S then 1 else 0)`
for any subset `S : Finset (Label B)`. -/
theorem strictB2_orderProj_not_busSubset (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (S : Finset (Label B)) :
    ctx.T * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.Tᴴ ≠
      (1 : Matter) ⊗ₖ Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) := by
  intro hEq
  obtain ⟨j, u, v, hu0, hv1, huNz, hvNz⟩ :=
    strictB2_needs_crossOrder_collision ctx H hH hDiag hNe hKer
  have hConj :
      ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0)) * ctx.T =
        (1 : Matter) ⊗ₖ orderProj (B := B) 0 := by
    rw [← hEq]
    calc
      ctx.Tᴴ * (ctx.T * ((1 : Matter) ⊗ₖ orderProj 0) * ctx.Tᴴ) * ctx.T
          = (ctx.Tᴴ * ctx.T) * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ * ctx.T) := by
              simp only [Matrix.mul_assoc]
      _ = (1 : Matter) ⊗ₖ orderProj 0 := by
              rw [(ctx.hG_unit _ ctx.hT_mem).1, Matrix.one_mul, Matrix.mul_one]
  -- If `j ∈ S`, then `E_{jj} ≤ diag_S`, so `D_j(T) v v = 0`; if `j ∉ S`, `E_{jj} ≤ 1 - diag_S`, so `D_j(T) u u = 0`!
  have hEval (w : Label B) (hw : w.1 = if j ∈ S then 1 else 0) :
      compressedEffect ctx.ω.matrix ctx.T j w w = 0 := by
    -- Compute `((1 ⊗ₖ E_{jj}) * T * (ω ⊗ₖ E_{ww}) * Tᴴ).trace` using `hEq`:
    have hMul :
        ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
          (ctx.T * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.Tᴴ) =
        if j ∈ S then ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) else 0 := by
      rw [hEq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        congr 1; ext a b
        simp only [Matrix.mul_diagonal, Matrix.single_apply]
        by_cases ha : j = a <;> by_cases hb : j = b
        · subst ha; subst hb; simp [hj]
        · simp [hb]
        · simp [ha]
        · simp [ha]
      · simp only [hj, ↓reduceIte]
        have h0 : Matrix.single j j (1 : ℂ) * Matrix.diagonal (fun k => if k ∈ S then (1 : ℂ) else 0) = 0 := by
          ext a b
          simp only [Matrix.mul_diagonal, Matrix.single_apply, Matrix.zero_apply]
          by_cases ha : j = a <;> by_cases hb : j = b
          · subst ha; subst hb; simp [hj]
          · simp [hb]
          · simp [ha]
          · simp [ha]
        rw [h0, Matrix.kronecker_zero]
    -- Therefore `(Tᴴ * (1 ⊗ₖ E_{jj}) * T) * (1 ⊗ₖ orderProj 0)` is either `Tᴴ * (1 ⊗ₖ E_{jj}) * T` (if `j ∈ S`) or `0` (if `j ∉ S`)!
    have hLeft :
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) *
          ((1 : Matter) ⊗ₖ orderProj (B := B) 0) =
        if j ∈ S then ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T else 0 := by
      have h1 :
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) *
            ((1 : Matter) ⊗ₖ orderProj (B := B) 0) =
          ctx.Tᴴ * (((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
            (ctx.T * ((1 : Matter) ⊗ₖ orderProj (B := B) 0) * ctx.Tᴴ)) * ctx.T := by
        calc
          _ = ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
                (ctx.T * ((1 : Matter) ⊗ₖ orderProj 0) * (ctx.Tᴴ * ctx.T)) := by
                  rw [(ctx.hG_unit _ ctx.hT_mem).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [h1, hMul]
      by_cases hj : j ∈ S <;> simp [hj]
    -- Apply entry `(p, w), (q, w)` of `hLeft`:
    have hEntry (p q : Path) :
        (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (p, w) (q, w) = 0 := by
      have h := congrFun (congrFun hLeft (p, w)) (q, w)
      have hDiagR :
          ((ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) *
            ((1 : Matter) ⊗ₖ orderProj (B := B) 0)) (p, w) (q, w) =
          (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (p, w) (q, w) *
            (if w.1 = 0 then (1 : ℂ) else 0) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path),
          Matrix.kroneckerMap_apply, Matrix.one_apply, orderProj, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single w]; simp
          · intro x _ hxw; simp [hxw]
          · intro hm; exact (hm (Finset.mem_univ w)).elim
        · intro r _ hrq
          refine Finset.sum_eq_zero fun x _ => by simp [hrq]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      rw [hDiagR] at h
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte] at hw h
        simp [hw] at h
        exact h.symm
      · simp only [hj, ↓reduceIte] at hw h
        simpa [hw] using h
    simp only [compressedEffect]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [hEntry q p, mul_zero]
  by_cases hj : j ∈ S
  · exact hvNz (hEval v (by simpa [hj] using hv1))
  · exact huNz (hEval u (by simpa [hj] using hu0))

end CrossOrderCollisionNecessity

/-! ## Section 4: Universal 2-Round Gauge-Real `H` Exact PPT Closure for `V2.V.ROWS.Q.1C` -/

section TwoRoundGaugeRealPPT1C

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A bus matrix `H` is *gauge-real* if there exists a diagonal unitary phase vector `φ`
(`|φ i| = 1`) such that `star (φ i) * H i j * φ j = H j i` (holds for every real-symmetric,
single-edge, and tree/forest Hermitian `H`). -/
def IsGaugeReal1C (H : BusMat B) : Prop :=
  ∃ φ : Label B → ℂ, (∀ i, star (φ i) * φ i = 1) ∧
    ∀ i j, star (φ i) * H i j * φ j = H j i

private def gaugeTranspose1C (φ : Label B → ℂ) (X : BusMat B) : BusMat B :=
  fun i j => φ i * X j i * star (φ j)

private def siteBSlice1C (ω : Matter) (a₁ a₂ : Qubit) : QMat :=
  fun b₁ b₂ => ω (a₁, b₁) (a₂, b₂)

private def partialTransposeA1C (M : Matter) : Matter :=
  fun i j => M (j.1, i.2) (i.1, j.2)

private lemma sub_gaugeTranspose_mem_kernel1C (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (φ : Label B → ℂ) (hφUnit : ∀ i, star (φ i) * φ i = 1)
    (hφH : ∀ i j, star (φ i) * H i j * φ j = H j i)
    (X : BusMat B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (X - gaugeTranspose1C φ X) := by
  rw [hKern]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Matrix.sub_apply, gaugeTranspose1C]
    have h1 : φ i * star (φ i) = 1 := by rw [mul_comm]; exact hφUnit i
    calc X i i - φ i * X i i * star (φ i)
        = X i i - (φ i * star (φ i)) * X i i := by ring
      _ = 0 := by rw [h1, one_mul, sub_self]
  · rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gaugeTranspose1C]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc H i j * X j i
        = (star (φ j) * H j i * φ i) * X j i := by rw [hφH j i]
      _ = H j i * (φ i * X j i * star (φ j)) := by ring

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_localLiftB_apply1C (V : LocalGate B) (ω : Matter) (X : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) :
    partialTraceRight (localLiftB V * (ω ⊗ₖ X) * (localLiftB V)ᴴ) (a₁, b₁) (a₂, b₂) =
      ∑ r : Label B, (V * (siteBSlice1C ω a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) := by
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, siteBSlice1C]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hL (p_a p_b : Qubit) (m : Label B) :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ i : Label B,
        ((if a₁ = x_a then (1 : ℂ) else 0) * V (b₁, r) (x_b, i)) *
          (ω (x_a, x_b) (p_a, p_b) * X i m)) =
      ∑ x_b : Qubit, ∑ i : Label B,
        V (b₁, r) (x_b, i) * (ω (a₁, x_b) (p_a, p_b) * X i m) := by
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
    · intro x_a _ hxa; refine Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hxa]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  simp_rw [hL]
  rw [Finset.sum_eq_single a₂]
  · simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
  · intro p_a _ hpa; refine Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hpa]
  · intro hm; exact (hm (Finset.mem_univ a₂)).elim

private lemma localLiftB_slice_gaugeTranspose_eq1C (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (φ : Label B → ℂ) (hφUnit : ∀ i, star (φ i) * φ i = 1)
    (hφH : ∀ i j, star (φ i) * H i j * φ j = H j i)
    (V : LocalGate B) (hV : localLiftB V ∈ ctx.G)
    (a₁ b₁ a₂ b₂ : Qubit) (X : BusMat B) :
    ∑ r : Label B, (V * (siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) =
      ∑ r : Label B, (V * (siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose1C φ X) * Vᴴ)
        (b₁, r) (b₂, r) := by
  have hAnn := (ctx.hAnn (localLiftB V) hV (X - gaugeTranspose1C φ X)
    (sub_gaugeTranspose_mem_kernel1C ctx H hKern φ hφUnit hφH X)).1
  have hEntry := congrFun (congrFun hAnn (a₁, b₁)) (a₂, b₂)
  rw [partialTraceRight_localLiftB_apply1C] at hEntry
  simp only [Matrix.zero_apply] at hEntry
  have hSub (r : Label B) :
      (V * (siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ (X - gaugeTranspose1C φ X)) * Vᴴ) (b₁, r) (b₂, r) =
      (V * (siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) -
      (V * (siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose1C φ X) * Vᴴ) (b₁, r) (b₂, r) := by
    have hK : siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ (X - gaugeTranspose1C φ X) =
        siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ X -
        siteBSlice1C ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose1C φ X := by
      ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp_rw [hSub, Finset.sum_sub_distrib] at hEntry
  exact sub_eq_zero.mp hEntry

private lemma posSemidef_transpose1C {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    have h := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · have hNN := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star v)
    have hEq : star v ⬝ᵥ Mᵀ *ᵥ v = star (star v) ⬝ᵥ M *ᵥ (star v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hEq]; exact hNN

omit [DecidableEq B] [Nonempty B] in
private lemma partialTraceRight_twoRound_AB_apply1C (U V : LocalGate B) (ω : Matter) (ρ : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) :
    partialTraceRight ((localLiftB V * localLiftA U) * (ω ⊗ₖ ρ) * (localLiftB V * localLiftA U)ᴴ)
        (a₁, b₁) (a₂, b₂) =
      ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ r : Label B,
        (V * (siteBSlice1C ω c₁ c₂ ⊗ₖ
          (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j)))) * Vᴴ)
          (b₁, r) (b₂, r) := by
  have hAssoc : (localLiftB V * localLiftA U) * (ω ⊗ₖ ρ) * (localLiftB V * localLiftA U)ᴴ =
      localLiftB V * (localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ) * (localLiftB V)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  let S : Gate B := localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ
  have hS (x₁ y₁ x₂ y₂ : Qubit) (m₁ m₂ : Label B) :
      S ((x₁, y₁), m₁) ((x₂, y₂), m₂) =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit,
          ω (c₁, y₁) (c₂, y₂) *
            (∑ i : Label B, ∑ j : Label B,
              U (x₁, m₁) (c₁, i) * ρ i j * star (U (x₂, m₂) (c₂, j))) := by
    simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      HeadlineShadowGQFTExclusion.localLiftA_apply]
    have hL (c₂ y₂' : Qubit) (j : Label B) :
        (∑ c₁ : Qubit, ∑ y₁' : Qubit, ∑ i : Label B,
          ((if y₁ = y₁' then (1 : ℂ) else 0) * U (x₁, m₁) (c₁, i)) *
            (ω (c₁, y₁') (c₂, y₂') * ρ i j)) =
        ∑ c₁ : Qubit, ∑ i : Label B,
          U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂') * ρ i j) := by
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_eq_single y₁]
      · refine Finset.sum_congr rfl fun _ _ => by simp
      · intro y₁' _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ y₁)).elim
    simp_rw [hL]
    have hR (c₂ : Qubit) :
        (∑ y₂' : Qubit, ∑ j : Label B,
          (∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂') * ρ i j)) *
            star ((if y₂ = y₂' then (1 : ℂ) else 0) * U (x₂, m₂) (c₂, j))) =
        ∑ j : Label B,
          (∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j)) *
            star (U (x₂, m₂) (c₂, j)) := by
      rw [Finset.sum_eq_single y₂]
      · refine Finset.sum_congr rfl fun _ _ => by simp
      · intro y₂' _ hy; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ y₂)).elim
    simp_rw [hR, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ c₂, ∑ c₁, ∑ i, U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j))
          = ∑ j, ∑ c₁, ∑ c₂, ∑ i, U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₁, ∑ j, ∑ c₂, ∑ i, U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) :=
            Finset.sum_comm
      _ = ∑ c₁, ∑ c₂, ∑ j, ∑ i, U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c₁, ∑ c₂, ∑ i, ∑ j, ω (c₁, y₁) (c₂, y₂) * (U (x₁, m₁) (c₁, i) * ρ i j * star (U (x₂, m₂) (c₂, j))) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change partialTraceRight (localLiftB V * S * (localLiftB V)ᴴ) (a₁, b₁) (a₂, b₂) = _
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hEachR (r : Label B) :
      (∑ x : Whole (Label B),
        (∑ y : Whole (Label B), localLiftB V ((a₁, b₁), r) y * S y x) *
          star (localLiftB V ((a₂, b₂), r) x)) =
      ∑ c₁ : Qubit, ∑ c₂ : Qubit,
        (V * (siteBSlice1C ω c₁ c₂ ⊗ₖ
          (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j)))) * Vᴴ)
          (b₁, r) (b₂, r) := by
    simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      HeadlineShadowGQFTExclusion.localLiftB_apply]
    have hL2 (x₂ y₂ : Qubit) (m₂ : Label B) :
        (∑ x₁ : Qubit, ∑ y₁ : Qubit, ∑ m₁ : Label B,
          ((if a₁ = x₁ then (1 : ℂ) else 0) * V (b₁, r) (y₁, m₁)) * S ((x₁, y₁), m₁) ((x₂, y₂), m₂)) =
        ∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((x₂, y₂), m₂) := by
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
      · intro x₁ _ hx; refine Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    simp_rw [hL2]
    rw [Finset.sum_eq_single a₂]
    · simp only [↓reduceIte, one_mul]
      let Kmat : Qubit → Qubit → BusMat B := fun c₁ c₂ =>
        Matrix.of fun m₁ m₂ : Label B =>
          ∑ i : Label B, ∑ j : Label B,
            U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j))
      have hRHS_rw (c₁ c₂ : Qubit) :
          (V * (siteBSlice1C ω c₁ c₂ ⊗ₖ Kmat c₁ c₂) * Vᴴ) (b₁, r) (b₂, r) =
          ∑ y₂ : Qubit, ∑ m₂ : Label B, ∑ y₁ : Qubit, ∑ m₁ : Label B,
            V (b₁, r) (y₁, m₁) * (ω (c₁, y₁) (c₂, y₂) * Kmat c₁ c₂ m₁ m₂) *
              star (V (b₂, r) (y₂, m₂)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          siteBSlice1C, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_mul]
      change (∑ y₂ : Qubit, ∑ m₂ : Label B,
          (∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((a₂, y₂), m₂)) *
            star (V (b₂, r) (y₂, m₂))) =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit, (V * (siteBSlice1C ω c₁ c₂ ⊗ₖ Kmat c₁ c₂) * Vᴴ) (b₁, r) (b₂, r)
      simp_rw [hRHS_rw]
      have hLHS_rw :
          (∑ y₂ : Qubit, ∑ m₂ : Label B,
            (∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((a₂, y₂), m₂)) *
              star (V (b₂, r) (y₂, m₂))) =
          ∑ y₂ : Qubit, ∑ m₂ : Label B, ∑ y₁ : Qubit, ∑ m₁ : Label B,
            ∑ c₁ : Qubit, ∑ c₂ : Qubit,
              V (b₁, r) (y₁, m₁) * (ω (c₁, y₁) (c₂, y₂) * Kmat c₁ c₂ m₁ m₂) *
                star (V (b₂, r) (y₂, m₂)) := by
        refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
        rw [hS a₁ y₁ a₂ y₂ m₁ m₂]
        simp only [Kmat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hLHS_rw]
      -- Swap `c₁, c₂` to the outside of `y₂, m₂, y₁, m₁`:
      calc
        ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₁, ∑ c₂,
            V (b₁, r) (y₁, m₁) * (ω (c₁, y₁) (c₂, y₂) * Kmat c₁ c₂ m₁ m₂) * star (V (b₂, r) (y₂, m₂))
            = ∑ y₂, ∑ m₂, ∑ y₁, ∑ c₁, ∑ m₁, ∑ c₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y₂, ∑ m₂, ∑ c₁, ∑ y₁, ∑ m₁, ∑ c₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y₂, ∑ c₁, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₂, _ := Finset.sum_comm
        _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ y₁, ∑ c₂, ∑ m₁, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ c₂, ∑ y₁, ∑ m₁, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₁, ∑ y₂, ∑ c₂, ∑ m₂, ∑ y₁, ∑ m₁, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₁, ∑ c₂, ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · intro x₂ _ hx; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ a₂)).elim
  simp_rw [hEachR]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Exact PPT for 2-round `AB` local circuit (`localLiftB V * localLiftA U`) with gauge-real `H`
on any product state `ω = σ ⊗ₖ τ` (`σ, τ ⪰ 0`). -/
theorem twoRound_AB_gaugeReal_ppt (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal1C H)
    (U V : LocalGate B) (hT : ctx.T = localLiftB V * localLiftA U)
    (hV : localLiftB V ∈ ctx.G) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨φ, hφUnit, hφH⟩ := hGR
  let U' : LocalGate B := fun x y => φ x.2 * star (U x y)
  have hPTA_ω : partialTransposeA1C ctx.ω.matrix = σᵀ ⊗ₖ τ := by
    rw [hω]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  have hIdentity :
      partialTransposeA1C (terminalMatter ctx ρ.matrix) =
        partialTraceRight ((localLiftB V * localLiftA U') *
          (partialTransposeA1C ctx.ω.matrix ⊗ₖ ρ.matrixᵀ) *
          (localLiftB V * localLiftA U')ᴴ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [partialTransposeA1C, terminalMatter, hT,
      partialTraceRight_twoRound_AB_apply1C U V ctx.ω.matrix ρ.matrix a₂ b₁ a₁ b₂,
      partialTraceRight_twoRound_AB_apply1C U' V (partialTransposeA1C ctx.ω.matrix) ρ.matrixᵀ a₁ b₁ a₂ b₂]
    have hStep (c₁ c₂ : Qubit) :
        (∑ r : Label B,
          (V * (siteBSlice1C ctx.ω.matrix c₁ c₂ ⊗ₖ
            (Matrix.of fun m₁ m₂ : Label B =>
              ∑ i : Label B, ∑ j : Label B,
                U (a₂, m₁) (c₁, i) * ρ.matrix i j * star (U (a₁, m₂) (c₂, j)))) * Vᴴ)
            (b₁, r) (b₂, r)) =
        ∑ r : Label B,
          (V * (siteBSlice1C (partialTransposeA1C ctx.ω.matrix) c₂ c₁ ⊗ₖ
            (Matrix.of fun m₁ m₂ : Label B =>
              ∑ i : Label B, ∑ j : Label B,
                U' (a₁, m₁) (c₂, i) * (ρ.matrixᵀ) i j * star (U' (a₂, m₂) (c₁, j)))) * Vᴴ)
            (b₁, r) (b₂, r) := by
      rw [localLiftB_slice_gaugeTranspose_eq1C ctx H hKern φ hφUnit hφH V hV c₁ b₁ c₂ b₂]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hSliceEq : siteBSlice1C ctx.ω.matrix c₁ c₂ =
          siteBSlice1C (partialTransposeA1C ctx.ω.matrix) c₂ c₁ := by ext x y; rfl
      have hBusEq :
          gaugeTranspose1C φ (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₂, m₁) (c₁, i) * ρ.matrix i j * star (U (a₁, m₂) (c₂, j))) =
          Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U' (a₁, m₁) (c₂, i) * (ρ.matrixᵀ) i j * star (U' (a₂, m₂) (c₁, j)) := by
        ext m₁ m₂
        simp only [gaugeTranspose1C, Matrix.of_apply, Matrix.transpose_apply, U', star_mul',
          star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hSliceEq, hBusEq]
    simp_rw [hStep]
    exact Finset.sum_comm
  have hPTA_PSD : (partialTransposeA1C (terminalMatter ctx ρ.matrix)).PosSemidef := by
    rw [hIdentity, hPTA_ω]
    exact partialTraceRight_positive _
      (((posSemidef_transpose1C hσ).kronecker hτ).kronecker
        (posSemidef_transpose1C ρ.positive) |>.mul_mul_conjTranspose_same _)
  have hPT_eq : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
      (partialTransposeA1C (terminalMatter ctx ρ.matrix))ᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  rw [hPT_eq]
  exact posSemidef_transpose1C hPTA_PSD

/-- Mirror exact PPT for 2-round `BA` local circuit (`localLiftA U * localLiftB V`) via `ctx.swap`. -/
theorem twoRound_BA_gaugeReal_ppt (ctx : QuantumContext B)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal1C H)
    (U V : LocalGate B) (hT : ctx.T = localLiftA U * localLiftB V)
    (hU : localLiftA U ∈ ctx.G) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hωSwap : ctx.swap.ω.matrix = τ ⊗ₖ σ := by
    change swapPathMatrix ctx.ω.matrix = τ ⊗ₖ σ
    rw [hω]; ext ⟨a, b⟩ ⟨c, d⟩; simp [swapPathMatrix, Matrix.kroneckerMap_apply, mul_comm]
  have hSwapWholeA (M : LocalGate B) : swapWholeMatrix (localLiftA M) = localLiftB M := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, localLiftA_apply, localLiftB_apply]
  have hSwapWholeB (M : LocalGate B) : swapWholeMatrix (localLiftB M) = localLiftA M := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, localLiftA_apply, localLiftB_apply]
  have hSwapMul (X Y : Gate B) : swapWholeMatrix (X * Y) = swapWholeMatrix X * swapWholeMatrix Y := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp only [swapWholeMatrix, swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.mul_apply,
      Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_comm]
  have hSwapAdj (X : Gate B) : (swapWholeMatrix X)ᴴ = swapWholeMatrix Xᴴ := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    rfl
  have hSwapKron (A : Matter) (C : BusMat B) :
      swapWholeMatrix (A ⊗ₖ C) = swapPathMatrix A ⊗ₖ C := rfl
  have hSwapPT (Y : Gate B) :
      partialTraceRight (swapWholeMatrix Y) = swapPathMatrix (partialTraceRight Y) := rfl
  have hTSwap : ctx.swap.T = localLiftB U * localLiftA V := by
    change swapWholeMatrix ctx.T = _
    rw [hT, hSwapMul, hSwapWholeA, hSwapWholeB]
  have hUSwap : localLiftB U ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB U) ∈ ctx.G
    rwa [hSwapWholeB]
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
    intro X
    have hEffEq (j : Label B) :
        compressedEffect ctx.swap.ω.matrix ctx.swap.T j = compressedEffect ctx.ω.matrix ctx.T j := by
      have hMid : ctx.swap.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.swap.T =
          swapWholeMatrix (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) := by
        have h1 : swapPathMatrix (1 : Matter) = 1 := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp [swapPathMatrix, Matrix.one_apply, Prod.mk.injEq, and_comm]
        change (swapWholeMatrix ctx.T)ᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) *
            swapWholeMatrix ctx.T = _
        rw [hSwapAdj, hSwapMul, hSwapMul, hSwapKron, h1]
      ext u v
      simp only [compressedEffect, hMid]
      change ∑ p : Path, ∑ q : Path,
          swapPathMatrix ctx.ω.matrix p q *
            swapWholeMatrix (ctx.Tᴴ * ((1 : Matter) ⊗ₖ Matrix.single j j (1 : ℂ)) * ctx.T) (q, u) (p, v) = _
      simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), swapPathMatrix, swapWholeMatrix,
        swapWholeEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
    have hIff : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      simp only [InQuantumShadowKernel, hEffEq]
    exact hIff.trans (hKern X)
  have hSwapPPT := twoRound_AB_gaugeReal_ppt ctx.swap τ σ hτ hσ hωSwap H hKernSwap hGR V U hTSwap hUSwap ρ
  -- `terminalMatter ctx.swap ρ = swapPathMatrix (terminalMatter ctx ρ)`, and PT commutes with swap + transpose:
  have hTermSwap : terminalMatter ctx.swap ρ.matrix = swapPathMatrix (terminalMatter ctx ρ.matrix) := by
    change partialTraceRight (swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ ρ.matrix) *
      (swapWholeMatrix ctx.T)ᴴ) = swapPathMatrix (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ))
    rw [hSwapAdj, ← hSwapKron, ← hSwapMul, ← hSwapMul, hSwapPT]
  rw [hTermSwap] at hSwapPPT
  -- `Classification.partialTranspose (swapPathMatrix M) = swapPathMatrix ((Classification.partialTranspose M)ᵀ)`:
  let S : Matter := Matrix.of fun p q : Path => if p = (q.2, q.1) then (1 : ℂ) else 0
  have hPT_conj :
      Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
        (S * Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix)) * Sᴴ)ᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, S,
      Matrix.of_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single b₂]
        · rw [Finset.sum_eq_single a₂]
          · simp [Classification.partialTranspose, swapPathMatrix]
          · intro x _ hx; simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ a₂)).elim
        · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · intro x _ hx; simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun x _ => by simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  rw [hPT_conj]
  exact posSemidef_transpose1C (hSwapPPT.mul_mul_conjTranspose_same S)

omit [Nonempty B] in
/-- Collapse a pure-siteA list of local letters into a single `localLiftA U`. -/
private lemma localCircuit_all_siteA (l : List (LocalLetter B))
    (hAll : ∀ x ∈ l, ∃ U, x = .siteA U) :
    ∃ U : LocalGate B, localCircuit l = localLiftA U := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;>
      simp [localCircuit, localLiftA_apply, Matrix.one_apply, ha, hb, hr]
  | cons x xs ih =>
    obtain ⟨U, rfl⟩ := hAll x (List.mem_cons_self ..)
    obtain ⟨V, hV⟩ := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    refine ⟨V * U, ?_⟩
    change localCircuit xs * localLiftA U = localLiftA (V * U)
    rw [hV]
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply]
    have hMid (c : Qubit) :
        (∑ d : Qubit, ∑ r : Label B,
          ((if b₁ = d then (1 : ℂ) else 0) * V (a₁, r₁) (c, r)) *
            ((if d = b₂ then (1 : ℂ) else 0) * U (c, r) (a₂, r₂))) =
        (if b₁ = b₂ then (1 : ℂ) else 0) * ∑ r : Label B, V (a₁, r₁) (c, r) * U (c, r) (a₂, r₂) := by
      rw [Finset.sum_eq_single b₁]
      · by_cases hb : b₁ = b₂
        · subst hb; simp
        · simp [hb]
      · intro d _ hd; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hd]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    simp_rw [hMid, ← Finset.mul_sum]
    congr 1
    simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]

omit [Nonempty B] in
private lemma localCircuit_all_siteB (l : List (LocalLetter B))
    (hAll : ∀ x ∈ l, ∃ V, x = .siteB V) :
    ∃ V : LocalGate B, localCircuit l = localLiftB V := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;>
      simp [localCircuit, localLiftB_apply, Matrix.one_apply, ha, hb, hr]
  | cons x xs ih =>
    obtain ⟨U, rfl⟩ := hAll x (List.mem_cons_self ..)
    obtain ⟨V, hV⟩ := ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    refine ⟨V * U, ?_⟩
    change localCircuit xs * localLiftB U = localLiftB (V * U)
    rw [hV]
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftB_apply]
    rw [Finset.sum_eq_single a₁]
    · by_cases ha : a₁ = a₂
      · subst ha; simp [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
      · simp [ha]
    · intro c _ hc; refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim

private lemma localCircuit_mem_G (ctx : QuantumContext B) (l : List (LocalLetter B))
    (hl : ∀ x ∈ l, x.toMatrix ∈ ctx.G) :
    localCircuit l ∈ ctx.G := by
  induction l with
  | nil =>
    have h1 : localCircuit ([] : List (LocalLetter B)) = ctx.Tᴴ * ctx.T :=
      (ctx.hG_unit _ ctx.hT_mem).1.symm
    rw [h1]
    exact ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ ctx.hT_mem
  | cons x xs ih =>
    change localCircuit xs * x.toMatrix ∈ ctx.G
    exact ctx.hG_mul _ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
      (hl x (List.mem_cons_self ..))

/-- **UNIVERSAL THEOREM 4 (`twoRound_gaugeReal_not_gie`):**
For EVERY `rest > 0`, EVERY faithful mixed–mixed `1C` model, EVERY gauge-real `H` (including every
single-edge, real-symmetric, or tree/forest `H`), and EVERY 2-round local circuit
`wordLetters = l₁ ++ l₂` (one `.siteA` run and one `.siteB` run, in either order), the native
output is exact PPT, discharging `¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)`. -/
theorem twoRound_gaugeReal_not_gie
    (m : ConcreteSemantics.Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Label (Fin rest)) [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (wordLetters : List (LocalLetter (Fin rest)))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordEq : localCircuit wordLetters = ctx.T)
    (σ τ : QMat) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : BusMat (Fin rest))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal1C H)
    (l₁ l₂ : List (LocalLetter (Fin rest))) (hSplit : wordLetters = l₁ ++ l₂)
    (hSites : ((∀ l ∈ l₁, ∃ V, l = .siteB V) ∧ (∀ l ∈ l₂, ∃ U, l = .siteA U)) ∨
              ((∀ l ∈ l₁, ∃ U, l = .siteA U) ∧ (∀ l ∈ l₂, ∃ V, l = .siteB V)))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hl₁ : ∀ l ∈ l₁, l.toMatrix ∈ ctx.G := fun l hl =>
    hWordMem l (hSplit ▸ List.mem_append_left l₂ hl)
  have hl₂ : ∀ l ∈ l₂, l.toMatrix ∈ ctx.G := fun l hl =>
    hWordMem l (hSplit ▸ List.mem_append_right l₁ hl)
  have hPPT : (Classification.partialTranspose (terminalMatter ctx (m.point.mediator.reindex e).matrix)).PosSemidef := by
    rcases hSites with ⟨hB₁, hA₂⟩ | ⟨hA₁, hB₂⟩
    · obtain ⟨V, hV⟩ := localCircuit_all_siteB l₁ hB₁
      obtain ⟨U, hU⟩ := localCircuit_all_siteA l₂ hA₂
      have hT : ctx.T = localLiftA U * localLiftB V := by
        rw [← hWordEq, hSplit, HeadlineShadowGQFTExclusion.localCircuit_append, hU, hV]
      have hUmem : localLiftA U ∈ ctx.G := hU ▸ localCircuit_mem_G ctx l₂ hl₂
      exact twoRound_BA_gaugeReal_ppt ctx σ τ hσ hτ hω H hKer hGR U V hT hUmem
        (m.point.mediator.reindex e)
    · obtain ⟨U, hU⟩ := localCircuit_all_siteA l₁ hA₁
      obtain ⟨V, hV⟩ := localCircuit_all_siteB l₂ hB₂
      have hT : ctx.T = localLiftB V * localLiftA U := by
        rw [← hWordEq, hSplit, HeadlineShadowGQFTExclusion.localCircuit_append, hV, hU]
      have hVmem : localLiftB V ∈ ctx.G := hV ▸ localCircuit_mem_G ctx l₂ hl₂
      exact twoRound_AB_gaugeReal_ppt ctx σ τ hσ hτ hω H hKer hGR U V hT hVmem
        (m.point.mediator.reindex e)
  exact not_gie_of_ppt_return m (hOut ▸ hPPT)

end TwoRoundGaugeRealPPT1C

/-! ## Section 5: Exact `ℚ` Single-Letter Cross-Order Collision Obstruction (`U_A` on `B = Fin 2`) -/

section SingleLetterCollisionObstruction

private abbrev L2 := Qubit × Fin 2
private abbrev W2 := Whole L2
private abbrev B2Q := Matrix L2 L2 ℚ
private abbrev G2Q := Matrix W2 W2 ℚ
private abbrev M2Q := Matrix Path Path ℚ
private abbrev LGate2Q := Matrix (Qubit × L2) (Qubit × L2) ℚ

private def castQ {I J : Type} (M : Matrix I J ℚ) : CMatrix I J := M.map (Rat.castHom ℂ)

private def l2Idx (i : L2) : Fin 4 :=
  match i with
  | (0, 0) => 0
  | (0, 1) => 1
  | (1, 0) => 2
  | (1, 1) => 3

private def vpQ : L2 → ℚ := fun i =>
  match l2Idx i with | 0 => 3 / 5 | 1 => 4 / 5 | _ => 0

private def vmQ : L2 → ℚ := fun i =>
  match l2Idx i with | 0 => 4 / 5 | 1 => -3 / 5 | _ => 0

private def e2Q : L2 → ℚ := fun i => if l2Idx i = 2 then 1 else 0
private def e3Q : L2 → ℚ := fun i => if l2Idx i = 3 then 1 else 0

private def pauliXQ : Matrix Qubit Qubit ℚ := !![0, 1; 1, 0]
private def pauliZQ : Matrix Qubit Qubit ℚ := !![1, 0; 0, -1]
private def eye2Q : Matrix Qubit Qubit ℚ := !![1, 0; 0, 1]

private def sigQ : Matrix Qubit Qubit ℚ := !![4 / 5, 0; 0, 1 / 5]
private def tauQ : Matrix Qubit Qubit ℚ := !![3 / 5, 0; 0, 2 / 5]
private def omegaQ : M2Q := sigQ ⊗ₖ tauQ

/-- The `8 × 8` rational local gate `U_A = I ⊗ |v_+⟩⟨v_+| + X ⊗ (|v_-⟩⟨2| + |2⟩⟨v_-|) + I ⊗ |3⟩⟨3|`. -/
private def uaLocQ : LGate2Q := fun x y =>
  eye2Q x.1 y.1 * (vpQ x.2 * vpQ y.2 + e3Q x.2 * e3Q y.2) +
  pauliXQ x.1 y.1 * (vmQ x.2 * e2Q y.2 + e2Q x.2 * vmQ y.2)

private def liftAQ (U : LGate2Q) : G2Q := fun x y =>
  (if x.1.2 = y.1.2 then 1 else 0) * U (x.1.1, x.2) (y.1.1, y.2)

private def liftBQ (U : LGate2Q) : G2Q := fun x y =>
  (if x.1.1 = y.1.1 then 1 else 0) * U (x.1.2, x.2) (y.1.2, y.2)

private def daLocQ : LGate2Q := fun x y =>
  (if x.2 = y.2 then (if x.2.1 = 0 then pauliZQ x.1 y.1 else pauliXQ x.1 y.1) else 0)

private def uaQ : G2Q := liftAQ uaLocQ
private def ubQ : G2Q := liftBQ uaLocQ
private def daQ : G2Q := liftAQ daLocQ
private def dbQ : G2Q := liftBQ daLocQ
private def dQ : G2Q := daQ * dbQ

private def omegaDiagQ : Path → ℚ := fun p => sigQ p.1 p.1 * tauQ p.2 p.2

private lemma omegaQ_eq_diag (p q : Path) :
    omegaQ p q = if p = q then omegaDiagQ p else 0 := by
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [omegaQ, omegaDiagQ, sigQ, tauQ, Matrix.kroneckerMap_apply]

/-- The `4 × 4` symmetric orthogonal bus change-of-basis matrix `Bchg = [v_+, v_-, e_2, e_3]`. -/
private def bChgQ : B2Q := fun i j =>
  match l2Idx i, l2Idx j with
  | 0, 0 => 3 / 5
  | 0, 1 => 4 / 5
  | 1, 0 => 4 / 5
  | 1, 1 => -3 / 5
  | 2, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

private def bFullQ : G2Q := (1 : M2Q) ⊗ₖ bChgQ

/-- Direct 4-term sum over `L2 = Qubit × Fin 2` (zero `Finset` overhead in `decide +kernel`!). -/
private def sumL2Q (f : L2 → ℚ) : ℚ :=
  f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)

private lemma sumL2Q_eq (f : L2 → ℚ) : ∑ r : L2, f r = sumL2Q f := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, sumL2Q]
  ring

/-- Direct 4-term sum over `Path = Qubit × Qubit` (zero `Finset` overhead in `decide +kernel`!). -/
private def sumPathQ (f : Path → ℚ) : ℚ :=
  f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)

private lemma sumPathQ_eq (f : Path → ℚ) : ∑ p : Path, f p = sumPathQ f := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, sumPathQ]
  ring

private lemma bChgQ_symm : bChgQᵀ = bChgQ := by
  ext i j; revert i j; decide +kernel

private lemma bChgQ_sq : bChgQ * bChgQ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, sumL2Q_eq]
  revert i j; decide +kernel

private lemma bFullQ_symm : bFullQᵀ = bFullQ := by
  ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
  simp only [bFullQ, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hB := congrFun (congrFun bChgQ_symm r₁) r₂
  simp only [Matrix.transpose_apply] at hB
  by_cases hp : p₁ = p₂
  · subst hp; simp [hB]
  · simp [hp, Ne.symm hp]

private lemma bFullQ_sq : bFullQ * bFullQ = 1 := by
  rw [bFullQ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, bChgQ_sq]
  ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
  by_cases hp : p₁ = p₂ <;> by_cases hr : r₁ = r₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hp, hr]

/-- Fast signed permutation representation on `W2 = Path × L2` (`O(16)` group operations!). -/
private structure SignedPerm where
  perm : W2 → W2
  sgn : W2 → ℚ

private def spId : SignedPerm := ⟨id, fun _ => 1⟩

private def spComp (p q : SignedPerm) : SignedPerm :=
  ⟨fun x => q.perm (p.perm x), fun x => p.sgn x * q.sgn (p.perm x)⟩

private def spMat (p : SignedPerm) : G2Q :=
  fun x y => if y = p.perm x then p.sgn x else 0

private lemma spMat_id : spMat spId = 1 := by
  ext x y
  simp only [spMat, spId, id_eq, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma spMat_mul (p q : SignedPerm) : spMat p * spMat q = spMat (spComp p q) := by
  ext x z
  simp only [Matrix.mul_apply, spMat, spComp]
  rw [Finset.sum_eq_single (p.perm x)]
  · by_cases hz : z = q.perm (p.perm x) <;> simp [hz]
  · intro y _ hy; simp [hy]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma spMat_transpose (p q : SignedPerm)
    (hqp : ∀ x, q.perm (p.perm x) = x) (hpq : ∀ x, p.perm (q.perm x) = x)
    (hs : ∀ x, q.sgn (p.perm x) = p.sgn x) :
    (spMat p)ᵀ = spMat q := by
  ext x y
  simp only [Matrix.transpose_apply, spMat]
  by_cases h : x = p.perm y
  · have hy : y = q.perm x := by rw [h, hqp]
    have hsg : p.sgn y = q.sgn x := by rw [h, hs]
    rw [if_pos h, if_pos hy, hsg]
  · have hy : y ≠ q.perm x := fun h' => h (by rw [h', hpq])
    rw [if_neg h, if_neg hy]

private lemma spMat_eq_of_ext {p q : SignedPerm}
    (hp : ∀ x, p.perm x = q.perm x) (hs : ∀ x, p.sgn x = q.sgn x) :
    spMat p = spMat q := by
  ext x y; simp [spMat, hp x, hs x]

/-- Generators `U_A`, `U_B`, `D` in the `{v_+, v_-, e_2, e_3}` bus eigenbasis (exact signed permutations!). -/
private def uaSP : SignedPerm where
  perm := fun ⟨⟨a, b⟩, r⟩ =>
    match l2Idx r with
    | 1 => ((a + 1, b), (1, 0))
    | 2 => ((a + 1, b), (0, 1))
    | _ => ((a, b), r)
  sgn := fun _ => 1

private def ubSP : SignedPerm where
  perm := fun ⟨⟨a, b⟩, r⟩ =>
    match l2Idx r with
    | 1 => ((a, b + 1), (1, 0))
    | 2 => ((a, b + 1), (0, 1))
    | _ => ((a, b), r)
  sgn := fun _ => 1

private def dSP : SignedPerm where
  perm := fun ⟨⟨a, b⟩, r⟩ =>
    if r.1 = 0 then ((a, b), r) else ((a + 1, b + 1), r)
  sgn := fun ⟨⟨a, b⟩, r⟩ =>
    if r.1 = 0 then (if a = b then 1 else -1) else 1

private def spGroup16 (k : Fin 16) : SignedPerm :=
  match k.val with
  | 0  => spId
  | 1  => uaSP
  | 2  => ubSP
  | 3  => dSP
  | 4  => spComp ubSP uaSP
  | 5  => spComp dSP uaSP
  | 6  => spComp dSP ubSP
  | 7  => spComp uaSP dSP
  | 8  => spComp ubSP dSP
  | 9  => spComp dSP (spComp ubSP uaSP)
  | 10 => spComp uaSP (spComp dSP uaSP)
  | 11 => spComp ubSP (spComp dSP uaSP)
  | 12 => spComp dSP (spComp uaSP dSP)
  | 13 => spComp dSP (spComp ubSP dSP)
  | 14 => spComp dSP (spComp uaSP (spComp dSP uaSP))
  | _  => spComp dSP (spComp ubSP (spComp dSP uaSP))

/-- Exact 16-element rational group `⟨U_A, U_B, D⟩` on `B = Fin 2` conjugated into the computational basis. -/
private def colGroup16 (k : Fin 16) : G2Q := bFullQ * spMat (spGroup16 k) * bFullQ

private lemma conj_spMat_apply (sp : SignedPerm) (p q : Path) (j u : L2) :
    (bFullQ * spMat sp * bFullQ) (p, j) (q, u) =
      ∑ r : L2, bChgQ j r * sp.sgn (p, r) *
        (if (sp.perm (p, r)).1 = q then bChgQ (sp.perm (p, r)).2 u else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path), bFullQ,
    Matrix.kroneckerMap_apply, Matrix.one_apply, spMat]
  have hL (x : Path) (m : L2) :
      (∑ p' : Path, ∑ r : L2,
        ((if p = p' then (1 : ℚ) else 0) * bChgQ j r) *
          (if (x, m) = sp.perm (p', r) then sp.sgn (p', r) else 0)) =
      ∑ r : L2, bChgQ j r * (if (x, m) = sp.perm (p, r) then sp.sgn (p, r) else 0) := by
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun r _ => by simp
    · intro p' _ hp'; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hp']
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  simp_rw [hL]
  rw [Finset.sum_eq_single q]
  · simp only [↓reduceIte, one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hq : (sp.perm (p, r)).1 = q
    · rw [Finset.sum_eq_single (sp.perm (p, r)).2]
      · have heq : (q, (sp.perm (p, r)).2) = sp.perm (p, r) := by
          cases hsp : sp.perm (p, r) with
          | mk a b => simp only [hsp] at hq ⊢; exact Prod.ext hq.symm rfl
        simp [hq, heq]
      · intro m _ hm
        have hne : (q, m) ≠ sp.perm (p, r) := fun h => hm (congrArg Prod.snd h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [hq, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : (q, m) ≠ sp.perm (p, r) := fun h => hq (congrArg Prod.fst h).symm
      simp [hne]
  · intro x _ hx; refine Finset.sum_eq_zero fun m _ => by simp [hx]
  · intro hm; exact (hm (Finset.mem_univ q)).elim

private lemma dQ_apply (a₁ b₁ a₂ b₂ : Qubit) (r₁ r₂ : L2) :
    dQ ((a₁, b₁), r₁) ((a₂, b₂), r₂) =
      if r₁ = r₂ then
        (if r₁.1 = 0 then pauliZQ a₁ a₂ * pauliZQ b₁ b₂ else pauliXQ a₁ a₂ * pauliXQ b₁ b₂)
      else 0 := by
  simp only [dQ, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), daQ, dbQ, liftAQ, liftBQ, daLocQ]
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single r₁.1]
      · rw [Finset.sum_eq_single r₁.2]
        · rcases r₁ with ⟨q₁, c₁⟩
          by_cases hr : (q₁, c₁) = r₂
          · subst hr; by_cases h0 : q₁ = 0 <;> simp [h0]
          · simp [hr]
        · intro c _ hc
          have hne : r₁ ≠ (r₁.1, c) := fun h => hc (congrArg Prod.snd h).symm
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro q _ hq
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : r₁ ≠ (q, c) := fun h => hq (congrArg Prod.fst h).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hx
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma uaQ_eq_conj : uaQ = colGroup16 1 := by
  ext ⟨p, j⟩ ⟨q, u⟩
  change uaQ (p, j) (q, u) = (bFullQ * spMat uaSP * bFullQ) (p, j) (q, u)
  rw [conj_spMat_apply, sumL2Q_eq]
  revert p j q u; decide +kernel

private lemma ubQ_eq_conj : ubQ = colGroup16 2 := by
  ext ⟨p, j⟩ ⟨q, u⟩
  change ubQ (p, j) (q, u) = (bFullQ * spMat ubSP * bFullQ) (p, j) (q, u)
  rw [conj_spMat_apply, sumL2Q_eq]
  revert p j q u; decide +kernel

private lemma dQ_eq_conj : dQ = colGroup16 3 := by
  ext ⟨⟨a₁, b₁⟩, j⟩ ⟨⟨a₂, b₂⟩, u⟩
  change dQ ((a₁, b₁), j) ((a₂, b₂), u) = (bFullQ * spMat dSP * bFullQ) ((a₁, b₁), j) ((a₂, b₂), u)
  rw [dQ_apply, conj_spMat_apply, sumL2Q_eq]
  revert a₁ b₁ j a₂ b₂ u; decide +kernel

/-- The 11 basis matrices of `ker(X_{01})` on `B = Fin 2` (`4 × 4` bus matrices). -/
private def ker2BasisQ (t : Fin 11) : B2Q :=
  let pair : L2 × L2 :=
    match t.val with
    | 0  => ((0, 0), (1, 0))
    | 1  => ((0, 0), (1, 1))
    | 2  => ((0, 1), (1, 0))
    | 3  => ((0, 1), (1, 1))
    | 4  => ((1, 0), (0, 0))
    | 5  => ((1, 0), (0, 1))
    | 6  => ((1, 0), (1, 1))
    | 7  => ((1, 1), (0, 0))
    | 8  => ((1, 1), (0, 1))
    | 9  => ((1, 1), (1, 0))
    | _  => ((0, 0), (0, 1))
  if t.val < 10 then
    fun i j => if i = pair.1 ∧ j = pair.2 then 1 else 0
  else
    fun i j => if i = (0, 0) ∧ j = (0, 1) then 1 else if i = (0, 1) ∧ j = (0, 0) then -1 else 0

private def matterQ (W : G2Q) (X : B2Q) : M2Q :=
  let Y := W * (omegaQ ⊗ₖ X) * Wᵀ
  fun p q => ∑ r : L2, Y (p, r) (q, r)

private def popQ (W : G2Q) (X : B2Q) (j : L2) : ℚ :=
  let Y := W * (omegaQ ⊗ₖ X) * Wᵀ
  ∑ p : Path, Y (p, j) (p, j)

private def zOrdQ : G2Q :=
  (1 : M2Q) ⊗ₖ Matrix.diagonal (fun i : L2 => if i.1 = 0 then (1 : ℚ) else -1)

/-- Precomputed rotated kernel basis matrices `Bchg * ker2BasisQ t * Bchg` (at most 2 nonzero entries each!). -/
private def ker2RotQ (t : Fin 11) : B2Q := fun i j =>
  match t.val, l2Idx i, l2Idx j with
  | 0, 0, 2 => 3 / 5
  | 0, 1, 2 => 4 / 5
  | 1, 0, 3 => 3 / 5
  | 1, 1, 3 => 4 / 5
  | 2, 0, 2 => 4 / 5
  | 2, 1, 2 => -3 / 5
  | 3, 0, 3 => 4 / 5
  | 3, 1, 3 => -3 / 5
  | 4, 2, 0 => 3 / 5
  | 4, 2, 1 => 4 / 5
  | 5, 2, 0 => 4 / 5
  | 5, 2, 1 => -3 / 5
  | 6, 2, 3 => 1
  | 7, 3, 0 => 3 / 5
  | 7, 3, 1 => 4 / 5
  | 8, 3, 0 => 4 / 5
  | 8, 3, 1 => -3 / 5
  | 9, 3, 2 => 1
  | 10, 0, 1 => -1
  | 10, 1, 0 => 1
  | _, _, _ => 0

private lemma ker2RotQ_eq : ∀ (t : Fin 11), bChgQ * ker2BasisQ t * bChgQ = ker2RotQ t := by
  intro t; ext i j
  simp only [Matrix.mul_apply, sumL2Q_eq]
  revert t i j; decide +kernel

/-- O(4) exact rotated matter readout for any signed permutation `sp` and rotated probe `Y = Bchg * X * Bchg`. -/
private def fastMatterQ (sp : SignedPerm) (Y : B2Q) (p q : Path) : ℚ :=
  sumL2Q fun r => sp.sgn (p, r) * sp.sgn (q, r) *
    (if (sp.perm (p, r)).1 = (sp.perm (q, r)).1 then
      omegaDiagQ (sp.perm (p, r)).1 * Y (sp.perm (p, r)).2 (sp.perm (q, r)).2
    else 0)

/-- O(16) exact rotated population readout (zero `Finset` overhead in `decide +kernel`!). -/
private def fastPopQ (sp : SignedPerm) (Y : B2Q) (j : L2) : ℚ :=
  let term (p : Path) (b₁ b₂ : Fin 2) : ℚ :=
    let r₁ : L2 := (j.1, b₁)
    let r₂ : L2 := (j.1, b₂)
    bChgQ j r₁ * bChgQ j r₂ * sp.sgn (p, r₁) * sp.sgn (p, r₂) *
      (if (sp.perm (p, r₁)).1 = (sp.perm (p, r₂)).1 then
        omegaDiagQ (sp.perm (p, r₁)).1 * Y (sp.perm (p, r₁)).2 (sp.perm (p, r₂)).2
      else 0)
  sumPathQ fun p => term p 0 0 + term p 0 1 + term p 1 0 + term p 1 1

private lemma bChgQ_eq_zero_of_fst_ne (j r : L2) (h : r.1 ≠ j.1) : bChgQ j r = 0 := by
  rcases j with ⟨qj, bj⟩; rcases r with ⟨qr, br⟩
  fin_cases qj <;> fin_cases bj <;> fin_cases qr <;> fin_cases br <;>
    simp_all [bChgQ, l2Idx]

private lemma spMat_conj_probe_apply (sp : SignedPerm) (Y : B2Q) (p q : Path) (r₁ r₂ : L2) :
    (spMat sp * (omegaQ ⊗ₖ Y) * (spMat sp)ᵀ) (p, r₁) (q, r₂) =
      sp.sgn (p, r₁) * sp.sgn (q, r₂) *
        (if (sp.perm (p, r₁)).1 = (sp.perm (q, r₂)).1 then
          omegaDiagQ (sp.perm (p, r₁)).1 * Y (sp.perm (p, r₁)).2 (sp.perm (q, r₂)).2
        else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, spMat, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single (sp.perm (q, r₂))]
  · rw [Finset.sum_eq_single (sp.perm (p, r₁))]
    · simp only [↓reduceIte, omegaQ_eq_diag]
      by_cases h : (sp.perm (p, r₁)).1 = (sp.perm (q, r₂)).1
      · simp [h]; ring
      · simp [h]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro y _ hy; simp [hy]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma conj_probe_eq (sp : SignedPerm) (X : B2Q) :
    (bFullQ * spMat sp * bFullQ) * (omegaQ ⊗ₖ X) * (bFullQ * spMat sp * bFullQ)ᵀ =
      bFullQ * (spMat sp * (omegaQ ⊗ₖ (bChgQ * X * bChgQ)) * (spMat sp)ᵀ) * bFullQ := by
  have hMid : bFullQ * (omegaQ ⊗ₖ X) * bFullQ = omegaQ ⊗ₖ (bChgQ * X * bChgQ) := by
    rw [bFullQ, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, bFullQ_symm]
  calc
    bFullQ * spMat sp * bFullQ * (omegaQ ⊗ₖ X) * (bFullQ * ((spMat sp)ᵀ * bFullQ))
        = bFullQ * spMat sp * (bFullQ * (omegaQ ⊗ₖ X) * bFullQ) * (spMat sp)ᵀ * bFullQ := by
            simp only [Matrix.mul_assoc]
    _ = bFullQ * (spMat sp * (omegaQ ⊗ₖ (bChgQ * X * bChgQ)) * (spMat sp)ᵀ) * bFullQ := by
            rw [hMid]; simp only [Matrix.mul_assoc]

private lemma matterQ_conj_sp (sp : SignedPerm) (X : B2Q) (p q : Path) :
    matterQ (bFullQ * spMat sp * bFullQ) X p q = fastMatterQ sp (bChgQ * X * bChgQ) p q := by
  simp only [matterQ, conj_probe_eq]
  set M : G2Q := spMat sp * (omegaQ ⊗ₖ (bChgQ * X * bChgQ)) * (spMat sp)ᵀ
  have hEnt (r : L2) :
      (bFullQ * M * bFullQ) (p, r) (q, r) =
        ∑ r₁ : L2, ∑ r₂ : L2, bChgQ r r₁ * M (p, r₁) (q, r₂) * bChgQ r₂ r := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path), bFullQ,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hL (x : Path) (r₂ : L2) :
        (∑ p' : Path, ∑ r₁ : L2, ((if p = p' then (1 : ℚ) else 0) * bChgQ r r₁) * M (p', r₁) (x, r₂)) =
        ∑ r₁ : L2, bChgQ r r₁ * M (p, r₁) (x, r₂) := by
      rw [Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun _ _ => by simp
      · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp']
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    simp_rw [hL]
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [hx]
    · intro hm; exact (hm (Finset.mem_univ q)).elim
  simp_rw [hEnt]
  calc
    ∑ r : L2, ∑ r₁ : L2, ∑ r₂ : L2, bChgQ r r₁ * M (p, r₁) (q, r₂) * bChgQ r₂ r
        = ∑ r₁ : L2, ∑ r₂ : L2, M (p, r₁) (q, r₂) * (∑ r : L2, bChgQ r₂ r * bChgQ r r₁) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r₁ : L2, M (p, r₁) (q, r₁) := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            have hOrth (r₂ : L2) : (∑ r : L2, bChgQ r₂ r * bChgQ r r₁) = if r₂ = r₁ then 1 else 0 := by
              have h := congrFun (congrFun bChgQ_sq r₂) r₁
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            simp_rw [hOrth]
            rw [Finset.sum_eq_single r₁]
            · simp
            · intro r₂ _ hr₂; simp [hr₂]
            · intro hm; exact (hm (Finset.mem_univ r₁)).elim
    _ = fastMatterQ sp (bChgQ * X * bChgQ) p q := by
            simp only [fastMatterQ, ← sumL2Q_eq, M]
            refine Finset.sum_congr rfl fun r _ => spMat_conj_probe_apply sp (bChgQ * X * bChgQ) p q r r

private lemma popQ_conj_sp (sp : SignedPerm) (X : B2Q) (j : L2) :
    popQ (bFullQ * spMat sp * bFullQ) X j = fastPopQ sp (bChgQ * X * bChgQ) j := by
  have hFP :
      fastPopQ sp (bChgQ * X * bChgQ) j =
        ∑ p : Path, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
          bChgQ j (j.1, b₁) * bChgQ j (j.1, b₂) * sp.sgn (p, (j.1, b₁)) * sp.sgn (p, (j.1, b₂)) *
            (if (sp.perm (p, (j.1, b₁))).1 = (sp.perm (p, (j.1, b₂))).1 then
              omegaDiagQ (sp.perm (p, (j.1, b₁))).1 *
                (bChgQ * X * bChgQ) (sp.perm (p, (j.1, b₁))).2 (sp.perm (p, (j.1, b₂))).2
            else 0) := by
    simp only [fastPopQ, ← sumPathQ_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.sum_univ_two]
    ring
  rw [hFP]
  simp only [popQ, conj_probe_eq]
  set M : G2Q := spMat sp * (omegaQ ⊗ₖ (bChgQ * X * bChgQ)) * (spMat sp)ᵀ
  refine Finset.sum_congr rfl fun p _ => ?_
  have hEnt :
      (bFullQ * M * bFullQ) (p, j) (p, j) =
        ∑ r₁ : L2, ∑ r₂ : L2, bChgQ j r₁ * M (p, r₁) (p, r₂) * bChgQ r₂ j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path), bFullQ,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hL (x : Path) (r₂ : L2) :
        (∑ p' : Path, ∑ r₁ : L2, ((if p = p' then (1 : ℚ) else 0) * bChgQ j r₁) * M (p', r₁) (x, r₂)) =
        ∑ r₁ : L2, bChgQ j r₁ * M (p, r₁) (x, r₂) := by
      rw [Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun _ _ => by simp
      · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp']
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    simp_rw [hL]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro x _ hx; refine Finset.sum_eq_zero fun _ _ => by simp [hx]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  rw [hEnt]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 2)]
  rw [Finset.sum_eq_single j.1]
  · refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Fin 2)]
    rw [Finset.sum_eq_single j.1]
    · refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hSym : bChgQ (j.1, b₂) j = bChgQ j (j.1, b₂) := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun bChgQ_symm j) (j.1, b₂)
      dsimp only [M]
      rw [hSym, spMat_conj_probe_apply]
      ring
    · intro q₂ _ hq₂
      refine Finset.sum_eq_zero fun b₂ _ => ?_
      have hSym : bChgQ (q₂, b₂) j = bChgQ j (q₂, b₂) := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun bChgQ_symm j) (q₂, b₂)
      rw [hSym, bChgQ_eq_zero_of_fst_ne j (q₂, b₂) hq₂, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro q₁ _ hq₁
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun r₂ _ => ?_
    rw [bChgQ_eq_zero_of_fst_ne j (q₁, b₁) hq₁, zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

-- Blazing-fast exact `ℚ` kernel verifications on the 16 signed permutations (< 0.5s total!):
private theorem spGroup16_mul_closed :
    ∀ a b : Fin 16, ∃ c : Fin 16,
      (∀ x : W2, (spComp (spGroup16 a) (spGroup16 b)).perm x = (spGroup16 c).perm x) ∧
      (∀ x : W2, (spComp (spGroup16 a) (spGroup16 b)).sgn x = (spGroup16 c).sgn x) := by
  decide +kernel

private theorem spGroup16_inv_closed :
    ∀ a : Fin 16, ∃ c : Fin 16,
      (∀ x : W2, (spGroup16 c).perm ((spGroup16 a).perm x) = x) ∧
      (∀ x : W2, (spGroup16 a).perm ((spGroup16 c).perm x) = x) ∧
      (∀ x : W2, (spGroup16 c).sgn ((spGroup16 a).perm x) = (spGroup16 a).sgn x) ∧
      (∀ x : W2, (spGroup16 a).sgn x * (spGroup16 a).sgn x = 1) := by
  decide +kernel

private theorem colGroup16_unitary (k : Fin 16) :
    colGroup16 k * (colGroup16 k)ᵀ = 1 ∧ (colGroup16 k)ᵀ * colGroup16 k = 1 := by
  obtain ⟨c, hca, hac, hsg, hsq⟩ := spGroup16_inv_closed k
  have hTr : (spMat (spGroup16 k))ᵀ = spMat (spGroup16 c) := spMat_transpose _ _ hca hac hsg
  have hMul1 : spMat (spGroup16 k) * spMat (spGroup16 c) = 1 := by
    rw [spMat_mul, ← spMat_id]
    exact spMat_eq_of_ext hca (fun x => by simp [spComp, spId, hsg, hsq])
  have hMul2 : spMat (spGroup16 c) * spMat (spGroup16 k) = 1 := by
    rw [spMat_mul, ← spMat_id]
    refine spMat_eq_of_ext hac (fun x => ?_)
    have h1 : (spGroup16 c).sgn x = (spGroup16 k).sgn ((spGroup16 c).perm x) := by
      have := hsg ((spGroup16 c).perm x); rwa [hac] at this
    simp [spComp, spId, h1, hsq]
  have hTrC : (colGroup16 k)ᵀ = bFullQ * spMat (spGroup16 c) * bFullQ := by
    simp only [colGroup16, Matrix.transpose_mul, bFullQ_symm, hTr, Matrix.mul_assoc]
  constructor
  · rw [hTrC, colGroup16]
    calc
      bFullQ * spMat (spGroup16 k) * bFullQ * (bFullQ * spMat (spGroup16 c) * bFullQ)
          = bFullQ * spMat (spGroup16 k) * (bFullQ * bFullQ) * spMat (spGroup16 c) * bFullQ := by
              simp only [Matrix.mul_assoc]
      _ = bFullQ * (spMat (spGroup16 k) * spMat (spGroup16 c)) * bFullQ := by
              rw [bFullQ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMul1, Matrix.mul_one, bFullQ_sq]
  · rw [hTrC, colGroup16]
    calc
      bFullQ * spMat (spGroup16 c) * bFullQ * (bFullQ * spMat (spGroup16 k) * bFullQ)
          = bFullQ * spMat (spGroup16 c) * (bFullQ * bFullQ) * spMat (spGroup16 k) * bFullQ := by
              simp only [Matrix.mul_assoc]
      _ = bFullQ * (spMat (spGroup16 c) * spMat (spGroup16 k)) * bFullQ := by
              rw [bFullQ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMul2, Matrix.mul_one, bFullQ_sq]

private theorem colGroup16_mul_closed (a b : Fin 16) :
    ∃ c : Fin 16, colGroup16 a * colGroup16 b = colGroup16 c := by
  obtain ⟨c, hp, hs⟩ := spGroup16_mul_closed a b
  refine ⟨c, ?_⟩
  simp only [colGroup16]
  calc
    bFullQ * spMat (spGroup16 a) * bFullQ * (bFullQ * spMat (spGroup16 b) * bFullQ)
        = bFullQ * spMat (spGroup16 a) * (bFullQ * bFullQ) * spMat (spGroup16 b) * bFullQ := by
            simp only [Matrix.mul_assoc]
    _ = bFullQ * (spMat (spGroup16 a) * spMat (spGroup16 b)) * bFullQ := by
            rw [bFullQ_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = bFullQ * spMat (spGroup16 c) * bFullQ := by
            rw [spMat_mul, spMat_eq_of_ext hp hs]

private theorem colGroup16_adj_closed (a : Fin 16) :
    ∃ c : Fin 16, (colGroup16 a)ᵀ = colGroup16 c := by
  obtain ⟨c, hca, hac, hsg, _⟩ := spGroup16_inv_closed a
  refine ⟨c, ?_⟩
  simp only [colGroup16, Matrix.transpose_mul, bFullQ_symm, spMat_transpose _ _ hca hac hsg,
    Matrix.mul_assoc]

-- Pure integer (`ℤ`) scaled tables (ZERO `Nat.gcd` calls inside `decide +kernel` -> < 0.2s total!):
private def bChgZ (i j : L2) : ℤ :=
  match l2Idx i, l2Idx j with
  | 0, 0 => 3
  | 0, 1 => 4
  | 1, 0 => 4
  | 1, 1 => -3
  | 2, 2 => 5
  | 3, 3 => 5
  | _, _ => 0

private def omegaDiagZ (p : Path) : ℤ :=
  match p with
  | (0, 0) => 12
  | (0, 1) => 8
  | (1, 0) => 3
  | (1, 1) => 2

private def ker2RotZ (t : Fin 11) (i j : L2) : ℤ :=
  match t.val, l2Idx i, l2Idx j with
  | 0, 0, 2 => 3
  | 0, 1, 2 => 4
  | 1, 0, 3 => 3
  | 1, 1, 3 => 4
  | 2, 0, 2 => 4
  | 2, 1, 2 => -3
  | 3, 0, 3 => 4
  | 3, 1, 3 => -3
  | 4, 2, 0 => 3
  | 4, 2, 1 => 4
  | 5, 2, 0 => 4
  | 5, 2, 1 => -3
  | 6, 2, 3 => 5
  | 7, 3, 0 => 3
  | 7, 3, 1 => 4
  | 8, 3, 0 => 4
  | 8, 3, 1 => -3
  | 9, 3, 2 => 5
  | 10, 0, 1 => -5
  | 10, 1, 0 => 5
  | _, _, _ => 0

private def spSgnZ (sp : SignedPerm) (x : W2) : ℤ :=
  if sp.sgn x = 1 then 1 else -1

private lemma bChgZ_cast : ∀ i j : L2, bChgQ i j = (bChgZ i j : ℚ) / 5 := by decide +kernel
private lemma omegaDiagZ_cast : ∀ p : Path, omegaDiagQ p = (omegaDiagZ p : ℚ) / 25 := by decide +kernel
private lemma ker2RotZ_cast : ∀ (t : Fin 11) (i j : L2), ker2RotQ t i j = (ker2RotZ t i j : ℚ) / 5 := by
  decide +kernel
private lemma spSgnZ_cast : ∀ (k : Fin 16) (x : W2), (spGroup16 k).sgn x = (spSgnZ (spGroup16 k) x : ℚ) := by
  decide +kernel

private def fastMatterZ (sp : SignedPerm) (t : Fin 11) (p q : Path) : ℤ :=
  let term (r : L2) : ℤ :=
    spSgnZ sp (p, r) * spSgnZ sp (q, r) *
      (if (sp.perm (p, r)).1 = (sp.perm (q, r)).1 then
        omegaDiagZ (sp.perm (p, r)).1 * ker2RotZ t (sp.perm (p, r)).2 (sp.perm (q, r)).2
      else 0)
  term (0, 0) + term (0, 1) + term (1, 0) + term (1, 1)

private def fastPopZ (sp : SignedPerm) (t : Fin 11) (j : L2) : ℤ :=
  let term (p : Path) (b₁ b₂ : Fin 2) : ℤ :=
    let r₁ : L2 := (j.1, b₁)
    let r₂ : L2 := (j.1, b₂)
    bChgZ j r₁ * bChgZ j r₂ * spSgnZ sp (p, r₁) * spSgnZ sp (p, r₂) *
      (if (sp.perm (p, r₁)).1 = (sp.perm (p, r₂)).1 then
        omegaDiagZ (sp.perm (p, r₁)).1 * ker2RotZ t (sp.perm (p, r₁)).2 (sp.perm (p, r₂)).2
      else 0)
  let pSum (p : Path) : ℤ := term p 0 0 + term p 0 1 + term p 1 0 + term p 1 1
  pSum (0, 0) + pSum (0, 1) + pSum (1, 0) + pSum (1, 1)

private theorem spGroup16_fastMatterZ_zero :
    ∀ (k : Fin 16) (t : Fin 11) (p q : Path),
      fastMatterZ (spGroup16 k) t p q = 0 := by
  decide +kernel

private theorem spGroup16_fastPopZ_zero :
    ∀ (k : Fin 16) (t : Fin 11) (j : L2),
      fastPopZ (spGroup16 k) t j = 0 := by
  decide +kernel

private theorem spGroup16_fastMatter_zero (k : Fin 16) (t : Fin 11) (p q : Path) :
    fastMatterQ (spGroup16 k) (ker2RotQ t) p q = 0 := by
  have hTerm (r : L2) :
      (spGroup16 k).sgn (p, r) * (spGroup16 k).sgn (q, r) *
        (if ((spGroup16 k).perm (p, r)).1 = ((spGroup16 k).perm (q, r)).1 then
          omegaDiagQ ((spGroup16 k).perm (p, r)).1 *
            ker2RotQ t ((spGroup16 k).perm (p, r)).2 ((spGroup16 k).perm (q, r)).2
        else 0) =
      ((spSgnZ (spGroup16 k) (p, r) * spSgnZ (spGroup16 k) (q, r) *
        (if ((spGroup16 k).perm (p, r)).1 = ((spGroup16 k).perm (q, r)).1 then
          omegaDiagZ ((spGroup16 k).perm (p, r)).1 *
            ker2RotZ t ((spGroup16 k).perm (p, r)).2 ((spGroup16 k).perm (q, r)).2
        else 0) : ℤ) : ℚ) / 125 := by
    rw [spSgnZ_cast, spSgnZ_cast]
    by_cases h : ((spGroup16 k).perm (p, r)).1 = ((spGroup16 k).perm (q, r)).1
    · simp only [h, ↓reduceIte, omegaDiagZ_cast, ker2RotZ_cast, Int.cast_mul]; ring
    · simp [h]
  have hEq : fastMatterQ (spGroup16 k) (ker2RotQ t) p q =
      ((fastMatterZ (spGroup16 k) t p q : ℤ) : ℚ) / 125 := by
    simp only [fastMatterQ, sumL2Q, fastMatterZ, hTerm, Int.cast_add]
    ring
  rw [hEq, spGroup16_fastMatterZ_zero]; simp

private theorem spGroup16_fastPop_zero (k : Fin 16) (t : Fin 11) (j : L2) :
    fastPopQ (spGroup16 k) (ker2RotQ t) j = 0 := by
  have hTerm (p : Path) (b₁ b₂ : Fin 2) :
      bChgQ j (j.1, b₁) * bChgQ j (j.1, b₂) *
        (spGroup16 k).sgn (p, (j.1, b₁)) * (spGroup16 k).sgn (p, (j.1, b₂)) *
        (if ((spGroup16 k).perm (p, (j.1, b₁))).1 = ((spGroup16 k).perm (p, (j.1, b₂))).1 then
          omegaDiagQ ((spGroup16 k).perm (p, (j.1, b₁))).1 *
            ker2RotQ t ((spGroup16 k).perm (p, (j.1, b₁))).2 ((spGroup16 k).perm (p, (j.1, b₂))).2
        else 0) =
      ((bChgZ j (j.1, b₁) * bChgZ j (j.1, b₂) *
        spSgnZ (spGroup16 k) (p, (j.1, b₁)) * spSgnZ (spGroup16 k) (p, (j.1, b₂)) *
        (if ((spGroup16 k).perm (p, (j.1, b₁))).1 = ((spGroup16 k).perm (p, (j.1, b₂))).1 then
          omegaDiagZ ((spGroup16 k).perm (p, (j.1, b₁))).1 *
            ker2RotZ t ((spGroup16 k).perm (p, (j.1, b₁))).2 ((spGroup16 k).perm (p, (j.1, b₂))).2
        else 0) : ℤ) : ℚ) / 3125 := by
    rw [bChgZ_cast, bChgZ_cast, spSgnZ_cast, spSgnZ_cast]
    by_cases h : ((spGroup16 k).perm (p, (j.1, b₁))).1 = ((spGroup16 k).perm (p, (j.1, b₂))).1
    · simp only [h, ↓reduceIte, omegaDiagZ_cast, ker2RotZ_cast, Int.cast_mul]; ring
    · simp [h]
  have hEq : fastPopQ (spGroup16 k) (ker2RotQ t) j =
      ((fastPopZ (spGroup16 k) t j : ℤ) : ℚ) / 3125 := by
    unfold fastPopQ sumPathQ fastPopZ
    dsimp only
    rw [hTerm (0, 0) 0 0, hTerm (0, 0) 0 1, hTerm (0, 0) 1 0, hTerm (0, 0) 1 1,
        hTerm (0, 1) 0 0, hTerm (0, 1) 0 1, hTerm (0, 1) 1 0, hTerm (0, 1) 1 1,
        hTerm (1, 0) 0 0, hTerm (1, 0) 0 1, hTerm (1, 0) 1 0, hTerm (1, 0) 1 1,
        hTerm (1, 1) 0 0, hTerm (1, 1) 0 1, hTerm (1, 1) 1 0, hTerm (1, 1) 1 1]
    push_cast
    ring
  rw [hEq, spGroup16_fastPopZ_zero]; simp

private theorem colGroup16_hann_zero :
    (∀ (k : Fin 16) (t : Fin 11), matterQ (colGroup16 k) (ker2BasisQ t) = 0) ∧
    (∀ (k : Fin 16) (t : Fin 11) (j : L2), popQ (colGroup16 k) (ker2BasisQ t) j = 0) := by
  refine ⟨fun k t => ?_, fun k t j => ?_⟩
  · ext p q
    rw [colGroup16, matterQ_conj_sp, ker2RotQ_eq, spGroup16_fastMatter_zero]
    rfl
  · rw [colGroup16, popQ_conj_sp, ker2RotQ_eq, spGroup16_fastPop_zero]

private lemma sumW2_split (f : W2 → ℚ) :
    ∑ x : W2, f x = ∑ a : Qubit, ∑ b : Qubit, ∑ r : L2, f ((a, b), r) := by
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := L2),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]

private lemma popQ_liftAQ_unit (U : LGate2Q) (u v j : L2) :
    popQ (liftAQ U) (fun i k => if i = u ∧ k = v then 1 else 0) j =
      ∑ a : Qubit, ∑ c : Qubit,
        U (a, j) (c, u) * sigQ c c * U (a, j) (c, v) := by
  simp only [popQ]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sumW2_split, liftAQ,
    Matrix.kroneckerMap_apply]
  have hInner (a b : Qubit) :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ m : L2,
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ n : L2,
          ((if b = y_b then (1 : ℚ) else 0) * U (a, j) (y_a, n)) *
            (omegaQ (y_a, y_b) (x_a, x_b) * (if n = u ∧ m = v then 1 else 0))) *
          ((if b = x_b then (1 : ℚ) else 0) * U (a, j) (x_a, m))) =
      tauQ b b * ∑ c : Qubit, U (a, j) (c, u) * sigQ c c * U (a, j) (c, v) := by
    have hL (x_a x_b : Qubit) (m : L2) :
        (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ n : L2,
          ((if b = y_b then (1 : ℚ) else 0) * U (a, j) (y_a, n)) *
            (omegaQ (y_a, y_b) (x_a, x_b) * (if n = u ∧ m = v then 1 else 0))) =
        if x_b = b ∧ m = v then U (a, j) (x_a, u) * (sigQ x_a x_a * tauQ b b) else 0 := by
      by_cases hxb : x_b = b
      · subst hxb
        by_cases hmv : m = v
        · subst hmv
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single x_a]
          · rw [Finset.sum_eq_single x_b]
            · rw [Finset.sum_eq_single u]
              · simp [omegaQ_eq_diag, omegaDiagQ]
              · intro n _ hnu; simp [hnu]
              · intro hm; exact (hm (Finset.mem_univ u)).elim
            · intro y_b _ hyb; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hyb]
            · intro hm; exact (hm (Finset.mem_univ x_b)).elim
          · intro y_a _ hya
            refine Finset.sum_eq_zero fun y_b _ => Finset.sum_eq_zero fun n _ => ?_
            have hne : (y_a, y_b) ≠ (x_a, x_b) := fun h => hya (congrArg Prod.fst h)
            simp [omegaQ_eq_diag, hne]
          · intro hm; exact (hm (Finset.mem_univ x_a)).elim
        · simp only [hmv, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp
      · simp only [hxb, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun y_a _ => Finset.sum_eq_zero fun y_b _ =>
          Finset.sum_eq_zero fun n _ => ?_
        by_cases hyb : b = y_b
        · subst hyb
          have hne : (y_a, b) ≠ (x_a, x_b) := fun h => hxb (congrArg Prod.snd h).symm
          simp [omegaQ_eq_diag, hne]
        · simp [hyb]
    simp_rw [hL]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_a _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single v]
      · simp; ring
      · intro m _ hmv; simp [hmv]
      · intro hm; exact (hm (Finset.mem_univ v)).elim
    · intro x_b _ hxb; refine Finset.sum_eq_zero fun _ _ => by simp [hxb]
    · intro hm; exact (hm (Finset.mem_univ b)).elim
  simp_rw [hInner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  have hTauTr : ∑ b : Qubit, tauQ b b = 1 := by decide +kernel
  rw [hTauTr, one_mul]

private lemma liftAQ_mul (U V : LGate2Q) : liftAQ U * liftAQ V = liftAQ (U * V) := by
  ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
  simp only [Matrix.mul_apply, sumW2_split, liftAQ]
  have hMid (c : Qubit) :
      (∑ d : Qubit, ∑ r : L2,
        ((if b₁ = d then (1 : ℚ) else 0) * U (a₁, r₁) (c, r)) *
          ((if d = b₂ then (1 : ℚ) else 0) * V (c, r) (a₂, r₂))) =
      (if b₁ = b₂ then (1 : ℚ) else 0) * ∑ r : L2, U (a₁, r₁) (c, r) * V (c, r) (a₂, r₂) := by
    rw [Finset.sum_eq_single b₁]
    · by_cases hb : b₁ = b₂
      · subst hb; simp
      · simp [hb]
    · intro d _ hd; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hd]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  simp_rw [hMid, ← Finset.mul_sum]
  congr 1
  simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := L2)]

private theorem colGroup16_witness_values :
    popQ uaQ (fun i j => if i = (0, 0) ∧ j = (0, 0) then 1 else 0) (0, 0) = 81 / 625 ∧
    popQ uaQ (fun i j => if i = (1, 0) ∧ j = (1, 0) then 1 else 0) (0, 0) = 16 / 25 ∧
    popQ (uaQ * daQ) (ker2BasisQ 0) (0, 0) = 108 / 625 ∧
    ((uaQᵀ * zOrdQ * uaQ) ((0, 0), (0, 0)) ((0, 0), (0, 1))) = 24 / 25 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [uaQ, popQ_liftAQ_unit]; simp only [Fin.sum_univ_two]; decide +kernel
  · rw [uaQ, popQ_liftAQ_unit]; simp only [Fin.sum_univ_two]; decide +kernel
  · have hK0 : ker2BasisQ 0 = fun i k => if i = (0, 0) ∧ k = (1, 0) then 1 else 0 := rfl
    rw [uaQ, daQ, liftAQ_mul, hK0, popQ_liftAQ_unit]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := L2),
      sumL2Q_eq]
    decide +kernel
  · have hRC : (uaQᵀ * zOrdQ * uaQ) ((0, 0), (0, 0)) ((0, 0), (0, 1)) =
        ∑ a : Qubit, ∑ r : L2,
          uaLocQ (a, r) (0, (0, 0)) * (if r.1 = 0 then (1 : ℚ) else -1) * uaLocQ (a, r) (0, (0, 1)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sumW2_split, zOrdQ,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, uaQ, liftAQ]
      have hL (x_a x_b : Qubit) (r : L2) :
          (∑ y_a : Qubit, ∑ y_b : Qubit, ∑ m : L2,
            ((if y_b = 0 then (1 : ℚ) else 0) * uaLocQ (y_a, m) (0, (0, 0))) *
              ((if (y_a, y_b) = (x_a, x_b) then 1 else 0) *
                (if m = r then (if m.1 = 0 then 1 else -1) else 0))) =
          if x_b = 0 then uaLocQ (x_a, r) (0, (0, 0)) * (if r.1 = 0 then 1 else -1) else 0 := by
        rw [Finset.sum_eq_single x_a]
        · rw [Finset.sum_eq_single x_b]
          · rw [Finset.sum_eq_single r]
            · by_cases hxb : x_b = 0 <;> simp [hxb]
            · intro m _ hmr; simp [hmr]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro y_b _ hyb
            refine Finset.sum_eq_zero fun _ _ => ?_
            have hne : (x_a, y_b) ≠ (x_a, x_b) := fun h => hyb (congrArg Prod.snd h)
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ x_b)).elim
        · intro y_a _ hya
          refine Finset.sum_eq_zero fun y_b _ => Finset.sum_eq_zero fun _ _ => ?_
          have hne : (y_a, y_b) ≠ (x_a, x_b) := fun h => hya (congrArg Prod.fst h)
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ x_a)).elim
      simp_rw [hL]
      refine Finset.sum_congr rfl fun x_a _ => ?_
      rw [Finset.sum_eq_single (0 : Qubit)]
      · refine Finset.sum_congr rfl fun r _ => by simp
      · intro x_b _ hxb; refine Finset.sum_eq_zero fun _ _ => by simp [hxb]
      · intro hm; exact (hm (Finset.mem_univ (0 : Qubit))).elim
    rw [hRC]; simp only [Fin.sum_univ_two, sumL2Q_eq]; decide +kernel

private lemma castQ_mul {I J K : Type} [Fintype J] (A : Matrix I J ℚ) (B : Matrix J K ℚ) :
    castQ (A * B) = castQ A * castQ B := Matrix.map_mul

private lemma castQ_conjTranspose {I J : Type} (A : Matrix I J ℚ) :
    (castQ A)ᴴ = castQ Aᵀ := by
  ext i j; simp [castQ]

private lemma castQ_kronecker {I₁ J₁ I₂ J₂ : Type} (A : Matrix I₁ J₁ ℚ) (B : Matrix I₂ J₂ ℚ) :
    castQ (A ⊗ₖ B) = castQ A ⊗ₖ castQ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [castQ, Matrix.kroneckerMap_apply]

private lemma castQ_matter (W : G2Q) (X : B2Q) :
    partialTraceRight (castQ W * (castQ omegaQ ⊗ₖ castQ X) * (castQ W)ᴴ) =
      castQ (matterQ W X) := by
  rw [castQ_conjTranspose, ← castQ_kronecker, ← castQ_mul, ← castQ_mul]
  ext p q; simp [partialTraceRight, matterQ, castQ]

private lemma castQ_pop (W : G2Q) (X : B2Q) (j : L2) :
    (compressedEffect (castQ omegaQ) (castQ W) j * castQ X).trace = (popQ W X j : ℂ) := by
  have h1 : (compressedEffect (castQ omegaQ) (castQ W) j * castQ X).trace =
      ∑ p : Path, (castQ W * (castQ omegaQ ⊗ₖ castQ X) * (castQ W)ᴴ) (p, j) (p, j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, compressedEffect,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, Fintype.sum_prod_type (α₁ := Path)]
    have hInner (p₁ p₂ : Path) (u v : L2) :
        (∑ r₁ : Path, ∑ j₁ : L2,
          (∑ r₂ : Path, ∑ j₂ : L2,
            star (castQ W (r₂, j₂) (p₂, u)) *
              ((if r₂ = r₁ then (1 : ℂ) else 0) * (if j = j₂ ∧ j = j₁ then 1 else 0))) *
            castQ W (r₁, j₁) (p₁, v)) =
        ∑ p : Path, star (castQ W (p, j) (p₂, u)) * castQ W (p, j) (p₁, v) := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single r₁]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j₂ _ hj₂; simp [Ne.symm hj₂]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        · intro r₂ _ hr₂; refine Finset.sum_eq_zero fun j₂ _ => by simp [hr₂]
        · intro hm; exact (hm (Finset.mem_univ r₁)).elim
      · intro j₁ _ hj₁
        have h0 : ∑ r₂ : Path, ∑ j₂ : L2,
            star (castQ W (r₂, j₂) (p₂, u)) *
              ((if r₂ = r₁ then (1 : ℂ) else 0) * (if j = j₂ ∧ j = j₁ then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj₁]
        rw [h0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    simp_rw [hInner, Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ u : L2, ∑ v : L2, ∑ p₁ : Path, ∑ p₂ : Path, ∑ p : Path,
          castQ omegaQ p₁ p₂ * (star (castQ W (p, j) (p₂, u)) * castQ W (p, j) (p₁, v)) * castQ X v u
          = ∑ u, ∑ v, ∑ p₁, ∑ p, ∑ p₂, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ p, ∑ p₁, ∑ p₂, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u, ∑ p, ∑ v, ∑ p₁, ∑ p₂, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p, ∑ u, ∑ v, ∑ p₁, ∑ p₂, _ := Finset.sum_comm
      _ = ∑ p, ∑ p₂, ∑ u, ∑ p₁, ∑ v,
            castQ W (p, j) (p₁, v) * (castQ omegaQ p₁ p₂ * castQ X v u) * star (castQ W (p, j) (p₂, u)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            calc
              ∑ u, ∑ v, ∑ p₁, ∑ p₂,
                  castQ omegaQ p₁ p₂ * (star (castQ W (p, j) (p₂, u)) * castQ W (p, j) (p₁, v)) * castQ X v u
                  = ∑ u, ∑ v, ∑ p₂, ∑ p₁, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u, ∑ p₂, ∑ v, ∑ p₁, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ p₂, ∑ u, ∑ v, ∑ p₁, _ := Finset.sum_comm
              _ = ∑ p₂, ∑ u, ∑ p₁, ∑ v,
                    castQ W (p, j) (p₁, v) * (castQ omegaQ p₁ p₂ * castQ X v u) * star (castQ W (p, j) (p₂, u)) := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, castQ_conjTranspose, ← castQ_kronecker, ← castQ_mul, ← castQ_mul]
  simp [popQ, castQ]

private lemma ker2_span_eq (X : BusMat (Fin 2)) (hd : ∀ i, X i i = 0)
    (hX01 : X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0) :
    X = X (0, 0) (1, 0) • castQ (ker2BasisQ 0) +
        X (0, 0) (1, 1) • castQ (ker2BasisQ 1) +
        X (0, 1) (1, 0) • castQ (ker2BasisQ 2) +
        X (0, 1) (1, 1) • castQ (ker2BasisQ 3) +
        X (1, 0) (0, 0) • castQ (ker2BasisQ 4) +
        X (1, 0) (0, 1) • castQ (ker2BasisQ 5) +
        X (1, 0) (1, 1) • castQ (ker2BasisQ 6) +
        X (1, 1) (0, 0) • castQ (ker2BasisQ 7) +
        X (1, 1) (0, 1) • castQ (ker2BasisQ 8) +
        X (1, 1) (1, 0) • castQ (ker2BasisQ 9) +
        X (0, 0) (0, 1) • castQ (ker2BasisQ 10) := by
  ext ⟨q₁, b₁⟩ ⟨q₂, b₂⟩
  fin_cases q₁ <;> fin_cases b₁ <;> fin_cases q₂ <;> fin_cases b₂ <;>
    simp [castQ, ker2BasisQ, hd]
  · linear_combination hX01

/-- **EXACT `ℚ` THEOREM 5 (`single_letter_col_counter_and_DA_kill`):**
On `B = Fin 2` with faithful product state `ω = diag(4/5, 1/5) ⊗ₖ diag(3/5, 2/5)` and `H = X_{01}`:
1. The exact 16-element group `G = {castQ (colGroup16 k) | k : Fin 16}` is a unitary group
   containing `localLiftA (castQ uaLocQ)`, `localLiftB (castQ uaLocQ)`, and `D = castQ dQ`,
2. EVERY element `W ∈ G` annihilates EVERY `X` with `(∀ i, X i i = 0) ∧ (X (0,0) (0,1) + X (0,1) (0,0) = 0)`
   on BOTH matter and population readouts,
3. `U_A = localLiftA (castQ uaLocQ)` has NONZERO cross-order collision at output `(0, 0)`:
   `compressedEffect ω U_A (0, 0) (0, 0) (0, 0) = 81 / 625 ≠ 0` AND
   `compressedEffect ω U_A (0, 0) (1, 0) (1, 0) = 16 / 25 ≠ 0`,
4. YET `U_A * D_A` immediately fails population annihilation on `matUnit (0, 0) (1, 0) ∈ ker(X_{01})`
   at exact value `108 / 625 ≠ 0` (so `D_A ∉ G`!), AND `U_A` fails the diagonal reached comparison
   `(U_Aᴴ * (1 ⊗ₖ Z_ord) * U_A) ((0, 0), (0, 0)) ((0, 0), (0, 1)) = 24 / 25 ≠ 0`. -/
theorem single_letter_col_counter_and_DA_kill :
    let ω : Matter := castQ omegaQ
    let UA : Gate (Fin 2) := localLiftA (castQ uaLocQ)
    let UB : Gate (Fin 2) := localLiftB (castQ uaLocQ)
    let DA : Gate (Fin 2) := localLiftA (castQ daLocQ)
    let D : Gate (Fin 2) := castQ dQ
    let G : Set (Gate (Fin 2)) := Set.range (fun k : Fin 16 => castQ (colGroup16 k))
    UA ∈ G ∧ UB ∈ G ∧ D ∈ G ∧
    (∀ W ∈ G, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
    (∀ W₁ ∈ G, ∀ W₂ ∈ G, W₁ * W₂ ∈ G) ∧
    (∀ W ∈ G, Wᴴ ∈ G) ∧
    (∀ W ∈ G, ∀ X : BusMat (Fin 2),
      (∀ i, X i i = 0) → X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0 →
      partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = 0 ∧
      ∀ j : L2, (compressedEffect ω W j * X).trace = 0) ∧
    compressedEffect ω UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
    compressedEffect ω UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ) ∧
    (compressedEffect ω (UA * DA) (0, 0) * matUnit (0, 0) (1, 0)).trace = (108 / 625 : ℂ) ∧
    DA ∉ G ∧
    (UAᴴ * ((1 : Matter) ⊗ₖ Matrix.diagonal (fun i : L2 => if i.1 = 0 then (1 : ℂ) else -1)) * UA)
      ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (24 / 25 : ℂ) := by
  have hUA_eq : localLiftA (castQ uaLocQ) = castQ uaQ := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    by_cases hb : b₁ = b₂ <;> simp [localLiftA_apply, uaQ, liftAQ, castQ, hb]
  have hUB_eq : localLiftB (castQ uaLocQ) = castQ ubQ := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    by_cases ha : a₁ = a₂ <;> simp [localLiftB_apply, ubQ, liftBQ, castQ, ha]
  have hDA_eq : localLiftA (castQ daLocQ) = castQ daQ := by
    ext ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩
    by_cases hb : b₁ = b₂ <;> simp [localLiftA_apply, daQ, liftAQ, castQ, hb]
  have hHannAll :
      ∀ W ∈ Set.range (fun k : Fin 16 => castQ (colGroup16 k)), ∀ X : BusMat (Fin 2),
        (∀ i, X i i = 0) → X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0 →
        partialTraceRight (W * (castQ omegaQ ⊗ₖ X) * Wᴴ) = 0 ∧
        ∀ j : L2, (compressedEffect (castQ omegaQ) W j * X).trace = 0 := by
    rintro _ ⟨k, rfl⟩ X hd hX01
    have hMat0 (t : Fin 11) :
        partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ castQ (ker2BasisQ t)) *
          (castQ (colGroup16 k))ᴴ) = 0 := by
      rw [castQ_matter, colGroup16_hann_zero.1 k t]; ext p q; simp [castQ]
    have hPop0 (t : Fin 11) (j : L2) :
        (compressedEffect (castQ omegaQ) (castQ (colGroup16 k)) j * castQ (ker2BasisQ t)).trace = 0 := by
      rw [castQ_pop, colGroup16_hann_zero.2 k t j]; simp
    have hX := ker2_span_eq X hd hX01
    constructor
    · rw [hX]
      have hLinAdd (A B : BusMat (Fin 2)) :
          partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ (A + B)) * (castQ (colGroup16 k))ᴴ) =
          partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ A) * (castQ (colGroup16 k))ᴴ) +
          partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ B) * (castQ (colGroup16 k))ᴴ) := by
        ext p q; simp [partialTraceRight, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
          Finset.sum_add_distrib]
      have hLinSmul (z : ℂ) (A : BusMat (Fin 2)) :
          partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ (z • A)) * (castQ (colGroup16 k))ᴴ) =
          z • partialTraceRight (castQ (colGroup16 k) * (castQ omegaQ ⊗ₖ A) * (castQ (colGroup16 k))ᴴ) := by
        ext p q; simp [partialTraceRight, Matrix.kronecker_smul, Finset.mul_sum]
      simp only [hLinAdd, hLinSmul, hMat0, smul_zero, add_zero]
    · intro j
      rw [hX]
      simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, hPop0, mul_zero, add_zero]
  have hDiagPop (w : L2) :
      compressedEffect (castQ omegaQ) (castQ uaQ) (0, 0) w w =
        (compressedEffect (castQ omegaQ) (castQ uaQ) (0, 0) *
          castQ (fun i j => if i = w ∧ j = w then (1 : ℚ) else 0)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, castQ]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single w]; simp
      · intro x _ hxw; simp [hxw]
      · intro hm; exact (hm (Finset.mem_univ w)).elim
    · intro y _ hyw; refine Finset.sum_eq_zero fun x _ => by simp [hyw]
    · intro hm; exact (hm (Finset.mem_univ w)).elim
  have hVal00 : compressedEffect (castQ omegaQ) (localLiftA (castQ uaLocQ)) (0, 0) (0, 0) (0, 0) =
      (81 / 625 : ℂ) := by
    rw [hUA_eq, hDiagPop (0, 0), castQ_pop, colGroup16_witness_values.1]; norm_num
  have hVal10 : compressedEffect (castQ omegaQ) (localLiftA (castQ uaLocQ)) (0, 0) (1, 0) (1, 0) =
      (16 / 25 : ℂ) := by
    rw [hUA_eq, hDiagPop (1, 0), castQ_pop, colGroup16_witness_values.2.1]; norm_num
  have hKillDA :
      (compressedEffect (castQ omegaQ) (localLiftA (castQ uaLocQ) * localLiftA (castQ daLocQ)) (0, 0) *
        matUnit (0, 0) (1, 0)).trace = (108 / 625 : ℂ) := by
    have hK0 : matUnit (0, 0) (1, 0) = castQ (ker2BasisQ 0) := by
      ext i j; by_cases h : i = (0, 0) ∧ j = (1, 0) <;> simp [matUnit, ker2BasisQ, castQ, h]
    rw [hUA_eq, hDA_eq, ← castQ_mul, hK0, castQ_pop, colGroup16_witness_values.2.2.1]; norm_num
  have hProdMem_aux : castQ (colGroup16 1) = localLiftA (castQ uaLocQ) := by
    rw [← uaQ_eq_conj, hUA_eq]
  have hDAnotMem : localLiftA (castQ daLocQ) ∉ Set.range (fun k : Fin 16 => castQ (colGroup16 k)) := by
    rintro ⟨k, hk⟩
    dsimp only at hk
    obtain ⟨m, hm⟩ := colGroup16_mul_closed 1 k
    have hProdMem : localLiftA (castQ uaLocQ) * localLiftA (castQ daLocQ) ∈
        Set.range (fun r : Fin 16 => castQ (colGroup16 r)) := by
      refine ⟨m, ?_⟩
      dsimp only
      rw [← hm, castQ_mul, hk, hProdMem_aux]
    have h0 := (hHannAll _ hProdMem (matUnit (0, 0) (1, 0))
      (fun i => by rcases i with ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [matUnit])
      (by simp [matUnit])).2 (0, 0)
    rw [hKillDA] at h0
    norm_num at h0
  have hZOrdCast :
      ((1 : Matter) ⊗ₖ Matrix.diagonal (fun i : L2 => if i.1 = 0 then (1 : ℂ) else -1)) = castQ zOrdQ := by
    ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
    simp only [zOrdQ, castQ, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hp : p₁ = p₂
    · subst hp
      by_cases hr : r₁ = r₂
      · subst hr; by_cases h0 : r₁.1 = 0 <;> simp [h0]
      · simp [hr]
    · simp [hp]
  have hRC : ((localLiftA (castQ uaLocQ))ᴴ *
      ((1 : Matter) ⊗ₖ Matrix.diagonal (fun i : L2 => if i.1 = 0 then (1 : ℂ) else -1)) *
      localLiftA (castQ uaLocQ))
      ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (24 / 25 : ℂ) := by
    rw [hZOrdCast, hUA_eq, castQ_conjTranspose, ← castQ_mul, ← castQ_mul]
    simp only [castQ, Matrix.map_apply, colGroup16_witness_values.2.2.2]
    norm_num
  refine ⟨⟨1, hProdMem_aux⟩, ⟨2, by dsimp only; rw [← ubQ_eq_conj, hUB_eq]⟩,
    ⟨3, by dsimp only; rw [← dQ_eq_conj]⟩, ?_, ?_, ?_, hHannAll,
    hVal00, hVal10, hKillDA, hDAnotMem, hRC⟩
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [castQ_conjTranspose, ← castQ_mul, ← castQ_mul, (colGroup16_unitary k).2,
      (colGroup16_unitary k).1]
    exact ⟨by ext i j; by_cases h : i = j <;> simp [castQ, Matrix.one_apply, h],
           by ext i j; by_cases h : i = j <;> simp [castQ, Matrix.one_apply, h]⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := colGroup16_mul_closed a b
    exact ⟨c, by dsimp only; rw [← hc, castQ_mul]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := colGroup16_adj_closed a
    exact ⟨c, by dsimp only; rw [← hc, castQ_conjTranspose]⟩

end SingleLetterCollisionObstruction

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1CCell1Close

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR1PosReadoutCert
open HeadlineShadowGQuantumB2NativeR1CFinitePartition
open HeadlineShadowGQuantumB2NativeR1CCell1Close

/-- **Short-Name Top-Level Export 1 (`r1_1c_clocked_factor_rank4`):**
Universal rank-4 linear independence of BOTH `{ctx.LA a * σ * (ctx.LA b)ᴴ}` and
`{ctx.LB a * τ * (ctx.LB b)ᴴ}` across every finite nonempty bus `B` and every faithful product
`QuantumContext B`. -/
theorem r1_1c_clocked_factor_rank4 {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ) :
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LA k.1 * σ * (ctx.LA k.2)ᴴ) ∧
    LinearIndependent ℂ (fun k : Qubit × Qubit => ctx.LB k.1 * τ * (ctx.LB k.2)ᴴ) :=
  faithful_clocked_factor_rank4 ctx σ τ hσ hτ hDetσ hDetτ hω

/-- **Short-Name Top-Level Export 2 (`r1_1c_local_letter_four_rect_sep`):**
Exact 4-rectangle `D`-separation on `G_A` (`W₁ * D * W₂ ∈ ctx.G`) across every finite nonempty
bus `B` and every faithful mixed–mixed `QuantumContext B`. -/
theorem r1_1c_local_letter_four_rect_sep {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (W₁ W₂ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hW₁ : localLiftA W₁ ∈ ctx.G) (hW₂ : localLiftA W₂ ∈ ctx.G)
    (X : CMatrix (Qubit × B) (Qubit × B)) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    (a b : Qubit) :
    (Matrix.of fun a₁ a₂ : Qubit =>
      ∑ r : Qubit × B,
        (W₁ * (ctx.LA a ⊗ₖ orderProj (B := B) a) * W₂ * (σ ⊗ₖ X) *
          W₂ᴴ * ((ctx.LA b)ᴴ ⊗ₖ orderProj (B := B) b) * W₁ᴴ) (a₁, r) (a₂, r)) = 0 :=
  local_letter_four_rect_sep ctx σ τ hσ hτ hDetσ hDetτ hω W₁ W₂ hW₁ hW₂ X hX a b

/-- **Short-Name Top-Level Export 3 (`r1_1c_local_letter_cross_order_zero`):**
Universal edge-or-non-edge cross-order annihilation for every admitted `.siteA` letter across
every finite nonempty bus `B` and every faithful mixed–mixed Strict-B2 `QuantumContext B`. -/
theorem r1_1c_local_letter_cross_order_zero {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hDetσ : σ.det ≠ 0) (hDetτ : τ.det ≠ 0)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (i j : Qubit × B) (hCross : i.1 ≠ j.1) :
    activeMatterReadout g (ctx.LA i.1 * σ * (ctx.LA j.1)ᴴ) (matUnit i j) = 0 :=
  local_letter_cross_order_zero ctx σ τ hσ hτ hDetσ hDetτ hω H hH hKer g hg i j hCross

/-- **Short-Name Top-Level Export 4 (`r1_1c_strictB2_needs_crossOrder_collision`):**
Universal Strict-B2 cross-order collision necessity across every finite nonempty bus `B`. -/
theorem r1_1c_strictB2_needs_crossOrder_collision {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ (j u v : Qubit × B), u.1 = 0 ∧ v.1 = 1 ∧
      compressedEffect ctx.ω.matrix ctx.T j u u ≠ 0 ∧
      compressedEffect ctx.ω.matrix ctx.T j v v ≠ 0 :=
  strictB2_needs_crossOrder_collision ctx H hH hDiag hNe hKer

/-- **Short-Name Top-Level Export 5 (`r1_1c_twoRound_gaugeReal_not_gie`):**
Universal 2-round gauge-real `H` exact PPT threshold exclusion across every `rest > 0` and every
faithful mixed–mixed `1C` model. -/
theorem r1_1c_twoRound_gaugeReal_not_gie
    (m : ConcreteSemantics.Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) [Nonempty (Fin rest)]
    (ctx : QuantumContext (Fin rest))
    (wordLetters : List (LocalLetter (Fin rest)))
    (hWordMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G)
    (hWordEq : localCircuit wordLetters = ctx.T)
    (σ τ : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = σ ⊗ₖ τ)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal1C H)
    (l₁ l₂ : List (LocalLetter (Fin rest))) (hSplit : wordLetters = l₁ ++ l₂)
    (hSites : ((∀ l ∈ l₁, ∃ V, l = .siteB V) ∧ (∀ l ∈ l₂, ∃ U, l = .siteA U)) ∨
              ((∀ l ∈ l₁, ∃ U, l = .siteA U) ∧ (∀ l ∈ l₂, ∃ V, l = .siteB V)))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx (m.point.mediator.reindex e).matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  twoRound_gaugeReal_not_gie m e ctx wordLetters hWordMem hWordEq σ τ hσ hτ hω H hKer hGR
    l₁ l₂ hSplit hSites hOut

/-- **Short-Name Top-Level Export 6 (`r1_1c_single_letter_col_counter_and_DA_kill`):**
Exact `ℚ` 16-element group obstruction `⟨U_A, U_B, D⟩` on `B = Fin 2` refuting single-letter
`⟨g, D⟩ → col(g) = 0` (`D_0(U_A)[(0,0),(0,0)] = 81/625 ≠ 0 ∧ D_0(U_A)[(1,0),(1,0)] = 16/25 ≠ 0`),
with exact `U_A * D_A` population kill (`108/625 ≠ 0`) and reached-comparison failure (`24/25 ≠ 0`). -/
theorem r1_1c_single_letter_col_counter_and_DA_kill :
    ∃ (ω : CMatrix Path Path) (UA UB DA D : CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)))
      (G : Set (CMatrix (Whole (Qubit × Fin 2)) (Whole (Qubit × Fin 2)))),
      (∃ uLoc : CMatrix (Qubit × (Qubit × Fin 2)) (Qubit × (Qubit × Fin 2)),
        UA = localLiftA uLoc ∧ UB = localLiftB uLoc) ∧
      (∃ dLoc : CMatrix (Qubit × (Qubit × Fin 2)) (Qubit × (Qubit × Fin 2)),
        DA = localLiftA dLoc) ∧
      UA ∈ G ∧ UB ∈ G ∧ D ∈ G ∧
      (∀ W ∈ G, Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧
      (∀ W₁ ∈ G, ∀ W₂ ∈ G, W₁ * W₂ ∈ G) ∧
      (∀ W ∈ G, Wᴴ ∈ G) ∧
      (∀ W ∈ G, ∀ X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2),
        (∀ i, X i i = 0) → X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0 →
        partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ) = 0 ∧
        ∀ j : Qubit × Fin 2, (compressedEffect ω W j * X).trace = 0) ∧
      compressedEffect ω UA (0, 0) (0, 0) (0, 0) = (81 / 625 : ℂ) ∧
      compressedEffect ω UA (0, 0) (1, 0) (1, 0) = (16 / 25 : ℂ) ∧
      (compressedEffect ω (UA * DA) (0, 0) * matUnit (0, 0) (1, 0)).trace = (108 / 625 : ℂ) ∧
      DA ∉ G ∧
      (UAᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal (fun i : Qubit × Fin 2 =>
        if i.1 = 0 then (1 : ℂ) else -1)) * UA) ((0, 0), (0, 0)) ((0, 0), (0, 1)) = (24 / 25 : ℂ) := by
  obtain ⟨hUA, hUB, hD, hUnit, hMul, hAdj, hHann, h00, h10, hKill, hNotMem, hRC⟩ :=
    single_letter_col_counter_and_DA_kill
  exact ⟨_, _, _, _, _, _, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, hUA, hUB, hD, hUnit, hMul, hAdj, hHann,
    h00, h10, hKill, hNotMem, hRC⟩

end SixBirdsQGGR.Verdict
