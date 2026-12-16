import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Shared

/-!
# Diagonal B1 Type II — `RayAB4` Shared-Pair Core Engines (Faithful `rank = 4`, `PosDef ω`)

Modular engines for `L3-SharedPair-V11` on faithful `ctx.ω.matrix.PosDef`:
1. `ab4_closed_4x4_half_mono_both_false`: Axis-agnostic, phase-agnostic, square-root-free polynomial
   determinant contradiction killing half-merge both-`MonoA` on ALL Closed `4×4` blocks (`A`-split or
   `B`-split, arbitrary `vA, vAB, U01, U11, λ, μ`).
2. `ab4_shared_pair_full_n0_close`: Universal closure for aligned `vA(m) ∥ uY t0` with a full-4-row
   Bob partner `n0` (`vA(n0) ∥ uY t0`, `vB(n0) ∥ vB(m)^⊥`) across all 4 subcases (full pair →
   `ColRayB2 W' m`; both `MonoA` → contradiction; mixed `MonoA + PairA` → singleton; both external
   `PairA` → `⟨ψ1|S(k0,k2)|ψ4⟩` + `L3-MixedExt-V11` Application I giving `2 d0 = 0`).
3. `ab4_shared_pair_split_n0_n1_false`: Universal contradiction for aligned `vA(m) ∥ uY t0` with two
   distinct split `|uY t0, vBp⟩` partners `n0` on `{r1, r3}` and `n1` on `{r2, r4}` (handling `MonoA`
   via singleton `m`, full pairing via singleton `m`, and two external `PairA` via `s1 = s0, s2 = 1 - s0`
   + `L3-MixedExt-V11` Application II).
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

section B1TypeIIRankGe3RayAB4Shared2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: Pure `2×2` Determinant & Polynomial Identities for `ab4_closed_4x4_half_mono_both_false` -/

/-- PSD quadratic form nonnegativity for `ctx.ω.matrix` on `Path → ℂ`. -/
lemma omega_quad_nonneg {ctx : QuantumContext B} (x : Path → ℂ) :
    0 ≤ (star x ⬝ᵥ ctx.ω.matrix.mulVec x).re ∧ (star x ⬝ᵥ ctx.ω.matrix.mulVec x).im = 0 := by
  have h1 := ctx.ω.positive.2 (Finsupp.equivFunOnFinite.symm x)
  have hEq :
      ((Finsupp.equivFunOnFinite.symm x).sum fun i xi =>
        (Finsupp.equivFunOnFinite.symm x).sum fun j xj =>
          star xi * ctx.ω.matrix i j * xj) =
      star x ⬝ᵥ ctx.ω.matrix.mulVec x := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (x i) * ctx.ω.matrix i j * x j = star (x i) * (ctx.ω.matrix i j * x j)
    ring
  rw [hEq, Complex.le_def] at h1
  exact ⟨h1.1, h1.2.symm⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For any `2×2` vectors `q1, q2, u1, u2` and unit scalars `c1, c2`, the determinant of
`c1 • |q1⟩⟨u1| + c2 • |q2⟩⟨u2|` is `c1 * c2 * (q1 0 * q2 1 - q1 1 * q2 0) * star (u1 0 * u2 1 - u1 1 * u2 0)`. -/
lemma det_add_rank1_eq (q1 q2 u1 u2 : Qubit → ℂ) (c1 c2 : ℂ) :
    (c1 • Matrix.vecMulVec q1 (star u1) + c2 • Matrix.vecMulVec q2 (star u2)).det =
      c1 * c2 * (q1 0 * q2 1 - q1 1 * q2 0) * star (u1 0 * u2 1 - u1 1 * u2 0) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, star_sub, star_mul']
  ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For unit vectors `u, v : Qubit → ℂ`, `‖u 0 * v 1 - u 1 * v 0‖ ^ 2 = 1 - ‖∑ i, star (u i) * v i‖ ^ 2`. -/
lemma norm_sq_det2_unit {u v : Qubit → ℂ}
    (hu : ∑ i : Qubit, star (u i) * u i = 1) (hv : ∑ i : Qubit, star (v i) * v i = 1) :
    ‖u 0 * v 1 - u 1 * v 0‖ ^ 2 = 1 - ‖∑ i : Qubit, star (u i) * v i‖ ^ 2 := by
  have hC : ((‖u 0 * v 1 - u 1 * v 0‖ ^ 2 : ℝ) : ℂ) + ((‖∑ i : Qubit, star (u i) * v i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : ((‖u 0 * v 1 - u 1 * v 0‖ ^ 2 : ℝ) : ℂ) =
        (u 0 * v 1 - u 1 * v 0) * star (u 0 * v 1 - u 1 * v 0) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((‖∑ i : Qubit, star (u i) * v i‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : Qubit, star (u i) * v i) * star (∑ i : Qubit, star (u i) * v i) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
    have hProd : (∑ i : Qubit, star (u i) * u i) * (∑ j : Qubit, star (v j) * v j) = 1 := by
      rw [hu, hv, mul_one]
    rw [← hProd]
    simp only [Fin.sum_univ_two, star_sub, star_add, star_mul', star_star]; ring
  have hRe := congrArg Complex.re hC
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hRe
  linarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For a `2×2` unitary `V` (`Vᴴ * V = 1`) and ONB `{u, u⊥}`, `‖⟨u⊥ | V | u⊥⟩‖ = ‖⟨u | V | u⟩‖`. -/
lemma norm_unitary_diag_onb {V : CMatrix Qubit Qubit} (hVL : Vᴴ * V = 1)
    {u up : Qubit → ℂ} (hu : ∑ i : Qubit, star (u i) * u i = 1)
    (hup : ∑ i : Qubit, star (up i) * up i = 1) (horth : ∑ i : Qubit, star (u i) * up i = 0) :
    ‖∑ i : Qubit, star (up i) * V.mulVec up i‖ = ‖∑ i : Qubit, star (u i) * V.mulVec u i‖ := by
  let M : CMatrix Qubit Qubit := fun i j => if j = 0 then u i else up i
  have hML : Mᴴ * M = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using hu
    · simpa using horth
    · have hs := congrArg star horth; simp only [star_sum, star_mul', star_star, star_zero] at hs
      simpa [Fin.sum_univ_two, mul_comm] using hs
    · simpa using hup
  have hMR : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
  let U : CMatrix Qubit Qubit := Mᴴ * V * M
  have hUL : Uᴴ * U = 1 := by
    calc Uᴴ * U = Mᴴ * Vᴴ * (M * Mᴴ) * V * M := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Mᴴ * (Vᴴ * V) * M := by rw [hMR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVL, Matrix.mul_one, hML]
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hU00 : U 0 0 = ∑ i : Qubit, star (u i) * V.mulVec u i := by
    simp only [U, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, ite_true]; ring
  have hU11 : U 1 1 = ∑ i : Qubit, star (up i) * V.mulVec up i := by
    simp only [U, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
  have hL0 := congrFun (congrFun hUL 0) 0
  have hR1 := congrFun (congrFun hUR 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Fin.sum_univ_two] at hL0 hR1
  have hEq : star (U 1 1) * U 1 1 = star (U 0 0) * U 0 0 := by linear_combination hR1 - hL0
  have hSq : ‖U 1 1‖ ^ 2 = ‖U 0 0‖ ^ 2 := by
    have hC := congrArg Complex.re hEq
    have hN : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hN, hN] at hC; exact hC
  rw [← hU00, ← hU11]
  nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 1)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Square-Root-Free Polynomial Contradiction Identity:**
For any `u1, v1, u2, v2 : ℂ` with `‖u1‖² + ‖v1‖² + ‖u2‖² + ‖v2‖² = 1`, `‖u1‖² * ‖v1‖² = ‖u2‖² * ‖v2‖²`,
`(u2 * star v2).re = -(u1 * star v1).re`, and `0 ≤ lam < 1`, it is IMPOSSIBLE to have BOTH
`‖(u1 + v1)² - lam * (u1 - v1)²‖² = 16 * lam² * ‖u1‖² * ‖v1‖²` AND
`‖(u2 + v2)² - lam * (u2 - v2)²‖² = 16 * lam² * ‖u2‖² * ‖v2‖²`! -/
lemma closed_4x4_poly_det_contradiction {u1 v1 u2 v2 : ℂ} {lam : ℝ}
    (hLam0 : 0 ≤ lam) (hLam1 : lam < 1)
    (hSum : ‖u1‖ ^ 2 + ‖v1‖ ^ 2 + ‖u2‖ ^ 2 + ‖v2‖ ^ 2 = 1)
    (hOpp : (u2 * star v2).re = -(u1 * star v1).re)
    (hEq1 : ‖(u1 + v1) ^ 2 - (lam : ℂ) * (u1 - v1) ^ 2‖ ^ 2 = 16 * lam ^ 2 * ‖u1‖ ^ 2 * ‖v1‖ ^ 2)
    (hEq2 : ‖(u2 + v2) ^ 2 - (lam : ℂ) * (u2 - v2) ^ 2‖ ^ 2 = 16 * lam ^ 2 * ‖u2‖ ^ 2 * ‖v2‖ ^ 2) :
    False := by
  have hFactor : ∀ u v : ℂ,
      ‖(u + v) ^ 2 - (lam : ℂ) * (u - v) ^ 2‖ ^ 2 - 16 * lam ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 =
      (1 - lam) * ((1 - lam) * ((‖u‖ ^ 2) ^ 2 + (‖v‖ ^ 2) ^ 2 + 4 * ((u * star v).re) ^ 2) +
        2 * (‖u‖ ^ 2) * (‖v‖ ^ 2) * (1 + 7 * lam) +
        4 * (1 + lam) * (‖u‖ ^ 2 + ‖v‖ ^ 2) * (u * star v).re) := by
    intro u v
    have hNorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hR : (u * star v).re = u.re * v.re + u.im * v.im := by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hNorm ((u + v) ^ 2 - (lam : ℂ) * (u - v) ^ 2), hNorm u, hNorm v, hR]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sq]
    ring
  have h1 := hFactor u1 v1; rw [hEq1, sub_self] at h1
  have h2 := hFactor u2 v2; rw [hEq2, sub_self] at h2
  have h1' : (1 - lam) * ((‖u1‖ ^ 2) ^ 2 + (‖v1‖ ^ 2) ^ 2 + 4 * ((u1 * star v1).re) ^ 2) +
      2 * (‖u1‖ ^ 2) * (‖v1‖ ^ 2) * (1 + 7 * lam) +
      4 * (1 + lam) * (‖u1‖ ^ 2 + ‖v1‖ ^ 2) * (u1 * star v1).re = 0 := by
    have h0 := (mul_eq_zero.mp h1.symm).resolve_left (by linarith); exact h0
  have h2' : (1 - lam) * ((‖u2‖ ^ 2) ^ 2 + (‖v2‖ ^ 2) ^ 2 + 4 * ((u2 * star v2).re) ^ 2) +
      2 * (‖u2‖ ^ 2) * (‖v2‖ ^ 2) * (1 + 7 * lam) +
      4 * (1 + lam) * (‖u2‖ ^ 2 + ‖v2‖ ^ 2) * (u2 * star v2).re = 0 := by
    have h0 := (mul_eq_zero.mp h2.symm).resolve_left (by linarith); exact h0
  have hA1 : 0 ≤ ‖u1‖ ^ 2 := sq_nonneg _
  have hB1 : 0 ≤ ‖v1‖ ^ 2 := sq_nonneg _
  have hA2 : 0 ≤ ‖u2‖ ^ 2 := sq_nonneg _
  have hB2 : 0 ≤ ‖v2‖ ^ 2 := sq_nonneg _
  by_cases hR : 0 ≤ (u1 * star v1).re
  · have hPos1 : 0 ≤ 2 * ‖u1‖ ^ 2 * ‖v1‖ ^ 2 * (1 + 7 * lam) := by positivity
    have hPos2 : 0 ≤ 4 * (1 + lam) * (‖u1‖ ^ 2 + ‖v1‖ ^ 2) * (u1 * star v1).re := by positivity
    have hQuad0 : (‖u1‖ ^ 2) ^ 2 + (‖v1‖ ^ 2) ^ 2 + 4 * ((u1 * star v1).re) ^ 2 = 0 := by nlinarith
    have hU1 : ‖u1‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖u1‖ ^ 2), sq_nonneg (‖v1‖ ^ 2), sq_nonneg (u1 * star v1).re]
    have hV1 : ‖v1‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖u1‖ ^ 2), sq_nonneg (‖v1‖ ^ 2), sq_nonneg (u1 * star v1).re]
    have hR0 : (u1 * star v1).re = 0 := by nlinarith [sq_nonneg (‖u1‖ ^ 2), sq_nonneg (‖v1‖ ^ 2), sq_nonneg (u1 * star v1).re]
    have hR20 : (u2 * star v2).re = 0 := by linarith
    have hSum2 : ‖u2‖ ^ 2 + ‖v2‖ ^ 2 = 1 := by linarith
    have hPos2' : 0 ≤ 2 * ‖u2‖ ^ 2 * ‖v2‖ ^ 2 * (1 + 7 * lam) := by positivity
    have hSqPos : 0 < (‖u2‖ ^ 2) ^ 2 + (‖v2‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg (‖u2‖ ^ 2 - ‖v2‖ ^ 2)]
    rw [hR20] at h2'
    nlinarith
  · push_neg at hR
    have hR2 : 0 < (u2 * star v2).re := by linarith
    have hPos1 : 0 ≤ 2 * ‖u2‖ ^ 2 * ‖v2‖ ^ 2 * (1 + 7 * lam) := by positivity
    have hPos2 : 0 ≤ 4 * (1 + lam) * (‖u2‖ ^ 2 + ‖v2‖ ^ 2) * (u2 * star v2).re := by positivity
    have hQuad0 : (‖u2‖ ^ 2) ^ 2 + (‖v2‖ ^ 2) ^ 2 + 4 * ((u2 * star v2).re) ^ 2 = 0 := by nlinarith
    have hR20 : (u2 * star v2).re = 0 := by nlinarith [sq_nonneg (‖u2‖ ^ 2), sq_nonneg (‖v2‖ ^ 2), sq_nonneg (u2 * star v2).re]
    linarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Pure-Algebraic `lam = 1` Hadamard Rank-1 Contradiction (`closed_4x4_lam1_hadamard_contradiction`):**
At `lam = 1` (`‖φ‖ = 1`), if 4 orthogonal-phase columns (`η : Fin 4 → Fin 4 → ℂ`, `H * Hᴴ = 4 I₄`)
with unit vectors `v : Fin 4 → Qubit → ℂ` (`v 0 ⊥ v 1`, `v 2 ⊥ v 3`) satisfy the `lam = 1` matrix
orthogonality `A k1 * (A k2)ᴴ = 0` for all `k1 ≠ k2`, then `False`! -/
lemma closed_4x4_lam1_hadamard_contradiction
    {t0 : Qubit} {z00 z01 z10 z11 φ : ℂ}
    {v : Fin 4 → Qubit → ℂ} {η : Fin 4 → Fin 4 → ℂ}
    {W3 W4 : CMatrix Qubit Qubit}
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hz10 : ‖z10‖ = 1) (hz11 : ‖z11‖ = 1) (hφ : ‖φ‖ = 1)
    (hZorth : z00 * star z01 + z10 * star z11 = 0)
    (hv : ∀ k, ∑ c : Qubit, star (v k c) * v k c = 1)
    (hη : ∀ k i, ‖η k i‖ = 1)
    (hW3L : W3ᴴ * W3 = 1) (hW4L : W4ᴴ * W4 = 1)
    (hPreOrth : ∀ k1 k2 : Fin 4, k1 ≠ k2 → ∑ i : Fin 4, η k1 i * star (η k2 i) = 0)
    (hAorth : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      let A : Fin 4 → Matrix Qubit (Fin 4) ℂ := fun k i j =>
        match j with
        | 0 => (∑ a, star (uY t0 a) * v k a) * (if i = 0 then z00 * η k 0 else z01 * star φ * η k 1)
        | 1 => (∑ a, star (uY (1 - t0) a) * v k a) * (if i = 0 then z10 * η k 0 else z11 * star φ * η k 1)
        | 2 => η k 2 * W3.mulVec (v k) i
        | 3 => η k 3 * W4.mulVec (v k) i
      A k1 * (A k2)ᴴ = 0) :
    False := by
  let a : Fin 4 → ℂ := fun k => ∑ x, star (uY t0 x) * v k x
  let b : Fin 4 → ℂ := fun k => ∑ x, star (uY (1 - t0) x) * v k x
  let A : Fin 4 → Matrix Qubit (Fin 4) ℂ := fun k i j =>
    match j with
    | 0 => a k * (if i = 0 then z00 * η k 0 else z01 * star φ * η k 1)
    | 1 => b k * (if i = 0 then z10 * η k 0 else z11 * star φ * η k 1)
    | 2 => η k 2 * W3.mulVec (v k) i
    | 3 => η k 3 * W4.mulVec (v k) i
  have hOrth : ∀ k1 k2 : Fin 4, k1 ≠ k2 → A k1 * (A k2)ᴴ = 0 := hAorth
  have hNormAB : ∀ k : Fin 4, a k * star (a k) + b k * star (b k) = 1 := by
    intro k
    have hI := uY_complete t0
    calc a k * star (a k) + b k * star (b k)
        = ∑ x : Qubit, ∑ y : Qubit, star (v k x) *
            (uY t0 x * star (uY t0 y) + uY (1 - t0) x * star (uY (1 - t0) y)) * v k y := by
          simp only [a, b, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      _ = ∑ x : Qubit, ∑ y : Qubit, star (v k x) * (if x = y then 1 else 0) * v k y := by simp_rw [hI]
      _ = ∑ x : Qubit, star (v k x) * v k x := by
          simp only [Fin.sum_univ_two, ite_true, show (0 : Qubit) ≠ 1 by decide,
            show (1 : Qubit) ≠ 0 by decide, ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      _ = 1 := hv k
  -- Step 1: Every `M k := A k * (A k)ᴴ` has `Tr(M k) = 4`, hence has a nonzero diagonal entry!
  have hDiagNZ : ∀ k : Fin 4, ∃ i : Qubit, (A k * (A k)ᴴ) i i ≠ 0 := by
    intro k
    have hTr : (A k * (A k)ᴴ) 0 0 + (A k * (A k)ᴴ) 1 1 = 4 := by
      have hW3u := unit_mulVec_unit hW3L (hv k)
      have hW4u := unit_mulVec_unit hW4L (hv k)
      have hA_exp : (A k * (A k)ᴴ) 0 0 + (A k * (A k)ᴴ) 1 1 =
          (a k * star (a k)) * ((z00 * star z00) * (η k 0 * star (η k 0)) +
            (z01 * star z01) * (φ * star φ) * (η k 1 * star (η k 1))) +
          (b k * star (b k)) * ((z10 * star z10) * (η k 0 * star (η k 0)) +
            (z11 * star z11) * (φ * star φ) * (η k 1 * star (η k 1))) +
          (η k 2 * star (η k 2)) * (∑ i : Qubit, star (W3.mulVec (v k) i) * W3.mulVec (v k) i) +
          (η k 3 * star (η k 3)) * (∑ i : Qubit, star (W4.mulVec (v k) i) * W4.mulVec (v k) i) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_two, A,
          ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_star]; ring
      rw [hA_exp, norm_one_mul_star hz00, norm_one_mul_star hz01, norm_one_mul_star hz10,
          norm_one_mul_star hz11, norm_one_mul_star hφ, norm_one_mul_star (hη k 0),
          norm_one_mul_star (hη k 1), norm_one_mul_star (hη k 2), norm_one_mul_star (hη k 3),
          hW3u, hW4u]
      linear_combination 2 * hNormAB k
    by_contra hAll; push_neg at hAll
    rw [hAll 0, hAll 1, zero_add] at hTr; norm_num at hTr
  -- Step 2: Every `M k := A k * (A k)ᴴ` has `det(M k) = 0` via a `5×5` zero-padded matrix `Rpad`!
  have hDet0 : ∀ k0 : Fin 4, (A k0 * (A k0)ᴴ).det = 0 := by
    intro k0; by_contra hDetNZ
    let other : Fin 3 → Fin 4 := fun t =>
      if t.val < k0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
    have hOther_ne : ∀ t : Fin 3, other t ≠ k0 := fun t => by
      dsimp only [other]; split_ifs with h <;> (intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega)
    have hOther_inj : ∀ t1 t2 : Fin 3, other t1 = other t2 → t1 = t2 := fun t1 t2 hEq => by
      dsimp only [other] at hEq
      split_ifs at hEq with h1 h2 h2 <;> (have := congrArg Fin.val hEq; dsimp only at this; ext; omega)
    choose idx hIdxNZ using fun t : Fin 3 => hDiagNZ (other t)
    let Rpad : Matrix (Fin 5) (Fin 5) ℂ := fun r c =>
      if hc : c.val < 4 then
        match r with
        | 0 => A k0 0 ⟨c.val, hc⟩
        | 1 => A k0 1 ⟨c.val, hc⟩
        | 2 => A (other 0) (idx 0) ⟨c.val, hc⟩
        | 3 => A (other 1) (idx 1) ⟨c.val, hc⟩
        | 4 => A (other 2) (idx 2) ⟨c.val, hc⟩
      else 0
    have hRpad_det : Rpad.det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (4 : Fin 5)
      intro r; simp [Rpad]
    have hG_eq : ∀ r1 r2 : Fin 5, (Rpad * Rpadᴴ) r1 r2 =
        if r1.val < 2 ∧ r2.val < 2 then (A k0 * (A k0)ᴴ) (if r1.val = 0 then 0 else 1) (if r2.val = 0 then 0 else 1)
        else if r1 = r2 then
          match r1 with
          | 2 => (A (other 0) * (A (other 0))ᴴ) (idx 0) (idx 0)
          | 3 => (A (other 1) * (A (other 1))ᴴ) (idx 1) (idx 1)
          | 4 => (A (other 2) * (A (other 2))ᴴ) (idx 2) (idx 2)
          | _ => 0
        else 0 := by
      have hDot : ∀ (p q : Fin 4) (ip iq : Qubit),
          ∑ c : Fin 5, (if hc : c.val < 4 then A p ip ⟨c.val, hc⟩ else 0) *
            star (if hc : c.val < 4 then A q iq ⟨c.val, hc⟩ else 0) = (A p * (A q)ᴴ) ip iq := by
        intro p q ip iq
        simp only [Fin.sum_univ_five, Fin.sum_univ_four, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp
      have hZ : ∀ (p q : Fin 4) (ip iq : Qubit), p ≠ q → (A p * (A q)ᴴ) ip iq = 0 := fun p q ip iq hne => by
        rw [hOrth p q hne]; rfl
      intro r1 r2
      fin_cases r1 <;> fin_cases r2 <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Rpad, hDot]
      all_goals first
        | rfl
        | (simp only [Fin.isValue, Fin.reduceFinMk,
            Nat.reduceLT, and_self, and_false, false_and, ite_true, ite_false,
            Fin.reduceEq, show (1 : ℕ) ≠ 0 by decide];
           first | rfl | exact hZ _ _ _ _ (hOther_ne _).symm | exact hZ _ _ _ _ (hOther_ne _)
                 | exact hZ _ _ _ _ (fun h => by have := hOther_inj _ _ h; simp at this))
    have hG_det_eq : (Rpad * Rpadᴴ).det = (A k0 * (A k0)ᴴ).det *
        (A (other 0) * (A (other 0))ᴴ) (idx 0) (idx 0) *
        (A (other 1) * (A (other 1))ᴴ) (idx 1) (idx 1) *
        (A (other 2) * (A (other 2))ᴴ) (idx 2) (idx 2) := by
      let B3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun t : Fin 3 =>
        (A (other t) * (A (other t))ᴴ) (idx t) (idx t)
      let e5 : Fin 5 ≃ Fin 2 ⊕ Fin 3 := (finSumFinEquiv (m := 2) (n := 3)).symm
      have hBlock : (Rpad * Rpadᴴ).reindex e5 e5 = Matrix.fromBlocks (A k0 * (A k0)ᴴ) 0 0 B3 := by
        ext a b
        rcases a with a | a <;> rcases b with b | b <;>
          (fin_cases a <;> fin_cases b <;>
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, B3, Matrix.diagonal,
              e5, finSumFinEquiv, hG_eq])
      have hD1 : (Rpad * Rpadᴴ).det = ((Rpad * Rpadᴴ).reindex e5 e5).det := (Matrix.det_reindex_self e5 _).symm
      rw [hD1, hBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Fin.prod_univ_three]
      ring
    have hG_det0 : (Rpad * Rpadᴴ).det = 0 := by rw [Matrix.det_mul, hRpad_det, zero_mul]
    rw [hG_det0] at hG_det_eq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hDetNZ (hIdxNZ 0)) (hIdxNZ 1)) (hIdxNZ 2) hG_det_eq.symm
  -- Step 3: From `det(A k * (A k)ᴴ) = 0`, extract `a k = 0 ∨ b k = 0` AND the exact ray `W3 v k`!
  have hColProp : ∀ k : Fin 4, (b k = 0 ∨ a k = 0) ∧
      ∃ w : Qubit → ℂ, w ≠ 0 ∧ (∀ j : Fin 4, ∑ i : Qubit, star (A k i j) * w i = 0) := by
    intro k
    let M : CMatrix Qubit Qubit := A k * (A k)ᴴ
    have hMd : M.det = 0 := hDet0 k
    have hM00_11 : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
      rw [Matrix.det_fin_two] at hMd; linear_combination hMd
    obtain ⟨w, hw_ne, hw_ker⟩ : ∃ w : Qubit → ℂ, w ≠ 0 ∧ M.mulVec w = 0 := by
      by_cases h00 : M 0 0 = 0
      · have hProd0 : M 0 1 * M 1 0 = 0 := by rw [← hM00_11, h00, zero_mul]
        have hM10 : M 1 0 = star (M 0 1) := by
          simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have h01 : M 0 1 = 0 := by
          rcases mul_eq_zero.mp hProd0 with h | h
          · exact h
          · rw [hM10] at h; exact star_eq_zero.mp h
        have h10 : M 1 0 = 0 := by rw [hM10, h01, star_zero]
        refine ⟨fun i => if i = 0 then 1 else 0, fun h => by simpa using congrFun h 0, ?_⟩
        ext i; rcases qubit_cases i with rfl | rfl <;>
          simp [Matrix.mulVec, dotProduct, h00, h10]
      · refine ⟨fun i => if i = 0 then -M 0 1 else M 0 0, fun h => h00 (by simpa using congrFun h 1), ?_⟩
        ext i; rcases qubit_cases i with rfl | rfl
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ite_true,
            show (1 : Qubit) ≠ 0 by decide, ite_false, Pi.zero_apply]
          linear_combination hM00_11
    have hColOrth : ∀ j : Fin 4, ∑ i : Qubit, star (A k i j) * w i = 0 := by
      have hQuad : ∑ j : Fin 4, ‖∑ i : Qubit, star (A k i j) * w i‖ ^ 2 = 0 := by
        have hC : ∑ j : Fin 4, (∑ i : Qubit, star (A k i j) * w i) * star (∑ i : Qubit, star (A k i j) * w i) = 0 := by
          have h1 : ∑ i : Qubit, star (w i) * M.mulVec w i = 0 := by rw [hw_ker]; simp
          have h2 : ∑ i : Qubit, star (w i) * M.mulVec w i =
              ∑ j : Fin 4, (∑ i : Qubit, star (A k i j) * w i) * star (∑ i : Qubit, star (A k i j) * w i) := by
            simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fin.sum_univ_four, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          rw [← h2]; exact h1
        have hRe := congrArg Complex.re hC
        simp only [Complex.re_sum, Complex.zero_re] at hRe
        rw [← hRe]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      intro j
      have hNN : ∀ t : Fin 4, 0 ≤ ‖∑ i : Qubit, star (A k i t) * w i‖ ^ 2 := fun _ => sq_nonneg _
      have hSq0 : ‖∑ i : Qubit, star (A k i j) * w i‖ ^ 2 = 0 := by
        have hLe := Finset.single_le_sum (fun t _ => hNN t) (Finset.mem_univ j)
        linarith [hNN j]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq0)
    refine ⟨?_, w, hw_ne, hColOrth⟩
    by_contra hBoth; push_neg at hBoth
    have h0 := hColOrth 0; have h1 := hColOrth 1
    simp only [A, Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_star] at h0 h1
    have hE0 : star (z00 * η k 0) * w 0 + star (z01 * star φ * η k 1) * w 1 = 0 := by
      have hFac : star (a k) * (star (z00 * η k 0) * w 0 + star (z01 * star φ * η k 1) * w 1) = 0 := by
        simp only [star_mul', star_star]; linear_combination h0
      exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hBoth.2)
    have hE1 : star (z10 * η k 0) * w 0 + star (z11 * star φ * η k 1) * w 1 = 0 := by
      have hFac : star (b k) * (star (z10 * η k 0) * w 0 + star (z11 * star φ * η k 1) * w 1) = 0 := by
        simp only [star_mul', star_star]; linear_combination h1
      exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hBoth.1)
    -- Determinant of `[star(z00 η0), star(z01 φ* η1); star(z10 η0), star(z11 φ* η1)]` is `≠ 0`!
    have hDetZ : star (z00 * η k 0) * star (z11 * star φ * η k 1) -
        star (z01 * star φ * η k 1) * star (z10 * η k 0) ≠ 0 := by
      have hZrel : z00 * z11 - z01 * z10 ≠ 0 := by
        intro hEq
        have h1 : z00 * (z00 * star z01 + z10 * star z11) = 0 := by rw [hZorth, mul_zero]
        have h2 : z00 * z11 = z01 * z10 := sub_eq_zero.mp hEq
        have h3 : (z00 * star z01) * (z00 * star z00 + z10 * star z10) = 0 := by
          have hs := norm_one_mul_star hz11
          have h4 : z00 * star z01 * (z00 * z11) * star z11 + z00 * star z01 * (z10 * star z11) * z11 =
              z00 * star z01 * z11 * (z00 * star z11 + z10 * star z11) := by ring
          -- Simpler: directly compute `‖z00 * z11 - z01 * z10‖ = 2`!
          have hZ1 : z10 * star z11 = -(z00 * star z01) := by linear_combination hZorth
          have hZ1' : z01 * z10 = -(z00 * z11) := by
            calc z01 * z10 = z01 * z10 * (z11 * star z11) := by rw [norm_one_mul_star hz11, mul_one]
              _ = z01 * (z10 * star z11) * z11 := by ring
              _ = z01 * (-(z00 * star z01)) * z11 := by rw [hZ1]
              _ = -(z00 * z11 * (z01 * star z01)) := by ring
              _ = -(z00 * z11) := by rw [norm_one_mul_star hz01, mul_one]
          rw [hZ1'] at h2
          have h0 : 2 * (z00 * z11) = 0 := by linear_combination h2
          have hNz : (2 : ℂ) * (z00 * z11) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hz00) (norm_one_ne_zero hz11))
          exact (hNz h0).elim
        exact (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz00) (star_ne_zero.mpr (norm_one_ne_zero hz01)))
          (by rw [norm_one_mul_star hz00, norm_one_mul_star hz10]; norm_num)) h3
      have hFact : star (z00 * η k 0) * star (z11 * star φ * η k 1) -
          star (z01 * star φ * η k 1) * star (z10 * η k 0) =
          star (z00 * z11 - z01 * z10) * (φ * star (η k 0) * star (η k 1)) := by
        simp only [star_sub, star_mul', star_star]; ring
      rw [hFact]
      exact mul_ne_zero (star_ne_zero.mpr hZrel)
        (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hφ) (star_ne_zero.mpr (norm_one_ne_zero (hη k 0))))
          (star_ne_zero.mpr (norm_one_ne_zero (hη k 1))))
    have hw0 : w 0 = 0 := by
      have h : (star (z00 * η k 0) * star (z11 * star φ * η k 1) -
          star (z01 * star φ * η k 1) * star (z10 * η k 0)) * w 0 = 0 := by
        linear_combination star (z11 * star φ * η k 1) * hE0 - star (z01 * star φ * η k 1) * hE1
      exact (mul_eq_zero.mp h).resolve_left hDetZ
    have hw1 : w 1 = 0 := by
      rw [hw0, mul_zero, zero_add] at hE0
      exact (mul_eq_zero.mp hE0).resolve_left
        (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (norm_one_ne_zero hφ))) (norm_one_ne_zero (hη k 1))))
    exact hw_ne (funext fun i => by rcases qubit_cases i with rfl | rfl <;> assumption)
  -- Step 4: Every `k : Fin 4` has the EXACT SAME ratio `η k 0 * star (η k 1) = η 0 0 * star (η 0 1)`!
  have hRatioEq : ∀ k : Fin 4, η k 0 * star (η k 1) = η 0 0 * star (η 0 1) := by
    -- Express `W3 *ᵥ (uY t0)` and `W3 *ᵥ (uY (1 - t0))` (an ONB of `ℂ²`!)
    let e0 : Qubit → ℂ := W3.mulVec (uY t0)
    let e1 : Qubit → ℂ := W3.mulVec (uY (1 - t0))
    have he0 : ∑ i, star (e0 i) * e0 i = 1 := unit_mulVec_unit hW3L (by simpa using uY_orth t0 t0)
    have he1 : ∑ i, star (e1 i) * e1 i = 1 := unit_mulVec_unit hW3L (by simpa using uY_orth (1 - t0) (1 - t0))
    have he01 : ∑ i, star (e0 i) * e1 i = 0 := by
      have h1 : ∑ i, star (W3.mulVec (uY t0) i) * W3.mulVec (uY (1 - t0)) i =
          ∑ x, star (uY t0 x) * uY (1 - t0) x := by
        calc ∑ i, star (W3.mulVec (uY t0) i) * W3.mulVec (uY (1 - t0)) i
            = ∑ x1, ∑ x2, star (uY t0 x1) * (W3ᴴ * W3) x1 x2 * uY (1 - t0) x2 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Fin.sum_univ_two, star_add, star_mul']; ring
          _ = ∑ x1, ∑ x2, star (uY t0 x1) * (1 : CMatrix Qubit Qubit) x1 x2 * uY (1 - t0) x2 := by rw [hW3L]
          _ = ∑ x, star (uY t0 x) * uY (1 - t0) x := by simp [Matrix.one_apply, Fin.sum_univ_two]
      rw [h1]; have hne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
      simpa [hne] using uY_orth t0 (1 - t0)
    -- Show `e0 0 * e0 1 ≠ 0`? No, even cleaner: directly equate `u_{k±} ∥ e0 / e1`!
    -- For each `k`: either `b k = 0` (so `v k = a k • uY t0`, `W3 v k = a k • e0`, hence `w_k ⊥ e0` and `w_k ⊥ u_{k+}`, so `u_{k+} ⊥ e1`)
    -- OR `a k = 0` (so `v k = b k • uY (1-t0)`, `W3 v k = b k • e1`, hence `w_k ⊥ e1` and `w_k ⊥ u_{k-}`, so `u_{k-} ⊥ e0`)!
    have hOrthE : ∀ k : Fin 4,
        star (e1 0) * (z00 * η k 0) + star (e1 1) * (z01 * star φ * η k 1) = 0 ∨
        star (e0 0) * (z10 * η k 0) + star (e0 1) * (z11 * star φ * η k 1) = 0 := by
      intro k
      obtain ⟨hAB, w, hw_ne, hColO⟩ := hColProp k
      have hExpandV : ∀ x, v k x = a k * uY t0 x + b k * uY (1 - t0) x := fun x => by
        have hI := uY_complete t0
        have hS : v k x = ∑ y, (uY t0 x * star (uY t0 y) + uY (1 - t0) x * star (uY (1 - t0) y)) * v k y := by
          simp_rw [hI x]; rcases qubit_cases x with rfl | rfl <;> simp
        rw [hS]; simp only [a, b, Fin.sum_univ_two]; ring
      have hDet2Orth : ∀ (p q u : Qubit → ℂ), u ≠ 0 →
          (∑ i, star (p i) * u i = 0) → (∑ i, star (q i) * u i = 0) →
          p 0 * q 1 - p 1 * q 0 = 0 := by
        intro p q u hu hp hq
        simp only [Fin.sum_univ_two] at hp hq
        by_cases hu0 : u 0 = 0
        · have hu1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by rcases qubit_cases i with rfl | rfl <;> assumption)
          rw [hu0, mul_zero, zero_add] at hp hq
          have hp1 : p 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hu1)
          have hq1 : q 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right hu1)
          rw [hp1, hq1]; ring
        · have h1 : (star (p 0) * star (q 1) - star (p 1) * star (q 0)) * u 0 = 0 := by
            linear_combination star (q 1) * hp - star (p 1) * hq
          have h2 := (mul_eq_zero.mp h1).resolve_right hu0
          have hs := congrArg star h2; simp only [star_sub, star_mul', star_star, star_zero] at hs; exact hs
      have hW3k : ∑ i, star (W3.mulVec (v k) i) * w i = 0 := by
        have h2 := hColO 2; simp only [A, star_mul'] at h2
        have hFac : star (η k 2) * ∑ i, star (W3.mulVec (v k) i) * w i = 0 := by
          rw [Finset.mul_sum]; simpa [mul_assoc] using h2
        exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (norm_one_ne_zero (hη k 2)))
      rcases hAB with hbk | hak
      · left
        have hak_ne : a k ≠ 0 := fun h0 => by have h := hNormAB k; rw [h0, hbk] at h; simp at h
        have hW3_e0 : ∀ i, W3.mulVec (v k) i = a k * e0 i := fun i => by
          simp only [e0, Matrix.mulVec, dotProduct, hExpandV, hbk, zero_mul, add_zero, Fin.sum_univ_two]; ring
        have he0_w : ∑ i, star (e0 i) * w i = 0 := by
          simp_rw [hW3_e0, star_mul'] at hW3k
          have hFac : star (a k) * ∑ i, star (e0 i) * w i = 0 := by
            rw [Finset.mul_sum]; simpa [mul_assoc] using hW3k
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hak_ne)
        have hu_w : ∑ i, star (if i = 0 then z00 * η k 0 else z01 * star φ * η k 1) * w i = 0 := by
          have h0 := hColO 0; simp only [A, star_mul'] at h0
          have hFac : star (a k) * ∑ i, star (if i = 0 then z00 * η k 0 else z01 * star φ * η k 1) * w i = 0 := by
            rw [Finset.mul_sum]; simpa [mul_assoc] using h0
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hak_ne)
        have hDet := hDet2Orth e0 (fun i => if i = 0 then z00 * η k 0 else z01 * star φ * η k 1) w hw_ne he0_w hu_w
        simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hDet
        -- Since `{e0, e1}` is ONB in `ℂ²`, `e1` is orthogonal to `e0`, so `e0 0 * u 1 - e0 1 * u 0 = 0` implies `⟨e1 | u⟩ = 0`!
        have hE1_dot : (e0 0 * star (e0 0) + e0 1 * star (e0 1)) *
            (star (e1 0) * (z00 * η k 0) + star (e1 1) * (z01 * star φ * η k 1)) = 0 := by
          have ho : star (e1 0) * e0 0 + star (e1 1) * e0 1 = 0 := by
            have hs := congrArg star he01; simp only [Fin.sum_univ_two, star_add, star_mul', star_star, star_zero] at hs
            linear_combination hs
          linear_combination (star (e1 1) * star (e0 0) - star (e1 0) * star (e0 1)) * hDet +
            (star (e0 0) * (z00 * η k 0) + star (e0 1) * (z01 * star φ * η k 1)) * ho
        have he0_n : e0 0 * star (e0 0) + e0 1 * star (e0 1) = 1 := by
          simp only [Fin.sum_univ_two] at he0; linear_combination he0
        rw [he0_n, one_mul] at hE1_dot; exact hE1_dot
      · right
        have hbk_ne : b k ≠ 0 := fun h0 => by have h := hNormAB k; rw [hak, h0] at h; simp at h
        have hW3_e1 : ∀ i, W3.mulVec (v k) i = b k * e1 i := fun i => by
          simp only [e1, Matrix.mulVec, dotProduct, hExpandV, hak, zero_mul, zero_add, Fin.sum_univ_two]; ring
        have he1_w : ∑ i, star (e1 i) * w i = 0 := by
          simp_rw [hW3_e1, star_mul'] at hW3k
          have hFac : star (b k) * ∑ i, star (e1 i) * w i = 0 := by
            rw [Finset.mul_sum]; simpa [mul_assoc] using hW3k
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hbk_ne)
        have hu_w : ∑ i, star (if i = 0 then z10 * η k 0 else z11 * star φ * η k 1) * w i = 0 := by
          have h1 := hColO 1; simp only [A, star_mul'] at h1
          have hFac : star (b k) * ∑ i, star (if i = 0 then z10 * η k 0 else z11 * star φ * η k 1) * w i = 0 := by
            rw [Finset.mul_sum]; simpa [mul_assoc] using h1
          exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hbk_ne)
        have hDet := hDet2Orth e1 (fun i => if i = 0 then z10 * η k 0 else z11 * star φ * η k 1) w hw_ne he1_w hu_w
        simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hDet
        have hE0_dot : (e1 0 * star (e1 0) + e1 1 * star (e1 1)) *
            (star (e0 0) * (z10 * η k 0) + star (e0 1) * (z11 * star φ * η k 1)) = 0 := by
          have ho : star (e0 0) * e1 0 + star (e0 1) * e1 1 = 0 := by simpa [Fin.sum_univ_two] using he01
          linear_combination (star (e0 1) * star (e1 0) - star (e0 0) * star (e1 1)) * hDet +
            (star (e1 0) * (z10 * η k 0) + star (e1 1) * (z11 * star φ * η k 1)) * ho
        have he1_n : e1 0 * star (e1 0) + e1 1 * star (e1 1) = 1 := by
          simp only [Fin.sum_univ_two] at he1; linear_combination he1
        rw [he1_n, one_mul] at hE0_dot; exact hE0_dot
    -- Notice BOTH branches of `hOrthE k` determine the EXACT SAME ratio `η k 0 * star (η k 1) = -(e0 0 * star (e0 1)) ...`!
    -- Specifically: from `⟨e1 | e0⟩ = 0` and `|e0 0|² + |e0 1|² = |e1 0|² + |e1 1|² = 1`:
    --   In branch 1: `star(e1 0) * z00 * η k 0 = -(star(e1 1) * z01 * star φ * η k 1)` ⇒
    --     `e1 0 ≠ 0 ∧ e1 1 ≠ 0` (since `|z00 η0| = |z01 φ* η1| = 1`!) AND
    --     `η k 0 * star (η k 1) = -(star (e1 1) / star (e1 0)) * (z01 * star z00 * star φ)`!
    --   In branch 2: `star(e0 0) * z10 * η k 0 = -(star(e0 1) * z11 * star φ * η k 1)` ⇒
    --     `e0 0 ≠ 0 ∧ e0 1 ≠ 0` AND
    --     `η k 0 * star (η k 1) = -(star (e0 1) / star (e0 0)) * (z11 * star z10 * star φ)`!
    --   AND because `e0 ⊥ e1` (`star (e1 1) * e0 1 = -(star (e1 0) * e0 0)`) and `z11 * star z10 = -(z01 * star z00)`:
    --     `-(star (e1 1) / star (e1 0)) * (z01 * star z00) = +(e0 0 / e0 1?)` Wait: check `|e1 0| = |e0 1|, |e1 1| = |e0 0|` AND
    --     `star (e1 1) * e1 0 = -(star (e0 1) * e0 0)`!! (Unitary `M = [e0, e1]` satisfies `M * Mᴴ = 1`, so `e0 0 * star (e0 1) + e1 0 * star (e1 1) = 0`!)
    --   SO `star (e1 1) * e1 0 * (z01 * star z00) = (-(star (e0 1) * e0 0)) * (-(z11 * star z10)) = star (e0 1) * e0 0 * (z11 * star z10)`!!
    have hM_off : e0 0 * star (e0 1) + e1 0 * star (e1 1) = 0 := by
      let M : CMatrix Qubit Qubit := fun i j => if j = 0 then e0 i else e1 i
      have hML : Mᴴ * M = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
        · simpa using he0
        · simpa using he01
        · have hs := congrArg star he01; simp only [star_sum, star_mul', star_star, star_zero] at hs
          simpa [Fin.sum_univ_two, mul_comm] using hs
        · simpa using he1
      have hMR' : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
      have hMR := congrFun (congrFun hMR' 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Fin.sum_univ_two,
        show (0 : Qubit) ≠ 1 by decide] using hMR
    have hZ_opp : z11 * star z10 = -(z01 * star z00) := by
      have hs := congrArg star hZorth; simp only [star_add, star_mul', star_star, star_zero] at hs
      linear_combination hs
    have hVal : ∀ k : Fin 4,
        (e1 0 * star (e1 0)) * (η k 0 * star (η k 1)) = -(e1 0 * star (e1 1)) * (z01 * star z00 * star φ) := by
      intro k
      rcases hOrthE k with h1 | h2
      · have h1' : star (e1 0) * z00 * η k 0 = -(star (e1 1) * z01 * star φ * η k 1) := by linear_combination h1
        have hM := congrArg (fun x => e1 0 * star z00 * star (η k 1) * x) h1'
        dsimp only at hM
        calc (e1 0 * star (e1 0)) * (η k 0 * star (η k 1))
            = (z00 * star z00) * ((e1 0 * star (e1 0)) * (η k 0 * star (η k 1))) := by rw [norm_one_mul_star hz00, one_mul]
          _ = e1 0 * star z00 * star (η k 1) * (star (e1 0) * z00 * η k 0) := by ring
          _ = e1 0 * star z00 * star (η k 1) * -(star (e1 1) * z01 * star φ * η k 1) := hM
          _ = -(e1 0 * star (e1 1)) * (z01 * star z00 * star φ) * (η k 1 * star (η k 1)) := by ring
          _ = -(e1 0 * star (e1 1)) * (z01 * star z00 * star φ) := by rw [norm_one_mul_star (hη k 1), mul_one]
      · have h2' : star (e0 0) * z10 * η k 0 = -(star (e0 1) * z11 * star φ * η k 1) := by linear_combination h2
        have hNormE0 : ‖e0 0‖ ^ 2 = ‖e0 1‖ ^ 2 := by
          have hN := congrArg (fun x => ‖x‖ ^ 2) h2'
          simp only [norm_neg, norm_mul, norm_star, hz10, hz11, hφ, hη k 0, hη k 1, mul_one] at hN
          exact hN
        have hE0_sq : e0 0 * star (e0 0) = (2 : ℂ)⁻¹ := by
          have hS : ‖e0 0‖ ^ 2 + ‖e0 1‖ ^ 2 = 1 := by
            have hR := congrArg Complex.re he0
            simp only [Fin.sum_univ_two, Complex.add_re, Complex.one_re] at hR
            have hN : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [hN, hN] at hR; exact hR
          have hHalf : ‖e0 0‖ ^ 2 = (2 : ℝ)⁻¹ := by linarith
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hHalf]; norm_num
        have hE1_sq : e1 0 * star (e1 0) = (2 : ℂ)⁻¹ := by
          let M : CMatrix Qubit Qubit := fun i j => if j = 0 then e0 i else e1 i
          have hML : Mᴴ * M = 1 := by
            ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M]
            rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
            · simpa using he0
            · simpa using he01
            · have hs := congrArg star he01; simp only [star_sum, star_mul', star_star, star_zero] at hs
              simpa [Fin.sum_univ_two, mul_comm] using hs
            · simpa using he1
          have hMR' : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
          have hMR0 := congrFun (congrFun hMR' 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
            show (1 : Qubit) ≠ 0 by decide, ite_false, M, Fin.sum_univ_two] at hMR0
          linear_combination hMR0 - hE0_sq
        have hM := congrArg (fun x => e0 0 * star z10 * star (η k 1) * x) h2'
        dsimp only at hM
        have hEqE0 : (e0 0 * star (e0 0)) * (η k 0 * star (η k 1)) = -(e0 0 * star (e0 1)) * (z11 * star z10 * star φ) := by
          calc (e0 0 * star (e0 0)) * (η k 0 * star (η k 1))
              = (z10 * star z10) * ((e0 0 * star (e0 0)) * (η k 0 * star (η k 1))) := by rw [norm_one_mul_star hz10, one_mul]
            _ = e0 0 * star z10 * star (η k 1) * (star (e0 0) * z10 * η k 0) := by ring
            _ = e0 0 * star z10 * star (η k 1) * -(star (e0 1) * z11 * star φ * η k 1) := hM
            _ = -(e0 0 * star (e0 1)) * (z11 * star z10 * star φ) * (η k 1 * star (η k 1)) := by ring
            _ = -(e0 0 * star (e0 1)) * (z11 * star z10 * star φ) := by rw [norm_one_mul_star (hη k 1), mul_one]
        rw [hE1_sq, ← hE0_sq, hEqE0, hZ_opp]
        have hEoff : -(e0 0 * star (e0 1)) = e1 0 * star (e1 1) := by linear_combination -hM_off
        rw [hEoff]; ring
    have hE10_nz : e1 0 * star (e1 0) ≠ 0 := by
      intro hZ
      have he10 : e1 0 = 0 := by
        have hR := congrArg Complex.re hZ
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.zero_re] at hR
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hR)
      rcases hOrthE 0 with h1 | h2
      · rw [he10, star_zero, zero_mul, zero_add] at h1
        have he11 : e1 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
          (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (norm_one_ne_zero hφ))) (norm_one_ne_zero (hη 0 1))))
        rw [Fin.sum_univ_two, he10, he11] at he1; simp at he1
      · have hE00 : e0 0 = 0 := by
          have h1 := hM_off; rw [he10, zero_mul, add_zero] at h1
          have ho : star (e0 1) * e1 1 = 0 := by
            have := he01; rw [Fin.sum_univ_two, he10, mul_zero, zero_add] at this; exact this
          have he11 : e1 1 ≠ 0 := fun h => by rw [Fin.sum_univ_two, he10, h] at he1; simp at he1
          have he01_z : e0 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp ho).resolve_right he11)
          rw [Fin.sum_univ_two, he01_z] at he0; simp only [star_zero, mul_zero, add_zero] at he0
          -- Wait: if `e1 0 = 0`, then `e0 1 = 0`, so `|e0 0| = 1`, contradicting `h2` (`e0 1 = 0` forces `e0 0 = 0`!)!
          rw [he01_z, star_zero, zero_mul, add_zero] at h2
          exact star_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (mul_ne_zero (norm_one_ne_zero hz10) (norm_one_ne_zero (hη 0 0))))
        have hho := he01; rw [Fin.sum_univ_two, he10, mul_zero, zero_add] at hho
        have he11 : e1 1 ≠ 0 := fun h => by rw [Fin.sum_univ_two, he10, h] at he1; simp at he1
        have he01_z : e0 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hho).resolve_right he11)
        rw [Fin.sum_univ_two, hE00, he01_z] at he0; simp at he0
    intro k
    exact mul_left_cancel₀ hE10_nz ((hVal k).trans (hVal 0).symm)
  -- Step 5: Unitarity of the `4×4` Hadamard matrix `H k i = (1/2) * η k i` gives `∑ k, η k 0 * star (η k 1) = 0`, contradicting `4 * c ≠ 0`!
  let H : Matrix (Fin 4) (Fin 4) ℂ := fun k i => (2 : ℂ)⁻¹ * η k i
  have hHR : H * Hᴴ = 1 := by
    ext k1 k2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, H]
    have h2 : (2 : ℂ)⁻¹ * star ((2 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
    have hPull : ∑ i : Fin 4, ((2 : ℂ)⁻¹ * η k1 i) * star ((2 : ℂ)⁻¹ * η k2 i) =
        (4 : ℂ)⁻¹ * ∑ i : Fin 4, η k1 i * star (η k2 i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [star_mul']; linear_combination (η k1 i * star (η k2 i)) * h2
    rw [hPull]
    by_cases hEq : k1 = k2
    · subst hEq; simp only [ite_true]
      have hSum4 : ∑ i : Fin 4, η k1 i * star (η k1 i) = 4 := by
        simp_rw [norm_one_mul_star (hη k1 _)]; norm_num
      rw [hSum4]; norm_num
    · rw [if_neg hEq, hPreOrth k1 k2 hEq, mul_zero]
  have hHL : Hᴴ * H = 1 := mul_eq_one_comm.mp hHR
  have hCol01 := congrFun (congrFun hHL 1) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    show (1 : Fin 4) ≠ 0 by decide, ite_false, H] at hCol01
  have h2 : star ((2 : ℂ)⁻¹) * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
  have hSumZero : (4 : ℂ)⁻¹ * ∑ k : Fin 4, η k 0 * star (η k 1) = 0 := by
    rw [Finset.mul_sum, ← hCol01]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul']; linear_combination -(η k 0 * star (η k 1)) * h2
  simp_rw [hRatioEq] at hSumZero
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hSumZero
  have hC0 : η 0 0 * star (η 0 1) = 0 := by linear_combination hSumZero
  exact mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hη 0 1))) hC0

/-- **Engine 1: Axis-Agnostic, Phase-Agnostic, Rank-Agnostic (`lam ≤ 1`, NO `PosDef`) Closed-`4×4`
Half-Merge Both-`MonoA` Kill (`ab4_closed_4x4_half_mono_both_false`):**
Works for ALL `TypeIICell_RankGe3` (both `rank = 4` via `closed_4x4_poly_det_contradiction` at `lam < 1`
AND `rank = 3` via `closed_4x4_lam1_hadamard_contradiction` at `lam = 1`)! -/
theorem ab4_closed_4x4_half_mono_both_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m mA mB mAB r1 r2 r3 r4 k0 k0' l3 l4 : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 : ℂ}
    {vA vAp vAB vABp vBm vBA vBB vBAB : Qubit → ℂ}
    {ηm ηA ηB ηAB : Fin 4 → ℂ} {ψ1 ψ2 ψ3 ψ4 : Path → ℂ}
    {U3 U4 : CMatrix Qubit Qubit}
    (hmA : m ≠ mA) (hmB : m ≠ mB) (hmAB : m ≠ mAB) (hmA_B : mA ≠ mB) (hmA_AB : mA ≠ mAB) (hmBAB : mB ≠ mAB)
    (hr12 : r1 ≠ r2) (hk0ne : k0 ≠ k0') (hl34 : l3 ≠ l4)
    (hk0_l3 : k0 ≠ l3) (hk0_l4 : k0 ≠ l4) (hk0'_l3 : k0' ≠ l3) (hk0'_l4 : k0' ≠ l4)
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hz10 : ‖z10‖ = 1) (hz11 : ‖z11‖ = 1)
    (hZorth : z00 * star z01 + z10 * star z11 = 0)
    (hvA : ∑ c : Qubit, star (vA c) * vA c = 1) (hvAp : ∑ c : Qubit, star (vAp c) * vAp c = 1)
    (hvAorth : ∑ c : Qubit, star (vA c) * vAp c = 0)
    (hvAB : ∑ c : Qubit, star (vAB c) * vAB c = 1) (hvABp : ∑ c : Qubit, star (vABp c) * vABp c = 1)
    (hvABorth : ∑ c : Qubit, star (vAB c) * vABp c = 0)
    (hvBm : ∑ d : Qubit, star (vBm d) * vBm d = 1) (hvBA : ∑ d : Qubit, star (vBA d) * vBA d = 1)
    (hvBB : ∑ d : Qubit, star (vBB d) * vBB d = 1) (hvBAB : ∑ d : Qubit, star (vBAB d) * vBAB d = 1)
    (hηm : ∀ i, ‖ηm i‖ = 1) (hηA : ∀ i, ‖ηA i‖ = 1) (hηB : ∀ i, ‖ηB i‖ = 1) (hηAB : ∀ i, ‖ηAB i‖ = 1)
    (hPreOrth : ∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ∑ i : Fin 4, (![ηm, ηA, ηB, ηAB] k1 i) * star (![ηm, ηA, ηB, ηAB] k2 i) = 0)
    (_hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (_hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (_hψ12 : ∑ p : Path, star (ψ1 p) * ψ2 p = 0)
    (hP1 : ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹)
    (hP2 : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2 = (4 : ℂ)⁻¹)
    (hP3 : ∑ x1 : Path, ∑ x2 : Path, star (ψ3 x1) * ctx.ω.matrix x1 x2 * ψ3 x2 = (4 : ℂ)⁻¹)
    (hP4 : ∑ x1 : Path, ∑ x2 : Path, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2 = (4 : ℂ)⁻¹)
    (hColG1 : ∀ a c m', g (c, m') (a, r1) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r2) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hU3L : U3ᴴ * U3 = 1) (hU3R : U3 * U3ᴴ = 1) (hU4L : U4ᴴ * U4 = 1) (hU4R : U4 * U4ᴴ = 1)
    (hColG3 : ∀ a c m', g (c, m') (a, r3) = if m' = l3 then U3 c a else 0)
    (hColG4 : ∀ a c m', g (c, m') (a, r4) = if m' = l4 then U4 c a else 0)
    (hSuppM : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row m = 0)
    (hSuppA : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row mA = 0)
    (hSuppB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row mB = 0)
    (hSuppAB : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row mAB = 0)
    (hWm : (∀ x y c d, W ((c, d), r1) ((x, y), m) = ηm 0 * vA c * vBm d * star (ψ1 (x, y))) ∧
           (∀ x y c d, W ((c, d), r2) ((x, y), m) = ηm 1 * vA c * vBm d * star (ψ2 (x, y))) ∧
           (∀ x y c d, W ((c, d), r3) ((x, y), m) = ηm 2 * vA c * vBm d * star (ψ3 (x, y))) ∧
           (∀ x y c d, W ((c, d), r4) ((x, y), m) = ηm 3 * vA c * vBm d * star (ψ4 (x, y))))
    (hWA : (∀ x y c d, W ((c, d), r1) ((x, y), mA) = ηA 0 * vAp c * vBA d * star (ψ1 (x, y))) ∧
           (∀ x y c d, W ((c, d), r2) ((x, y), mA) = ηA 1 * vAp c * vBA d * star (ψ2 (x, y))) ∧
           (∀ x y c d, W ((c, d), r3) ((x, y), mA) = ηA 2 * vAp c * vBA d * star (ψ3 (x, y))) ∧
           (∀ x y c d, W ((c, d), r4) ((x, y), mA) = ηA 3 * vAp c * vBA d * star (ψ4 (x, y))))
    (hWB : (∀ x y c d, W ((c, d), r1) ((x, y), mB) = ηB 0 * vAB c * vBB d * star (ψ1 (x, y))) ∧
           (∀ x y c d, W ((c, d), r2) ((x, y), mB) = ηB 1 * vAB c * vBB d * star (ψ2 (x, y))) ∧
           (∀ x y c d, W ((c, d), r3) ((x, y), mB) = ηB 2 * vAB c * vBB d * star (ψ3 (x, y))) ∧
           (∀ x y c d, W ((c, d), r4) ((x, y), mB) = ηB 3 * vAB c * vBB d * star (ψ4 (x, y))))
    (hWAB : (∀ x y c d, W ((c, d), r1) ((x, y), mAB) = ηAB 0 * vABp c * vBAB d * star (ψ1 (x, y))) ∧
            (∀ x y c d, W ((c, d), r2) ((x, y), mAB) = ηAB 1 * vABp c * vBAB d * star (ψ2 (x, y))) ∧
            (∀ x y c d, W ((c, d), r3) ((x, y), mAB) = ηAB 2 * vABp c * vBAB d * star (ψ3 (x, y))) ∧
            (∀ x y c d, W ((c, d), r4) ((x, y), mAB) = ηAB 3 * vABp c * vBAB d * star (ψ4 (x, y)))) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  obtain ⟨hK0, hK0'⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hL3 : ∀ x y c d q, W' ((c, d), l3) ((x, y), q) = ∑ a' : Qubit, U3 c a' * W ((a', d), r3) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l3) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r3]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG3 a' c l3, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU3R hColG3 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hL4 : ∀ x y c d q, W' ((c, d), l4) ((x, y), q) = ∑ a' : Qubit, U4 c a' * W ((a', d), r4) ((x, y), q) := by
    intro x y c d q; change (localLiftA g * W) ((c, d), l4) ((x, y), q) = _
    rw [localLiftA_mul_apply, Finset.sum_eq_single r4]
    · refine Finset.sum_congr rfl fun a' _ => by rw [hColG4 a' c l4, if_pos rfl]
    · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
      rw [isMonomialCol_row_zero hgUnitR hU4R hColG4 a' c r' hr', zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hSuppW' : ∀ q : Bus, (∀ row, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row q = 0) →
      ∀ k : Bus, k ≠ k0 → k ≠ k0' → k ≠ l3 → k ≠ l4 → mediatorBlock W' k q = 0 := by
    intro q hSq k h0 h0' h3 h4; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), q) = 0
    rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
    by_cases h1 : row = r1
    · subst h1; apply Finset.sum_eq_zero; intro a' _; rw [hColG1, if_neg h0, if_neg h0', mul_zero, zero_mul]
    · by_cases h2 : row = r2
      · subst h2; apply Finset.sum_eq_zero; intro a' _; rw [hColG2, if_neg h0, if_neg h0', mul_zero, zero_mul]
      · by_cases h3' : row = r3
        · subst h3'; apply Finset.sum_eq_zero; intro a' _; rw [hColG3, if_neg h3, zero_mul]
        · by_cases h4' : row = r4
          · subst h4'; apply Finset.sum_eq_zero; intro a' _; rw [hColG4, if_neg h4, zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSq row h1 h2 h3' h4') (a', d)) (x, y)
            rw [hz, mul_zero]
  let ov : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ2 x2
  have hHerm : ∀ x1 x2 : Path, star (ctx.ω.matrix x2 x1) = ctx.ω.matrix x1 x2 := fun x1 x2 =>
    congrFun (congrFun ctx.ω.positive.1.eq x1) x2
  have hov_conj : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = star ov := by
    dsimp only [ov]; simp only [star_sum, star_mul', star_star, hHerm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  let V : CMatrix Qubit Qubit := U3ᴴ * U4
  have hVL : Vᴴ * V = 1 := by
    calc Vᴴ * V = U4ᴴ * (U3 * U3ᴴ) * U4 := by simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hU3R, Matrix.mul_one, hU4L]
  let UY_s : CMatrix Qubit Qubit := fun a i => if i = 0 then uY s0 a else uY (1 - s0) a
  have hUYsL : UY_sᴴ * UY_s = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UY_s]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa using huY_self s0
    · simpa using huY_orth_ne s0
    · simpa using huY_orth_ne' s0
    · simpa using huY_self (1 - s0)
  have hUYsR : UY_s * UY_sᴴ = 1 := mul_eq_one_comm.mp hUYsL
  -- Generic `2×2` matrix identity for ANY pair of distinct columns `(q1, q2)` supported on `{r1, r2, r3, r4}`!
  have hPairMat : ∀ (q1 q2 : Bus) (u1 u2 w1 w2 : Qubit → ℂ) (η1 η2 : Fin 4 → ℂ),
      q1 ≠ q2 →
      (∀ row, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row q1 = 0) →
      (∑ d, star (w1 d) * w1 d = 1) → (∑ d, star (w2 d) * w2 d = 1) →
      (∀ x y c d, W ((c, d), r1) ((x, y), q1) = η1 0 * u1 c * w1 d * star (ψ1 (x, y))) →
      (∀ x y c d, W ((c, d), r2) ((x, y), q1) = η1 1 * u1 c * w1 d * star (ψ2 (x, y))) →
      (∀ x y c d, W ((c, d), r3) ((x, y), q1) = η1 2 * u1 c * w1 d * star (ψ3 (x, y))) →
      (∀ x y c d, W ((c, d), r4) ((x, y), q1) = η1 3 * u1 c * w1 d * star (ψ4 (x, y))) →
      (∀ x y c d, W ((c, d), r1) ((x, y), q2) = η2 0 * u2 c * w2 d * star (ψ1 (x, y))) →
      (∀ x y c d, W ((c, d), r2) ((x, y), q2) = η2 1 * u2 c * w2 d * star (ψ2 (x, y))) →
      (∀ x y c d, W ((c, d), r3) ((x, y), q2) = η2 2 * u2 c * w2 d * star (ψ3 (x, y))) →
      (∀ x y c d, W ((c, d), r4) ((x, y), q2) = η2 3 * u2 c * w2 d * star (ψ4 (x, y))) →
      (fun i j : Qubit =>
        if i = 0 then
          (if j = 0 then (4 : ℂ)⁻¹ * (η1 0 * star (η2 0)) *
              ((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) +
               (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a))
           else (z00 * star z01) * (η1 0 * star (η2 1)) *
              ((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) -
               (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a)) * ov)
        else
          (if j = 0 then (z01 * star z00) * (η1 1 * star (η2 0)) *
              ((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) -
               (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a)) * star ov
           else (4 : ℂ)⁻¹ * (η1 1 * star (η2 1)) *
              ((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) +
               (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a)))) =
      UY_sᴴ * ((-(4 : ℂ)⁻¹ * (η1 2 * star (η2 2))) • Matrix.vecMulVec (U3.mulVec u1) (star (U3.mulVec u2)) +
               (-(4 : ℂ)⁻¹ * (η1 3 * star (η2 3))) • Matrix.vecMulVec (U4.mulVec u1) (star (U4.mulVec u2))) * UY_s := by
    intro q1 q2 u1 u2 w1 w2 η1 η2 hq12 hSq1 hw1 hw2 h10 h11 h12 h13 h20 h21 h22 h23
    have hAnn := (ctx.hAnn W' hW'mem (matUnit q1 q2) (data.hB1 q1 q2 hq12)).1
    rw [partialTraceRight_mul_matUnit] at hAnn
    have hSub : ∑ k : Bus, mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ =
        mediatorBlock W' k0 q1 * ctx.ω.matrix * (mediatorBlock W' k0 q2)ᴴ +
        mediatorBlock W' k0' q1 * ctx.ω.matrix * (mediatorBlock W' k0' q2)ᴴ +
        mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ +
        mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ := by
      have hS : ∑ k : Bus, mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ =
          ∑ k ∈ ({k0, k0', l3, l4} : Finset Bus), mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hSuppW' q1 hSq1 k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2, Matrix.zero_mul, Matrix.zero_mul]
      rw [hS, Finset.sum_insert (by simp [hk0ne, hk0_l3, hk0_l4]),
        Finset.sum_insert (by simp [hk0'_l3, hk0'_l4]), Finset.sum_pair hl34]; abel
    rw [hSub] at hAnn
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hw1; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hw2
    let a1 := ∑ a, star (uY t0 a) * u1 a; let b1 := ∑ a, star (uY (1 - t0) a) * u1 a
    let a2 := ∑ a, star (uY t0 a) * u2 a; let b2 := ∑ a, star (uY (1 - t0) a) * u2 a
    let c1 : ℂ := η1 0 * star (η2 0); let c2 : ℂ := η1 1 * star (η2 1)
    let c3 : ℂ := η1 2 * star (η2 2); let c4 : ℂ := η1 3 * star (η2 3)
    let ip : ℂ := a1 * star a2 + b1 * star b2
    let df : ℂ := a1 * star a2 - b1 * star b2
    let M_L : CMatrix Qubit Qubit := fun i j =>
      if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ * c1 * ip else (z00 * star z01) * (η1 0 * star (η2 1)) * df * ov)
      else (if j = 0 then (z01 * star z00) * (η1 1 * star (η2 0)) * df * star ov else (4 : ℂ)⁻¹ * c2 * ip)
    let M_R : CMatrix Qubit Qubit :=
      (-(4 : ℂ)⁻¹ * c3) • Matrix.vecMulVec (U3.mulVec u1) (star (U3.mulVec u2)) +
      (-(4 : ℂ)⁻¹ * c4) • Matrix.vecMulVec (U4.mulVec u1) (star (U4.mulVec u2))
    show M_L = UY_sᴴ * M_R * UY_s
    have hMEq : M_L = UY_sᴴ * M_R * UY_s := by
      have hK0_q1 : ∀ c d x y, W' ((c, d), k0) ((x, y), q1) =
          uY s0 c * (z00 * η1 0 * a1 * w1 d * star (ψ1 (x, y))) +
          uY (1 - s0) c * (z01 * η1 1 * a1 * w1 d * star (ψ2 (x, y))) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k0) ((x, y), q1) = _; rw [hK0]; simp_rw [h10, h11]
        dsimp only [a1]; simp only [Fin.sum_univ_two]; ring
      have hK0_q2 : ∀ c d x y, W' ((c, d), k0) ((x, y), q2) =
          uY s0 c * (z00 * η2 0 * a2 * w2 d * star (ψ1 (x, y))) +
          uY (1 - s0) c * (z01 * η2 1 * a2 * w2 d * star (ψ2 (x, y))) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k0) ((x, y), q2) = _; rw [hK0]; simp_rw [h20, h21]
        dsimp only [a2]; simp only [Fin.sum_univ_two]; ring
      have hK0'_q1 : ∀ c d x y, W' ((c, d), k0') ((x, y), q1) =
          uY s0 c * (z10 * η1 0 * b1 * w1 d * star (ψ1 (x, y))) +
          uY (1 - s0) c * (z11 * η1 1 * b1 * w1 d * star (ψ2 (x, y))) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k0') ((x, y), q1) = _; rw [hK0']; simp_rw [h10, h11]
        dsimp only [b1]; simp only [Fin.sum_univ_two]; ring
      have hK0'_q2 : ∀ c d x y, W' ((c, d), k0') ((x, y), q2) =
          uY s0 c * (z10 * η2 0 * b2 * w2 d * star (ψ1 (x, y))) +
          uY (1 - s0) c * (z11 * η2 1 * b2 * w2 d * star (ψ2 (x, y))) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k0') ((x, y), q2) = _; rw [hK0']; simp_rw [h20, h21]
        dsimp only [b2]; simp only [Fin.sum_univ_two]; ring
      have hW'l3_1 : ∀ x y c d, W' ((c, d), l3) ((x, y), q1) = η1 2 * U3.mulVec u1 c * w1 d * star (ψ3 (x, y)) := fun x y c d => by
        rw [hL3]; simp_rw [h12]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hW'l3_2 : ∀ x y c d, W' ((c, d), l3) ((x, y), q2) = η2 2 * U3.mulVec u2 c * w2 d * star (ψ3 (x, y)) := fun x y c d => by
        rw [hL3]; simp_rw [h22]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hW'l4_1 : ∀ x y c d, W' ((c, d), l4) ((x, y), q1) = η1 3 * U4.mulVec u1 c * w1 d * star (ψ4 (x, y)) := fun x y c d => by
        rw [hL4]; simp_rw [h13]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hW'l4_2 : ∀ x y c d, W' ((c, d), l4) ((x, y), q2) = η2 3 * U4.mulVec u2 c * w2 d * star (ψ4 (x, y)) := fun x y c d => by
        rw [hL4]; simp_rw [h23]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      -- Helper to evaluate `(uY_i, uY_j)` projection of `mediatorBlock W' k q1 * ω * (mediatorBlock W' k q2)ᴴ` for `k ∈ {k0, k0'}`!
      have hEvalK : ∀ (k : Bus) (za zb α1 α2 : ℂ), ‖za‖ = 1 → ‖zb‖ = 1 →
          (∀ c d x y, W' ((c, d), k) ((x, y), q1) =
            uY s0 c * (za * η1 0 * α1 * w1 d * star (ψ1 (x, y))) +
            uY (1 - s0) c * (zb * η1 1 * α1 * w1 d * star (ψ2 (x, y)))) →
          (∀ c d x y, W' ((c, d), k) ((x, y), q2) =
            uY s0 c * (za * η2 0 * α2 * w2 d * star (ψ1 (x, y))) +
            uY (1 - s0) c * (zb * η2 1 * α2 * w2 d * star (ψ2 (x, y)))) →
          ∀ i j : Qubit, ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
            (mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j =
            (w1 d1 * star (w2 d2)) * (α1 * star α2) *
              (if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ * c1 else (za * star zb) * (η1 0 * star (η2 1)) * ov)
               else (if j = 0 then (zb * star za) * (η1 1 * star (η2 0)) * star ov else (4 : ℂ)⁻¹ * c2)) := by
        intro k za zb α1 α2 hza hzb hFk1 hFk2 i j
        have h1 : ∀ p1 p2, (mediatorBlock W' k q1 * ctx.ω.matrix * (mediatorBlock W' k q2)ᴴ) (p1, d1) (p2, d2) =
            ∑ x1 : Path, ∑ x2 : Path, W' ((p1, d1), k) (x1, q1) * ctx.ω.matrix x1 x2 * star (W' ((p2, d2), k) (x2, q2)) := by
          intro p1 p2; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        simp_rw [h1]
        have hSwap : ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
            (∑ x1 : Path, ∑ x2 : Path, W' ((p1, d1), k) (x1, q1) * ctx.ω.matrix x1 x2 * star (W' ((p2, d2), k) (x2, q2))) * UY_s p2 j =
            ∑ x1 : Path, ∑ x2 : Path,
              (∑ p1 : Qubit, star (UY_s p1 i) * W' ((p1, d1), k) (x1, q1)) * ctx.ω.matrix x1 x2 *
              star (∑ p2 : Qubit, star (UY_s p2 j) * W' ((p2, d2), k) (x2, q2)) := by
          have hPull : ∀ x1 x2,
              (∑ p1 : Qubit, star (UY_s p1 i) * W' ((p1, d1), k) (x1, q1)) * ctx.ω.matrix x1 x2 *
              star (∑ p2 : Qubit, star (UY_s p2 j) * W' ((p2, d2), k) (x2, q2)) =
              ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
                (W' ((p1, d1), k) (x1, q1) * ctx.ω.matrix x1 x2 * star (W' ((p2, d2), k) (x2, q2))) * UY_s p2 j := by
            intro x1 x2; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          simp_rw [hPull]
          calc ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
                  (∑ x1 : Path, ∑ x2 : Path, W' ((p1, d1), k) (x1, q1) * ctx.ω.matrix x1 x2 * star (W' ((p2, d2), k) (x2, q2))) * UY_s p2 j
              = ∑ p1 : Qubit, ∑ p2 : Qubit, ∑ x1 : Path, ∑ x2 : Path, star (UY_s p1 i) *
                  (W' ((p1, d1), k) (x1, q1) * ctx.ω.matrix x1 x2 * star (W' ((p2, d2), k) (x2, q2))) * UY_s p2 j := by
                  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
        rw [hSwap]
        have hPr1 : ∀ (idx : Qubit) (p : Path), ∑ p1 : Qubit, star (UY_s p1 idx) * W' ((p1, d1), k) (p, q1) =
            if idx = 0 then za * η1 0 * α1 * w1 d1 * star (ψ1 p) else zb * η1 1 * α1 * w1 d1 * star (ψ2 p) := by
          intro idx ⟨x, y⟩; simp_rw [hFk1]; rcases qubit_cases idx with rfl | rfl
          · simp only [UY_s, ite_true]
            have hS : ∑ p1, star (uY s0 p1) * (uY s0 p1 * (za * η1 0 * α1 * w1 d1 * star (ψ1 (x, y))) +
                uY (1 - s0) p1 * (zb * η1 1 * α1 * w1 d1 * star (ψ2 (x, y)))) =
                (∑ p1, star (uY s0 p1) * uY s0 p1) * (za * η1 0 * α1 * w1 d1 * star (ψ1 (x, y))) +
                (∑ p1, star (uY s0 p1) * uY (1 - s0) p1) * (zb * η1 1 * α1 * w1 d1 * star (ψ2 (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_self s0, huY_orth_ne s0]; ring
          · simp only [UY_s, show (1 : Qubit) ≠ 0 by decide, ite_false]
            have hS : ∑ p1, star (uY (1 - s0) p1) * (uY s0 p1 * (za * η1 0 * α1 * w1 d1 * star (ψ1 (x, y))) +
                uY (1 - s0) p1 * (zb * η1 1 * α1 * w1 d1 * star (ψ2 (x, y)))) =
                (∑ p1, star (uY (1 - s0) p1) * uY s0 p1) * (za * η1 0 * α1 * w1 d1 * star (ψ1 (x, y))) +
                (∑ p1, star (uY (1 - s0) p1) * uY (1 - s0) p1) * (zb * η1 1 * α1 * w1 d1 * star (ψ2 (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
        have hPr2 : ∀ (idx : Qubit) (p : Path), ∑ p2 : Qubit, star (UY_s p2 idx) * W' ((p2, d2), k) (p, q2) =
            if idx = 0 then za * η2 0 * α2 * w2 d2 * star (ψ1 p) else zb * η2 1 * α2 * w2 d2 * star (ψ2 p) := by
          intro idx ⟨x, y⟩; simp_rw [hFk2]; rcases qubit_cases idx with rfl | rfl
          · simp only [UY_s, ite_true]
            have hS : ∑ p2, star (uY s0 p2) * (uY s0 p2 * (za * η2 0 * α2 * w2 d2 * star (ψ1 (x, y))) +
                uY (1 - s0) p2 * (zb * η2 1 * α2 * w2 d2 * star (ψ2 (x, y)))) =
                (∑ p2, star (uY s0 p2) * uY s0 p2) * (za * η2 0 * α2 * w2 d2 * star (ψ1 (x, y))) +
                (∑ p2, star (uY s0 p2) * uY (1 - s0) p2) * (zb * η2 1 * α2 * w2 d2 * star (ψ2 (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_self s0, huY_orth_ne s0]; ring
          · simp only [UY_s, show (1 : Qubit) ≠ 0 by decide, ite_false]
            have hS : ∑ p2, star (uY (1 - s0) p2) * (uY s0 p2 * (za * η2 0 * α2 * w2 d2 * star (ψ1 (x, y))) +
                uY (1 - s0) p2 * (zb * η2 1 * α2 * w2 d2 * star (ψ2 (x, y)))) =
                (∑ p2, star (uY (1 - s0) p2) * uY s0 p2) * (za * η2 0 * α2 * w2 d2 * star (ψ1 (x, y))) +
                (∑ p2, star (uY (1 - s0) p2) * uY (1 - s0) p2) * (zb * η2 1 * α2 * w2 d2 * star (ψ2 (x, y))) := by
              simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
        simp_rw [hPr1, hPr2]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
        · simp only [ite_true]
          have hP : ∑ x1, ∑ x2, (za * η1 0 * α1 * w1 d1 * star (ψ1 x1)) * ctx.ω.matrix x1 x2 *
              star (za * η2 0 * α2 * w2 d2 * star (ψ1 x2)) =
              (za * star za) * (w1 d1 * star (w2 d2)) * (α1 * star α2) * c1 *
                (∑ x1, ∑ x2, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) := by
            dsimp only [c1]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hP, norm_one_mul_star hza, hP1]; ring
        · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
          have hP : ∑ x1, ∑ x2, (za * η1 0 * α1 * w1 d1 * star (ψ1 x1)) * ctx.ω.matrix x1 x2 *
              star (zb * η2 1 * α2 * w2 d2 * star (ψ2 x2)) =
              ((w1 d1 * star (w2 d2)) * (α1 * star α2) * (za * star zb) * (η1 0 * star (η2 1))) * ov := by
            dsimp only [ov]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hP]; ring
        · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
          have hP : ∑ x1, ∑ x2, (zb * η1 1 * α1 * w1 d1 * star (ψ2 x1)) * ctx.ω.matrix x1 x2 *
              star (za * η2 0 * α2 * w2 d2 * star (ψ1 x2)) =
              ((w1 d1 * star (w2 d2)) * (α1 * star α2) * (zb * star za) * (η1 1 * star (η2 0))) *
                (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hP, hov_conj]; ring
        · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]
          have hP : ∑ x1, ∑ x2, (zb * η1 1 * α1 * w1 d1 * star (ψ2 x1)) * ctx.ω.matrix x1 x2 *
              star (zb * η2 1 * α2 * w2 d2 * star (ψ2 x2)) =
              (zb * star zb) * (w1 d1 * star (w2 d2)) * (α1 * star α2) * c2 *
                (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) := by
            dsimp only [c2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hP, norm_one_mul_star hzb, hP2]; ring
      ext i j
      have hSand : ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
          (mediatorBlock W' k0 q1 * ctx.ω.matrix * (mediatorBlock W' k0 q2)ᴴ +
           mediatorBlock W' k0' q1 * ctx.ω.matrix * (mediatorBlock W' k0' q2)ᴴ +
           mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ +
           mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j = 0 := by
        rw [hAnn]; simp
      have hSplit : ∑ p1 : Qubit, ∑ p2 : Qubit, star (UY_s p1 i) *
          (mediatorBlock W' k0 q1 * ctx.ω.matrix * (mediatorBlock W' k0 q2)ᴴ +
           mediatorBlock W' k0' q1 * ctx.ω.matrix * (mediatorBlock W' k0' q2)ᴴ +
           mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ +
           mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j =
          (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' k0 q1 * ctx.ω.matrix * (mediatorBlock W' k0 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) +
          (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' k0' q1 * ctx.ω.matrix * (mediatorBlock W' k0' q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) +
          (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) +
          (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) := by
        simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
      rw [hSplit, hEvalK k0 z00 z01 a1 a2 hz00 hz01 hK0_q1 hK0_q2 i j,
          hEvalK k0' z10 z11 b1 b2 hz10 hz11 hK0'_q1 hK0'_q2 i j] at hSand
      have hL34 : (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) +
          (∑ p1, ∑ p2, star (UY_s p1 i) * (mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ) (p1, d1) (p2, d2) * UY_s p2 j) =
          -(w1 d1 * star (w2 d2)) * (UY_sᴴ * M_R * UY_s) i j := by
        have hT3 : ∀ p1 p2, (mediatorBlock W' l3 q1 * ctx.ω.matrix * (mediatorBlock W' l3 q2)ᴴ) (p1, d1) (p2, d2) =
            (4 : ℂ)⁻¹ * c3 * (U3.mulVec u1 p1 * star (U3.mulVec u2 p2)) * (w1 d1 * star (w2 d2)) := fun p1 p2 =>
          ab4_rank1_matter_term hP3 hW'l3_1 hW'l3_2 p1 d1 p2 d2
        have hT4 : ∀ p1 p2, (mediatorBlock W' l4 q1 * ctx.ω.matrix * (mediatorBlock W' l4 q2)ᴴ) (p1, d1) (p2, d2) =
            (4 : ℂ)⁻¹ * c4 * (U4.mulVec u1 p1 * star (U4.mulVec u2 p2)) * (w1 d1 * star (w2 d2)) := fun p1 p2 =>
          ab4_rank1_matter_term hP4 hW'l4_1 hW'l4_2 p1 d1 p2 d2
        simp_rw [hT3, hT4]
        simp only [M_R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]; ring
      have hK00' : (w1 d1 * star (w2 d2)) * (a1 * star a2) *
            (if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ * c1 else (z00 * star z01) * (η1 0 * star (η2 1)) * ov)
             else (if j = 0 then (z01 * star z00) * (η1 1 * star (η2 0)) * star ov else (4 : ℂ)⁻¹ * c2)) +
          (w1 d1 * star (w2 d2)) * (b1 * star b2) *
            (if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ * c1 else (z10 * star z11) * (η1 0 * star (η2 1)) * ov)
             else (if j = 0 then (z11 * star z10) * (η1 1 * star (η2 0)) * star ov else (4 : ℂ)⁻¹ * c2)) =
          (w1 d1 * star (w2 d2)) * M_L i j := by
        have hZ1 : z10 * star z11 = -(z00 * star z01) := by linear_combination hZorth
        have hZ2 : z11 * star z10 = -(z01 * star z00) := by
          have hs := congrArg star hZ1; simp only [star_neg, star_mul', star_star] at hs
          simpa [mul_comm] using hs
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
        · dsimp only [M_L, ip]; simp only [ite_true]; ring
        · dsimp only [M_L, df]; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; rw [hZ1]; ring
        · dsimp only [M_L, df]; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; rw [hZ2]; ring
        · dsimp only [M_L, ip]; simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      rw [add_assoc, hL34, hK00'] at hSand
      have hFac : (w1 d1 * star (w2 d2)) * (M_L i j - (UY_sᴴ * M_R * UY_s) i j) = 0 := by linear_combination hSand
      exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
    exact hMEq
  -- Derive `hPairDet` from `hPairMat`!
  have hPairDet : ∀ (q1 q2 : Bus) (u1 u2 w1 w2 : Qubit → ℂ) (η1 η2 : Fin 4 → ℂ),
      q1 ≠ q2 →
      (∀ row, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row q1 = 0) →
      (∑ c, star (u1 c) * u1 c = 1) → (∑ c, star (u2 c) * u2 c = 1) →
      (∑ d, star (w1 d) * w1 d = 1) → (∑ d, star (w2 d) * w2 d = 1) →
      (∀ i, ‖η1 i‖ = 1) → (∀ i, ‖η2 i‖ = 1) →
      (∀ x y c d, W ((c, d), r1) ((x, y), q1) = η1 0 * u1 c * w1 d * star (ψ1 (x, y))) →
      (∀ x y c d, W ((c, d), r2) ((x, y), q1) = η1 1 * u1 c * w1 d * star (ψ2 (x, y))) →
      (∀ x y c d, W ((c, d), r3) ((x, y), q1) = η1 2 * u1 c * w1 d * star (ψ3 (x, y))) →
      (∀ x y c d, W ((c, d), r4) ((x, y), q1) = η1 3 * u1 c * w1 d * star (ψ4 (x, y))) →
      (∀ x y c d, W ((c, d), r1) ((x, y), q2) = η2 0 * u2 c * w2 d * star (ψ1 (x, y))) →
      (∀ x y c d, W ((c, d), r2) ((x, y), q2) = η2 1 * u2 c * w2 d * star (ψ2 (x, y))) →
      (∀ x y c d, W ((c, d), r3) ((x, y), q2) = η2 2 * u2 c * w2 d * star (ψ3 (x, y))) →
      (∀ x y c d, W ((c, d), r4) ((x, y), q2) = η2 3 * u2 c * w2 d * star (ψ4 (x, y))) →
      ‖((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) +
        (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a)) ^ 2 -
       ((16 * ‖ov‖ ^ 2 : ℝ) : ℂ) *
        ((∑ a, star (uY t0 a) * u1 a) * star (∑ a, star (uY t0 a) * u2 a) -
         (∑ a, star (uY (1 - t0) a) * u1 a) * star (∑ a, star (uY (1 - t0) a) * u2 a)) ^ 2‖ ^ 2 =
      (1 - ‖∑ i, star (u1 i) * V.mulVec u1 i‖ ^ 2) * (1 - ‖∑ i, star (u2 i) * V.mulVec u2 i‖ ^ 2) := by
    intro q1 q2 u1 u2 w1 w2 η1 η2 hq12 hSq1 hu1 hu2 hw1 hw2 hη1 hη2
      h10 h11 h12 h13 h20 h21 h22 h23
    let a1 := ∑ a, star (uY t0 a) * u1 a; let b1 := ∑ a, star (uY (1 - t0) a) * u1 a
    let a2 := ∑ a, star (uY t0 a) * u2 a; let b2 := ∑ a, star (uY (1 - t0) a) * u2 a
    let c1 : ℂ := η1 0 * star (η2 0); let c2 : ℂ := η1 1 * star (η2 1)
    let c3 : ℂ := η1 2 * star (η2 2); let c4 : ℂ := η1 3 * star (η2 3)
    let ip : ℂ := a1 * star a2 + b1 * star b2
    let df : ℂ := a1 * star a2 - b1 * star b2
    let M_L : CMatrix Qubit Qubit := fun i j =>
      if i = 0 then (if j = 0 then (4 : ℂ)⁻¹ * c1 * ip else (z00 * star z01) * (η1 0 * star (η2 1)) * df * ov)
      else (if j = 0 then (z01 * star z00) * (η1 1 * star (η2 0)) * df * star ov else (4 : ℂ)⁻¹ * c2 * ip)
    let M_R : CMatrix Qubit Qubit :=
      (-(4 : ℂ)⁻¹ * c3) • Matrix.vecMulVec (U3.mulVec u1) (star (U3.mulVec u2)) +
      (-(4 : ℂ)⁻¹ * c4) • Matrix.vecMulVec (U4.mulVec u1) (star (U4.mulVec u2))
    have hMEq : M_L = UY_sᴴ * M_R * UY_s :=
      hPairMat q1 q2 u1 u2 w1 w2 η1 η2 hq12 hSq1 hw1 hw2 h10 h11 h12 h13 h20 h21 h22 h23
    -- Take `‖det‖²` of both sides of `hMEq`!
    have hDet := congrArg (fun X => ‖Matrix.det X‖ ^ 2) hMEq
    dsimp only at hDet
    have hNormUY : ‖UY_s.det‖ = 1 := by
      have h1 := congrArg Matrix.det hUYsL
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
      have hSq : ‖UY_s.det‖ ^ 2 = 1 := by
        have hR := congrArg Complex.re h1
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hR
        exact hR
      nlinarith [norm_nonneg UY_s.det]
    have hRhsNorm : ‖(UY_sᴴ * M_R * UY_s).det‖ ^ 2 = ‖M_R.det‖ ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul, norm_star, hNormUY]
      ring
    rw [hRhsNorm] at hDet
    have hDetL : M_L.det = (16 : ℂ)⁻¹ * (c1 * c2) * (ip ^ 2 - ((16 * ‖ov‖ ^ 2 : ℝ) : ℂ) * df ^ 2) := by
      rw [Matrix.det_fin_two]
      simp only [M_L, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
      have hZ : (z00 * star z01) * (z01 * star z00) = 1 := by
        have h1 := norm_one_mul_star hz00; have h2 := norm_one_mul_star hz01
        calc (z00 * star z01) * (z01 * star z00) = (z00 * star z00) * (z01 * star z01) := by ring
          _ = 1 := by rw [h1, h2, mul_one]
      have hOv : ov * star ov = ((‖ov‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hC12 : (η1 0 * star (η2 1)) * (η1 1 * star (η2 0)) = c1 * c2 := by dsimp only [c1, c2]; ring
      calc (4 : ℂ)⁻¹ * c1 * ip * ((4 : ℂ)⁻¹ * c2 * ip) -
            z00 * star z01 * (η1 0 * star (η2 1)) * df * ov * (z01 * star z00 * (η1 1 * star (η2 0)) * df * star ov)
          = (16 : ℂ)⁻¹ * (c1 * c2) * ip ^ 2 -
            ((z00 * star z01) * (z01 * star z00)) * ((η1 0 * star (η2 1)) * (η1 1 * star (η2 0))) * (ov * star ov) * df ^ 2 := by ring
        _ = (16 : ℂ)⁻¹ * (c1 * c2) * (ip ^ 2 - ((16 * ‖ov‖ ^ 2 : ℝ) : ℂ) * df ^ 2) := by
            rw [hZ, hC12, hOv]; push_cast; ring
    have hDetR : M_R.det = (16 : ℂ)⁻¹ * (c3 * c4) *
        (U3.mulVec u1 0 * U4.mulVec u1 1 - U3.mulVec u1 1 * U4.mulVec u1 0) *
        star (U3.mulVec u2 0 * U4.mulVec u2 1 - U3.mulVec u2 1 * U4.mulVec u2 0) := by
      dsimp only [M_R]; rw [det_add_rank1_eq]; ring
    rw [hDetL, hDetR] at hDet
    have hc1 : ‖c1‖ = 1 := by simp [c1, hη1, hη2]
    have hc2 : ‖c2‖ = 1 := by simp [c2, hη1, hη2]
    have hc3 : ‖c3‖ = 1 := by simp [c3, hη1, hη2]
    have hc4 : ‖c4‖ = 1 := by simp [c4, hη1, hη2]
    simp only [norm_mul, norm_star, hc1, hc2, hc3, hc4, mul_one, mul_pow] at hDet
    have h16ne : (‖(16 : ℂ)⁻¹‖ ^ 2 : ℝ) ≠ 0 := by norm_num
    have hCancel : ‖ip ^ 2 - ((16 * ‖ov‖ ^ 2 : ℝ) : ℂ) * df ^ 2‖ ^ 2 =
        ‖U3.mulVec u1 0 * U4.mulVec u1 1 - U3.mulVec u1 1 * U4.mulVec u1 0‖ ^ 2 *
        ‖U3.mulVec u2 0 * U4.mulVec u2 1 - U3.mulVec u2 1 * U4.mulVec u2 0‖ ^ 2 := by
      have h1 : ‖(16 : ℂ)⁻¹‖ ^ 2 * ‖ip ^ 2 - ((16 * ‖ov‖ ^ 2 : ℝ) : ℂ) * df ^ 2‖ ^ 2 =
          ‖(16 : ℂ)⁻¹‖ ^ 2 * (‖U3.mulVec u1 0 * U4.mulVec u1 1 - U3.mulVec u1 1 * U4.mulVec u1 0‖ ^ 2 *
          ‖U3.mulVec u2 0 * U4.mulVec u2 1 - U3.mulVec u2 1 * U4.mulVec u2 0‖ ^ 2) := by linear_combination hDet
      exact mul_left_cancel₀ h16ne h1
    have hIP_V : ∀ u : Qubit → ℂ, ∑ i : Qubit, star (U3.mulVec u i) * U4.mulVec u i =
        ∑ i : Qubit, star (u i) * V.mulVec u i := fun u => by
      simp only [V, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul']; ring
    rw [norm_sq_det2_unit (unit_mulVec_unit hU3L hu1) (unit_mulVec_unit hU4L hu1),
        norm_sq_det2_unit (unit_mulVec_unit hU3L hu2) (unit_mulVec_unit hU4L hu2),
        hIP_V u1, hIP_V u2] at hCancel
    exact hCancel
  -- Apply `hPairDet` to the 4 pairs `(m, mA)`, `(mB, mAB)`, `(m, mB)`, `(m, mAB)`!
  have hD_mA := hPairDet m mA vA vAp vBm vBA ηm ηA hmA hSuppM hvA hvAp hvBm hvBA hηm hηA
    hWm.1 hWm.2.1 hWm.2.2.1 hWm.2.2.2 hWA.1 hWA.2.1 hWA.2.2.1 hWA.2.2.2
  have hD_BAB := hPairDet mB mAB vAB vABp vBB vBAB ηB ηAB hmBAB hSuppB hvAB hvABp hvBB hvBAB hηB hηAB
    hWB.1 hWB.2.1 hWB.2.2.1 hWB.2.2.2 hWAB.1 hWAB.2.1 hWAB.2.2.1 hWAB.2.2.2
  have hD_mB := hPairDet m mB vA vAB vBm vBB ηm ηB hmB hSuppM hvA hvAB hvBm hvBB hηm hηB
    hWm.1 hWm.2.1 hWm.2.2.1 hWm.2.2.2 hWB.1 hWB.2.1 hWB.2.2.1 hWB.2.2.2
  have hD_mAB := hPairDet m mAB vA vABp vBm vBAB ηm ηAB hmAB hSuppM hvA hvABp hvBm hvBAB hηm hηAB
    hWm.1 hWm.2.1 hWm.2.2.1 hWm.2.2.2 hWAB.1 hWAB.2.1 hWAB.2.2.1 hWAB.2.2.2
  -- Evaluate `aA, bA, aB, bB` coordinates in `{uY t0, uY (1 - t0)}`!
  let aA := ∑ a, star (uY t0 a) * vA a; let bA := ∑ a, star (uY (1 - t0) a) * vA a
  let aAp := ∑ a, star (uY t0 a) * vAp a; let bAp := ∑ a, star (uY (1 - t0) a) * vAp a
  let aB := ∑ a, star (uY t0 a) * vAB a; let bB := ∑ a, star (uY (1 - t0) a) * vAB a
  let aBp := ∑ a, star (uY t0 a) * vABp a; let bBp := ∑ a, star (uY (1 - t0) a) * vABp a
  have hCompIP : ∀ u w : Qubit → ℂ,
      (∑ a, star (uY t0 a) * u a) * star (∑ a, star (uY t0 a) * w a) +
      (∑ a, star (uY (1 - t0) a) * u a) * star (∑ a, star (uY (1 - t0) a) * w a) =
      ∑ a, star (w a) * u a := fun u w => by
    have hI := uY_complete t0
    calc _ = ∑ x : Qubit, ∑ y : Qubit, star (w x) * (uY t0 x * star (uY t0 y) + uY (1 - t0) x * star (uY (1 - t0) y)) * u y := by
            simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      _ = ∑ x : Qubit, ∑ y : Qubit, star (w x) * (if x = y then 1 else 0) * u y := by simp_rw [hI]
      _ = ∑ a, star (w a) * u a := by
            simp only [Fin.sum_univ_two, ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
              ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  -- Unitary coordinate norms: `‖aA‖² + ‖bA‖² = 1`, `‖aB‖² + ‖bB‖² = 1`, and `aAp, bAp` / `aBp, bBp`!
  have hNormCoord : ∀ u : Qubit → ℂ, (∑ a, star (u a) * u a = 1) →
      ‖∑ a, star (uY t0 a) * u a‖ ^ 2 + ‖∑ a, star (uY (1 - t0) a) * u a‖ ^ 2 = 1 := fun u hu => by
    have h1 := hCompIP u u; rw [hu] at h1
    have hRe := congrArg Complex.re h1
    have hN : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.add_re, hN, hN, Complex.one_re] at hRe; exact hRe
  have hOrthCoord : ∀ u w : Qubit → ℂ, (∑ a, star (u a) * u a = 1) → (∑ a, star (w a) * w a = 1) →
      (∑ a, star (u a) * w a = 0) →
      ‖(∑ a, star (uY t0 a) * u a) * star (∑ a, star (uY t0 a) * w a) -
       (∑ a, star (uY (1 - t0) a) * u a) * star (∑ a, star (uY (1 - t0) a) * w a)‖ ^ 2 =
      4 * ‖∑ a, star (uY t0 a) * u a‖ ^ 2 * ‖∑ a, star (uY (1 - t0) a) * u a‖ ^ 2 := by
    intro u w hu hw horth
    have h0 := hCompIP u w
    have hwo : ∑ a, star (w a) * u a = 0 := by
      have hs := congrArg star horth; simp only [star_sum, star_mul', star_star, star_zero] at hs
      rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hwo] at h0
    set x1 := ∑ a, star (uY t0 a) * u a; set y1 := ∑ a, star (uY (1 - t0) a) * u a
    set x2 := ∑ a, star (uY t0 a) * w a; set y2 := ∑ a, star (uY (1 - t0) a) * w a
    change x1 * star x2 + y1 * star y2 = 0 at h0
    have hDiff : x1 * star x2 - y1 * star y2 = 2 * (x1 * star x2) := by linear_combination -h0
    rw [hDiff]
    have hN1 := hNormCoord u hu; have hN2 := hNormCoord w hw
    have hEqNorm : ‖x1‖ ^ 2 * ‖x2‖ ^ 2 = ‖y1‖ ^ 2 * ‖y2‖ ^ 2 := by
      have h1 : x1 * star x2 = -(y1 * star y2) := by linear_combination h0
      have h2 := congrArg (fun z => ‖z‖ ^ 2) h1
      simp only [norm_neg, norm_mul, norm_star, mul_pow] at h2; exact h2
    have hX2 : ‖x2‖ ^ 2 = ‖y1‖ ^ 2 := by
      have h1 : ‖x2‖ ^ 2 * (‖x1‖ ^ 2 + ‖y1‖ ^ 2) = ‖y1‖ ^ 2 * (‖x2‖ ^ 2 + ‖y2‖ ^ 2) := by linarith
      rw [hN1, hN2, mul_one, mul_one] at h1; exact h1
    simp only [norm_mul, norm_star, mul_pow, Complex.norm_ofNat]; rw [hX2]; ring
  -- Now extract `1 - ‖⟨vA|V|vA⟩‖² = 4 * lam * ‖aA‖² * ‖bA‖²` and `1 - ‖⟨vAB|V|vAB⟩‖² = 4 * lam * ‖aB‖² * ‖bB‖²`!
  let lam : ℝ := 16 * ‖ov‖ ^ 2
  have hLam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  -- From `ctx.ω.positive`: `⟨ψ1 - (4 * star ov) • ψ2 | ω | ψ1 - (4 * star ov) • ψ2⟩ ≥ 0` ⇒ `lam ≤ 1`!
  have hLamLe : lam ≤ 1 := by
    let t : ℂ := 4 * star ov
    let x : Path → ℂ := fun p => ψ1 p - t * ψ2 p
    have hNonneg : 0 ≤ (star x ⬝ᵥ ctx.ω.matrix.mulVec x).re := (omega_quad_nonneg x).1
    have hExpand : star x ⬝ᵥ ctx.ω.matrix.mulVec x =
        (∑ x1, ∑ x2, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) -
        t * ov - star t * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) +
        (star t * t) * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x, star_sub, star_mul', ov,
        Finset.mul_sum]
      have h1 : ∀ x1, ∑ x2, (star (ψ1 x1) - star t * star (ψ2 x1)) * (ctx.ω.matrix x1 x2 * (ψ1 x2 - t * ψ2 x2)) =
          (∑ x2, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) -
          (∑ x2, t * (star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ2 x2)) -
          (∑ x2, star t * (star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ1 x2)) +
          (∑ x2, star t * t * (star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2)) := fun x1 => by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x2 _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hExpand, hP1, hP2, hov_conj] at hNonneg
    have hOvSq : star ov * ov = ((‖ov‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hVal : (4 : ℂ)⁻¹ - t * ov - star t * star ov + star t * t * (4 : ℂ)⁻¹ =
        ((4⁻¹ - 4 * ‖ov‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : t * ov = 4 * (star ov * ov) := by dsimp only [t]; ring
      have h2 : star t * star ov = 4 * (star ov * ov) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
      have h3 : star t * t = 16 * (star ov * ov) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
      rw [h1, h2, h3, hOvSq]; push_cast; ring
    rw [hVal, Complex.ofReal_re] at hNonneg
    dsimp only [lam]; linarith
  by_cases hLam1 : lam < 1
  · have hVA_eq : 1 - ‖∑ i, star (vA i) * V.mulVec vA i‖ ^ 2 = 4 * lam * ‖aA‖ ^ 2 * ‖bA‖ ^ 2 := by
      rw [norm_unitary_diag_onb hVL hvA hvAp hvAorth] at hD_mA
      have hZero : aA * star aAp + bA * star bAp = 0 := by
        rw [hCompIP]; have hs := congrArg star hvAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      change ‖(aA * star aAp + bA * star bAp) ^ 2 - (lam : ℂ) * (aA * star aAp - bA * star bAp) ^ 2‖ ^ 2 = _ at hD_mA
      rw [hZero, zero_pow (by decide : 2 ≠ 0), zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hLam0, mul_pow, norm_pow, ← pow_mul] at hD_mA
      have hO := hOrthCoord vA vAp hvA hvAp hvAorth
      change ‖aA * star aAp - bA * star bAp‖ ^ 2 = 4 * ‖aA‖ ^ 2 * ‖bA‖ ^ 2 at hO
      have hPow4 : ‖aA * star aAp - bA * star bAp‖ ^ (2 * 2) = (4 * ‖aA‖ ^ 2 * ‖bA‖ ^ 2) ^ 2 := by rw [pow_mul, hO]
      rw [hPow4] at hD_mA
      have hNonneg : 0 ≤ 1 - ‖∑ i, star (vA i) * V.mulVec vA i‖ ^ 2 := by
        have hV' : ∑ i, star (U3.mulVec vA i) * U4.mulVec vA i = ∑ i, star (vA i) * V.mulVec vA i := by
          simp only [V, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, star_add, star_mul']; ring
        rw [← hV', ← norm_sq_det2_unit (unit_mulVec_unit hU3L hvA) (unit_mulVec_unit hU4L hvA)]
        exact sq_nonneg _
      have hRhsNonneg : 0 ≤ 4 * lam * ‖aA‖ ^ 2 * ‖bA‖ ^ 2 := by positivity
      nlinarith
    have hVAB_eq : 1 - ‖∑ i, star (vAB i) * V.mulVec vAB i‖ ^ 2 = 4 * lam * ‖aB‖ ^ 2 * ‖bB‖ ^ 2 := by
      rw [norm_unitary_diag_onb hVL hvAB hvABp hvABorth] at hD_BAB
      have hZero : aB * star aBp + bB * star bBp = 0 := by
        rw [hCompIP]; have hs := congrArg star hvABorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      change ‖(aB * star aBp + bB * star bBp) ^ 2 - (lam : ℂ) * (aB * star aBp - bB * star bBp) ^ 2‖ ^ 2 = _ at hD_BAB
      rw [hZero, zero_pow (by decide : 2 ≠ 0), zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hLam0, mul_pow, norm_pow, ← pow_mul] at hD_BAB
      have hO := hOrthCoord vAB vABp hvAB hvABp hvABorth
      change ‖aB * star aBp - bB * star bBp‖ ^ 2 = 4 * ‖aB‖ ^ 2 * ‖bB‖ ^ 2 at hO
      have hPow4 : ‖aB * star aBp - bB * star bBp‖ ^ (2 * 2) = (4 * ‖aB‖ ^ 2 * ‖bB‖ ^ 2) ^ 2 := by rw [pow_mul, hO]
      rw [hPow4] at hD_BAB
      have hNonneg : 0 ≤ 1 - ‖∑ i, star (vAB i) * V.mulVec vAB i‖ ^ 2 := by
        have hV' : ∑ i, star (U3.mulVec vAB i) * U4.mulVec vAB i = ∑ i, star (vAB i) * V.mulVec vAB i := by
          simp only [V, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, star_add, star_mul']; ring
        rw [← hV', ← norm_sq_det2_unit (unit_mulVec_unit hU3L hvAB) (unit_mulVec_unit hU4L hvAB)]
        exact sq_nonneg _
      have hRhsNonneg : 0 ≤ 4 * lam * ‖aB‖ ^ 2 * ‖bB‖ ^ 2 := by positivity
      nlinarith
    -- Plug into `hD_mB` and `hD_mAB` and apply `closed_4x4_poly_det_contradiction`!
    let u1 : ℂ := aA * star aB; let v1 : ℂ := bA * star bB
    let u2 : ℂ := aA * star aBp; let v2 : ℂ := bA * star bBp
    have hSum : ‖u1‖ ^ 2 + ‖v1‖ ^ 2 + ‖u2‖ ^ 2 + ‖v2‖ ^ 2 = 1 := by
      have h1 := hNormCoord vA hvA; have h2 := hNormCoord vAB hvAB; have h3 := hNormCoord vABp hvABp
      have hB_swap : ‖aBp‖ ^ 2 = ‖bB‖ ^ 2 ∧ ‖bBp‖ ^ 2 = ‖aB‖ ^ 2 := by
        have h0 := hCompIP vAB vABp
        have hwo : ∑ a, star (vABp a) * vAB a = 0 := by
          have hs := congrArg star hvABorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hwo] at h0
        have hEqN : ‖aB‖ ^ 2 * ‖aBp‖ ^ 2 = ‖bB‖ ^ 2 * ‖bBp‖ ^ 2 := by
          have h1' : aB * star aBp = -(bB * star bBp) := by linear_combination h0
          have h2' := congrArg (fun z => ‖z‖ ^ 2) h1'
          simp only [norm_neg, norm_mul, norm_star, mul_pow] at h2'; exact h2'
        have hA : ‖aBp‖ ^ 2 * (‖aB‖ ^ 2 + ‖bB‖ ^ 2) = ‖bB‖ ^ 2 * (‖aBp‖ ^ 2 + ‖bBp‖ ^ 2) := by linarith
        rw [h2, h3, mul_one, mul_one] at hA; exact ⟨hA, by linarith⟩
      dsimp only [u1, v1, u2, v2]
      simp only [norm_mul, norm_star, mul_pow]
      rw [hB_swap.1, hB_swap.2]
      calc ‖aA‖ ^ 2 * ‖aB‖ ^ 2 + ‖bA‖ ^ 2 * ‖bB‖ ^ 2 + ‖aA‖ ^ 2 * ‖bB‖ ^ 2 + ‖bA‖ ^ 2 * ‖aB‖ ^ 2
          = (‖aA‖ ^ 2 + ‖bA‖ ^ 2) * (‖aB‖ ^ 2 + ‖bB‖ ^ 2) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hOpp : (u2 * star v2).re = -(u1 * star v1).re := by
      have h0 := hCompIP vAB vABp
      have hwo : ∑ a, star (vABp a) * vAB a = 0 := by
        have hs := congrArg star hvABorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hwo] at h0
      -- `(aB, bB)` and `(aBp, bBp)` are ONB in `ℂ²`, so `star aBp * bBp = -(star aB * bB)`!
      have hU2 : star aBp * bBp = -(star aB * bB) := by
        let M : Matrix Qubit Qubit ℂ := fun i j =>
          if i = 0 then (if j = 0 then aB else aBp) else (if j = 0 then bB else bBp)
        have hML : Mᴴ * M = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, M, Fin.sum_univ_two]
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
          · simp only [ite_true]; have h := hCompIP vAB vAB; rw [hvAB] at h
            change aB * star aB + bB * star bB = 1 at h
            simpa [Complex.star_def, mul_comm] using h
          · simp only [ite_true, show (0 : Qubit) ≠ 1 by decide, ite_false]
            have h := hCompIP vABp vAB; rw [hvABorth] at h
            change aBp * star aB + bBp * star bB = 0 at h
            simpa [Complex.star_def, mul_comm] using h
          · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
            change aB * star aBp + bB * star bBp = 0 at h0
            simpa [Complex.star_def, mul_comm] using h0
          · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]; have h := hCompIP vABp vABp; rw [hvABp] at h
            change aBp * star aBp + bBp * star bBp = 1 at h
            simpa [Complex.star_def, mul_comm] using h
        have hMR' : M * Mᴴ = 1 := mul_eq_one_comm.mp hML
        have hMR : (M * Mᴴ) 1 0 = 0 := by
          rw [hMR']; simp [show (1 : Qubit) ≠ 0 by decide]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Fin.sum_univ_two,
          ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at hMR
        change bB * star aB + bBp * star aBp = 0 at hMR
        linear_combination hMR
      have hEq : u2 * star v2 = -(u1 * star v1) := by
        dsimp only [u1, v1, u2, v2]; simp only [star_mul', star_star]
        linear_combination (aA * star bA) * hU2
      rw [hEq, Complex.neg_re]
    have hEq1 : ‖(u1 + v1) ^ 2 - (lam : ℂ) * (u1 - v1) ^ 2‖ ^ 2 = 16 * lam ^ 2 * ‖u1‖ ^ 2 * ‖v1‖ ^ 2 := by
      change ‖(u1 + v1) ^ 2 - (lam : ℂ) * (u1 - v1) ^ 2‖ ^ 2 = _ at hD_mB
      rw [hD_mB, hVA_eq, hVAB_eq]; dsimp only [u1, v1]; simp only [norm_mul, norm_star, mul_pow]; ring
    have hEq2 : ‖(u2 + v2) ^ 2 - (lam : ℂ) * (u2 - v2) ^ 2‖ ^ 2 = 16 * lam ^ 2 * ‖u2‖ ^ 2 * ‖v2‖ ^ 2 := by
      rw [norm_unitary_diag_onb hVL hvAB hvABp hvABorth] at hD_mAB
      change ‖(u2 + v2) ^ 2 - (lam : ℂ) * (u2 - v2) ^ 2‖ ^ 2 = _ at hD_mAB
      rw [hD_mAB, hVA_eq, hVAB_eq]
      have hB_swap : ‖aBp‖ ^ 2 = ‖bB‖ ^ 2 ∧ ‖bBp‖ ^ 2 = ‖aB‖ ^ 2 := by
        have h2 := hNormCoord vAB hvAB; have h3 := hNormCoord vABp hvABp
        have h0 := hCompIP vAB vABp
        have hwo : ∑ a, star (vABp a) * vAB a = 0 := by
          have hs := congrArg star hvABorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun a _ => mul_comm _ _
        rw [hwo] at h0
        have hEqN : ‖aB‖ ^ 2 * ‖aBp‖ ^ 2 = ‖bB‖ ^ 2 * ‖bBp‖ ^ 2 := by
          have h1' : aB * star aBp = -(bB * star bBp) := by linear_combination h0
          have h2' := congrArg (fun z => ‖z‖ ^ 2) h1'
          simp only [norm_neg, norm_mul, norm_star, mul_pow] at h2'; exact h2'
        have hA : ‖aBp‖ ^ 2 * (‖aB‖ ^ 2 + ‖bB‖ ^ 2) = ‖bB‖ ^ 2 * (‖aBp‖ ^ 2 + ‖bBp‖ ^ 2) := by linarith
        rw [h2, h3, mul_one, mul_one] at hA; exact ⟨hA, by linarith⟩
      dsimp only [u2, v2]; simp only [norm_mul, norm_star, mul_pow]; rw [hB_swap.1, hB_swap.2]; ring
    exact closed_4x4_poly_det_contradiction hLam0 hLam1 hSum hOpp hEq1 hEq2
  · -- Case `lam = 1` (`rank = 3`, `‖4 * ov‖ = 1`): kill by `closed_4x4_lam1_hadamard_contradiction`!
    have hLamEq : lam = 1 := le_antisymm hLamLe (not_lt.mp hLam1)
    let φ : ℂ := 4 * ov
    have hφ : ‖φ‖ = 1 := by
      have hSq : ‖φ‖ ^ 2 = 1 := by
        dsimp only [φ, lam] at hLamEq ⊢; simp only [norm_mul, Complex.norm_ofNat, mul_pow]; linarith
      nlinarith [norm_nonneg φ]
    have hOvEq : ov = (4 : ℂ)⁻¹ * φ := by dsimp only [φ]; ring
    have hW3L : (UY_sᴴ * U3)ᴴ * (UY_sᴴ * U3) = 1 := by
      calc (UY_sᴴ * U3)ᴴ * (UY_sᴴ * U3) = U3ᴴ * (UY_s * UY_sᴴ) * U3 := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hUYsR, Matrix.mul_one, hU3L]
    have hW4L : (UY_sᴴ * U4)ᴴ * (UY_sᴴ * U4) = 1 := by
      calc (UY_sᴴ * U4)ᴴ * (UY_sᴴ * U4) = U4ᴴ * (UY_s * UY_sᴴ) * U4 := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hUYsR, Matrix.mul_one, hU4L]
    let qBus : Fin 4 → Bus := ![m, mA, mB, mAB]
    let vCol : Fin 4 → Qubit → ℂ := ![vA, vAp, vAB, vABp]
    let wCol : Fin 4 → Qubit → ℂ := ![vBm, vBA, vBB, vBAB]
    let ηCol : Fin 4 → Fin 4 → ℂ := ![ηm, ηA, ηB, ηAB]
    have hqInj : ∀ k1 k2 : Fin 4, k1 ≠ k2 → qBus k1 ≠ qBus k2 := by
      intro k1 k2 hne
      fin_cases k1 <;> fin_cases k2 <;>
        simp only [qBus, ne_eq, not_true_eq_false] at hne ⊢
      all_goals first
        | exact (hne rfl).elim | exact hmA | exact hmA.symm | exact hmB | exact hmB.symm
        | exact hmAB | exact hmAB.symm | exact hmA_B | exact hmA_B.symm
        | exact hmA_AB | exact hmA_AB.symm | exact hmBAB | exact hmBAB.symm
    have hSuppCol : ∀ k : Fin 4, ∀ row, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row (qBus k) = 0 := by
      intro k; fin_cases k; exact hSuppM; exact hSuppA; exact hSuppB; exact hSuppAB
    have hvCol : ∀ k : Fin 4, ∑ c : Qubit, star (vCol k c) * vCol k c = 1 := by
      intro k; fin_cases k; exact hvA; exact hvAp; exact hvAB; exact hvABp
    have hwCol : ∀ k : Fin 4, ∑ d : Qubit, star (wCol k d) * wCol k d = 1 := by
      intro k; fin_cases k; exact hvBm; exact hvBA; exact hvBB; exact hvBAB
    have hηCol : ∀ k i : Fin 4, ‖ηCol k i‖ = 1 := by
      intro k; fin_cases k; exact hηm; exact hηA; exact hηB; exact hηAB
    have hWCol : ∀ k : Fin 4,
        (∀ x y c d, W ((c, d), r1) ((x, y), qBus k) = ηCol k 0 * vCol k c * wCol k d * star (ψ1 (x, y))) ∧
        (∀ x y c d, W ((c, d), r2) ((x, y), qBus k) = ηCol k 1 * vCol k c * wCol k d * star (ψ2 (x, y))) ∧
        (∀ x y c d, W ((c, d), r3) ((x, y), qBus k) = ηCol k 2 * vCol k c * wCol k d * star (ψ3 (x, y))) ∧
        (∀ x y c d, W ((c, d), r4) ((x, y), qBus k) = ηCol k 3 * vCol k c * wCol k d * star (ψ4 (x, y))) := by
      intro k; fin_cases k; exact hWm; exact hWA; exact hWB; exact hWAB
    refine closed_4x4_lam1_hadamard_contradiction (t0 := t0) hz00 hz01 hz10 hz11 hφ hZorth hvCol hηCol hW3L hW4L hPreOrth ?_
    intro k1 k2 hne
    have hMat := hPairMat (qBus k1) (qBus k2) (vCol k1) (vCol k2) (wCol k1) (wCol k2) (ηCol k1) (ηCol k2)
      (hqInj k1 k2 hne) (hSuppCol k1) (hwCol k1) (hwCol k2)
      (hWCol k1).1 (hWCol k1).2.1 (hWCol k1).2.2.1 (hWCol k1).2.2.2
      (hWCol k2).1 (hWCol k2).2.1 (hWCol k2).2.2.1 (hWCol k2).2.2.2
    have hZ1 : z10 * star z11 = -(z00 * star z01) := by linear_combination hZorth
    have hZ2 : z11 * star z10 = -(z01 * star z00) := by
      have hs := congrArg star hZ1; simp only [star_neg, star_mul', star_star] at hs; linear_combination hs
    have hU3v : ∀ (U : CMatrix Qubit Qubit) (u : Qubit → ℂ) (i : Qubit),
        (UY_sᴴ * U).mulVec u i = ∑ p : Qubit, star (UY_s p i) * U.mulVec u p := fun U u i => by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    ext i j
    have hAt := congrFun (congrFun hMat i) j
    have hAt4 : (4 : ℂ) * (fun i j : Qubit =>
        if i = 0 then
          (if j = 0 then (4 : ℂ)⁻¹ * (ηCol k1 0 * star (ηCol k2 0)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) +
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a))
           else (z00 * star z01) * (ηCol k1 0 * star (ηCol k2 1)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) -
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)) * ov)
        else
          (if j = 0 then (z01 * star z00) * (ηCol k1 1 * star (ηCol k2 0)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) -
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)) * star ov
           else (4 : ℂ)⁻¹ * (ηCol k1 1 * star (ηCol k2 1)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) +
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)))) i j -
        (4 : ℂ) * (UY_sᴴ * ((-(4 : ℂ)⁻¹ * (ηCol k1 2 * star (ηCol k2 2))) • Matrix.vecMulVec (U3.mulVec (vCol k1)) (star (U3.mulVec (vCol k2))) +
               (-(4 : ℂ)⁻¹ * (ηCol k1 3 * star (ηCol k2 3))) • Matrix.vecMulVec (U4.mulVec (vCol k1)) (star (U4.mulVec (vCol k2)))) * UY_s) i j = 0 := by
      dsimp only; rw [hAt, sub_self]
    have hRhs : -(4 : ℂ) * (UY_sᴴ * ((-(4 : ℂ)⁻¹ * (ηCol k1 2 * star (ηCol k2 2))) • Matrix.vecMulVec (U3.mulVec (vCol k1)) (star (U3.mulVec (vCol k2))) +
               (-(4 : ℂ)⁻¹ * (ηCol k1 3 * star (ηCol k2 3))) • Matrix.vecMulVec (U4.mulVec (vCol k1)) (star (U4.mulVec (vCol k2)))) * UY_s) i j =
        (ηCol k1 2 * (UY_sᴴ * U3).mulVec (vCol k1) i) * star (ηCol k2 2 * (UY_sᴴ * U3).mulVec (vCol k2) j) +
        (ηCol k1 3 * (UY_sᴴ * U4).mulVec (vCol k1) i) * star (ηCol k2 3 * (UY_sᴴ * U4).mulVec (vCol k2) j) := by
      rw [hU3v U3, hU3v U3, hU3v U4, hU3v U4]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Fin.sum_univ_four]
    have hLhs : (∑ a, star (uY t0 a) * vCol k1 a) * (if i = 0 then z00 * ηCol k1 0 else z01 * star φ * ηCol k1 1) *
          star ((∑ a, star (uY t0 a) * vCol k2 a) * (if j = 0 then z00 * ηCol k2 0 else z01 * star φ * ηCol k2 1)) +
        (∑ a, star (uY (1 - t0) a) * vCol k1 a) * (if i = 0 then z10 * ηCol k1 0 else z11 * star φ * ηCol k1 1) *
          star ((∑ a, star (uY (1 - t0) a) * vCol k2 a) * (if j = 0 then z10 * ηCol k2 0 else z11 * star φ * ηCol k2 1)) =
        (4 : ℂ) * (fun i j : Qubit =>
        if i = 0 then
          (if j = 0 then (4 : ℂ)⁻¹ * (ηCol k1 0 * star (ηCol k2 0)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) +
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a))
           else (z00 * star z01) * (ηCol k1 0 * star (ηCol k2 1)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) -
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)) * ov)
        else
          (if j = 0 then (z01 * star z00) * (ηCol k1 1 * star (ηCol k2 0)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) -
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)) * star ov
           else (4 : ℂ)⁻¹ * (ηCol k1 1 * star (ηCol k2 1)) *
              ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) +
               (∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a)))) i j := by
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simp only [ite_true, star_mul']
        have h1 := norm_one_mul_star hz00; have h2 := norm_one_mul_star hz10
        calc _ = (z00 * star z00) * ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) * (ηCol k1 0 * star (ηCol k2 0))) +
                (z10 * star z10) * ((∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a) * (ηCol k1 0 * star (ηCol k2 0))) := by ring
          _ = _ := by rw [h1, h2]; ring
      · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_star]
        rw [hOvEq]
        calc _ = (z00 * star z01) * ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) * (ηCol k1 0 * star (ηCol k2 1)) * φ) +
                (z10 * star z11) * ((∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a) * (ηCol k1 0 * star (ηCol k2 1)) * φ) := by ring
          _ = _ := by rw [hZ1]; ring
      · dsimp only
        have h1 : star φ = (4 : ℂ) * star ov := by
          dsimp only [φ]; rw [star_mul', show star (4 : ℂ) = 4 by norm_num, mul_comm]
        simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, h1, star_mul']
        calc _ = (z01 * star z00) * ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) * (ηCol k1 1 * star (ηCol k2 0)) * (4 * star ov)) +
                (z11 * star z10) * ((∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a) * (ηCol k1 1 * star (ηCol k2 0)) * (4 * star ov)) := by ring
          _ = _ := by rw [hZ2]; ring
      · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, star_mul', star_star]
        have h1 := norm_one_mul_star hz01; have h2 := norm_one_mul_star hz11; have h3 := norm_one_mul_star hφ
        calc _ = (z01 * star z01) * (φ * star φ) * ((∑ a, star (uY t0 a) * vCol k1 a) * star (∑ a, star (uY t0 a) * vCol k2 a) * (ηCol k1 1 * star (ηCol k2 1))) +
                (z11 * star z11) * (φ * star φ) * ((∑ a, star (uY (1 - t0) a) * vCol k1 a) * star (∑ a, star (uY (1 - t0) a) * vCol k2 a) * (ηCol k1 1 * star (ηCol k2 1))) := by ring
          _ = _ := by rw [h1, h2, h3]; ring
    linear_combination hLhs - hRhs + hAt4

/-! ### Section 2: Universal Aligned Full-4-Row Bob-Partner Closure Engine (`ab4_shared_pair_full_n0_close`) -/

/-- **Engine 2 (`ab4_shared_pair_full_n0_close`):**
If `m ≠ n0` share the exact same 4 distinct `RowRayAB4` rows `r00, r10, r01, r11`, BOTH carry `uY t0`
on Alice (`vA(m) = φm • uY t0`, `vA(n0) = φn • uY t0`), carry orthogonal Bob rays `vB ⊥ vBp`,
`g` pairs `{r00, r10} → {k0, k0'}`, AND we have a callback killing the `(MonoA, MonoA)` case and
a callback killing the mixed `(MonoA, DisjointPairA)` case on `{r01, r11}`, then
`ColRayB2 (localLiftA g * W) m` holds (for ANY unit phases `η, ηN` and ANY `s0`)! -/
theorem ab4_shared_pair_full_n0_close
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m n0 r00 r10 r01 r11 k0 k0' : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 φm φn : ℂ} {vB vBp : Qubit → ℂ}
    {η ηN : Qubit → Qubit → ℂ} {ψ : Qubit → Qubit → Path → ℂ}
    (hmn : m ≠ n0)
    (hrInj : ∀ a1 b1 a2 b2 : Qubit,
      (if a1 = 0 then (if b1 = 0 then r00 else r01) else (if b1 = 0 then r10 else r11)) =
      (if a2 = 0 then (if b2 = 0 then r00 else r01) else (if b2 = 0 then r10 else r11)) → a1 = a2 ∧ b1 = b2)
    (hk0ne : k0 ≠ k0')
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hφm : ‖φm‖ = 1) (hφn : ‖φn‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBp d = 0)
    (hη : ∀ a b, ‖η a b‖ = 1) (hηN : ∀ a b, ‖ηN a b‖ = 1)
    (hψ : ∀ a1 b1 a2 b2, ∑ p : Path, star (ψ a1 b1 p) * ψ a2 b2 p = if a1 = a2 ∧ b1 = b2 then 1 else 0)
    (hP : ∀ a b, ∑ x1 : Path, ∑ x2 : Path, star (ψ a b x1) * ctx.ω.matrix x1 x2 * ψ a b x2 = (4 : ℂ)⁻¹)
    (hColG00 : ∀ a c m', g (c, m') (a, r00) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG10 : ∀ a c m', g (c, m') (a, r10) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r00 ∨ i' = r10)
    (hRow : ∀ a b : Qubit, RowRayAB4 W (if a = 0 then (if b = 0 then r00 else r01) else (if b = 0 then r10 else r11)))
    (hSuppM : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row m = 0)
    (hSuppN : ∀ row : Bus, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row n0 = 0)
    (hWm : ∀ a b x y c d, W ((c, d), if a = 0 then (if b = 0 then r00 else r01) else (if b = 0 then r10 else r11)) ((x, y), m) =
      η a b * (φm * uY t0 c) * vB d * star (ψ a b (x, y)))
    (hWn : ∀ a b x y c d, W ((c, d), if a = 0 then (if b = 0 then r00 else r01) else (if b = 0 then r10 else r11)) ((x, y), n0) =
      ηN a b * (φn * uY t0 c) * vBp d * star (ψ a b (x, y)))
    (hBothMono : IsMonomialCol g r01 → IsMonomialCol g r11 → ColHalfMergeA (localLiftA g * W) m)
    (hNoOneMono : (IsMonomialCol g r01 ∧ ¬ IsMonomialCol g r11) ∨ (¬ IsMonomialCol g r01 ∧ IsMonomialCol g r11) → False) :
    ColRayB2 (localLiftA g * W) m ∨ ColHalfMergeA (localLiftA g * W) m := by
  by_cases hBothM : IsMonomialCol g r01 ∧ IsMonomialCol g r11
  · exact Or.inr (hBothMono hBothM.1 hBothM.2)
  left
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  let r : Qubit → Qubit → Bus := fun a b => if a = 0 then (if b = 0 then r00 else r01) else (if b = 0 then r10 else r11)
  have hr00_10 : r00 ≠ r10 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj 0 0 1 0 h).1
  have hr01_11 : r01 ≠ r11 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj 0 1 1 1 h).1
  have hr00_01 : r00 ≠ r01 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj 0 0 0 1 h).2
  have hr00_11 : r00 ≠ r11 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj 0 0 1 1 h).1
  have hr10_01 : r10 ≠ r01 := fun h => (by decide : (1 : Qubit) ≠ 0) (hrInj 1 0 0 1 h).1
  have hr10_11 : r10 ≠ r11 := fun h => (by decide : (0 : Qubit) ≠ 1) (hrInj 1 0 1 1 h).2
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hNotM01 : ¬ IsMonomialCol g r01 := fun hM01 => by
    by_cases hM11 : IsMonomialCol g r11
    · exact hBothM ⟨hM01, hM11⟩
    · exact hNoOneMono (Or.inl ⟨hM01, hM11⟩)
  have hNotM11 : ¬ IsMonomialCol g r11 := fun hM11 => hNoOneMono (Or.inr ⟨hNotM01, hM11⟩)
  rcases (hgDich r01).resolve_left hNotM01 with
    ⟨r', k1, k1', s1, t1, w00, w10, w01, w11, hr'_ne, hk1ne, hw00, hw10, hw01, hw11,
     _, hCG01, hCG', hRG1, hRG1'⟩
  -- Helper: normalize `t1` to `t0` (swapping `k1 ↔ k1'` if `t1 = 1 - t0`)!
  have hNormPair : ∀ (ra rb : Bus) (ka kb : Bus) (sa ta : Qubit) (za0 za1 zb0 zb1 : ℂ),
      ka ≠ kb → ‖za0‖ = 1 → ‖za1‖ = 1 → ‖zb0‖ = 1 → ‖zb1‖ = 1 →
      (∀ a c m', g (c, m') (a, ra) = uY sa c * (if m' = ka then za0 * star (uY ta a) else if m' = kb then za1 * star (uY (1 - ta) a) else 0)) →
      (∀ a c m', g (c, m') (a, rb) = uY (1 - sa) c * (if m' = ka then zb0 * star (uY ta a) else if m' = kb then zb1 * star (uY (1 - ta) a) else 0)) →
      (∀ a c i', g (c, ka) (a, i') ≠ 0 → i' = ra ∨ i' = rb) →
      (∀ a c i', g (c, kb) (a, i') ≠ 0 → i' = ra ∨ i' = rb) →
      ∃ (ka' kb' : Bus) (za0' za1' zb0' zb1' : ℂ),
        ka' ≠ kb' ∧ ‖za0'‖ = 1 ∧ ‖za1'‖ = 1 ∧ ‖zb0'‖ = 1 ∧ ‖zb1'‖ = 1 ∧
        (∀ a c m', g (c, m') (a, ra) = uY sa c * (if m' = ka' then za0' * star (uY t0 a) else if m' = kb' then za1' * star (uY (1 - t0) a) else 0)) ∧
        (∀ a c m', g (c, m') (a, rb) = uY (1 - sa) c * (if m' = ka' then zb0' * star (uY t0 a) else if m' = kb' then zb1' * star (uY (1 - t0) a) else 0)) ∧
        (∀ a c i', g (c, ka') (a, i') ≠ 0 → i' = ra ∨ i' = rb) ∧
        (∀ a c i', g (c, kb') (a, i') ≠ 0 → i' = ra ∨ i' = rb) := by
    intro ra rb ka kb sa ta za0 za1 zb0 zb1 hkab hza0 hza1 hzb0 hzb1 hCa hCb hRa hRb
    by_cases ht : ta = t0
    · subst ht; exact ⟨ka, kb, za0, za1, zb0, zb1, hkab, hza0, hza1, hzb0, hzb1, hCa, hCb, hRa, hRb⟩
    · have ht1 : ta = 1 - t0 := qubit_eq_one_sub_of_ne ht
      have ht2 : 1 - ta = t0 := by rw [ht1]; rcases qubit_cases t0 with rfl | rfl <;> decide
      refine ⟨kb, ka, za1, za0, zb1, zb0, hkab.symm, hza1, hza0, hzb1, hzb0, ?_, ?_, hRb, hRa⟩
      · intro a c m'; rw [hCa, ht2, ht1]
        by_cases h1 : m' = kb
        · rw [if_pos h1, if_neg (h1 ▸ hkab.symm), if_pos h1]
        · by_cases h2 : m' = ka
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      · intro a c m'; rw [hCb, ht2, ht1]
        by_cases h1 : m' = kb
        · rw [if_pos h1, if_neg (h1 ▸ hkab.symm), if_pos h1]
        · by_cases h2 : m' = ka
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
  obtain ⟨k1, k1', w00, w10, w01, w11, hk1ne, hw00, hw10, hw01, hw11, hCG01, hCG', hRG1, hRG1'⟩ :=
    hNormPair r01 r' k1 k1' s1 t1 w00 w10 w01 w11 hk1ne hw00 hw10 hw01 hw11 hCG01 hCG' hRG1 hRG1'
  -- Note `r' ≠ r00` and `r' ≠ r10` (because `r00, r10` are paired with each other!).
  have hr'_ne00 : r' ≠ r00 := by
    intro hEq
    have hnz : g (0, k1) (0, r00) ≠ 0 := by
      rw [← hEq, hCG' 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _)))
    have hk_in : k1 = k0 ∨ k1 = k0' := by
      by_contra h; push_neg at h; exact hnz (by rw [hColG00 0 0 k1, if_neg h.1, if_neg h.2, mul_zero])
    have hnz01 : g (0, k1) (0, r01) ≠ 0 := by
      rw [hCG01 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hk_in with rfl | rfl
    · rcases hRowGk0 0 0 r01 hnz01 with h | h; exact hr00_01 h.symm; exact hr10_01 h.symm
    · rcases hRowGk0' 0 0 r01 hnz01 with h | h; exact hr00_01 h.symm; exact hr10_01 h.symm
  have hr'_ne10 : r' ≠ r10 := by
    intro hEq
    have hnz : g (0, k1) (0, r10) ≠ 0 := by
      rw [← hEq, hCG' 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _)))
    have hk_in : k1 = k0 ∨ k1 = k0' := by
      by_contra h; push_neg at h; exact hnz (by rw [hColG10 0 0 k1, if_neg h.1, if_neg h.2, mul_zero])
    have hnz01 : g (0, k1) (0, r01) ≠ 0 := by
      rw [hCG01 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hk_in with rfl | rfl
    · rcases hRowGk0 0 0 r01 hnz01 with h | h; exact hr00_01 h.symm; exact hr10_01 h.symm
    · rcases hRowGk0' 0 0 r01 hnz01 with h | h; exact hr00_01 h.symm; exact hr10_01 h.symm
  have hk0_k1 : k0 ≠ k1 := by
    intro hEq; subst hEq
    have hnz01 : g (0, k0) (0, r01) ≠ 0 := by
      rw [hCG01 0 0 k0, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowGk0 0 0 r01 hnz01 with h | h; exact hr00_01 h.symm; exact hr10_01 h.symm
  -- Case split: either `r' = r11` (Full Remerge → `ColRayB2 W' m`!), OR `r' ≠ r11` (Two external `PairA` → `False`!)!
  by_cases hr'11 : r' = r11
  · subst hr'11
    refine ab4_shared_pair_remerge_to_rayB2 hmn hrInj
      (k := fun b => if b = 0 then k0 else k1) (k' := fun b => if b = 0 then k0' else k1')
      (s := fun b => if b = 0 then s0 else s1)
      (z0 := fun b => if b = 0 then z00 else w00) (z1 := fun b => if b = 0 then z01 else w01)
      (z0' := fun b => if b = 0 then z10 else w10) (z1' := fun b => if b = 0 then z11 else w11)
      (fun b => by rcases qubit_cases b with rfl | rfl; exact hk0ne; exact hk1ne) hk0_k1
      (fun b => by rcases qubit_cases b with rfl | rfl; exact hz00; exact hw00)
      (fun b => by rcases qubit_cases b with rfl | rfl; exact hz01; exact hw01)
      (fun b a c m' => by rcases qubit_cases b with rfl | rfl; simpa [r] using hColG00 a c m'; simpa [r] using hCG01 a c m')
      (fun b a c m' => by rcases qubit_cases b with rfl | rfl; simpa [r] using hColG10 a c m'; simpa [r] using hCG' a c m')
      (fun b a c i' h => by rcases qubit_cases b with rfl | rfl; simpa [r] using hRowGk0 a c i' h; simpa [r] using hRG1 a c i' h)
      (fun b a c i' h => by rcases qubit_cases b with rfl | rfl; simpa [r] using hRowGk0' a c i' h; simpa [r] using hRG1' a c i' h)
      (fun row hAll => hSuppM row (hAll 0 0) (hAll 1 0) (hAll 0 1) (hAll 1 1))
      (fun row hAll => hSuppN row (hAll 0 0) (hAll 1 0) (hAll 0 1) (hAll 1 1))
      hRow hφm hφn hvB hvBp hvBorth hη hηN hψ hWm hWn
  · -- Both `r01` and `r11` are external disjoint `PairA`: `{r01, r'} → {k1, k1'}`, `{r11, r''} → {k2, k2'}`!
    exfalso
    rcases (hgDich r11).resolve_left hNotM11 with
      ⟨r'', k2, k2', s2, t2, u00, u10, u01, u11, hr''_ne, hk2ne, hu00, hu10, hu01, hu11,
       _, hCG11, hCG'', hRG2, hRG2'⟩
    obtain ⟨k2, k2', u00, u10, u01, u11, hk2ne, hu00, hu10, hu01, hu11, hCG11, hCG'', hRG2, hRG2'⟩ :=
      hNormPair r11 r'' k2 k2' s2 t2 u00 u10 u01 u11 hk2ne hu00 hu10 hu01 hu11 hCG11 hCG'' hRG2 hRG2'
    have hr''_ne00 : r'' ≠ r00 := by
      intro hEq
      have hnz : g (0, k2) (0, r00) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k0 ∨ k2 = k0' := by
        by_contra h; push_neg at h; exact hnz (by rw [hColG00 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz11 : g (0, k2) (0, r11) ≠ 0 := by
        rw [hCG11 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRowGk0 0 0 r11 hnz11 with h | h; exact hr00_11 h.symm; exact hr10_11 h.symm
      · rcases hRowGk0' 0 0 r11 hnz11 with h | h; exact hr00_11 h.symm; exact hr10_11 h.symm
    have hr''_ne10 : r'' ≠ r10 := by
      intro hEq
      have hnz : g (0, k2) (0, r10) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k0 ∨ k2 = k0' := by
        by_contra h; push_neg at h; exact hnz (by rw [hColG10 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz11 : g (0, k2) (0, r11) ≠ 0 := by
        rw [hCG11 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRowGk0 0 0 r11 hnz11 with h | h; exact hr00_11 h.symm; exact hr10_11 h.symm
      · rcases hRowGk0' 0 0 r11 hnz11 with h | h; exact hr00_11 h.symm; exact hr10_11 h.symm
    have hr''_ne01 : r'' ≠ r01 := by
      intro hEq
      have hnz : g (0, k2) (0, r01) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k1 ∨ k2 = k1' := by
        by_contra h; push_neg at h; exact hnz (by rw [hCG01 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz11 : g (0, k2) (0, r11) ≠ 0 := by
        rw [hCG11 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRG1 0 0 r11 hnz11 with h | h; exact hr01_11 h.symm; exact hr'11 h.symm
      · rcases hRG1' 0 0 r11 hnz11 with h | h; exact hr01_11 h.symm; exact hr'11 h.symm
    have hk0_k2 : k0 ≠ k2 := by
      intro hEq; subst hEq
      have hnz11 : g (0, k0) (0, r11) ≠ 0 := by
        rw [hCG11 0 0 k0, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hRowGk0 0 0 r11 hnz11 with h | h; exact hr00_11 h.symm; exact hr10_11 h.symm
    have hk1_k2 : k1 ≠ k2 := by
      intro hEq; subst hEq
      have hnz11 : g (0, k1) (0, r11) ≠ 0 := by
        rw [hCG11 0 0 k1, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hRG1 0 0 r11 hnz11 with h | h; exact hr01_11 h.symm; exact hr'11 h.symm
    -- Exact row formulas for `k0, k1, k2` and support `S(W', m) = S(W', n0) ⊆ {k0, k1, k2}`!
    obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr00_10.symm hColG00 hColG10 hRowGk0 hRowGk0'
    obtain ⟨hK1, _⟩ := localLiftA_mul_row_pair g W hk1ne hr'_ne hCG01 hCG' hRG1 hRG1'
    obtain ⟨hK2, _⟩ := localLiftA_mul_row_pair g W hk2ne hr''_ne hCG11 hCG'' hRG2 hRG2'
    have hSupp3 : ∀ (q : Bus) (φq : ℂ) (vBq : Qubit → ℂ) (ηq : Qubit → Qubit → ℂ),
        (∀ row, row ≠ r00 → row ≠ r10 → row ≠ r01 → row ≠ r11 → mediatorBlock W row q = 0) →
        (∀ a b x y c d, W ((c, d), r a b) ((x, y), q) = ηq a b * (φq * uY t0 c) * vBq d * star (ψ a b (x, y))) →
        ∀ k : Bus, k ≠ k0 → k ≠ k1 → k ≠ k2 → mediatorBlock W' k q = 0 := by
      intro q φq vBq ηq hSq hWq k hk0 hk1 hk2
      ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), q) = 0
      rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
      have hOrthKill : ∀ (a0 b0 : Qubit) (sX : Qubit) (zX : ℂ),
          (∀ a', g (c, k) (a', r a0 b0) = uY sX c * (zX * star (uY (1 - t0) a'))) →
          ∑ a', g (c, k) (a', r a0 b0) * W ((a', d), r a0 b0) ((x, y), q) = 0 := fun a0 b0 sX zX hG => by
        have hP : ∑ a', g (c, k) (a', r a0 b0) * W ((a', d), r a0 b0) ((x, y), q) =
            (uY sX c * zX * ηq a0 b0 * φq * vBq d * star (ψ a0 b0 (x, y))) *
              ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
          simp_rw [hG, hWq]; simp only [Fin.sum_univ_two]; ring
        rw [hP, huY_orth_ne' t0, mul_zero]
      by_cases h00 : row = r00
      · rw [h00]; by_cases hk' : k = k0'
        · exact hOrthKill 0 0 s0 z10 fun a' => by rw [show r 0 0 = r00 from rfl, hColG00 a' c k, if_neg hk0, if_pos hk']
        · apply Finset.sum_eq_zero; intro a' _; rw [hColG00, if_neg hk0, if_neg hk', mul_zero, zero_mul]
      · by_cases h10 : row = r10
        · rw [h10]; by_cases hk' : k = k0'
          · exact hOrthKill 1 0 (1 - s0) z11 fun a' => by rw [show r 1 0 = r10 from rfl, hColG10 a' c k, if_neg hk0, if_pos hk']
          · apply Finset.sum_eq_zero; intro a' _; rw [hColG10, if_neg hk0, if_neg hk', mul_zero, zero_mul]
        · by_cases h01 : row = r01
          · rw [h01]; by_cases hk' : k = k1'
            · exact hOrthKill 0 1 s1 w10 fun a' => by rw [show r 0 1 = r01 from rfl, hCG01 a' c k, if_neg hk1, if_pos hk']
            · apply Finset.sum_eq_zero; intro a' _; rw [hCG01, if_neg hk1, if_neg hk', mul_zero, zero_mul]
          · by_cases h11 : row = r11
            · rw [h11]; by_cases hk' : k = k2'
              · exact hOrthKill 1 1 s2 u10 fun a' => by rw [show r 1 1 = r11 from rfl, hCG11 a' c k, if_neg hk2, if_pos hk']
              · apply Finset.sum_eq_zero; intro a' _; rw [hCG11, if_neg hk2, if_neg hk', mul_zero, zero_mul]
            · apply Finset.sum_eq_zero; intro a' _
              have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSq row h00 h10 h01 h11) (a', d)) (x, y)
              rw [hz, mul_zero]
    have hSuppW'm := hSupp3 m φm vB η hSuppM hWm
    have hSuppW'n := hSupp3 n0 φn vBp ηN hSuppN hWn
    -- Exact formulas on `k0, k1, k2` for `m` and `n0`!
    have hK0_mn : (∀ c d x y, W' ((c, d), k0) ((x, y), m) =
          uY s0 c * (z00 * η 0 0 * φm * vB d * star (ψ 0 0 (x, y))) +
          uY (1 - s0) c * (z01 * η 1 0 * φm * vB d * star (ψ 1 0 (x, y)))) ∧
        (∀ c d x y, W' ((c, d), k0) ((x, y), n0) =
          uY s0 c * (z00 * ηN 0 0 * φn * vBp d * star (ψ 0 0 (x, y))) +
          uY (1 - s0) c * (z01 * ηN 1 0 * φn * vBp d * star (ψ 1 0 (x, y)))) := by
      constructor <;> intro c d x y <;> change (localLiftA g * W) ((c, d), k0) ((x, y), _) = _ <;> rw [hK0]
      · have h0 := hWm 0 0 x y; have h1 := hWm 1 0 x y; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
        simp_rw [h0, h1]
        have hS0 : ∑ a', star (uY t0 a') * (η 0 0 * (φm * uY t0 a') * vB d * star (ψ 0 0 (x, y))) =
            η 0 0 * φm * vB d * star (ψ 0 0 (x, y)) := by
          have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η 0 0 * φm * vB d * star (ψ 0 0 (x, y))) * h
        have hS1 : ∑ a', star (uY t0 a') * (η 1 0 * (φm * uY t0 a') * vB d * star (ψ 1 0 (x, y))) =
            η 1 0 * φm * vB d * star (ψ 1 0 (x, y)) := by
          have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η 1 0 * φm * vB d * star (ψ 1 0 (x, y))) * h
        rw [hS0, hS1]; ring
      · have h0 := hWn 0 0 x y; have h1 := hWn 1 0 x y; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
        simp_rw [h0, h1]
        have hS0 : ∑ a', star (uY t0 a') * (ηN 0 0 * (φn * uY t0 a') * vBp d * star (ψ 0 0 (x, y))) =
            ηN 0 0 * φn * vBp d * star (ψ 0 0 (x, y)) := by
          have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηN 0 0 * φn * vBp d * star (ψ 0 0 (x, y))) * h
        have hS1 : ∑ a', star (uY t0 a') * (ηN 1 0 * (φn * uY t0 a') * vBp d * star (ψ 1 0 (x, y))) =
            ηN 1 0 * φn * vBp d * star (ψ 1 0 (x, y)) := by
          have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (ηN 1 0 * φn * vBp d * star (ψ 1 0 (x, y))) * h
        rw [hS0, hS1]; ring
    have hK1_mn : (∀ c d x, mediatorBlock W' k1 m (c, d) x = (w00 * η 0 1 * φm) * uY s1 c * vB d * star (ψ 0 1 x)) ∧
        (∀ c d x, mediatorBlock W' k1 n0 (c, d) x = (w00 * ηN 0 1 * φn) * uY s1 c * vBp d * star (ψ 0 1 x)) := by
      constructor <;> intro c d ⟨x, y⟩ <;> change (localLiftA g * W) ((c, d), k1) ((x, y), _) = _ <;> rw [hK1]
      · have hz : ∀ a', W ((a', d), r') ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hSuppM r' hr'_ne00 hr'_ne10 hr'_ne hr'11) (a', d)) (x, y)
        have h0 := hWm 0 1 x y; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0
        simp_rw [hz, h0]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
        have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
        linear_combination (uY s1 c * w00 * η 0 1 * φm * vB d * star (ψ 0 1 (x, y))) * h
      · have hz : ∀ a', W ((a', d), r') ((x, y), n0) = 0 := fun a' =>
          congrFun (congrFun (hSuppN r' hr'_ne00 hr'_ne10 hr'_ne hr'11) (a', d)) (x, y)
        have h0 := hWn 0 1 x y; simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0
        simp_rw [hz, h0]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
        have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
        linear_combination (uY s1 c * w00 * ηN 0 1 * φn * vBp d * star (ψ 0 1 (x, y))) * h
    have hK2_mn : (∀ c d x, mediatorBlock W' k2 m (c, d) x = (u00 * η 1 1 * φm) * uY s2 c * vB d * star (ψ 1 1 x)) ∧
        (∀ c d x, mediatorBlock W' k2 n0 (c, d) x = (u00 * ηN 1 1 * φn) * uY s2 c * vBp d * star (ψ 1 1 x)) := by
      constructor <;> intro c d ⟨x, y⟩ <;> change (localLiftA g * W) ((c, d), k2) ((x, y), _) = _ <;> rw [hK2]
      · have hz : ∀ a', W ((a', d), r'') ((x, y), m) = 0 := fun a' =>
          congrFun (congrFun (hSuppM r'' hr''_ne00 hr''_ne10 hr''_ne01 hr''_ne) (a', d)) (x, y)
        have h0 := hWm 1 1 x y; simp only [show (1 : Qubit) ≠ 0 by decide, ite_false] at h0
        simp_rw [hz, h0]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
        have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
        linear_combination (uY s2 c * u00 * η 1 1 * φm * vB d * star (ψ 1 1 (x, y))) * h
      · have hz : ∀ a', W ((a', d), r'') ((x, y), n0) = 0 := fun a' =>
          congrFun (congrFun (hSuppN r'' hr''_ne00 hr''_ne10 hr''_ne01 hr''_ne) (a', d)) (x, y)
        have h0 := hWn 1 1 x y; simp only [show (1 : Qubit) ≠ 0 by decide, ite_false] at h0
        simp_rw [hz, h0]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
        have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
        linear_combination (uY s2 c * u00 * ηN 1 1 * φn * vBp d * star (ψ 1 1 (x, y))) * h
    -- Prove ONLY `{m, n0}` enter `k0`, enter `k1` from `r01`, and enter `k2` from `r11`!
    have hProj0 : ∀ (a b : Qubit) (q : Bus), q ≠ m → q ≠ n0 →
        ∀ d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), q) = 0 := by
      intro a b q hqm hqn d x y
      have huM : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = 1 := by
        have h1 : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = (φm * star φm) * ∑ c, star (uY t0 c) * uY t0 c := by
          simp only [Fin.sum_univ_two, star_mul']; ring
        rw [h1, norm_one_mul_star hφm, huY_self t0, mul_one]
      have huN : ∑ c, star (φn * uY t0 c) * (φn * uY t0 c) = 1 := by
        have h1 : ∑ c, star (φn * uY t0 c) * (φn * uY t0 c) = (φn * star φn) * ∑ c, star (uY t0 c) * uY t0 c := by
          simp only [Fin.sum_univ_two, star_mul']; ring
        rw [h1, norm_one_mul_star hφn, huY_self t0, mul_one]
      have hψN : ∑ p, star (ψ a b p) * ψ a b p = 1 := by simpa using hψ a b a b
      have hWmq : ∀ x0 y0 c0 d0, W ((c0, d0), r a b) ((x0, y0), m) = η a b * (φm * uY t0 c0) * vB d0 * star (ψ a b (x0, y0)) := hWm a b
      have hWnq : ∀ x0 y0 c0 d0, W ((c0, d0), r a b) ((x0, y0), n0) = ηN a b * (φn * uY t0 c0) * vBp d0 * star (ψ a b (x0, y0)) := hWn a b
      rcases hRow a b with ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩ |
          ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩
      · by_cases hIn : ∃ i j, q = col i j
        · obtain ⟨i, j, rfl⟩ := hIn
          have hUAu : ∑ c, star (UA c i) * UA c i = 1 := by
            have h := congrFun (congrFun hUAL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hUBu : ∑ d', star (UB' i d' j) * UB' i d' j = 1 := by
            have h := congrFun (congrFun (hUB' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hO1 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
            (hη a b) (hζ i j) huM hvB hψN hUAu hUBu hψr hWmq (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqm.symm
          have hO2 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
            (hηN a b) (hζ i j) huN hvBp hψN hUAu hUBu hψr hWnq (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqn.symm
          have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA a' i = 0 := by
            by_contra hne
            have hM1 : ∑ a', star (φm * uY t0 a') * UA a' i ≠ 0 := by
              have hEq : ∑ a', star (φm * uY t0 a') * UA a' i = star φm * ∑ a', star (uY t0 a') * UA a' i := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
            have hN1 : ∑ a', star (φn * uY t0 a') * UA a' i ≠ 0 := by
              have hEq : ∑ a', star (φn * uY t0 a') * UA a' i = star φn * ∑ a', star (uY t0 a') * UA a' i := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφn)) hne
            obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth ((mul_eq_zero.mp hO1).resolve_left hM1)
            have h3 : γ * ∑ d', star (vBp d') * vBp d' = 0 := by
              rw [Finset.mul_sum]; convert (mul_eq_zero.mp hO2).resolve_left hN1 using 2 with d'; rw [hEq d']; ring
            rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
          have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), col i j) =
              (ζ i j * UB' i d j * star (ψr (x, y))) * (∑ a' : Qubit, star (uY t0 a') * UA a' i) := by
            dsimp only [r]; simp_rw [hWr]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hPull, hA0, mul_zero]
        · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r a b) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (a', d)) (x, y)
          rw [hz, mul_zero]
      · by_cases hIn : ∃ i j, q = col i j
        · obtain ⟨i, j, rfl⟩ := hIn
          have hUBu : ∑ d', star (UB' d' i) * UB' d' i = 1 := by
            have h := congrFun (congrFun hUBL' i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hUAu : ∑ c, star (UA i c j) * UA i c j = 1 := by
            have h := congrFun (congrFun (hUA' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
          have hψrS : ∑ p : Path, star (ψr (p.2, p.1)) * ψr (p.2, p.1) = 1 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψr; exact hψr
          have hWcol : ∀ x0 y0 c0 d0, W ((c0, d0), r a b) ((x0, y0), col i j) =
              ζ i j * UA i c0 j * UB' d0 i * star (ψr (y0, x0)) := fun x0 y0 c0 d0 => by
            have h := hWr i j y0 x0 d0 c0; change W ((c0, d0), r a b) ((x0, y0), col i j) = _ at h; linear_combination h
          have hO1 := (ab4_row_two_cols_match (hRow a b) (hη a b) (hζ i j) huM hvB hψN hUAu hUBu hψrS hWmq hWcol).2 hqm.symm
          have hO2 := (ab4_row_two_cols_match (hRow a b) (hηN a b) (hζ i j) huN hvBp hψN hUAu hUBu hψrS hWnq hWcol).2 hqn.symm
          have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA i a' j = 0 := by
            by_contra hne
            have hM1 : ∑ a', star (φm * uY t0 a') * UA i a' j ≠ 0 := by
              have hEq : ∑ a', star (φm * uY t0 a') * UA i a' j = star φm * ∑ a', star (uY t0 a') * UA i a' j := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
            have hN1 : ∑ a', star (φn * uY t0 a') * UA i a' j ≠ 0 := by
              have hEq : ∑ a', star (φn * uY t0 a') * UA i a' j = star φn * ∑ a', star (uY t0 a') * UA i a' j := by
                simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφn)) hne
            obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth ((mul_eq_zero.mp hO1).resolve_left hM1)
            have h3 : γ * ∑ d', star (vBp d') * vBp d' = 0 := by
              rw [Finset.mul_sum]; convert (mul_eq_zero.mp hO2).resolve_left hN1 using 2 with d'; rw [hEq d']; ring
            rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
          have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r a b) ((x, y), col i j) =
              (ζ i j * UB' d i * star (ψr (y, x))) * (∑ a' : Qubit, star (uY t0 a') * UA i a' j) := by
            simp_rw [hWcol]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hPull, hA0, mul_zero]
        · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r a b) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (d, a')) (y, x)
          rw [hz, mul_zero]
    have hK0_ext0 : ∀ q : Bus, q ≠ m → q ≠ n0 → mediatorBlock W' k0 q = 0 := fun q hqm hqn => by
      ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = 0
      rw [hK0, show r00 = r 0 0 from rfl, show r10 = r 1 0 from rfl, hProj0 0 0 q hqm hqn, hProj0 1 0 q hqm hqn]; ring
    -- Step A: From diagonal of `ctx.hAnn W' (matUnit m n0) = 0` in `{uY s0, uY (1 - s0)}`, prove `s2 = 1 - s1` AND phase matching!
    have hDiagMN : ∀ u : Qubit,
        ((if u = s0 then η 0 0 * star (ηN 0 0) else η 1 0 * star (ηN 1 0)) +
         (if u = s1 then η 0 1 * star (ηN 0 1) else 0) +
         (if u = s2 then η 1 1 * star (ηN 1 1) else 0)) = 0 := by
      intro u
      have hAnn := (ctx.hAnn W' hW'mem (matUnit m n0) (data.hB1 m n0 hmn)).1
      rw [partialTraceRight_mul_matUnit] at hAnn
      have hSub : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ =
          mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ +
          mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ +
          mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ := by
        have hS : ∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ =
            ∑ k ∈ ({k0, k1, k2} : Finset Bus), mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hSuppW'm k hk.1 hk.2.1 hk.2.2, Matrix.zero_mul, Matrix.zero_mul]
        rw [hS, Finset.sum_insert (by simp [hk0_k1, hk0_k2]), Finset.sum_pair hk1_k2, add_assoc]
      rw [hSub] at hAnn
      obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
      have hSand : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY u a1) *
          (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ +
           mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ +
           mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2 = 0 := by
        rw [hAnn]; simp
      have hSplit : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY u a1) *
          (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ +
           mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ +
           mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2 =
          (∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2) +
          (∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2) +
          (∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2) := by
        simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
      -- Evaluate `k0`, `k1`, `k2` diagonal `(uY u, uY u)` entries!
      have hK0u : ∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) * uY u a2 =
          ((4 : ℂ)⁻¹ * (φm * star φn) * (vB d1 * star (vBp d2))) * (if u = s0 then η 0 0 * star (ηN 0 0) else η 1 0 * star (ηN 1 0)) := by
        have h1 : ∀ a1 a2, (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) =
            ∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, n0)) := fun a1 a2 => by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        simp_rw [h1]
        have hSwap : ∑ a1, ∑ a2, star (uY u a1) *
            (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, n0))) * uY u a2 =
            ∑ x1 : Path, ∑ x2 : Path, (∑ a1, star (uY u a1) * W' ((a1, d1), k0) (x1, m)) * ctx.ω.matrix x1 x2 *
              star (∑ a2, star (uY u a2) * W' ((a2, d2), k0) (x2, n0)) := by
          have hPull : ∀ x1 x2, (∑ a1, star (uY u a1) * W' ((a1, d1), k0) (x1, m)) * ctx.ω.matrix x1 x2 *
              star (∑ a2, star (uY u a2) * W' ((a2, d2), k0) (x2, n0)) =
              ∑ a1, ∑ a2, star (uY u a1) * (W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, n0))) * uY u a2 := fun x1 x2 => by
            simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          simp_rw [hPull]
          calc _ = ∑ a1, ∑ a2, ∑ x1 : Path, ∑ x2 : Path, star (uY u a1) *
                  (W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k0) (x2, n0))) * uY u a2 := by
                refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
            _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
        rw [hSwap]
        by_cases hu : u = s0
        · subst hu; simp only [ite_true]
          have hPm : ∀ p : Path, ∑ a1, star (uY u a1) * W' ((a1, d1), k0) (p, m) = z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 p) := fun ⟨x, y⟩ => by
            simp_rw [hK0_mn.1]
            have hS : ∑ a1, star (uY u a1) * (uY u a1 * (z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 (x, y))) +
                uY (1 - u) a1 * (z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 (x, y)))) =
                (∑ a1, star (uY u a1) * uY u a1) * (z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 (x, y))) +
                (∑ a1, star (uY u a1) * uY (1 - u) a1) * (z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_self u, huY_orth_ne u]; ring
          have hPn : ∀ p : Path, ∑ a2, star (uY u a2) * W' ((a2, d2), k0) (p, n0) = z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 p) := fun ⟨x, y⟩ => by
            simp_rw [hK0_mn.2]
            have hS : ∑ a2, star (uY u a2) * (uY u a2 * (z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 (x, y))) +
                uY (1 - u) a2 * (z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 (x, y)))) =
                (∑ a2, star (uY u a2) * uY u a2) * (z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 (x, y))) +
                (∑ a2, star (uY u a2) * uY (1 - u) a2) * (z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_self u, huY_orth_ne u]; ring
          simp_rw [hPm, hPn]
          have hPull : ∑ x1, ∑ x2, (z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 x1)) * ctx.ω.matrix x1 x2 *
              star (z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 x2)) =
              (z00 * star z00) * (η 0 0 * star (ηN 0 0)) * (φm * star φn) * (vB d1 * star (vBp d2)) *
                (∑ x1, ∑ x2, star (ψ 0 0 x1) * ctx.ω.matrix x1 x2 * ψ 0 0 x2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hPull, norm_one_mul_star hz00, hP 0 0]; ring
        · rw [if_neg hu]; have hu1 : u = 1 - s0 := qubit_eq_one_sub_of_ne hu; subst hu1
          have hPm : ∀ p : Path, ∑ a1, star (uY (1 - s0) a1) * W' ((a1, d1), k0) (p, m) = z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 p) := fun ⟨x, y⟩ => by
            simp_rw [hK0_mn.1]
            have hS : ∑ a1, star (uY (1 - s0) a1) * (uY s0 a1 * (z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 (x, y))) +
                uY (1 - s0) a1 * (z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 (x, y)))) =
                (∑ a1, star (uY (1 - s0) a1) * uY s0 a1) * (z00 * η 0 0 * φm * vB d1 * star (ψ 0 0 (x, y))) +
                (∑ a1, star (uY (1 - s0) a1) * uY (1 - s0) a1) * (z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
          have hPn : ∀ p : Path, ∑ a2, star (uY (1 - s0) a2) * W' ((a2, d2), k0) (p, n0) = z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 p) := fun ⟨x, y⟩ => by
            simp_rw [hK0_mn.2]
            have hS : ∑ a2, star (uY (1 - s0) a2) * (uY s0 a2 * (z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 (x, y))) +
                uY (1 - s0) a2 * (z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 (x, y)))) =
                (∑ a2, star (uY (1 - s0) a2) * uY s0 a2) * (z00 * ηN 0 0 * φn * vBp d2 * star (ψ 0 0 (x, y))) +
                (∑ a2, star (uY (1 - s0) a2) * uY (1 - s0) a2) * (z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 (x, y))) := by simp only [Fin.sum_univ_two]; ring
            rw [hS, huY_orth_ne' s0, huY_self (1 - s0)]; ring
          simp_rw [hPm, hPn]
          have hPull : ∑ x1, ∑ x2, (z01 * η 1 0 * φm * vB d1 * star (ψ 1 0 x1)) * ctx.ω.matrix x1 x2 *
              star (z01 * ηN 1 0 * φn * vBp d2 * star (ψ 1 0 x2)) =
              (z01 * star z01) * (η 1 0 * star (ηN 1 0)) * (φm * star φn) * (vB d1 * star (vBp d2)) *
                (∑ x1, ∑ x2, star (ψ 1 0 x1) * ctx.ω.matrix x1 x2 * ψ 1 0 x2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hPull, norm_one_mul_star hz01, hP 1 0]; ring
      have hRank1U : ∀ (k : Bus) (sX : Qubit) (zX : ℂ) (a0 b0 : Qubit), ‖zX‖ = 1 →
          (∀ c d x, mediatorBlock W' k m (c, d) x = (zX * η a0 b0 * φm) * uY sX c * vB d * star (ψ a0 b0 x)) →
          (∀ c d x, mediatorBlock W' k n0 (c, d) x = (zX * ηN a0 b0 * φn) * uY sX c * vBp d * star (ψ a0 b0 x)) →
          ∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * uY u a2 =
          ((4 : ℂ)⁻¹ * (φm * star φn) * (vB d1 * star (vBp d2))) * (if u = sX then η a0 b0 * star (ηN a0 b0) else 0) := by
        intro k sX zX a0 b0 hzX hFm hFn
        have hT : ∀ a1 a2, (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) =
            (4 : ℂ)⁻¹ * (η a0 b0 * star (ηN a0 b0)) * (φm * star φn) * (vB d1 * star (vBp d2)) * (uY sX a1 * star (uY sX a2)) := fun a1 a2 => by
          have h := ab4_rank1_matter_term (hP a0 b0) (fun x y c d => hFm c d (x, y)) (fun x y c d => hFn c d (x, y)) a1 d1 a2 d2
          have hz1 := norm_one_mul_star hzX
          rw [h]
          calc _ = (zX * star zX) * ((4 : ℂ)⁻¹ * (η a0 b0 * star (ηN a0 b0)) * (φm * star φn) * (vB d1 * star (vBp d2)) * (uY sX a1 * star (uY sX a2))) := by
                simp only [star_mul']; ring
            _ = _ := by rw [hz1, one_mul]
        simp_rw [hT]
        have hSep : ∑ a1, ∑ a2, star (uY u a1) *
            ((4 : ℂ)⁻¹ * (η a0 b0 * star (ηN a0 b0)) * (φm * star φn) * (vB d1 * star (vBp d2)) * (uY sX a1 * star (uY sX a2))) * uY u a2 =
            ((4 : ℂ)⁻¹ * (η a0 b0 * star (ηN a0 b0)) * (φm * star φn) * (vB d1 * star (vBp d2))) *
              ((∑ a1, star (uY u a1) * uY sX a1) * (∑ a2, star (uY sX a2) * uY u a2)) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hSep, uY_orth u sX, uY_orth sX u]
        by_cases h : u = sX
        · simp [h]; ring
        · simp [h, Ne.symm h]
      rw [hSplit, hK0u, hRank1U k1 s1 w00 0 1 hw00 hK1_mn.1 hK1_mn.2,
          hRank1U k2 s2 u00 1 1 hu00 hK2_mn.1 hK2_mn.2] at hSand
      have hFac : ((4 : ℂ)⁻¹ * (φm * star φn) * (vB d1 * star (vBp d2))) *
          ((if u = s0 then η 0 0 * star (ηN 0 0) else η 1 0 * star (ηN 1 0)) +
           (if u = s1 then η 0 1 * star (ηN 0 1) else 0) +
           (if u = s2 then η 1 1 * star (ηN 1 1) else 0)) = 0 := by linear_combination hSand
      exact (mul_eq_zero.mp hFac).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφn))))
          (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
    have hs12 : s2 = 1 - s1 := by
      by_contra hne
      have heq : s2 = s1 := by
        rcases qubit_cases s1 with rfl | rfl <;> rcases qubit_cases s2 with rfl | rfl
        · rfl
        · exact (hne (by decide)).elim
        · exact (hne (by decide)).elim
        · rfl
      have hD := hDiagMN (1 - s1)
      have hns : (1 - s1) ≠ s1 := by rcases qubit_cases s1 with rfl | rfl <;> decide
      rw [heq, if_neg hns, if_neg hns, add_zero, add_zero] at hD
      by_cases h : 1 - s1 = s0
      · rw [if_pos h] at hD; exact mul_ne_zero (norm_one_ne_zero (hη 0 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηN 0 0))) hD
      · rw [if_neg h] at hD; exact mul_ne_zero (norm_one_ne_zero (hη 1 0)) (star_ne_zero.mpr (norm_one_ne_zero (hηN 1 0))) hD
    -- Step B: Compute the exact phase ratios from `hDiagMN`!
    -- Regardless of `s1 = s0` vs `s1 = 1 - s0`, define `d0, d1` in `(s1, 1 - s1)` order!
    have hZetaRel : ∀ (a0 : Qubit) (sA : Qubit), (sA = s0 ∧ a0 = 0) ∨ (sA = 1 - s0 ∧ a0 = 1) →
        (s1 = sA → η 0 1 * star (ηN 0 1) = -(η a0 0 * star (ηN a0 0)) ∧
                    η 1 1 * star (ηN 1 1) = -(η (1 - a0) 0 * star (ηN (1 - a0) 0))) := by
      intro a0 sA hCase hs1A
      have h1 := hDiagMN s1; have h2 := hDiagMN (1 - s1)
      have hns : (1 - s1) ≠ s1 := by rcases qubit_cases s1 with rfl | rfl <;> decide
      rw [hs12, if_pos rfl, if_neg hns.symm, add_zero] at h1
      rw [hs12, if_neg hns, if_pos rfl, add_zero] at h2
      rcases hCase with ⟨hsA, rfl⟩ | ⟨hsA, rfl⟩
      · rw [hs1A, hsA, if_pos rfl] at h1
        rw [hs1A, hsA, if_neg (by rcases qubit_cases s0 with rfl | rfl <;> decide)] at h2
        refine ⟨by linear_combination h1, ?_⟩
        rw [show (1 : Qubit) - 0 = 1 by decide]; linear_combination h2
      · have h1s : (1 : Qubit) - (1 - s0) = s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
        rw [hs1A, hsA, if_neg (by rcases qubit_cases s0 with rfl | rfl <;> decide)] at h1
        rw [hs1A, hsA, h1s, if_pos rfl] at h2
        refine ⟨by linear_combination h1, ?_⟩
        rw [show (1 : Qubit) - 1 = 0 by decide]; linear_combination h2
    -- Step C: Extract TWO equations for `d0 := ⟨uY s1, vB | ω | uY (1 - s1), vB⟩` and `d1 := ⟨uY s1, vBp | ω | uY (1 - s1), vBp⟩`:
    -- (1) From `L3-MixedExt-V11` on `(k1, k2)` with `S_int = {m, n0}`: `d0 + γ * d1 = 0`!
    -- (2) From `⟨ψ a0 0 | ctx.hAnn W'ᴴ (matUnit k0 k2) | ψ 1 1⟩ = 0` (ZERO external columns on `k0`!): `d0 - γ * d1 = 0`!
    -- Adding (1) + (2) gives `2 * d0 = 0`, contradicting `typeII_M01_quad_re_pos` (`Re(d0) > 0`)!
    let γ : ℂ := (star (η 0 1) * η 1 1)⁻¹ * (star (ηN 0 1) * ηN 1 1)
    let d0 : ℂ := star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vB
    let d1 : ℂ := star vBp ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vBp
    -- First: `L3-MixedExt-V11` on `(k1, k2)` gives `d0 + γ * d1 = 0`!
    have hEqPlus : d0 + γ * d1 = 0 := by
      by_contra hNe
      have hAdjFull : ∑ c : Bus, (mediatorBlock W' k1 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 c = 0 := by
        have hA := (ctx.hAnn W'ᴴ hW'adj (matUnit k1 k2) (data.hB1 k1 k2 hk1_k2)).1
        rw [partialTraceRight_mul_matUnit] at hA
        have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
        simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hA
      have hExt : ∀ c : Bus, c ∉ ({m, n0} : Finset Bus) →
          (∀ x : Path, star (ctx.ω.matrix.mulVec (ψ 0 1)) ⬝ᵥ (fun y => star (mediatorBlock W' k1 c x y)) = 0) ∨
          (∀ x : Path, (mediatorBlock W' k2 c).mulVec (ctx.ω.matrix.mulVec (ψ 1 1)) x = 0) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        left
        refine (ab4_shared_pair_mixed_ext_ann data hW'mem (Ne.symm hc.1) hk1_k2
          (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hw00) (norm_one_ne_zero (hη 0 1))) (norm_one_ne_zero hφm))
          (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hu00) (norm_one_ne_zero (hη 1 1))) (norm_one_ne_zero hφm))
          hvB hSuppW'm (hK0_ext0 c hc.1 hc.2) hK1_mn.1 (by simpa [hs12] using hK2_mn.1) ?_ ?_).1
        · intro c0 d0' ⟨x, y⟩; change W' ((c0, d0'), k1) ((x, y), c) = _
          have hF : ∀ a0, W' ((a0, d0'), k1) ((x, y), c) = uY (1 - s1) a0 * (w01 * ∑ a', star (uY t0 a') * W ((a', d0'), r') ((x, y), c)) := fun a0 => by
            change (localLiftA g * W) ((a0, d0'), k1) ((x, y), c) = _
            rw [hK1, show r01 = r 0 1 from rfl, hProj0 0 1 c hc.1 hc.2]; ring
          change W' ((c0, d0'), k1) ((x, y), c) = uY (1 - s1) c0 * ∑ c1, star (uY (1 - s1) c1) * W' ((c1, d0'), k1) ((x, y), c)
          simp_rw [hF]
          have hSelf := huY_self (1 - s1); simp only [Fin.sum_univ_two] at hSelf ⊢
          linear_combination -(uY (1 - s1) c0 * (w01 * (star (uY t0 0) * W ((0, d0'), r') ((x, y), c) + star (uY t0 1) * W ((1, d0'), r') ((x, y), c)))) * hSelf
        · intro c0 d0' ⟨x, y⟩; change W' ((c0, d0'), k2) ((x, y), c) = _
          have h1s : (1 : Qubit) - s2 = s1 := by rw [hs12]; rcases qubit_cases s1 with rfl | rfl <;> decide
          have hF : ∀ a0, W' ((a0, d0'), k2) ((x, y), c) = uY s1 a0 * (u01 * ∑ a', star (uY t0 a') * W ((a', d0'), r'') ((x, y), c)) := fun a0 => by
            change (localLiftA g * W) ((a0, d0'), k2) ((x, y), c) = _
            rw [hK2, h1s, show r11 = r 1 1 from rfl, hProj0 1 1 c hc.1 hc.2]; ring
          change W' ((c0, d0'), k2) ((x, y), c) = uY s1 c0 * ∑ c1, star (uY s1 c1) * W' ((c1, d0'), k2) ((x, y), c)
          simp_rw [hF]
          have hSelf := huY_self s1; simp only [Fin.sum_univ_two] at hSelf ⊢
          linear_combination -(uY s1 c0 * (u01 * (star (uY t0 0) * W ((0, d0'), r'') ((x, y), c) + star (uY t0 1) * W ((1, d0'), r'') ((x, y), c)))) * hSelf
      -- Compute the internal sum over `{m, n0}`!
      have hTerm : ∀ (q : Bus) (φq : ℂ) (vBq : Qubit → ℂ) (ηq : Qubit → Qubit → ℂ), ‖φq‖ = 1 →
          (∀ c d x, mediatorBlock W' k1 q (c, d) x = (w00 * ηq 0 1 * φq) * uY s1 c * vBq d * star (ψ 0 1 x)) →
          (∀ c d x, mediatorBlock W' k2 q (c, d) x = (u00 * ηq 1 1 * φq) * uY (1 - s1) c * vBq d * star (ψ 1 1 x)) →
          star (ctx.ω.matrix.mulVec (ψ 0 1)) ⬝ᵥ
            ((mediatorBlock W' k1 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 q).mulVec (ctx.ω.matrix.mulVec (ψ 1 1)) =
          ((16 : ℂ)⁻¹ * (star w00 * u00)) * (star (ηq 0 1) * ηq 1 1) *
            (star vBq ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vBq) := by
        intro q φq vBq ηq hφq h1q h2q
        have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ), star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        have hV1 : ∀ a d, (mediatorBlock W' k1 q *ᵥ ctx.ω.matrix.mulVec (ψ 0 1)) (a, d) =
            (4 : ℂ)⁻¹ * (w00 * ηq 0 1 * φq) * uY s1 a * vBq d := fun a d => by
          simp only [Matrix.mulVec, dotProduct, h1q]
          have hP' : ∑ x1, ((w00 * ηq 0 1 * φq) * uY s1 a * vBq d * star (ψ 0 1 x1)) * ∑ x2, ctx.ω.matrix x1 x2 * ψ 0 1 x2 =
              ((w00 * ηq 0 1 * φq) * uY s1 a * vBq d) * ∑ x1, ∑ x2, star (ψ 0 1 x1) * ctx.ω.matrix x1 x2 * ψ 0 1 x2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by ring
          rw [hP', hP 0 1]; ring
        have hV2 : ∀ a d, (mediatorBlock W' k2 q *ᵥ ctx.ω.matrix.mulVec (ψ 1 1)) (a, d) =
            (4 : ℂ)⁻¹ * (u00 * ηq 1 1 * φq) * uY (1 - s1) a * vBq d := fun a d => by
          simp only [Matrix.mulVec, dotProduct, h2q]
          have hP' : ∑ x1, ((u00 * ηq 1 1 * φq) * uY (1 - s1) a * vBq d * star (ψ 1 1 x1)) * ∑ x2, ctx.ω.matrix x1 x2 * ψ 1 1 x2 =
              ((u00 * ηq 1 1 * φq) * uY (1 - s1) a * vBq d) * ∑ x1, ∑ x2, star (ψ 1 1 x1) * ctx.ω.matrix x1 x2 * ψ 1 1 x2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by ring
          rw [hP', hP 1 1]; ring
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
        have hLHS : star (mediatorBlock W' k1 q *ᵥ ctx.ω.matrix.mulVec (ψ 0 1)) ⬝ᵥ
            ctx.ω.matrix.mulVec (mediatorBlock W' k2 q *ᵥ ctx.ω.matrix.mulVec (ψ 1 1)) =
            ∑ a1 : Qubit, ∑ d1 : Qubit, star ((mediatorBlock W' k1 q *ᵥ ctx.ω.matrix.mulVec (ψ 0 1)) (a1, d1)) *
              ∑ a2 : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (a1, d1) (a2, d2) *
                (mediatorBlock W' k2 q *ᵥ ctx.ω.matrix.mulVec (ψ 1 1)) (a2, d2) := by
          rw [dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun d1 _ => ?_
          simp only [Pi.star_apply]; congr 1; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [hLHS]; simp_rw [hV1, hV2]
        have hRHS : star vBq ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vBq =
            ∑ d1 : Qubit, star (vBq d1) * ∑ d2 : Qubit,
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s1) a2) * vBq d2 := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, omegaBlockB, Matrix.of_apply]
        rw [hRHS]
        have hφ1 : star φq * φq = 1 := by rw [mul_comm]; exact norm_one_mul_star hφq
        have hS4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by norm_num
        calc _ = (star φq * φq) * (((16 : ℂ)⁻¹ * (star w00 * u00)) * (star (ηq 0 1) * ηq 1 1) *
              ∑ d1 : Qubit, star (vBq d1) * ∑ d2 : Qubit,
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s1) a2) * vBq d2) := by
              simp only [Fin.sum_univ_two, star_mul', hS4]; ring
          _ = _ := by rw [hφ1, one_mul]
      refine typeII_l3_mixed_ext_sandwich_kill (ψa := ψ 0 1) (ψb := ψ 1 1) ({m, n0} : Finset Bus) hAdjFull hExt ?_
      rw [Finset.sum_pair hmn, hTerm m φm vB η hφm hK1_mn.1 (by simpa [hs12] using hK2_mn.1),
          hTerm n0 φn vBp ηN hφn hK1_mn.2 (by simpa [hs12] using hK2_mn.2)]
      have hη01_11 : star (η 0 1) * η 1 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη 0 1))) (norm_one_ne_zero (hη 1 1))
      have hEq : ((16 : ℂ)⁻¹ * (star w00 * u00)) * (star (η 0 1) * η 1 1) * d0 +
          ((16 : ℂ)⁻¹ * (star w00 * u00)) * (star (ηN 0 1) * ηN 1 1) * d1 =
          ((16 : ℂ)⁻¹ * (star w00 * u00) * (star (η 0 1) * η 1 1)) * (d0 + γ * d1) := by
        have hG : (star (η 0 1) * η 1 1) * γ = star (ηN 0 1) * ηN 1 1 :=
          mul_inv_cancel_left₀ hη01_11 _
        linear_combination -((16 : ℂ)⁻¹ * (star w00 * u00) * d1) * hG
      rw [hEq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hw00)) (norm_one_ne_zero hu00))) hη01_11) hNe
    -- Second: ZERO-external adjoint equation `⟨ψ a0 0 | ctx.hAnn W'ᴴ (matUnit k0 k2) | ψ 1 1⟩ = 0` gives `d0 - γ * d1 = 0`!
    have hEqMinus : d0 - γ * d1 = 0 := by
      have hAdj02 : ∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 c = 0 := by
        have hA := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k2) (data.hB1 k0 k2 hk0_k2)).1
        rw [partialTraceRight_mul_matUnit] at hA
        have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
        simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hA
      have hOnlyMN : (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 m +
          (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 n0 = 0 := by
        have hSub : ∑ c ∈ ({m, n0} : Finset Bus), (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 c =
            ∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 c := by
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          rw [hK0_ext0 c hc.1 hc.2, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [Finset.sum_pair hmn, hAdj02] at hSub
        exact hSub
      have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ), star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hEval02 : ∀ (a0 : Qubit) (zA : ℂ),
          ((s1 = s0 ∧ a0 = 0 ∧ zA = z00) ∨ (s1 = 1 - s0 ∧ a0 = 1 ∧ zA = z01)) →
          (∀ (q : Bus) (φq : ℂ) (vBq : Qubit → ℂ) (ηq : Qubit → Qubit → ℂ), ‖φq‖ = 1 →
            (∀ c d x y, W' ((c, d), k0) ((x, y), q) =
              uY s0 c * (z00 * ηq 0 0 * φq * vBq d * star (ψ 0 0 (x, y))) +
              uY (1 - s0) c * (z01 * ηq 1 0 * φq * vBq d * star (ψ 1 0 (x, y)))) →
            (∀ c d x, mediatorBlock W' k2 q (c, d) x = (u00 * ηq 1 1 * φq) * uY (1 - s1) c * vBq d * star (ψ 1 1 x)) →
            star (ψ a0 0) ⬝ᵥ ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 q).mulVec (ψ 1 1) =
            (star zA * u00) * (star (ηq a0 0) * ηq 1 1) * (star vBq ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vBq)) := by
        intro a0 zA hC q φq vBq ηq hφq h0q h2q
        have hV1 : ∀ c d, (mediatorBlock W' k0 q *ᵥ ψ a0 0) (c, d) = zA * ηq a0 0 * φq * uY s1 c * vBq d := fun c d => by
          simp only [Matrix.mulVec, dotProduct, mediatorBlock]
          have hStep : ∀ p : Path, W' ((c, d), k0) (p, q) * ψ a0 0 p =
              (uY s0 c * z00 * ηq 0 0 * φq * vBq d) * (star (ψ 0 0 p) * ψ a0 0 p) +
              (uY (1 - s0) c * z01 * ηq 1 0 * φq * vBq d) * (star (ψ 1 0 p) * ψ a0 0 p) := fun ⟨x, y⟩ => by rw [h0q]; ring
          simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψ 0 0 a0 0, hψ 1 0 a0 0]
          rcases hC with ⟨hs, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
          · rw [hs]; simp only [if_true, if_false, show (1 : Qubit) ≠ 0 by decide, false_and, and_self]; ring
          · rw [hs]; simp only [if_true, if_false, show (0 : Qubit) ≠ 1 by decide, false_and, and_self]; ring
        have hV2 : ∀ c d, (mediatorBlock W' k2 q *ᵥ ψ 1 1) (c, d) = u00 * ηq 1 1 * φq * uY (1 - s1) c * vBq d := fun c d => by
          simp only [Matrix.mulVec, dotProduct, h2q]
          have hS : ∑ x, ((u00 * ηq 1 1 * φq) * uY (1 - s1) c * vBq d * star (ψ 1 1 x)) * ψ 1 1 x =
              ((u00 * ηq 1 1 * φq) * uY (1 - s1) c * vBq d) * ∑ x, star (ψ 1 1 x) * ψ 1 1 x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hS, hψ 1 1 1 1, if_pos ⟨rfl, rfl⟩]; ring
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
        have hLHS : star (mediatorBlock W' k0 q *ᵥ ψ a0 0) ⬝ᵥ ctx.ω.matrix.mulVec (mediatorBlock W' k2 q *ᵥ ψ 1 1) =
            ∑ a1 : Qubit, ∑ d1 : Qubit, star ((mediatorBlock W' k0 q *ᵥ ψ a0 0) (a1, d1)) *
              ∑ a2 : Qubit, ∑ d2 : Qubit, ctx.ω.matrix (a1, d1) (a2, d2) * (mediatorBlock W' k2 q *ᵥ ψ 1 1) (a2, d2) := by
          rw [dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun d1 _ => ?_
          simp only [Pi.star_apply]; congr 1; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [hLHS]; simp_rw [hV1, hV2]
        have hRHS : star vBq ⬝ᵥ (omegaBlockB ctx.ω.matrix s1 (1 - s1)).mulVec vBq =
            ∑ d1 : Qubit, star (vBq d1) * ∑ d2 : Qubit,
              (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s1) a2) * vBq d2 := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, omegaBlockB, Matrix.of_apply]
        rw [hRHS]
        have hφ1 : star φq * φq = 1 := by rw [mul_comm]; exact norm_one_mul_star hφq
        calc _ = (star φq * φq) * ((star zA * u00) * (star (ηq a0 0) * ηq 1 1) *
              ∑ d1 : Qubit, star (vBq d1) * ∑ d2 : Qubit,
                (∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s1 a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s1) a2) * vBq d2) := by
              simp only [Fin.sum_univ_two, star_mul']; ring
          _ = _ := by rw [hφ1, one_mul]
      have hGo : ∀ (a0 : Qubit) (zA : ℂ), ‖zA‖ = 1 →
          ((s1 = s0 ∧ a0 = 0 ∧ zA = z00) ∨ (s1 = 1 - s0 ∧ a0 = 1 ∧ zA = z01)) →
          η 0 1 * star (ηN 0 1) = -(η a0 0 * star (ηN a0 0)) → d0 - γ * d1 = 0 := by
        intro a0 zA hzA hC hSign
        have h0 : star (ψ a0 0) ⬝ᵥ ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 m +
            (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 n0).mulVec (ψ 1 1) = 0 := by
          rw [hOnlyMN, Matrix.zero_mulVec, dotProduct_zero]
        rw [Matrix.add_mulVec, dotProduct_add,
          hEval02 a0 zA hC m φm vB η hφm hK0_mn.1 (by simpa [hs12] using hK2_mn.1),
          hEval02 a0 zA hC n0 φn vBp ηN hφn hK0_mn.2 (by simpa [hs12] using hK2_mn.2)] at h0
        -- Note `(star (ηN a0 0) * ηN 1 1) = - γ * (star (η a0 0) * η 1 1)` from `hSign`!
        have hRatio : star (ηN a0 0) * ηN 1 1 = -(γ * (star (η a0 0) * η 1 1)) := by
          have hη01_nz : η 0 1 ≠ 0 := norm_one_ne_zero (hη 0 1)
          have hη11_nz : η 1 1 ≠ 0 := norm_one_ne_zero (hη 1 1)
          have hStarRel : star (ηN a0 0) * η a0 0 = -(star (ηN 0 1) * η 0 1) := by
            linear_combination hSign
          have h1 : (star (η 0 1) * η 0 1) = 1 := by rw [mul_comm]; exact norm_one_mul_star (hη 0 1)
          have h2 : (star (η a0 0) * η a0 0) = 1 := by rw [mul_comm]; exact norm_one_mul_star (hη a0 0)
          have hDen : star (η 0 1) * η 1 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr hη01_nz) hη11_nz
          have hMul : (star (η 0 1) * η 1 1) * (star (ηN a0 0) * ηN 1 1) =
              -((star (ηN 0 1) * ηN 1 1) * (star (η a0 0) * η 1 1)) := by
            calc (star (η 0 1) * η 1 1) * (star (ηN a0 0) * ηN 1 1)
                = (star (η a0 0) * η a0 0) * ((star (η 0 1) * η 1 1) * (star (ηN a0 0) * ηN 1 1)) := by rw [h2, one_mul]
              _ = (star (ηN a0 0) * η a0 0) * (star (η a0 0) * η 1 1) * (star (η 0 1) * ηN 1 1) := by ring
              _ = -(star (ηN 0 1) * η 0 1) * (star (η a0 0) * η 1 1) * (star (η 0 1) * ηN 1 1) := by rw [hStarRel]
              _ = -((star (η 0 1) * η 0 1) * ((star (ηN 0 1) * ηN 1 1) * (star (η a0 0) * η 1 1))) := by ring
              _ = -((star (ηN 0 1) * ηN 1 1) * (star (η a0 0) * η 1 1)) := by rw [h1, one_mul]
          apply mul_left_cancel₀ hDen
          rw [hMul, mul_neg]
          have hG : (star (η 0 1) * η 1 1) * γ = star (ηN 0 1) * ηN 1 1 :=
            mul_inv_cancel_left₀ hDen _
          linear_combination (star (η a0 0) * η 1 1) * hG
        rw [hRatio] at h0
        have hFac : ((star zA * u00) * (star (η a0 0) * η 1 1)) * (d0 - γ * d1) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hFac).resolve_left
          (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hzA)) (norm_one_ne_zero hu00))
            (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero (hη a0 0))) (norm_one_ne_zero (hη 1 1))))
      by_cases hs : s1 = s0
      · exact hGo 0 z00 hz00 (Or.inl ⟨hs, rfl, rfl⟩) (hZetaRel 0 s0 (Or.inl ⟨rfl, rfl⟩) hs).1
      · have hs' : s1 = 1 - s0 := qubit_eq_one_sub_of_ne hs
        exact hGo 1 z01 hz01 (Or.inr ⟨hs', rfl, rfl⟩) (hZetaRel 1 (1 - s0) (Or.inr ⟨rfl, rfl⟩) hs').1
    -- Add `hEqPlus` and `hEqMinus`: `2 * d0 = 0`, contradicting `typeII_M01_quad_re_pos`!
    have hd0_zero : d0 = 0 := by linear_combination (hEqPlus + hEqMinus) / 2
    obtain ⟨dB0, hdB0⟩ := unit_vec_ne_zero hvB
    have hPos := typeII_M01_quad_re_pos data s1 (1 - s1) (v := vB) (fun h0 => hdB0 (congrFun h0 dB0))
    change 0 < d0.re at hPos
    rw [hd0_zero, Complex.zero_re] at hPos
    linarith

/-! ### Section 3: Universal Split-Partner `(n0, n1)` Contradiction Engine (`ab4_shared_pair_split_n0_n1_false`) -/

private lemma ab4_split_diagZero_of_disj
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m nA r1 r2 k0 k0' k : Bus} {s0 t0 u d1 d2 : Qubit} {z00 z01 z10 z11 : ℂ}
    (hk0 : k ≠ k0)
    (hColG1 : ∀ a c m', g (c, m') (a, r1) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r2) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hK0'_m0 : mediatorBlock (localLiftA g * W) k0' m = 0)
    (hDisjK : ∀ row, (∃ a c, g (c, k) (a, row) ≠ 0) → row ≠ r1 → row ≠ r2 →
      (mediatorBlock W row m = 0 ∨ mediatorBlock W row nA = 0)) :
    ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY u a1) *
      (mediatorBlock (localLiftA g * W) k m * ctx.ω.matrix * (mediatorBlock (localLiftA g * W) k nA)ᴴ) (a1, d1) (a2, d2) * uY u a2 = 0 := by
  set W' : JointMat := localLiftA g * W
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  by_cases hk0' : k = k0'
  · subst hk0'; rw [hK0'_m0, Matrix.zero_mul, Matrix.zero_mul]; simp
  · have hNo12 : ∀ row, (∃ a c, g (c, k) (a, row) ≠ 0) → row ≠ r1 ∧ row ≠ r2 := fun row ⟨a, c, hnz⟩ =>
      ⟨fun h => by subst h; exact hnz (by rw [hColG1 a c k, if_neg hk0, if_neg hk0', mul_zero]),
       fun h => by subst h; exact hnz (by rw [hColG2 a c k, if_neg hk0, if_neg hk0', mul_zero])⟩
    by_cases hEx : ∃ row : Bus, ∃ a c : Qubit, g (c, k) (a, row) ≠ 0
    · obtain ⟨row, a0, c0, hGnz⟩ := hEx
      have hDrow : mediatorBlock W row m = 0 ∨ mediatorBlock W row nA = 0 :=
        hDisjK row ⟨a0, c0, hGnz⟩ (hNo12 row ⟨a0, c0, hGnz⟩).1 (hNo12 row ⟨a0, c0, hGnz⟩).2
      rcases hgDich row with ⟨l, A, _, hAR, hCG⟩ |
        ⟨r', ka, kb, s', t', za0, za1, zb0, zb1, hr'_ne, hkab, _, _, hzb0, hzb1, _, hCG1, hCG2, hRGa, hRGb⟩
      · have hkl : k = l := by by_contra hne; exact hGnz (by rw [hCG a0 c0 k, if_neg hne])
        subst hkl
        have hM : ∀ q x y c d, W' ((c, d), k) ((x, y), q) = ∑ a', A c a' * W ((a', d), row) ((x, y), q) := fun q x y c d => by
          change (localLiftA g * W) ((c, d), k) ((x, y), q) = _
          rw [localLiftA_mul_apply, Finset.sum_eq_single row]
          · refine Finset.sum_congr rfl fun a' _ => by rw [hCG a' c k, if_pos rfl]
          · intro r0 _ hr0; apply Finset.sum_eq_zero; intro a' _
            rw [isMonomialCol_row_zero hgUnitR hAR hCG a' c r0 hr0, zero_mul]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rcases hDrow with hzM | hzN
        · have hz : mediatorBlock W' k m = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k) ((x, y), m) = 0; rw [hM]
            apply Finset.sum_eq_zero; intro a' _
            have h := congrFun (congrFun hzM (a', d)) (x, y); change W ((a', d), row) ((x, y), m) = 0 at h
            rw [h, mul_zero]
          rw [hz, Matrix.zero_mul, Matrix.zero_mul]; simp
        · have hz : mediatorBlock W' k nA = 0 := by
            ext ⟨c, d⟩ ⟨x, y⟩; change W' ((c, d), k) ((x, y), nA) = 0; rw [hM]
            apply Finset.sum_eq_zero; intro a' _
            have h := congrFun (congrFun hzN (a', d)) (x, y); change W ((a', d), row) ((x, y), nA) = 0 at h
            rw [h, mul_zero]
          rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]; simp
      · have hk_in : k = ka ∨ k = kb := by
          by_contra hne; push_neg at hne; exact hGnz (by rw [hCG1 a0 c0 k, if_neg hne.1, if_neg hne.2, mul_zero])
        have hG2nz : ∃ a c, g (c, k) (a, r') ≠ 0 := by
          refine ⟨0, 0, ?_⟩
          rcases hk_in with h1 | h1
          · rw [h1, hCG2 0 0 ka, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hzb0) (star_ne_zero.mpr (uY_ne_zero _ _)))
          · rw [h1, hCG2 0 0 kb, if_neg hkab.symm, if_pos rfl]
            exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hzb1) (star_ne_zero.mpr (uY_ne_zero _ _)))
        have hDr' : mediatorBlock W r' m = 0 ∨ mediatorBlock W r' nA = 0 :=
          hDisjK r' hG2nz (hNo12 r' hG2nz).1 (hNo12 r' hG2nz).2
        obtain ⟨hKa, hKb⟩ := localLiftA_mul_row_pair g W hkab hr'_ne hCG1 hCG2 hRGa hRGb
        have hFactor : ∀ (u1 u2 : Qubit) (B1 B2 : Path → ℂ), u1 ≠ u2 →
            (∀ a1 x, W' ((a1, d1), k) (x, m) = uY u1 a1 * B1 x) →
            (∀ a2 x, W' ((a2, d2), k) (x, nA) = uY u2 a2 * B2 x) →
            ∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY u a2 = 0 := by
          intro u1 u2 B1 B2 hu12 hF1 hF2
          have hStep : ∀ a1 a2, (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) =
              (uY u1 a1 * star (uY u2 a2)) * (∑ x1 : Path, ∑ x2 : Path, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2)) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, hF1, hF2, star_mul']
            simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
          simp_rw [hStep]
          have hSep : ∑ a1, ∑ a2, star (uY u a1) * ((uY u1 a1 * star (uY u2 a2)) * (∑ x1, ∑ x2, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2))) * uY u a2 =
              (∑ a1, star (uY u a1) * uY u1 a1) * (∑ a2, star (uY u2 a2) * uY u a2) * (∑ x1, ∑ x2, B1 x1 * ctx.ω.matrix x1 x2 * star (B2 x2)) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSep]
          by_cases hu1 : u = u1
          · subst hu1; have hO : ∑ a2, star (uY u2 a2) * uY u a2 = 0 := by simpa [hu12.symm] using uY_orth u2 u
            rw [hO, mul_zero, zero_mul]
          · have hO : ∑ a1, star (uY u a1) * uY u1 a1 = 0 := by simpa [hu1] using uY_orth u u1
            rw [hO, zero_mul, zero_mul]
        have hs'_ne : s' ≠ 1 - s' := by rcases qubit_cases s' with rfl | rfl <;> decide
        have hKill : ∀ (tX : Qubit) (wA wB : ℂ),
            (∀ a d x y q, W' ((a, d), k) ((x, y), q) =
              uY s' a * wA * (∑ a', star (uY tX a') * W ((a', d), row) ((x, y), q)) +
              uY (1 - s') a * wB * (∑ a', star (uY tX a') * W ((a', d), r') ((x, y), q))) →
            ∑ a1, ∑ a2, star (uY u a1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY u a2 = 0 := by
          intro tX wA wB hRk
          rcases hDrow with hrM | hrN <;> rcases hDr' with hr'M | hr'N
          · have hz : mediatorBlock W' k m = 0 := by
              ext ⟨a, d⟩ ⟨x, y⟩; change W' ((a, d), k) ((x, y), m) = 0; rw [hRk]
              have h1 : ∀ a', W ((a', d), row) ((x, y), m) = 0 := fun a' => congrFun (congrFun hrM (a', d)) (x, y)
              have h2 : ∀ a', W ((a', d), r') ((x, y), m) = 0 := fun a' => congrFun (congrFun hr'M (a', d)) (x, y)
              simp [h1, h2]
            rw [hz, Matrix.zero_mul, Matrix.zero_mul]; simp
          · refine hFactor (1 - s') s' (fun p => wB * ∑ a', star (uY tX a') * W ((a', d1), r') (p, m))
              (fun p => wA * ∑ a', star (uY tX a') * W ((a', d2), row) (p, nA)) hs'_ne.symm ?_ ?_
            · intro a1 ⟨x, y⟩; rw [hRk]
              have h1 : ∀ a', W ((a', d1), row) ((x, y), m) = 0 := fun a' => congrFun (congrFun hrM (a', d1)) (x, y)
              simp [h1, mul_assoc]
            · intro a2 ⟨x, y⟩; rw [hRk]
              have h2 : ∀ a', W ((a', d2), r') ((x, y), nA) = 0 := fun a' => congrFun (congrFun hr'N (a', d2)) (x, y)
              simp [h2, mul_assoc]
          · refine hFactor s' (1 - s') (fun p => wA * ∑ a', star (uY tX a') * W ((a', d1), row) (p, m))
              (fun p => wB * ∑ a', star (uY tX a') * W ((a', d2), r') (p, nA)) hs'_ne ?_ ?_
            · intro a1 ⟨x, y⟩; rw [hRk]
              have h1 : ∀ a', W ((a', d1), r') ((x, y), m) = 0 := fun a' => congrFun (congrFun hr'M (a', d1)) (x, y)
              simp [h1, mul_assoc]
            · intro a2 ⟨x, y⟩; rw [hRk]
              have h2 : ∀ a', W ((a', d2), row) ((x, y), nA) = 0 := fun a' => congrFun (congrFun hrN (a', d2)) (x, y)
              simp [h2, mul_assoc]
          · have hz : mediatorBlock W' k nA = 0 := by
              ext ⟨a, d⟩ ⟨x, y⟩; change W' ((a, d), k) ((x, y), nA) = 0; rw [hRk]
              have h1 : ∀ a', W ((a', d), row) ((x, y), nA) = 0 := fun a' => congrFun (congrFun hrN (a', d)) (x, y)
              have h2 : ∀ a', W ((a', d), r') ((x, y), nA) = 0 := fun a' => congrFun (congrFun hr'N (a', d)) (x, y)
              simp [h1, h2]
            rw [hz, Matrix.conjTranspose_zero, Matrix.mul_zero]; simp
        rcases hk_in with rfl | rfl
        · exact hKill t' za0 zb0 hKa
        · exact hKill (1 - t') za1 zb1 hKb
    · push_neg at hEx
      have hz : mediatorBlock W' k m = 0 := by
        ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _; apply Finset.sum_eq_zero; intro a' _
        rw [hEx row a' c, zero_mul]
      rw [hz, Matrix.zero_mul, Matrix.zero_mul]; simp

/-- **Half-Merge Structure Law (`colHalfMergeA_L0_omega_rank1`):**
For any `ColHalfMergeA W m` block on `W ∈ ctx.G`, forward annihilation `(m, mA1)`, `(m, mB)`
and `Tr(ω) = 1` force:
- `⟨ψ0 | ω | ψ0⟩ = 1/4` and `⟨ψ1 | ω | ψ1⟩ = 1/4`,
- `L0 * ω * L0ᴴ = (1/2) • |wA⟩⟨wA|`,
- `∃ α, ‖α‖ = 1 ∧ V0 *ᵥ wA = α • wA ∧ V0ᴴ *ᵥ wA = star α • wA ∧ η0 * star ηB0 = -star α ∧ η1 * star ηB1 = -star α`. -/
theorem colHalfMergeA_L0_omega_rank1
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G)
    {m mB mA1 k0 l0 l1 : Bus} {wA wAp vB vBp vBA : Qubit → ℂ}
    {L0 : CMatrix Qubit Path} {V0 : CMatrix Qubit Qubit}
    {η0 η1 ηB0 ηB1 ηA0 ηA1 : ℂ} {ψ0 ψ1 : Path → ℂ}
    (hmB : mB ≠ m) (hmA1 : mA1 ≠ m) (hmBA1 : mA1 ≠ mB)
    (hk0l0 : k0 ≠ l0) (hk0l1 : k0 ≠ l1) (hl01 : l0 ≠ l1)
    (hwA : ∑ c : Qubit, star (wA c) * wA c = 1)
    (hwAp : ∑ c : Qubit, star (wAp c) * wAp c = 1)
    (hwAorth : ∑ c : Qubit, star (wA c) * wAp c = 0)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBA : ∑ d : Qubit, star (vBA d) * vBA d = 1)
    (hL0 : L0 * L0ᴴ = 1) (hV0L : V0ᴴ * V0 = 1) (_hV0R : V0 * V0ᴴ = 1)
    (hη0 : ‖η0‖ = 1) (_hη1 : ‖η1‖ = 1) (hηB0 : ‖ηB0‖ = 1) (_hηB1 : ‖ηB1‖ = 1)
    (hηA0 : ‖ηA0‖ = 1) (_hηA1 : ‖ηA1‖ = 1)
    (hψ0 : ∑ p : Path, star (ψ0 p) * ψ0 p = 1)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1)
    (hψ01 : ∑ p : Path, star (ψ0 p) * ψ1 p = 0)
    (hL0ψ0 : L0.mulVec ψ0 = 0) (hL0ψ1 : L0.mulVec ψ1 = 0)
    (hSupp : ∀ r : Bus, r ≠ k0 → r ≠ l0 → r ≠ l1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r mB = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ m → c ≠ mB → mediatorBlock W k0 c = 0)
    (hWk0m : ∀ x y c d, W ((c, d), k0) ((x, y), m) = vB d * L0 c (x, y))
    (hWk0B : ∀ x y c d, W ((c, d), k0) ((x, y), mB) = vBp d * (V0 * L0) c (x, y))
    (hWl0m : ∀ x y c d, W ((c, d), l0) ((x, y), m) = η0 * wA c * vB d * star (ψ0 (x, y)))
    (hWl1m : ∀ x y c d, W ((c, d), l1) ((x, y), m) = η1 * wA c * vB d * star (ψ1 (x, y)))
    (hWl0B : ∀ x y c d, W ((c, d), l0) ((x, y), mB) = ηB0 * wA c * vBp d * star (ψ0 (x, y)))
    (hWl1B : ∀ x y c d, W ((c, d), l1) ((x, y), mB) = ηB1 * wA c * vBp d * star (ψ1 (x, y)))
    (hWl0A : ∀ x y c d, W ((c, d), l0) ((x, y), mA1) = ηA0 * wAp c * vBA d * star (ψ0 (x, y)))
    (hWl1A : ∀ x y c d, W ((c, d), l1) ((x, y), mA1) = ηA1 * wAp c * vBA d * star (ψ1 (x, y)))
    (hSignA : η0 * star ηA0 + η1 * star ηA1 = 0)
    (hLamB : η0 * star ηB0 = η1 * star ηB1) :
    (∑ x1 : Path, ∑ x2 : Path, star (ψ0 x1) * ctx.ω.matrix x1 x2 * ψ0 x2 = (4 : ℂ)⁻¹) ∧
    (∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹) ∧
    L0 * ctx.ω.matrix * L0ᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA) ∧
    ∃ α : ℂ, ‖α‖ = 1 ∧ (∀ c : Qubit, V0.mulVec wA c = α * wA c) ∧
      (∀ c : Qubit, V0ᴴ.mulVec wA c = star α * wA c) ∧
      η0 * star ηB0 = -star α ∧ η1 * star ηB1 = -star α := by
  let P0 : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ0 x1) * ctx.ω.matrix x1 x2 * ψ0 x2
  let P1 : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2
  let M : CMatrix Qubit Qubit := L0 * ctx.ω.matrix * L0ᴴ
  -- Step 1: Stack `L0` and `⟨ψ0|, ⟨ψ1|` into a `4×4` unitary `U` to get `Tr(M) + P0 + P1 = 1`!
  have hTrSum : Matrix.trace M + P0 + P1 = 1 := by
    let U : CMatrix Path Path := Matrix.of fun i p =>
      if i.1 = 0 then L0 i.2 p else if i.2 = 0 then star (ψ0 p) else star (ψ1 p)
    have hUR : U * Uᴴ = 1 := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply,
        Prod.mk.injEq]
      rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases a2 with rfl | rfl
      · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hL0 b1) b2
      · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rcases qubit_cases b2 with rfl | rfl
        · simpa [Matrix.mulVec, dotProduct, star_star] using congrFun hL0ψ0 b1
        · simpa [Matrix.mulVec, dotProduct, star_star] using congrFun hL0ψ1 b1
      · simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]
        rcases qubit_cases b1 with rfl | rfl
        · have hs := congrArg star (congrFun hL0ψ0 b2)
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, star_sum, star_mul', star_zero] at hs
          simpa [mul_comm] using hs
        · have hs := congrArg star (congrFun hL0ψ1 b2)
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, star_sum, star_mul', star_zero] at hs
          simpa [mul_comm] using hs
      · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, true_and]
        rcases qubit_cases b1 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
        · simpa [star_star] using hψ0
        · simpa [star_star] using hψ01
        · have hs := congrArg star hψ01; simp only [star_sum, star_mul', star_star, star_zero] at hs
          simpa [star_star, mul_comm] using hs
        · simpa [star_star] using hψ1
    have hUL : Uᴴ * U = 1 := mul_eq_one_comm.mp hUR
    have hTr1 : Matrix.trace (U * ctx.ω.matrix * Uᴴ) = 1 := by
      rw [Matrix.trace_mul_cycle, hUL, Matrix.one_mul, ctx.ω.trace_one]
    have hExp : Matrix.trace (U * ctx.ω.matrix * Uᴴ) = Matrix.trace M + P0 + P1 := by
      rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, M, U, P0, P1,
        Matrix.of_apply, Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false, star_star]
      have hP : ∀ ψ : Path → ℂ,
          ∑ p2 : Path, (∑ p1 : Path, star (ψ p1) * ctx.ω.matrix p1 p2) * ψ p2 =
          ∑ p1 : Path, ∑ p2 : Path, star (ψ p1) * ctx.ω.matrix p1 p2 * ψ p2 := fun ψ => by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hP ψ0, hP ψ1]; ring
    exact hExp.symm.trans hTr1
  -- Step 2: `fwd mat (m, mA1) = 0` gives `P0 = P1`!
  have hP01 : P0 = P1 := by
    have hAnnA := (ctx.hAnn W hW (matUnit m mA1) (data.hB1 m mA1 hmA1.symm)).1
    rw [partialTraceRight_mul_matUnit] at hAnnA
    have hSum2 : ∑ k : Bus, mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k mA1)ᴴ =
        mediatorBlock W l0 m * ctx.ω.matrix * (mediatorBlock W l0 mA1)ᴴ +
        mediatorBlock W l1 m * ctx.ω.matrix * (mediatorBlock W l1 mA1)ᴴ := by
      have hS := Finset.sum_subset (f := fun k : Bus => mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k mA1)ᴴ)
        (Finset.subset_univ ({l0, l1} : Finset Bus)) fun k _ hk => by
        dsimp only; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        by_cases hk0 : k = k0
        · rw [hk0, hSuppK0 mA1 hmA1 hmBA1, Matrix.conjTranspose_zero, Matrix.mul_zero]
        · rw [(hSupp k hk0 hk.1 hk.2).1, Matrix.zero_mul, Matrix.zero_mul]
      rw [← hS, Finset.sum_pair hl01]
    rw [hSum2] at hAnnA
    obtain ⟨c1, hc1⟩ := unit_vec_ne_zero hwA; obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB
    obtain ⟨c2, hc2⟩ := unit_vec_ne_zero hwAp; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBA
    have hAt := congrFun (congrFun hAnnA (c1, d1)) (c2, d2)
    simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
    have hTerm : ∀ (r : Bus) (ηm ηa : ℂ) (ψ : Path → ℂ),
        (∀ x y c d, W ((c, d), r) ((x, y), m) = ηm * wA c * vB d * star (ψ (x, y))) →
        (∀ x y c d, W ((c, d), r) ((x, y), mA1) = ηa * wAp c * vBA d * star (ψ (x, y))) →
        (mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r mA1)ᴴ) (c1, d1) (c2, d2) =
        (wA c1 * star (wAp c2) * vB d1 * star (vBA d2)) * (ηm * star ηa) *
        (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) := fun r ηm ηa ψ h1 h2 => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      calc ∑ x2 : Path, (∑ x1 : Path, W ((c1, d1), r) (x1, m) * ctx.ω.matrix x1 x2) * star (W ((c2, d2), r) (x2, mA1))
          = ∑ x1 : Path, ∑ x2 : Path, (W ((c1, d1), r) (x1, m) * ctx.ω.matrix x1 x2) * star (W ((c2, d2), r) (x2, mA1)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x2, y2⟩ _ => ?_
            rw [h1 x1 y1 c1 d1, h2 x2 y2 c2 d2]; simp only [star_mul', star_star]; ring
    rw [hTerm l0 η0 ηA0 ψ0 hWl0m hWl0A, hTerm l1 η1 ηA1 ψ1 hWl1m hWl1A] at hAt
    have hRel : η1 * star ηA1 = -(η0 * star ηA0) := by linear_combination hSignA
    have hFac : (wA c1 * star (wAp c2) * vB d1 * star (vBA d2) * (η0 * star ηA0)) * (P0 - P1) = 0 := by
      dsimp only [P0, P1]; linear_combination hAt - (wA c1 * star (wAp c2) * vB d1 * star (vBA d2) * P1) * hRel
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 (star_ne_zero.mpr hc2)) hd1) (star_ne_zero.mpr hd2))
        (mul_ne_zero (norm_one_ne_zero hη0) (star_ne_zero.mpr (norm_one_ne_zero hηA0)))))
  -- `P0` is real nonnegative!
  have hP0_real : P0 = ((P0.re : ℝ) : ℂ) ∧ 0 ≤ P0.re := by
    have hPos := omega_quad_nonneg (ctx := ctx) ψ0
    have hEq : star ψ0 ⬝ᵥ ctx.ω.matrix.mulVec ψ0 = P0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, P0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
    rw [hEq] at hPos
    exact ⟨Complex.ext rfl (by simpa using hPos.2), hPos.1⟩
  let p : ℝ := P0.re
  have hP0_eq : P0 = (p : ℂ) := hP0_real.1
  have hP1_eq : P1 = (p : ℂ) := hP01.symm.trans hP0_eq
  -- Step 3: `fwd mat (m, mB) = 0` gives `M * V0ᴴ = c0 • |wA⟩⟨wA|` with `c0 = -2 * (η0 * star ηB0) * p`!
  let c0 : ℂ := -2 * (η0 * star ηB0) * (p : ℂ)
  have hMV : M * V0ᴴ = c0 • Matrix.vecMulVec wA (star wA) := by
    have hAnnB := (ctx.hAnn W hW (matUnit m mB) (data.hB1 m mB hmB.symm)).1
    rw [partialTraceRight_mul_matUnit] at hAnnB
    have hSum3 : ∑ k : Bus, mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k mB)ᴴ =
        mediatorBlock W k0 m * ctx.ω.matrix * (mediatorBlock W k0 mB)ᴴ +
        mediatorBlock W l0 m * ctx.ω.matrix * (mediatorBlock W l0 mB)ᴴ +
        mediatorBlock W l1 m * ctx.ω.matrix * (mediatorBlock W l1 mB)ᴴ := by
      have hS := Finset.sum_subset (f := fun k : Bus => mediatorBlock W k m * ctx.ω.matrix * (mediatorBlock W k mB)ᴴ)
        (Finset.subset_univ ({k0, l0, l1} : Finset Bus)) fun k _ hk => by
        dsimp only; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [(hSupp k hk.1 hk.2.1 hk.2.2).1, Matrix.zero_mul, Matrix.zero_mul]
      rw [← hS, Finset.sum_insert (by simp [hk0l0, hk0l1]), Finset.sum_pair hl01, add_assoc]
    rw [hSum3] at hAnnB
    obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
    ext i j
    have hAt := congrFun (congrFun hAnnB (i, d1)) (j, d2)
    simp only [Matrix.add_apply, Matrix.zero_apply] at hAt
    have hK0t : (mediatorBlock W k0 m * ctx.ω.matrix * (mediatorBlock W k0 mB)ᴴ) (i, d1) (j, d2) =
        (vB d1 * star (vBp d2)) * (M * V0ᴴ) i j := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, M]
      calc ∑ x2 : Path, (∑ x1 : Path, W ((i, d1), k0) (x1, m) * ctx.ω.matrix x1 x2) * star (W ((j, d2), k0) (x2, mB))
          = ∑ x1 : Path, ∑ x2 : Path, (vB d1 * L0 i x1) * ctx.ω.matrix x1 x2 * star (vBp d2 * (V0 * L0) j x2) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => Finset.sum_congr rfl fun ⟨x2, y2⟩ _ => by
              rw [hWk0m x1 y1 i d1, hWk0B x2 y2 j d2]
        _ = (vB d1 * star (vBp d2)) * ∑ k : Qubit, (∑ x2 : Path, (∑ x1 : Path, L0 i x1 * ctx.ω.matrix x1 x2) * star (L0 k x2)) * star (V0 j k) := by
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul']; ring
    have hLt : ∀ (r : Bus) (ηm ηb : ℂ) (ψ : Path → ℂ),
        (∀ x y c d, W ((c, d), r) ((x, y), m) = ηm * wA c * vB d * star (ψ (x, y))) →
        (∀ x y c d, W ((c, d), r) ((x, y), mB) = ηb * wA c * vBp d * star (ψ (x, y))) →
        (mediatorBlock W r m * ctx.ω.matrix * (mediatorBlock W r mB)ᴴ) (i, d1) (j, d2) =
        (vB d1 * star (vBp d2)) * ((ηm * star ηb) * (wA i * star (wA j)) *
        (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2)) := fun r ηm ηb ψ h1 h2 => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      calc ∑ x2 : Path, (∑ x1 : Path, W ((i, d1), r) (x1, m) * ctx.ω.matrix x1 x2) * star (W ((j, d2), r) (x2, mB))
          = ∑ x1 : Path, ∑ x2 : Path, (W ((i, d1), r) (x1, m) * ctx.ω.matrix x1 x2) * star (W ((j, d2), r) (x2, mB)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x2, y2⟩ _ => ?_
            rw [h1 x1 y1 i d1, h2 x2 y2 j d2]; simp only [star_mul', star_star]; ring
    rw [hK0t, hLt l0 η0 ηB0 ψ0 hWl0m hWl0B, hLt l1 η1 ηB1 ψ1 hWl1m hWl1B] at hAt
    change (vB d1 * star (vBp d2)) * (M * V0ᴴ) i j +
      (vB d1 * star (vBp d2)) * ((η0 * star ηB0) * (wA i * star (wA j)) * P0) +
      (vB d1 * star (vBp d2)) * ((η1 * star ηB1) * (wA i * star (wA j)) * P1) = 0 at hAt
    rw [hP0_eq, hP1_eq, ← hLamB] at hAt
    have hFac : (vB d1 * star (vBp d2)) * ((M * V0ᴴ) i j - c0 * (wA i * star (wA j))) = 0 := by
      dsimp only [c0]; linear_combination hAt
    have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
    simpa [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul] using hEq
  -- Step 4: `wApᴴ * M * V0ᴴ = 0` → `wApᴴ * M = 0` → `M = (1 - 2p) • |wA⟩⟨wA|`!
  have hM_herm : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ctx.ω.positive.1.eq, Matrix.mul_assoc]
  have hMwAp : ∀ i : Qubit, ∑ k : Qubit, M i k * wAp k = 0 := by
    have hLeft0 : ∀ j : Qubit, ∑ k : Qubit, star (wAp k) * M k j = 0 := by
      have hMV0 : ∀ j : Qubit, ∑ k : Qubit, star (wAp k) * (M * V0ᴴ) k j = 0 := fun j => by
        rw [hMV]
        have h1 : ∑ k : Qubit, star (wAp k) * (c0 • Matrix.vecMulVec wA (star wA)) k j =
            (c0 * star (wA j)) * ∑ k : Qubit, star (wAp k) * wA k := by
          simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        have hwApA : ∑ k : Qubit, star (wAp k) * wA k = 0 := by
          have hs := congrArg star hwAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [h1, hwApA, mul_zero]
      intro j
      calc ∑ k : Qubit, star (wAp k) * M k j
          = ∑ k : Qubit, star (wAp k) * (M * (V0ᴴ * V0)) k j := by rw [hV0L, Matrix.mul_one]
        _ = ∑ l : Qubit, (∑ k : Qubit, star (wAp k) * (M * V0ᴴ) k l) * V0 l j := by
            simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        _ = 0 := by simp_rw [hMV0]; simp
    intro i
    have hs := congrArg star (hLeft0 i)
    simp only [star_sum, star_mul', star_star, star_zero] at hs
    rw [← hs]; refine Finset.sum_congr rfl fun k _ => ?_
    have hH := congrFun (congrFun hM_herm i) k
    simp only [Matrix.conjTranspose_apply] at hH; rw [hH]; ring
  let S : ℂ := (1 - 2 * p : ℝ)
  have hM_eq : M = S • Matrix.vecMulVec wA (star wA) := by
    let Q : CMatrix Qubit Qubit := fun i j => if j = 0 then wA i else wAp i
    have hQL : Qᴴ * Q = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Q]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa using hwA
      · simpa using hwAorth
      · have hs := congrArg star hwAorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        simpa [Fin.sum_univ_two, mul_comm] using hs
      · simpa using hwAp
    have hQR : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQL
    have hS_val : ∑ i : Qubit, ∑ j : Qubit, star (wA i) * M i j * wA j = S := by
      have hTrQ : Matrix.trace (Qᴴ * M * Q) = Matrix.trace M := by
        rw [Matrix.trace_mul_cycle, hQR, Matrix.one_mul]
      have hTrM : Matrix.trace M = S := by
        have h1 := hTrSum; rw [hP0_eq, hP1_eq] at h1; dsimp only [S]; push_cast; linear_combination h1
      have hExp : Matrix.trace (Qᴴ * M * Q) = (∑ i, ∑ j, star (wA i) * M i j * wA j) +
          ∑ i, star (wAp i) * (∑ j, M i j * wAp j) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Q,
          Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      simp_rw [hMwAp] at hExp; simp only [mul_zero, Finset.sum_const_zero, add_zero] at hExp
      exact hExp.symm.trans (hTrQ.trans hTrM)
    have hQMQ : Qᴴ * M * Q = S • matUnit 0 0 := by
      ext i j
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, matUnit, Q,
          ite_true, and_self, smul_eq_mul, mul_one, ← hS_val, Fin.sum_univ_two]; ring
      · have h0 : (Qᴴ * M * Q) 0 1 = ∑ r, star (wA r) * (∑ k, M r k * wAp k) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Fin.sum_univ_two, ite_true,
            show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
        rw [h0]; simp_rw [hMwAp]; simp [matUnit]
      · have h0 : (Qᴴ * M * Q) 1 0 = star ((Qᴴ * M * Q) 0 1) := by
          have hH : (Qᴴ * M * Q)ᴴ = Qᴴ * M * Q := by
            simp [Matrix.conjTranspose_mul, hM_herm, Matrix.mul_assoc]
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH 1) 0).symm
        have h1 : (Qᴴ * M * Q) 0 1 = 0 := by
          have h0' : (Qᴴ * M * Q) 0 1 = ∑ r, star (wA r) * (∑ k, M r k * wAp k) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Fin.sum_univ_two, ite_true,
              show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
          rw [h0']; simp_rw [hMwAp]; simp
        rw [h0, h1, star_zero]; simp [matUnit]
      · have h0 : (Qᴴ * M * Q) 1 1 = ∑ r, star (wAp r) * (∑ k, M r k * wAp k) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q, Fin.sum_univ_two,
            show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
        rw [h0]; simp_rw [hMwAp]; simp [matUnit]
    calc M = Q * (Qᴴ * M * Q) * Qᴴ := by
          simp only [← Matrix.mul_assoc, hQR, Matrix.one_mul]; rw [Matrix.mul_assoc, hQR, Matrix.mul_one]
      _ = Q * (S • matUnit 0 0) * Qᴴ := by rw [hQMQ]
      _ = S • Matrix.vecMulVec wA (star wA) := by
          ext i j; simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, matUnit, Q, smul_eq_mul,
            Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide,
            ite_false, and_self, and_false, false_and, mul_one, mul_zero, zero_mul, add_zero]; ring
  -- Step 5: Plug `M = S • |wA⟩⟨wA|` into `M * V0ᴴ = c0 • |wA⟩⟨wA|` → `(1 - 2p)² = 4p²` → `p = 1/4`!
  have hVecEq : ∀ j : Qubit, S * star (V0.mulVec wA j) = c0 * star (wA j) := by
    obtain ⟨i0, hi0⟩ := unit_vec_ne_zero hwA
    intro j
    have hAt := congrFun (congrFun hMV i0) j
    rw [hM_eq] at hAt
    have hL : ((S • Matrix.vecMulVec wA (star wA)) * V0ᴴ) i0 j = wA i0 * (S * star (V0.mulVec wA j)) := by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply, smul_eq_mul,
        Fin.sum_univ_two, star_add, star_mul']; ring
    have hR : (c0 • Matrix.vecMulVec wA (star wA)) i0 j = wA i0 * (c0 * star (wA j)) := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]; ring
    rw [hL, hR] at hAt
    exact mul_left_cancel₀ hi0 hAt
  have hp_eq : p = 1 / 4 := by
    have hNormEq : ∑ j : Qubit, star (S * star (V0.mulVec wA j)) * (S * star (V0.mulVec wA j)) =
        ∑ j : Qubit, star (c0 * star (wA j)) * (c0 * star (wA j)) :=
      Finset.sum_congr rfl fun j _ => by rw [hVecEq j]
    have hLHS : ∑ j : Qubit, star (S * star (V0.mulVec wA j)) * (S * star (V0.mulVec wA j)) =
        (((1 - 2 * p) ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ j : Qubit, star (S * star (V0.mulVec wA j)) * (S * star (V0.mulVec wA j)) =
          (star S * S) * ∑ j : Qubit, star (V0.mulVec wA j) * V0.mulVec wA j := by
        simp only [Fin.sum_univ_two, star_mul', star_star]; ring
      rw [h1, unit_mulVec_unit hV0L hwA, mul_one]; dsimp only [S]
      simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have hRHS : ∑ j : Qubit, star (c0 * star (wA j)) * (c0 * star (wA j)) =
        ((4 * p ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ j : Qubit, star (c0 * star (wA j)) * (c0 * star (wA j)) =
          (star c0 * c0) * ∑ j : Qubit, star (wA j) * wA j := by
        simp only [Fin.sum_univ_two, star_mul', star_star]; ring
      rw [h1, hwA, mul_one]; dsimp only [c0]
      have hη1' : ‖η0 * star ηB0‖ = 1 := by simp [hη0, hηB0]
      have hη2 := norm_one_mul_star hη1'
      simp only [star_mul', star_neg, star_ofNat, star_star]
      have hConjP : star (p : ℂ) = (p : ℂ) := by simp
      rw [hConjP]
      have hη2' : (η0 * star ηB0) * (star η0 * ηB0) = 1 := by simpa [star_mul', star_star, mul_comm] using hη2
      push_cast; linear_combination (4 * (p : ℂ) ^ 2) * hη2'
    rw [hLHS, hRHS] at hNormEq
    have hRe := congrArg Complex.re hNormEq
    simp only [Complex.ofReal_re] at hRe
    linarith
  have hS_half : S = (2 : ℂ)⁻¹ := by dsimp only [S]; rw [hp_eq]; norm_num
  have hP0_q : P0 = (4 : ℂ)⁻¹ := by rw [hP0_eq, hp_eq]; norm_num
  have hP1_q : P1 = (4 : ℂ)⁻¹ := by rw [hP1_eq, hp_eq]; norm_num
  let α : ℂ := -star (η0 * star ηB0)
  have hα_norm : ‖α‖ = 1 := by simp [α, hη0, hηB0]
  have hV0wA : ∀ c : Qubit, V0.mulVec wA c = α * wA c := by
    intro c
    have h1 := hVecEq c
    rw [hS_half] at h1
    have hc0_eq : c0 = -(2 : ℂ)⁻¹ * (η0 * star ηB0) := by dsimp only [c0]; rw [hp_eq]; norm_num; ring
    rw [hc0_eq] at h1
    have h2 : star (V0.mulVec wA c) = -(η0 * star ηB0) * star (wA c) := by
      have h' : (2 : ℂ)⁻¹ * (star (V0.mulVec wA c) - (-(η0 * star ηB0) * star (wA c))) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (by norm_num))
    have hs := congrArg star h2
    simp only [star_star, star_mul', star_neg] at hs
    simpa [α, star_mul'] using hs
  have hV0HwA : ∀ c : Qubit, V0ᴴ.mulVec wA c = star α * wA c := by
    have hEq : V0ᴴ.mulVec (V0.mulVec wA) = wA := by rw [Matrix.mulVec_mulVec, hV0L, Matrix.one_mulVec]
    have hEq2 : V0ᴴ.mulVec (V0.mulVec wA) = α • V0ᴴ.mulVec wA := by
      have h' : V0.mulVec wA = α • wA := funext hV0wA
      rw [h', Matrix.mulVec_smul]
    intro c
    have hAt := congrFun (hEq2.symm.trans hEq) c
    simp only [Pi.smul_apply, smul_eq_mul] at hAt
    calc V0ᴴ.mulVec wA c = (α * star α) * V0ᴴ.mulVec wA c := by rw [norm_one_mul_star hα_norm, one_mul]
      _ = star α * (α * V0ᴴ.mulVec wA c) := by ring
      _ = star α * wA c := by rw [hAt]
  have hM_half : L0 * ctx.ω.matrix * L0ᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA) := by
    simpa [M, hS_half] using hM_eq
  refine ⟨hP0_q, hP1_q, hM_half, α, hα_norm, hV0wA, hV0HwA, ?_, ?_⟩
  · simp [α]
  · rw [← hLamB]; simp [α]

/-- **Half-Merge-B `1/8` Norm Law (`colHalfMergeB_R0_omega_norm_sq`):**
If `{ψ1, ψ2, ψ3, ψ4}` is an ONB of `Path` with `⟨ψi | ω | ψi⟩ = 1/4`, `R0 * R0ᴴ = 1`,
`R0 *ᵥ ψ1 = 0`, `R0 *ᵥ ψ3 = 0`, and `R0 * ω * R0ᴴ = (1/2) • |wB⟩⟨wB|` (`wB` unit),
then `‖⟨R0ᴴ wB | ω | ψ4⟩‖² = 1/8`. -/
lemma colHalfMergeB_R0_omega_norm_sq
    {ctx : QuantumContext B}
    {ψ1 ψ2 ψ3 ψ4 : Path → ℂ} {wB : Qubit → ℂ} {R0 : CMatrix Qubit Path}
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hψ3 : ∑ p : Path, star (ψ3 p) * ψ3 p = 1) (hψ4 : ∑ p : Path, star (ψ4 p) * ψ4 p = 1)
    (hψ12 : ∑ p : Path, star (ψ1 p) * ψ2 p = 0) (hψ13 : ∑ p : Path, star (ψ1 p) * ψ3 p = 0)
    (hψ14 : ∑ p : Path, star (ψ1 p) * ψ4 p = 0) (hψ23 : ∑ p : Path, star (ψ2 p) * ψ3 p = 0)
    (hψ24 : ∑ p : Path, star (ψ2 p) * ψ4 p = 0) (hψ34 : ∑ p : Path, star (ψ3 p) * ψ4 p = 0)
    (hP2 : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2 = (4 : ℂ)⁻¹)
    (hP4 : ∑ x1 : Path, ∑ x2 : Path, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2 = (4 : ℂ)⁻¹)
    (hwB : ∑ d : Qubit, star (wB d) * wB d = 1)
    (hR0 : R0 * R0ᴴ = 1) (hR0ψ1 : R0.mulVec ψ1 = 0) (hR0ψ3 : R0.mulVec ψ3 = 0)
    (hR0ω : R0 * ctx.ω.matrix * R0ᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wB (star wB)) :
    ‖∑ x1 : Path, ∑ x2 : Path, star (R0ᴴ.mulVec wB x1) * ctx.ω.matrix x1 x2 * ψ4 x2‖ ^ 2 = 1 / 8 := by
  let u : Path → ℂ := R0ᴴ.mulVec wB
  have hu_norm : ∑ p : Path, star (u p) * u p = 1 := by
    have h1 : ∑ p : Path, star (u p) * u p = ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (R0 * R0ᴴ) d1 d2 * wB d2 := by
      simp only [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [h1, hR0]; simpa [Matrix.one_apply, Fin.sum_univ_two] using hwB
  have huψ1 : ∑ p : Path, star (ψ1 p) * u p = 0 := by
    have h1 : ∑ p : Path, star (ψ1 p) * u p = ∑ d : Qubit, star (R0.mulVec ψ1 d) * wB d := by
      simp only [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_add, star_mul']; ring
    rw [h1, hR0ψ1]; simp
  have huψ3 : ∑ p : Path, star (ψ3 p) * u p = 0 := by
    have h1 : ∑ p : Path, star (ψ3 p) * u p = ∑ d : Qubit, star (R0.mulVec ψ3 d) * wB d := by
      simp only [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, star_add, star_mul']; ring
    rw [h1, hR0ψ3]; simp
  -- Expand `u = c2 • ψ2 + c4 • ψ4` in the ONB `{ψ1, ψ2, ψ3, ψ4}`!
  let c2 : ℂ := ∑ p : Path, star (ψ2 p) * u p
  let c4 : ℂ := ∑ p : Path, star (ψ4 p) * u p
  let U : CMatrix Path Path := Matrix.of fun p q =>
    if q.1 = 0 then (if q.2 = 0 then ψ1 p else ψ2 p) else (if q.2 = 0 then ψ3 p else ψ4 p)
  have hUL : Uᴴ * U = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    have hConj : ∀ f g : Path → ℂ, (∑ p, star (f p) * g p = 0) → ∑ p, star (g p) * f p = 0 := fun f g h => by
      have hs := congrArg star h; simp only [star_sum, star_mul', star_star, star_zero] at hs
      rw [← hs]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply, Prod.mk.injEq]
    rcases qubit_cases a1 with rfl | rfl <;> rcases qubit_cases b1 with rfl | rfl <;>
      rcases qubit_cases a2 with rfl | rfl <;> rcases qubit_cases b2 with rfl | rfl
    all_goals simp only [ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide,
      and_self, and_false, false_and]
    all_goals first
      | exact hψ1 | exact hψ2 | exact hψ3 | exact hψ4
      | exact hψ12 | exact hψ13 | exact hψ14 | exact hψ23 | exact hψ24 | exact hψ34
      | exact hConj _ _ hψ12 | exact hConj _ _ hψ13 | exact hConj _ _ hψ14
      | exact hConj _ _ hψ23 | exact hConj _ _ hψ24 | exact hConj _ _ hψ34
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  have hu_exp : ∀ p : Path, u p = c2 * ψ2 p + c4 * ψ4 p := by
    intro p
    have h1 : (U * Uᴴ).mulVec u p = u p := by rw [hUR, Matrix.one_mulVec]
    have hAt00 : (Uᴴ *ᵥ u) (0, 0) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U] using huψ1
    have hAt01 : (Uᴴ *ᵥ u) (0, 1) = c2 := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, c2]
    have hAt10 : (Uᴴ *ᵥ u) (1, 0) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U] using huψ3
    have hAt11 : (Uᴴ *ᵥ u) (1, 1) = c4 := by
      simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, c4]
    rw [← h1, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hAt00, hAt01, hAt10, hAt11, U, Matrix.of_apply, ite_true,
      show (1 : Qubit) ≠ 0 by decide, ite_false]
    ring
  have hc_sum : ‖c2‖ ^ 2 + ‖c4‖ ^ 2 = 1 := by
    have h1 : ∑ p : Path, star (u p) * u p = star c2 * c2 + star c4 * c4 := by
      simp_rw [hu_exp]
      have h2 : ∑ p : Path, star (c2 * ψ2 p + c4 * ψ4 p) * (c2 * ψ2 p + c4 * ψ4 p) =
          (star c2 * c2) * (∑ p, star (ψ2 p) * ψ2 p) + (star c2 * c4) * (∑ p, star (ψ2 p) * ψ4 p) +
          (star c4 * c2) * (∑ p, star (ψ4 p) * ψ2 p) + (star c4 * c4) * (∑ p, star (ψ4 p) * ψ4 p) := by
        simp only [star_add, star_mul', Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      have hψ42 : ∑ p : Path, star (ψ4 p) * ψ2 p = 0 := by
        have hs := congrArg star hψ24; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [h2, hψ2, hψ4, hψ24, hψ42]; ring
    rw [hu_norm] at h1
    have hRe := congrArg Complex.re h1.symm
    simp only [Complex.add_re, Complex.one_re] at hRe
    have hN : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hN c2, hN c4] at hRe; exact hRe
  let z : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ4 x2
  have hz_conj : ∑ x1 : Path, ∑ x2 : Path, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ2 x2 = star z := by
    simp only [z, star_sum, star_mul', star_star]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    have hH := congrFun (congrFun ctx.ω.positive.1.eq x2) x1
    simp only [Matrix.conjTranspose_apply] at hH; rw [← hH]; ring
  have hz_le : ‖z‖ ≤ 1 / 4 := by
    let t : ℂ := 4 * star z
    let v : Path → ℂ := fun p => ψ2 p - t * ψ4 p
    have hNonneg : 0 ≤ (star v ⬝ᵥ ctx.ω.matrix.mulVec v).re := (omega_quad_nonneg v).1
    have hExp : star v ⬝ᵥ ctx.ω.matrix.mulVec v =
        (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) - t * z - star t * star z +
        (star t * t) * (∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) := by
      rw [← hz_conj]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, z, star_sub, star_mul',
        Finset.mul_sum]
      have h1 : ∀ x1, ∑ x2, (star (ψ2 x1) - star t * star (ψ4 x1)) * (ctx.ω.matrix x1 x2 * (ψ2 x2 - t * ψ4 x2)) =
          (∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) - (∑ x2, t * (star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ4 x2)) -
          (∑ x2, star t * (star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ2 x2)) +
          (∑ x2, star t * t * (star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2)) := fun x1 => by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x2 _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hExp, hP2, hP4] at hNonneg
    have hzSq : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hVal : (4 : ℂ)⁻¹ - t * z - star t * star z + star t * t * (4 : ℂ)⁻¹ = ((4⁻¹ - 4 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : t * z = 4 * (star z * z) := by dsimp only [t]; ring
      have h2 : star t * star z = 4 * (star z * z) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
      have h3 : star t * t = 16 * (star z * z) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
      rw [h1, h2, h3, hzSq]; push_cast; ring
    rw [hVal, Complex.ofReal_re] at hNonneg
    nlinarith [norm_nonneg z]
  have huωu : ∑ x1 : Path, ∑ x2 : Path, star (u x1) * ctx.ω.matrix x1 x2 * u x2 = (2 : ℂ)⁻¹ := by
    have h1 : ∑ x1 : Path, ∑ x2 : Path, star (u x1) * ctx.ω.matrix x1 x2 * u x2 =
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * (R0 * ctx.ω.matrix * R0ᴴ) d1 d2 * wB d2 := by
      simp only [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [h1, hR0ω]
    have h2 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (wB d1) * ((2 : ℂ)⁻¹ • Matrix.vecMulVec wB (star wB)) d1 d2 * wB d2 =
        (2 : ℂ)⁻¹ * (∑ d1, star (wB d1) * wB d1) * (∑ d2, star (wB d2) * wB d2) := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [h2, hwB, mul_one, mul_one]
  have huωu_exp : ∑ x1 : Path, ∑ x2 : Path, star (u x1) * ctx.ω.matrix x1 x2 * u x2 =
      (4 : ℂ)⁻¹ * (star c2 * c2 + star c4 * c4) + star c2 * c4 * z + star (star c2 * c4 * z) := by
    simp_rw [hu_exp]
    have h1 : ∑ x1 : Path, ∑ x2 : Path, star (c2 * ψ2 x1 + c4 * ψ4 x1) * ctx.ω.matrix x1 x2 * (c2 * ψ2 x2 + c4 * ψ4 x2) =
        (star c2 * c2) * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) +
        (star c2 * c4) * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) +
        (star c4 * c2) * (∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) +
        (star c4 * c4) * (∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by simp only [star_add, star_mul']; ring
    rw [h1, hP2, hP4, hz_conj]; simp only [star_mul', star_star]; dsimp only [z]; ring
  have hReEq : (star c2 * c4 * z).re = 1 / 8 := by
    have hEq := huωu_exp.symm.trans huωu
    have hRe := congrArg Complex.re hEq
    have hN : ∀ w : ℂ, (star w * w).re = ‖w‖ ^ 2 := fun w => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : ((4 : ℂ)⁻¹ * (star c2 * c2 + star c4 * c4)).re = (1 / 4 : ℝ) * (‖c2‖ ^ 2 + ‖c4‖ ^ 2) := by
      have h4 : ((4 : ℂ)⁻¹ : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [h4, Complex.re_ofReal_mul, Complex.add_re, hN c2, hN c4]
    rw [Complex.add_re, Complex.add_re, h1, hc_sum, mul_one] at hRe
    simp only [Complex.star_def, Complex.conj_re] at hRe
    have hHalf : ((2 : ℂ)⁻¹).re = 1 / 2 := by norm_num
    rw [hHalf] at hRe; rw [Complex.star_def]; linarith
  have hNormProd : ‖star c2 * c4 * z‖ = ‖c2‖ * ‖c4‖ * ‖z‖ := by simp
  have hReLe : (star c2 * c4 * z).re ≤ ‖star c2 * c4 * z‖ := Complex.re_le_norm _
  have hc4_sq : ‖c4‖ ^ 2 = 1 / 2 := by
    have h1 : ‖c2‖ * ‖c4‖ ≤ (‖c2‖ ^ 2 + ‖c4‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖c2‖ - ‖c4‖)]
    have h2 : 1 / 8 ≤ ‖c2‖ * ‖c4‖ * ‖z‖ := by linarith [hReEq, hReLe, hNormProd]
    have h2' : ‖c2‖ * ‖c4‖ * ‖z‖ ≤ (‖c2‖ * ‖c4‖) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hz_le (mul_nonneg (norm_nonneg c2) (norm_nonneg c4))
    have h3 : ‖c2‖ * ‖c4‖ = 1 / 2 := by linarith
    nlinarith [sq_nonneg (‖c2‖ - ‖c4‖)]
  have hProdEq : star c2 * c4 * z = (8 : ℂ)⁻¹ := by
    have hNormEq : ‖star c2 * c4 * z‖ = 1 / 8 := by
      have h2 : ‖c2‖ * ‖c4‖ * ‖z‖ ≤ (1 / 2) * (1 / 4) := by
        nlinarith [sq_nonneg (‖c2‖ - ‖c4‖), norm_nonneg c2, norm_nonneg c4, norm_nonneg z]
      nlinarith
    have hIm : (star c2 * c4 * z).im = 0 := by
      have hSq := Complex.normSq_apply (star c2 * c4 * z)
      rw [Complex.normSq_eq_norm_sq, hNormEq, hReEq] at hSq
      nlinarith [sq_nonneg (star c2 * c4 * z).im]
    apply Complex.ext
    · rw [hReEq]; norm_num
    · rw [hIm]; norm_num
  have hInner : ∑ x1 : Path, ∑ x2 : Path, star (u x1) * ctx.ω.matrix x1 x2 * ψ4 x2 = star c2 * z + star c4 * (4 : ℂ)⁻¹ := by
    simp_rw [hu_exp]
    have h1 : ∑ x1 : Path, ∑ x2 : Path, star (c2 * ψ2 x1 + c4 * ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2 =
        star c2 * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) +
        star c4 * (∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by simp only [star_add, star_mul']; ring
    rw [h1, hP4]
  have hMulC4 : c4 * (star c2 * z + star c4 * (4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by
    have hc4s : c4 * star c4 = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc4_sq]
    calc c4 * (star c2 * z + star c4 * (4 : ℂ)⁻¹)
        = (star c2 * c4 * z) + (c4 * star c4) * (4 : ℂ)⁻¹ := by ring
      _ = (8 : ℂ)⁻¹ + ((1 / 2 : ℝ) : ℂ) * (4 : ℂ)⁻¹ := by rw [hProdEq, hc4s]
      _ = (4 : ℂ)⁻¹ := by norm_num
  rw [hInner]
  have hNS := congrArg (fun w : ℂ => ‖w‖ ^ 2) hMulC4
  simp only [norm_mul, mul_pow, norm_inv, Complex.norm_ofNat] at hNS
  rw [hc4_sq] at hNS; linarith

omit [Fintype B] [Nonempty B] in
private lemma ab4_split_col_vAB_match
    {W : JointMat} (hAuto : AutoStateRankGe3 W)
    {rRef rExt nX : Bus} {t0 : Qubit} {φX ηRef : ℂ}
    {vBp : Qubit → ℂ} {ψRef : Path → ℂ}
    (hRowRef : RowRayAB4 W rRef) (hRowExt : RowRayAB4 W rExt)
    (hφX : ‖φX‖ = 1) (hηRef : ‖ηRef‖ = 1)
    (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1) (hψRef : ∑ p : Path, star (ψRef p) * ψRef p = 1)
    (hWref : ∀ x y c d, W ((c, d), rRef) ((x, y), nX) = ηRef * (φX * uY t0 c) * vBp d * star (ψRef (x, y)))
    (hExtN : mediatorBlock W rExt nX ≠ 0) :
    ∃ (ηA : ℂ) (ψExt : Path → ℂ), ‖ηA‖ = 1 ∧ (∑ p, star (ψExt p) * ψExt p = 1) ∧
      (∀ x y c d, W ((c, d), rExt) ((x, y), nX) = ηA * (φX * uY t0 c) * vBp d * star (ψExt (x, y))) := by
  have huY_self : ∑ c : Qubit, star (uY t0 c) * uY t0 c = 1 := by simpa using uY_orth t0 t0
  have hRefNZ : mediatorBlock W rRef nX ≠ 0 := by
    intro hz; obtain ⟨c, hc'⟩ := unit_vec_ne_zero huY_self; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
    have hp : ∃ p, ψRef p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψRef
    obtain ⟨⟨x, y⟩, hxy⟩ := hp
    have hAt := congrFun (congrFun hz (c, d)) (x, y); change W ((c, d), rRef) ((x, y), nX) = 0 at hAt; rw [hWref] at hAt
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηRef) (mul_ne_zero (norm_one_ne_zero hφX) hc')) hd) (star_ne_zero.mpr hxy) hAt
  obtain ⟨vA0, vB0, hvA0, hvB0, hConst⟩ := ab4_row_col_const_ray hAuto hRowRef hRefNZ
  obtain ⟨η1, ψ1, hη1, _, hW1⟩ := hConst rRef hRowRef hRefNZ
  obtain ⟨ηE, ψE, hηE, hψE, hWE⟩ := hConst rExt hRowExt hExtN
  have hMatchAB : ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ c d, vA0 c * vB0 d = γ * (φX * uY t0 c) * vBp d := by
    have hp : ∃ p, ψRef p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψRef
    obtain ⟨⟨x0, y0⟩, hxy0⟩ := hp
    have hEq : ∀ c d, η1 * vA0 c * vB0 d * star (ψ1 (x0, y0)) =
        ηRef * (φX * uY t0 c) * vBp d * star (ψRef (x0, y0)) := fun c d =>
      (hW1 x0 y0 c d).symm.trans (hWref x0 y0 c d)
    obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huY_self; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
    have hRne : ηRef * (φX * uY t0 c0) * vBp d0 * star (ψRef (x0, y0)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηRef) (mul_ne_zero (norm_one_ne_zero hφX) hc0)) hd0) (star_ne_zero.mpr hxy0)
    have hLne : η1 * star (ψ1 (x0, y0)) ≠ 0 := fun h0 => by
      have := hEq c0 d0
      rw [show η1 * vA0 c0 * vB0 d0 * star (ψ1 (x0, y0)) = (η1 * star (ψ1 (x0, y0))) * (vA0 c0 * vB0 d0) by ring, h0, zero_mul] at this
      exact hRne this.symm
    let γ : ℂ := (ηRef * star (ψRef (x0, y0))) / (η1 * star (ψ1 (x0, y0)))
    have hProp : ∀ c d, vA0 c * vB0 d = γ * (φX * uY t0 c) * vBp d := fun c d => by
      calc vA0 c * vB0 d
          = (η1 * vA0 c * vB0 d * star (ψ1 (x0, y0))) / (η1 * star (ψ1 (x0, y0))) := by
              rw [show η1 * vA0 c * vB0 d * star (ψ1 (x0, y0)) = (vA0 c * vB0 d) * (η1 * star (ψ1 (x0, y0))) by ring,
                mul_div_cancel_right₀ _ hLne]
        _ = (ηRef * (φX * uY t0 c) * vBp d * star (ψRef (x0, y0))) / (η1 * star (ψ1 (x0, y0))) := by
              rw [hEq c d]
        _ = γ * (φX * uY t0 c) * vBp d := by dsimp only [γ]; ring
    have hγn : ‖γ‖ = 1 := by
      have h1 : (∑ c, star (vA0 c) * vA0 c) * (∑ d, star (vB0 d) * vB0 d) =
          (star γ * γ) * (φX * star φX) * (∑ c, star (uY t0 c) * uY t0 c) * (∑ d, star (vBp d) * vBp d) := by
        calc (∑ c, star (vA0 c) * vA0 c) * (∑ d, star (vB0 d) * vB0 d)
            = ∑ c, ∑ d, star (vA0 c * vB0 d) * (vA0 c * vB0 d) := by simp only [Fin.sum_univ_two, star_mul']; ring
          _ = ∑ c, ∑ d, star (γ * (φX * uY t0 c) * vBp d) * (γ * (φX * uY t0 c) * vBp d) := by simp_rw [hProp]
          _ = _ := by simp only [Fin.sum_univ_two, star_mul']; ring
      rw [hvA0, hvB0, norm_one_mul_star hφX, huY_self, hvBp, mul_one, mul_one, mul_one, mul_one] at h1
      have hRe := congrArg Complex.re h1.symm
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hRe
      nlinarith [norm_nonneg γ]
    exact ⟨γ, hγn, hProp⟩
  obtain ⟨γ, hγ, hAB⟩ := hMatchAB
  refine ⟨ηE * γ, ψE, by simp [hηE, hγ], hψE, fun x y c d => ?_⟩
  rw [hWE, show ηE * vA0 c * vB0 d * star (ψE (x, y)) = ηE * (vA0 c * vB0 d) * star (ψE (x, y)) by ring, hAB]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma ab4_split_find_ext_col
    {W : JointMat} (hAuto : AutoStateRankGe3 W)
    {m n0 n1 r1 r2 rExt nA : Bus} {t0 : Qubit} {φ0 φ1 φA ηN01 ηN12 : ℂ}
    {vBp : Qubit → ℂ} {ψ1 ψ2 : Path → ℂ}
    (hφ0 : ‖φ0‖ = 1) (hφ1 : ‖φ1‖ = 1) (hφA : ‖φA‖ = 1)
    (hηN01 : ‖ηN01‖ = 1) (hηN12 : ‖ηN12‖ = 1)
    (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hRow1 : RowRayAB4 W r1) (hRow2 : RowRayAB4 W r2)
    (hWn0_1 : ∀ x y c d, W ((c, d), r1) ((x, y), n0) = ηN01 * (φ0 * uY t0 c) * vBp d * star (ψ1 (x, y)))
    (hWn1_2 : ∀ x y c d, W ((c, d), r2) ((x, y), n1) = ηN12 * (φ1 * uY t0 c) * vBp d * star (ψ2 (x, y)))
    (hExtM : mediatorBlock W rExt m = 0) (hExtN : mediatorBlock W rExt nA ≠ 0)
    (hRowE : RowRayAB4 W rExt)
    (hExForm : ∃ (ηA : ℂ) (ψExt : Path → ℂ), ‖ηA‖ = 1 ∧ (∑ p, star (ψExt p) * ψExt p = 1) ∧
      (∀ x y c d, W ((c, d), rExt) ((x, y), nA) = ηA * (φA * uY t0 c) * vBp d * star (ψExt (x, y)))) :
    ∃ (cExt : Bus) (ηE : ℂ) (uE wE : Qubit → ℂ) (ψExt : Path → ℂ),
      cExt ≠ m ∧ cExt ≠ n0 ∧ cExt ≠ n1 ∧ ‖ηE‖ = 1 ∧
      (∑ c, star (uE c) * uE c = 1) ∧ (∑ d, star (wE d) * wE d = 1) ∧
      (∑ a', star (uY t0 a') * uE a') ≠ 0 ∧
      (∃ ηA', ‖ηA'‖ = 1 ∧ ∀ x0 y0 c0 d0, W ((c0, d0), rExt) ((x0, y0), nA) = ηA' * (φA * uY t0 c0) * vBp d0 * star (ψExt (x0, y0))) ∧
      (∀ x y c d, W ((c, d), rExt) ((x, y), cExt) = ηE * uE c * wE d * star (ψExt (x, y))) := by
  obtain ⟨ηA, ψExt, hηA, hψExt, hWextN⟩ := hExForm
  have huY_self : ∑ c : Qubit, star (uY t0 c) * uY t0 c = 1 := by simpa using uY_orth t0 t0
  have huA_u : ∑ c, star (φA * uY t0 c) * (φA * uY t0 c) = 1 := by
    have h1 : ∑ c, star (φA * uY t0 c) * (φA * uY t0 c) = (φA * star φA) * ∑ c, star (uY t0 c) * uY t0 c := by simp only [Fin.sum_univ_two, star_mul']; ring
    rw [h1, norm_one_mul_star hφA, huY_self, mul_one]
  have hColNotMatch : ∀ (rRef nX : Bus) (φX ηRef : ℂ) (ψRef : Path → ℂ),
      ‖φX‖ = 1 → ‖ηRef‖ = 1 → (∑ p, star (ψRef p) * ψRef p = 1) → RowRayAB4 W rRef →
      (∀ x y c d, W ((c, d), rRef) ((x, y), nX) = ηRef * (φX * uY t0 c) * vBp d * star (ψRef (x, y))) →
      ∀ (cExt : Bus) (ηE : ℂ) (uE wE : Qubit → ℂ), ‖ηE‖ = 1 →
      (∑ c, star (uE c) * uE c = 1) → (∑ d, star (wE d) * wE d = 1) → (∑ d, star (vBp d) * wE d = 0) →
      (∀ x y c d, W ((c, d), rExt) ((x, y), cExt) = ηE * uE c * wE d * star (ψExt (x, y))) →
      cExt ≠ nX := by
    intro rRef nX φX ηRef ψRef hφX hηRef hψRef hRowRef hWref cExt ηE uE wE hηE huE hwE hOrthB hWce hEqC
    subst hEqC
    have hce_nz : mediatorBlock W rExt cExt ≠ 0 := by
      intro h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero huE; obtain ⟨d, hd⟩ := unit_vec_ne_zero hwE
      have hp : ∃ p, ψExt p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψExt
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), rExt) ((x, y), cExt) = 0 at hAt; rw [hWce] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηE) hc) hd) (star_ne_zero.mpr hxy) hAt
    have hRefNZ : mediatorBlock W rRef cExt ≠ 0 := by
      intro h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero huY_self; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
      have hp : ∃ p, ψRef p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψRef
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), rRef) ((x, y), cExt) = 0 at hAt; rw [hWref] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηRef) (mul_ne_zero (norm_one_ne_zero hφX) hc)) hd) (star_ne_zero.mpr hxy) hAt
    have huX_u : ∑ c, star (φX * uY t0 c) * (φX * uY t0 c) = 1 := by
      have h1 : ∑ c, star (φX * uY t0 c) * (φX * uY t0 c) = (φX * star φX) * ∑ c, star (uY t0 c) * uY t0 c := by simp only [Fin.sum_univ_two, star_mul']; ring
      rw [h1, norm_one_mul_star hφX, huY_self, mul_one]
    obtain ⟨vA4, vB4, hvA4, hvB4, hConst⟩ := ab4_row_col_const_ray hAuto hRowRef hRefNZ
    obtain ⟨ηR1, ψR1, hηR1, hψR1, hWR1⟩ := hConst rRef hRowRef hRefNZ
    obtain ⟨ηE2, ψX', hηE2, hψX', hWE2⟩ := hConst rExt hRowE hce_nz
    obtain ⟨⟨γA, hγA, hvA4eq⟩, ⟨γB, hγB, hvB4eq⟩⟩ :
        (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c, vA4 c = γA * (φX * uY t0 c)) ∧
        (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d, vB4 d = γB * vBp d) := by
      have hEq : ∀ x y c d, ηR1 * vA4 c * vB4 d * star (ψR1 (x, y)) = ηRef * (φX * uY t0 c) * vBp d * star (ψRef (x, y)) :=
        fun x y c d => (hWR1 x y c d).symm.trans (hWref x y c d)
      have hProjA : ∀ c1 c2, vA4 c1 * star (vA4 c2) = (φX * uY t0 c1) * star (φX * uY t0 c2) := by
        intro c1 c2
        have hS1 : ∑ p : Path, ∑ d : Qubit, (ηR1 * vA4 c1 * vB4 d * star (ψR1 p)) * star (ηR1 * vA4 c2 * vB4 d * star (ψR1 p)) =
            vA4 c1 * star (vA4 c2) := by
          have h1 : ∀ p : Path, ∑ d : Qubit, (ηR1 * vA4 c1 * vB4 d * star (ψR1 p)) * star (ηR1 * vA4 c2 * vB4 d * star (ψR1 p)) =
              ((ηR1 * star ηR1) * (vA4 c1 * star (vA4 c2)) * (star (ψR1 p) * ψR1 p)) * ∑ d, star (vB4 d) * vB4 d := fun p => by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          simp_rw [h1, hvB4, mul_one, norm_one_mul_star hηR1, one_mul, ← Finset.mul_sum, hψR1, mul_one]
        have hS2 : ∑ p : Path, ∑ d : Qubit, (ηRef * (φX * uY t0 c1) * vBp d * star (ψRef p)) * star (ηRef * (φX * uY t0 c2) * vBp d * star (ψRef p)) =
            (φX * uY t0 c1) * star (φX * uY t0 c2) := by
          have h1 : ∀ p : Path, ∑ d : Qubit, (ηRef * (φX * uY t0 c1) * vBp d * star (ψRef p)) * star (ηRef * (φX * uY t0 c2) * vBp d * star (ψRef p)) =
              ((ηRef * star ηRef) * ((φX * uY t0 c1) * star (φX * uY t0 c2)) * (star (ψRef p) * ψRef p)) * ∑ d, star (vBp d) * vBp d := fun p => by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          simp_rw [h1, hvBp, mul_one, norm_one_mul_star hηRef, one_mul, ← Finset.mul_sum, hψRef, mul_one]
        rw [← hS1, ← hS2]; exact Finset.sum_congr rfl fun ⟨x, y⟩ _ => Finset.sum_congr rfl fun d _ => by rw [hEq x y c1 d, hEq x y c2 d]
      have hProjB : ∀ d1 d2, vB4 d1 * star (vB4 d2) = vBp d1 * star (vBp d2) := by
        intro d1 d2
        have hS1 : ∑ p : Path, ∑ c : Qubit, (ηR1 * vA4 c * vB4 d1 * star (ψR1 p)) * star (ηR1 * vA4 c * vB4 d2 * star (ψR1 p)) =
            vB4 d1 * star (vB4 d2) := by
          have h1 : ∀ p : Path, ∑ c : Qubit, (ηR1 * vA4 c * vB4 d1 * star (ψR1 p)) * star (ηR1 * vA4 c * vB4 d2 * star (ψR1 p)) =
              ((ηR1 * star ηR1) * (vB4 d1 * star (vB4 d2)) * (star (ψR1 p) * ψR1 p)) * ∑ c, star (vA4 c) * vA4 c := fun p => by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          simp_rw [h1, hvA4, mul_one, norm_one_mul_star hηR1, one_mul, ← Finset.mul_sum, hψR1, mul_one]
        have hS2 : ∑ p : Path, ∑ c : Qubit, (ηRef * (φX * uY t0 c) * vBp d1 * star (ψRef p)) * star (ηRef * (φX * uY t0 c) * vBp d2 * star (ψRef p)) =
            vBp d1 * star (vBp d2) := by
          have h1 : ∀ p : Path, ∑ c : Qubit, (ηRef * (φX * uY t0 c) * vBp d1 * star (ψRef p)) * star (ηRef * (φX * uY t0 c) * vBp d2 * star (ψRef p)) =
              ((ηRef * star ηRef) * (vBp d1 * star (vBp d2)) * (star (ψRef p) * ψRef p)) * ∑ c, star (φX * uY t0 c) * (φX * uY t0 c) := fun p => by
            simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          simp_rw [h1, huX_u, mul_one, norm_one_mul_star hηRef, one_mul, ← Finset.mul_sum, hψRef, mul_one]
        rw [← hS1, ← hS2]; exact Finset.sum_congr rfl fun ⟨x, y⟩ _ => Finset.sum_congr rfl fun c _ => by rw [hEq x y c d1, hEq x y c d2]
      exact ⟨unit_vec_eq_smul_of_proj_eq huX_u hvA4 (fun c1 c2 => (hProjA c1 c2).symm),
        unit_vec_eq_smul_of_proj_eq hvBp hvB4 (fun d1 d2 => (hProjB d1 d2).symm)⟩
    let ηX' : ℂ := ηE2 * γA * γB
    have hηX' : ‖ηX'‖ = 1 := by simp [ηX', hηE2, hγA, hγB]
    have hWX' : ∀ x y c d, W ((c, d), rExt) ((x, y), cExt) = ηX' * (φX * uY t0 c) * vBp d * star (ψX' (x, y)) := fun x y c d => by
      rw [hWE2, hvA4eq, hvB4eq]; dsimp only [ηX']; ring
    obtain ⟨⟨φp, hφp, hψp⟩, _⟩ := ab4_row_two_cols_match hRowE hηA hηX' huA_u hvBp hψExt huX_u hvBp hψX' hWextN hWX'
    have hW0 : ∀ x0 y0 c0 d0, W ((c0, d0), rExt) ((x0, y0), cExt) = (ηX' * star φp) * (φX * uY t0 c0) * vBp d0 * star (ψExt (x0, y0)) := fun x0 y0 c0 d0 => by
      rw [hWX', hψp (x0, y0), star_mul']; ring
    obtain ⟨c, hc⟩ := unit_vec_ne_zero huE; have hp : ∃ p, ψExt p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψExt
    obtain ⟨⟨x, y⟩, hxy⟩ := hp
    have hS : ∑ d, star (vBp d) * (ηE * uE c * wE d * star (ψExt (x, y))) =
        ∑ d, star (vBp d) * ((ηX' * star φp) * (φX * uY t0 c) * vBp d * star (ψExt (x, y))) :=
      Finset.sum_congr rfl fun d _ => by rw [← hWce x y c d, hW0 x y c d]
    have hL : ∑ d, star (vBp d) * (ηE * uE c * wE d * star (ψExt (x, y))) = 0 := by
      have h1 : ∑ d, star (vBp d) * (ηE * uE c * wE d * star (ψExt (x, y))) =
          (ηE * uE c * star (ψExt (x, y))) * ∑ d, star (vBp d) * wE d := by simp only [Fin.sum_univ_two]; ring
      rw [h1, hOrthB, mul_zero]
    have hR : ∑ d, star (vBp d) * ((ηX' * star φp) * (φX * uY t0 c) * vBp d * star (ψExt (x, y))) =
        (ηX' * star φp) * (φX * uY t0 c) * star (ψExt (x, y)) := by
      have h1 : ∑ d, star (vBp d) * ((ηX' * star φp) * (φX * uY t0 c) * vBp d * star (ψExt (x, y))) =
          ((ηX' * star φp) * (φX * uY t0 c) * star (ψExt (x, y))) * ∑ d, star (vBp d) * vBp d := by simp only [Fin.sum_univ_two]; ring
      rw [h1, hvBp, mul_one]
    rw [hL, hR] at hS
    have hu0c : φX * uY t0 c = 0 := by
      have h1 : ((ηX' * star φp) * star (ψExt (x, y))) * (φX * uY t0 c) = 0 := by linear_combination -hS
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηX') (star_ne_zero.mpr (norm_one_ne_zero hφp))) (star_ne_zero.mpr hxy))
    obtain ⟨d, hd⟩ := unit_vec_ne_zero hwE
    have hEq := (hWce x y c d).symm.trans (hW0 x y c d); rw [hu0c] at hEq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηE) hc) hd) (star_ne_zero.mpr hxy) (by simpa using hEq)
  have hNotN01 : ∀ (cExt : Bus) (ηE : ℂ) (uE wE : Qubit → ℂ), ‖ηE‖ = 1 →
      (∑ c, star (uE c) * uE c = 1) → (∑ d, star (wE d) * wE d = 1) → (∑ d, star (vBp d) * wE d = 0) →
      (∀ x y c d, W ((c, d), rExt) ((x, y), cExt) = ηE * uE c * wE d * star (ψExt (x, y))) →
      cExt ≠ m ∧ cExt ≠ n0 ∧ cExt ≠ n1 := fun cExt ηE uE wE hηE huE hwE hOrthB hWce => by
    have hce_nz : mediatorBlock W rExt cExt ≠ 0 := by
      intro h0; obtain ⟨c, hc⟩ := unit_vec_ne_zero huE; obtain ⟨d, hd⟩ := unit_vec_ne_zero hwE
      have hp : ∃ p, ψExt p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψExt
      obtain ⟨⟨x, y⟩, hxy⟩ := hp
      have hAt := congrFun (congrFun h0 (c, d)) (x, y); change W ((c, d), rExt) ((x, y), cExt) = 0 at hAt; rw [hWce] at hAt
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηE) hc) hd) (star_ne_zero.mpr hxy) hAt
    exact ⟨fun h => hce_nz (h ▸ hExtM),
      hColNotMatch r1 n0 φ0 ηN01 ψ1 hφ0 hηN01 hψ1 hRow1 hWn0_1 cExt ηE uE wE hηE huE hwE hOrthB hWce,
      hColNotMatch r2 n1 φ1 ηN12 ψ2 hφ1 hηN12 hψ2 hRow2 hWn1_2 cExt ηE uE wE hηE huE hwE hOrthB hWce⟩
  rcases hRowE with ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩ |
      ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩
  · have hIn : ∃ i j, nA = col i j := by by_contra h; push_neg at h; exact hExtN (hSupp nA h)
    obtain ⟨i0, j0, hnAeq⟩ := hIn
    have hUAu : ∀ i, ∑ c, star (UA c i) * UA c i = 1 := fun i => by
      have h := congrFun (congrFun hUAL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUBu : ∀ i j, ∑ d, star (UB' i d j) * UB' i d j = 1 := fun i j => by
      have h := congrFun (congrFun (hUB' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUBorth : ∑ d, star (UB' i0 d j0) * UB' i0 d (1 - j0) = 0 := by
      have h := congrFun (congrFun (hUB' i0).1 j0) (1 - j0)
      have hne : j0 ≠ 1 - j0 := by rcases qubit_cases j0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using h
    obtain ⟨⟨φp, hφp, hψp⟩, _⟩ := ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
      hηA (hζ i0 j0) huA_u hvBp hψExt (hUAu i0) (hUBu i0 j0) hψr hWextN (hWr i0 j0)
    have hMatchU : (∑ a', star (uY t0 a') * UA a' i0) ≠ 0 ∧ (∑ d, star (vBp d) * UB' i0 d (1 - j0) = 0) := by
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huY_self; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp
      have hp : ∃ p, ψExt p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψExt
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hp
      have hEq : ∀ c d, ζ i0 j0 * UA c i0 * UB' i0 d j0 * star (ψr (x0, y0)) =
          ηA * (φA * uY t0 c) * vBp d * star (ψExt (x0, y0)) := fun c d => by
        have h1 := hWr i0 j0 x0 y0 c d; rw [← hnAeq, hWextN] at h1; exact h1.symm
      constructor
      · intro h0
        have hS : ∑ c, star (uY t0 c) * (ζ i0 j0 * UA c i0 * UB' i0 d0 j0 * star (ψr (x0, y0))) =
            ∑ c, star (uY t0 c) * (ηA * (φA * uY t0 c) * vBp d0 * star (ψExt (x0, y0))) :=
          Finset.sum_congr rfl fun c _ => by rw [hEq c d0]
        have hL : ∑ c, star (uY t0 c) * (ζ i0 j0 * UA c i0 * UB' i0 d0 j0 * star (ψr (x0, y0))) = 0 := by
          have h1 : ∑ c, star (uY t0 c) * (ζ i0 j0 * UA c i0 * UB' i0 d0 j0 * star (ψr (x0, y0))) =
              (ζ i0 j0 * UB' i0 d0 j0 * star (ψr (x0, y0))) * ∑ c, star (uY t0 c) * UA c i0 := by simp only [Fin.sum_univ_two]; ring
          rw [h1, h0, mul_zero]
        have hR : ∑ c, star (uY t0 c) * (ηA * (φA * uY t0 c) * vBp d0 * star (ψExt (x0, y0))) =
            ηA * φA * vBp d0 * star (ψExt (x0, y0)) := by
          have h1 : ∑ c, star (uY t0 c) * (ηA * (φA * uY t0 c) * vBp d0 * star (ψExt (x0, y0))) =
              (ηA * φA * vBp d0 * star (ψExt (x0, y0))) * ∑ c, star (uY t0 c) * uY t0 c := by simp only [Fin.sum_univ_two]; ring
          rw [h1, huY_self, mul_one]
        rw [hL, hR] at hS
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηA) (norm_one_ne_zero hφA)) hd0) (star_ne_zero.mpr hxy0) hS.symm
      · have hS : (ηA * (φA * uY t0 c0) * star (ψExt (x0, y0))) * ∑ d, star (UB' i0 d (1 - j0)) * vBp d =
            (ζ i0 j0 * UA c0 i0 * star (ψr (x0, y0))) * ∑ d, star (UB' i0 d (1 - j0)) * UB' i0 d j0 := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          linear_combination -(star (UB' i0 d (1 - j0))) * hEq c0 d
        have hO' : ∑ d, star (UB' i0 d (1 - j0)) * UB' i0 d j0 = 0 := by
          have hs := congrArg star hUBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
        rw [hO', mul_zero] at hS
        have h0 := (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηA) (mul_ne_zero (norm_one_ne_zero hφA) hc0)) (star_ne_zero.mpr hxy0))
        have hs := congrArg star h0; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
    have hWce : ∀ x y c d, W ((c, d), rExt) ((x, y), col i0 (1 - j0)) =
        (ζ i0 (1 - j0) * star φp) * UA c i0 * UB' i0 d (1 - j0) * star (ψExt (x, y)) := fun x y c d => by
      rw [hWr, hψp (x, y), star_mul']; ring
    have hNot := hNotN01 (col i0 (1 - j0)) (ζ i0 (1 - j0) * star φp) (fun c => UA c i0) (fun d => UB' i0 d (1 - j0))
      (by simp [hζ, hφp]) (hUAu i0) (hUBu i0 (1 - j0)) hMatchU.2 hWce
    exact ⟨col i0 (1 - j0), ζ i0 (1 - j0) * star φp, fun c => UA c i0, fun d => UB' i0 d (1 - j0), ψExt,
      hNot.1, hNot.2.1, hNot.2.2, by simp [hζ, hφp], hUAu i0, hUBu i0 (1 - j0), hMatchU.1,
      ⟨ηA, hηA, hWextN⟩, hWce⟩
  · have hIn : ∃ i j, nA = col i j := by
      by_contra h; push_neg at h
      have hs := hSupp nA h
      exact hExtN (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hs)
    obtain ⟨i0, j0, hnAeq⟩ := hIn
    have hUBu : ∀ i, ∑ d, star (UB' d i) * UB' d i = 1 := fun i => by
      have h := congrFun (congrFun hUBL' i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUAu : ∀ i j, ∑ c, star (UA i c j) * UA i c j = 1 := fun i j => by
      have h := congrFun (congrFun (hUA' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
    have hUBorth : ∑ d, star (UB' d i0) * UB' d (1 - i0) = 0 := by
      have h := congrFun (congrFun hUBL' i0) (1 - i0)
      have hne : i0 ≠ 1 - i0 := by rcases qubit_cases i0 with rfl | rfl <;> decide
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hne] using h
    have hψrS : ∑ p : Path, star (ψr (p.2, p.1)) * ψr (p.2, p.1) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψr; exact hψr
    have hWcol : ∀ i j x y c d, W ((c, d), rExt) ((x, y), col i j) = ζ i j * UA i c j * UB' d i * star (ψr (y, x)) := fun i j x y c d => by
      have h := hWr i j y x d c; change W ((c, d), rExt) ((x, y), col i j) = _ at h; linear_combination h
    obtain ⟨⟨φp, hφp, hψp⟩, _⟩ := ab4_row_two_cols_match (Or.inr ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩)
      hηA (hζ i0 j0) huA_u hvBp hψExt (hUAu i0 j0) (hUBu i0) hψrS hWextN (hWcol i0 j0)
    have hBorth : ∑ d, star (vBp d) * UB' d (1 - i0) = 0 := by
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero huY_self
      have hp : ∃ p, ψExt p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψExt
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := hp
      have hEq : ∀ d, ζ i0 j0 * UA i0 c0 j0 * UB' d i0 * star (ψr (y0, x0)) =
          ηA * (φA * uY t0 c0) * vBp d * star (ψExt (x0, y0)) := fun d => by
        have h1 := hWcol i0 j0 x0 y0 c0 d; rw [← hnAeq, hWextN] at h1; exact h1.symm
      have hS : (ηA * (φA * uY t0 c0) * star (ψExt (x0, y0))) * ∑ d, star (UB' d (1 - i0)) * vBp d =
          (ζ i0 j0 * UA i0 c0 j0 * star (ψr (y0, x0))) * ∑ d, star (UB' d (1 - i0)) * UB' d i0 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        linear_combination -(star (UB' d (1 - i0))) * hEq d
      have hO' : ∑ d, star (UB' d (1 - i0)) * UB' d i0 = 0 := by
        have hs := congrArg star hUBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
        rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
      rw [hO', mul_zero] at hS
      have h0 := (mul_eq_zero.mp hS).resolve_left (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηA) (mul_ne_zero (norm_one_ne_zero hφA) hc0)) (star_ne_zero.mpr hxy0))
      have hs := congrArg star h0; simp only [star_sum, star_mul', star_star, star_zero] at hs
      rw [← hs]; refine Finset.sum_congr rfl fun d _ => mul_comm _ _
    have hExJ : ∃ j1 : Qubit, (∑ a', star (uY t0 a') * UA (1 - i0) a' j1) ≠ 0 := by
      by_contra h; push_neg at h
      have h1 : ∑ j1 : Qubit, (∑ a', star (uY t0 a') * UA (1 - i0) a' j1) * star (∑ a', star (uY t0 a') * UA (1 - i0) a' j1) = 1 := by
        have hUR := (hUA' (1 - i0)).2
        have hE : ∀ x y, ∑ j1 : Qubit, UA (1 - i0) x j1 * star (UA (1 - i0) y j1) = if x = y then 1 else 0 := fun x y => by
          have h' := congrFun (congrFun hUR x) y; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h'
        calc _ = ∑ x, ∑ y, star (uY t0 x) * (∑ j1, UA (1 - i0) x j1 * star (UA (1 - i0) y j1)) * uY t0 y := by
              simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          _ = ∑ x, ∑ y, star (uY t0 x) * (if x = y then 1 else 0) * uY t0 y := by simp_rw [hE]
          _ = ∑ x, star (uY t0 x) * uY t0 x := by simp only [Fin.sum_univ_two, ite_true, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_add]
          _ = 1 := huY_self
      simp_rw [h] at h1; simp at h1
    obtain ⟨j1, hj1⟩ := hExJ
    have hWce : ∀ x y c d, W ((c, d), rExt) ((x, y), col (1 - i0) j1) =
        (ζ (1 - i0) j1 * star φp) * UA (1 - i0) c j1 * UB' d (1 - i0) * star (ψExt (x, y)) := fun x y c d => by
      rw [hWcol, hψp (x, y), star_mul']; ring
    have hNot := hNotN01 (col (1 - i0) j1) (ζ (1 - i0) j1 * star φp) (fun c => UA (1 - i0) c j1) (fun d => UB' d (1 - i0))
      (by simp [hζ, hφp]) (hUAu (1 - i0) j1) (hUBu (1 - i0)) hBorth hWce
    exact ⟨col (1 - i0) j1, ζ (1 - i0) j1 * star φp, fun c => UA (1 - i0) c j1, fun d => UB' d (1 - i0), ψExt,
      hNot.1, hNot.2.1, hNot.2.2, by simp [hζ, hφp], hUAu (1 - i0) j1, hUBu (1 - i0), hj1,
      ⟨ηA, hηA, hWextN⟩, hWce⟩

/-- **Engine 3 (`ab4_shared_pair_split_n0_n1_false`):**
If `m` has 4 distinct `RowRayAB4` rows `r1, r2, r3, r4` with `vA(m) = φm • uY t0`, `g` pairs
`{r1, r2} → {k0, k0'}`, and `m` has TWO DISTINCT `|uY t0, vBp⟩` partners:
- `n0 ≠ m` on `{r1, r3}` (missing `r2, r4`, relative sign `-1` on `{r1, r3}`),
- `n1 ≠ m` (`n1 ≠ n0`) on `{r2, r4}` (missing `r1, r3`, relative sign `-1` on `{r2, r4}`),
AND `r3, r4` are NOT paired with `r1, r2`, then `False`!
(Handles `MonoA` via singleton `m`, full `{r3, r4}` pairing via singleton `m`, and two external
`PairA` via `s1 = s0, s2 = 1 - s0` + `L3-MixedExt-V11` Application II!) -/
theorem ab4_shared_pair_split_n0_n1_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    (hAuto : AutoStateRankGe3 W)
    {m n0 n1 r1 r2 r3 r4 k0 k0' : Bus} {s0 t0 : Qubit}
    {z00 z01 z10 z11 φm φ0 φ1 : ℂ} {vB vBp : Qubit → ℂ}
    {η1 η2 η3 η4 ηN01 ηN03 ηN12 ηN14 : ℂ} {ψ1 ψ2 ψ3 ψ4 : Path → ℂ}
    (hmn0 : m ≠ n0) (hmn1 : m ≠ n1) (_hn01 : n0 ≠ n1)
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr14 : r1 ≠ r4) (hr23 : r2 ≠ r3) (hr24 : r2 ≠ r4) (hr34 : r3 ≠ r4)
    (hk0ne : k0 ≠ k0')
    (hz00 : ‖z00‖ = 1) (hz01 : ‖z01‖ = 1) (hφm : ‖φm‖ = 1) (hφ0 : ‖φ0‖ = 1) (hφ1 : ‖φ1‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1) (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBp d = 0)
    (hη1 : ‖η1‖ = 1) (hη2 : ‖η2‖ = 1) (hη3 : ‖η3‖ = 1) (hη4 : ‖η4‖ = 1)
    (hηN01 : ‖ηN01‖ = 1) (hηN03 : ‖ηN03‖ = 1) (hηN12 : ‖ηN12‖ = 1) (hηN14 : ‖ηN14‖ = 1)
    (_hSign0 : η1 * star ηN01 + η3 * star ηN03 = 0)
    (_hSign1 : η2 * star ηN12 + η4 * star ηN14 = 0)
    (hψ1 : ∑ p : Path, star (ψ1 p) * ψ1 p = 1) (hψ2 : ∑ p : Path, star (ψ2 p) * ψ2 p = 1)
    (hψ3 : ∑ p : Path, star (ψ3 p) * ψ3 p = 1) (hψ4 : ∑ p : Path, star (ψ4 p) * ψ4 p = 1)
    (hψ12 : ∑ p : Path, star (ψ1 p) * ψ2 p = 0) (hψ13 : ∑ p : Path, star (ψ1 p) * ψ3 p = 0)
    (hψ14 : ∑ p : Path, star (ψ1 p) * ψ4 p = 0)
    (hψ23 : ∑ p : Path, star (ψ2 p) * ψ3 p = 0) (hψ24 : ∑ p : Path, star (ψ2 p) * ψ4 p = 0)
    (hψ34 : ∑ p : Path, star (ψ3 p) * ψ4 p = 0)
    (hP1 : ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹)
    (hP2 : ∑ x1 : Path, ∑ x2 : Path, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ2 x2 = (4 : ℂ)⁻¹)
    (hP3 : ∑ x1 : Path, ∑ x2 : Path, star (ψ3 x1) * ctx.ω.matrix x1 x2 * ψ3 x2 = (4 : ℂ)⁻¹)
    (hP4 : ∑ x1 : Path, ∑ x2 : Path, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2 = (4 : ℂ)⁻¹)
    (hColG1 : ∀ a c m', g (c, m') (a, r1) = uY s0 c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k0' then z10 * star (uY (1 - t0) a) else 0))
    (hColG2 : ∀ a c m', g (c, m') (a, r2) = uY (1 - s0) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k0' then z11 * star (uY (1 - t0) a) else 0))
    (hRowGk0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRowGk0' : ∀ a c i', g (c, k0') (a, i') ≠ 0 → i' = r1 ∨ i' = r2)
    (hRow1 : RowRayAB4 W r1) (hRow2 : RowRayAB4 W r2) (hRow3 : RowRayAB4 W r3) (hRow4 : RowRayAB4 W r4)
    (hSuppM : ∀ row : Bus, row ≠ r1 → row ≠ r2 → row ≠ r3 → row ≠ r4 → mediatorBlock W row m = 0)
    (hWm1 : ∀ x y c d, W ((c, d), r1) ((x, y), m) = η1 * (φm * uY t0 c) * vB d * star (ψ1 (x, y)))
    (hWm2 : ∀ x y c d, W ((c, d), r2) ((x, y), m) = η2 * (φm * uY t0 c) * vB d * star (ψ2 (x, y)))
    (hWm3 : ∀ x y c d, W ((c, d), r3) ((x, y), m) = η3 * (φm * uY t0 c) * vB d * star (ψ3 (x, y)))
    (hWm4 : ∀ x y c d, W ((c, d), r4) ((x, y), m) = η4 * (φm * uY t0 c) * vB d * star (ψ4 (x, y)))
    (hWn0_1 : ∀ x y c d, W ((c, d), r1) ((x, y), n0) = ηN01 * (φ0 * uY t0 c) * vBp d * star (ψ1 (x, y)))
    (hWn0_3 : ∀ x y c d, W ((c, d), r3) ((x, y), n0) = ηN03 * (φ0 * uY t0 c) * vBp d * star (ψ3 (x, y)))
    (hWn0_2 : mediatorBlock W r2 n0 = 0) (hWn0_4 : mediatorBlock W r4 n0 = 0)
    (hWn1_2 : ∀ x y c d, W ((c, d), r2) ((x, y), n1) = ηN12 * (φ1 * uY t0 c) * vBp d * star (ψ2 (x, y)))
    (hWn1_4 : ∀ x y c d, W ((c, d), r4) ((x, y), n1) = ηN14 * (φ1 * uY t0 c) * vBp d * star (ψ4 (x, y)))
    (hWn1_1 : mediatorBlock W r1 n1 = 0) (hWn1_3 : mediatorBlock W r3 n1 = 0) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
  have huY_self : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY u a = 1 := fun u => by simpa using uY_orth u u
  have huY_orth_ne : ∀ u : Qubit, ∑ a : Qubit, star (uY u a) * uY (1 - u) a = 0 := fun u => by
    have hne : u ≠ 1 - u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth u (1 - u)
  have huY_orth_ne' : ∀ u : Qubit, ∑ a : Qubit, star (uY (1 - u) a) * uY u a = 0 := fun u => by
    have hne : 1 - u ≠ u := by rcases qubit_cases u with rfl | rfl <;> decide
    simpa [hne] using uY_orth (1 - u) u
  have hAdjDot : ∀ (M : CMatrix Path Path) (u v : Path → ℂ), star u ⬝ᵥ Mᴴ.mulVec v = star (M.mulVec u) ⬝ᵥ v := fun M u v => by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  -- Helper: on any row `row` where `m` (`|uY t0, vB⟩`) and `nX` (`|uY t0, vBp⟩`) sit, EVERY other column `q ≠ m, nX` satisfies `⟨uY t0 | W_{row, q}⟩ = 0`!
  have hProjRow : ∀ (row nX : Bus) (φX ηM ηX : ℂ) (ψX : Path → ℂ),
      RowRayAB4 W row → ‖φX‖ = 1 → ‖ηM‖ = 1 → ‖ηX‖ = 1 → (∑ p, star (ψX p) * ψX p = 1) →
      (∀ x y c d, W ((c, d), row) ((x, y), m) = ηM * (φm * uY t0 c) * vB d * star (ψX (x, y))) →
      (∀ x y c d, W ((c, d), row) ((x, y), nX) = ηX * (φX * uY t0 c) * vBp d * star (ψX (x, y))) →
      ∀ q : Bus, q ≠ m → q ≠ nX → ∀ d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), row) ((x, y), q) = 0 := by
    intro row nX φX ηM ηX ψX hRw hφX hηM hηX hψX hWmr hWnr q hqm hqn d x y
    have huM : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = 1 := by
      have h1 : ∑ c, star (φm * uY t0 c) * (φm * uY t0 c) = (φm * star φm) * ∑ c, star (uY t0 c) * uY t0 c := by
        simp only [Fin.sum_univ_two, star_mul']; ring
      rw [h1, norm_one_mul_star hφm, huY_self t0, mul_one]
    have huX : ∑ c, star (φX * uY t0 c) * (φX * uY t0 c) = 1 := by
      have h1 : ∑ c, star (φX * uY t0 c) * (φX * uY t0 c) = (φX * star φX) * ∑ c, star (uY t0 c) * uY t0 c := by
        simp only [Fin.sum_univ_two, star_mul']; ring
      rw [h1, norm_one_mul_star hφX, huY_self t0, mul_one]
    rcases hRw with ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩ |
        ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩
    · by_cases hIn : ∃ i j, q = col i j
      · obtain ⟨i, j, rfl⟩ := hIn
        have hUAu : ∑ c, star (UA c i) * UA c i = 1 := by
          have h := congrFun (congrFun hUAL i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hUBu : ∑ d', star (UB' i d' j) * UB' i d' j = 1 := by
          have h := congrFun (congrFun (hUB' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hO1 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
          hηM (hζ i j) huM hvB hψX hUAu hUBu hψr hWmr (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqm.symm
        have hO2 := (ab4_row_two_cols_match (Or.inl ⟨col, UA, UB', ζ, ψr, hInj, hUAL, hUAR, hUB', hζ, hψr, hSupp, hWr⟩)
          hηX (hζ i j) huX hvBp hψX hUAu hUBu hψr hWnr (fun x0 y0 c0 d0 => hWr i j x0 y0 c0 d0)).2 hqn.symm
        have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA a' i = 0 := by
          by_contra hne
          have hM1 : ∑ a', star (φm * uY t0 a') * UA a' i ≠ 0 := by
            have hEq : ∑ a', star (φm * uY t0 a') * UA a' i = star φm * ∑ a', star (uY t0 a') * UA a' i := by
              simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
          have hN1 : ∑ a', star (φX * uY t0 a') * UA a' i ≠ 0 := by
            have hEq : ∑ a', star (φX * uY t0 a') * UA a' i = star φX * ∑ a', star (uY t0 a') * UA a' i := by
              simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφX)) hne
          obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth ((mul_eq_zero.mp hO1).resolve_left hM1)
          have h3 : γ * ∑ d', star (vBp d') * vBp d' = 0 := by
            rw [Finset.mul_sum]; convert (mul_eq_zero.mp hO2).resolve_left hN1 using 2 with d'; rw [hEq d']; ring
          rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
        have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), row) ((x, y), col i j) =
            (ζ i j * UB' i d j * star (ψr (x, y))) * (∑ a' : Qubit, star (uY t0 a') * UA a' i) := by
          simp_rw [hWr]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
        rw [hPull, hA0, mul_zero]
      · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (a', d)) (x, y)
        rw [hz, mul_zero]
    · by_cases hIn : ∃ i j, q = col i j
      · obtain ⟨i, j, rfl⟩ := hIn
        have hUBu : ∑ d', star (UB' d' i) * UB' d' i = 1 := by
          have h := congrFun (congrFun hUBL' i) i; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hUAu : ∑ c, star (UA i c j) * UA i c j = 1 := by
          have h := congrFun (congrFun (hUA' i).1 j) j; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hψrS : ∑ p : Path, star (ψr (p.2, p.1)) * ψr (p.2, p.1) = 1 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]; rw [Fintype.sum_prod_type] at hψr; exact hψr
        have hWcol : ∀ x0 y0 c0 d0, W ((c0, d0), row) ((x0, y0), col i j) =
            ζ i j * UA i c0 j * UB' d0 i * star (ψr (y0, x0)) := fun x0 y0 c0 d0 => by
          have h := hWr i j y0 x0 d0 c0; change W ((c0, d0), row) ((x0, y0), col i j) = _ at h; linear_combination h
        have hO1 := (ab4_row_two_cols_match (Or.inr ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩)
          hηM (hζ i j) huM hvB hψX hUAu hUBu hψrS hWmr hWcol).2 hqm.symm
        have hO2 := (ab4_row_two_cols_match (Or.inr ⟨col, UB', UA, ζ, ψr, hInj, hUBL', hUBR', hUA', hζ, hψr, hSupp, hWr⟩)
          hηX (hζ i j) huX hvBp hψX hUAu hUBu hψrS hWnr hWcol).2 hqn.symm
        have hA0 : ∑ a' : Qubit, star (uY t0 a') * UA i a' j = 0 := by
          by_contra hne
          have hM1 : ∑ a', star (φm * uY t0 a') * UA i a' j ≠ 0 := by
            have hEq : ∑ a', star (φm * uY t0 a') * UA i a' j = star φm * ∑ a', star (uY t0 a') * UA i a' j := by
              simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφm)) hne
          have hN1 : ∑ a', star (φX * uY t0 a') * UA i a' j ≠ 0 := by
            have hEq : ∑ a', star (φX * uY t0 a') * UA i a' j = star φX * ∑ a', star (uY t0 a') * UA i a' j := by
              simp_rw [star_mul']; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hEq]; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hφX)) hne
          obtain ⟨γ, hγ, hEq⟩ := unit_orth_vec_eq_smul hvB hvBp hUBu hvBorth ((mul_eq_zero.mp hO1).resolve_left hM1)
          have h3 : γ * ∑ d', star (vBp d') * vBp d' = 0 := by
            rw [Finset.mul_sum]; convert (mul_eq_zero.mp hO2).resolve_left hN1 using 2 with d'; rw [hEq d']; ring
          rw [hvBp, mul_one] at h3; exact norm_one_ne_zero hγ h3
        have hPull : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), row) ((x, y), col i j) =
            (ζ i j * UB' d i * star (ψr (y, x))) * (∑ a' : Qubit, star (uY t0 a') * UA i a' j) := by
          simp_rw [hWcol]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
        rw [hPull, hA0, mul_zero]
      · push_neg at hIn; apply Finset.sum_eq_zero; intro a' _
        have hz : W ((a', d), row) ((x, y), q) = 0 := congrFun (congrFun (hSupp q hIn) (d, a')) (y, x)
        rw [hz, mul_zero]
  have hProj1 := hProjRow r1 n0 φ0 η1 ηN01 ψ1 hRow1 hφ0 hη1 hηN01 hψ1 hWm1 hWn0_1
  have hProj2 := hProjRow r2 n1 φ1 η2 ηN12 ψ2 hRow2 hφ1 hη2 hηN12 hψ2 hWm2 hWn1_2
  have hProj3 := hProjRow r3 n0 φ0 η3 ηN03 ψ3 hRow3 hφ0 hη3 hηN03 hψ3 hWm3 hWn0_3
  have hProj4 := hProjRow r4 n1 φ1 η4 ηN14 ψ4 hRow4 hφ1 hη4 hηN14 hψ4 hWm4 hWn1_4
  have hK0_ext0 : ∀ q : Bus, q ≠ m → q ≠ n0 → q ≠ n1 → mediatorBlock W' k0 q = 0 := fun q hqm hqn0 hqn1 => by
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = 0
    rw [hK0, hProj1 q hqm hqn0, hProj2 q hqm hqn1]; ring
  have hK0_m : ∀ c d x y, W' ((c, d), k0) ((x, y), m) =
      uY s0 c * (z00 * η1 * φm * vB d * star (ψ1 (x, y))) +
      uY (1 - s0) c * (z01 * η2 * φm * vB d * star (ψ2 (x, y))) := fun c d x y => by
    change (localLiftA g * W) ((c, d), k0) ((x, y), m) = _; rw [hK0]; simp_rw [hWm1, hWm2]
    have hS1 : ∑ a', star (uY t0 a') * (η1 * (φm * uY t0 a') * vB d * star (ψ1 (x, y))) =
        η1 * φm * vB d * star (ψ1 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η1 * φm * vB d * star (ψ1 (x, y))) * h
    have hS2 : ∑ a', star (uY t0 a') * (η2 * (φm * uY t0 a') * vB d * star (ψ2 (x, y))) =
        η2 * φm * vB d * star (ψ2 (x, y)) := by
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η2 * φm * vB d * star (ψ2 (x, y))) * h
    rw [hS1, hS2]; ring
  have hK0_n0 : ∀ c d x y, W' ((c, d), k0) ((x, y), n0) = uY s0 c * (z00 * ηN01 * φ0 * vBp d * star (ψ1 (x, y))) := fun c d x y => by
    change (localLiftA g * W) ((c, d), k0) ((x, y), n0) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), r2) ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_2 (a', d)) (x, y)
    simp_rw [hz, hWn0_1]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
    have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
    linear_combination (uY s0 c * z00 * ηN01 * φ0 * vBp d * star (ψ1 (x, y))) * h
  have hK0_n1 : ∀ c d x y, W' ((c, d), k0) ((x, y), n1) = uY (1 - s0) c * (z01 * ηN12 * φ1 * vBp d * star (ψ2 (x, y))) := fun c d x y => by
    change (localLiftA g * W) ((c, d), k0) ((x, y), n1) = _; rw [hK0]
    have hz : ∀ a', W ((a', d), r1) ((x, y), n1) = 0 := fun a' => congrFun (congrFun hWn1_1 (a', d)) (x, y)
    simp_rw [hz, hWn1_2]; simp only [mul_zero, Finset.sum_const_zero, zero_add]
    have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
    linear_combination (uY (1 - s0) c * z01 * ηN12 * φ1 * vBp d * star (ψ2 (x, y))) * h
  -- Helper: `W' k0' m = 0` (since `k0'` receives ONLY from `{r1, r2}` via `uY (1 - t0) ⊥ uY t0`)!
  have hK0'_m0 : mediatorBlock W' k0' m = 0 := by
    obtain ⟨_, hK0'⟩ := localLiftA_mul_row_pair g W hk0ne hr12.symm hColG1 hColG2 hRowGk0 hRowGk0'
    ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k0') ((x, y), m) = 0; rw [hK0']; simp_rw [hWm1, hWm2]
    have h1 : ∑ a', star (uY (1 - t0) a') * (η1 * (φm * uY t0 a') * vB d * star (ψ1 (x, y))) = 0 := by
      have hS : ∑ a', star (uY (1 - t0) a') * (η1 * (φm * uY t0 a') * vB d * star (ψ1 (x, y))) =
          (η1 * φm * vB d * star (ψ1 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [hS, huY_orth_ne' t0, mul_zero]
    have h2 : ∑ a', star (uY (1 - t0) a') * (η2 * (φm * uY t0 a') * vB d * star (ψ2 (x, y))) = 0 := by
      have hS : ∑ a', star (uY (1 - t0) a') * (η2 * (φm * uY t0 a') * vB d * star (ψ2 (x, y))) =
          (η2 * φm * vB d * star (ψ2 (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by simp only [Fin.sum_univ_two]; ring
      rw [hS, huY_orth_ne' t0, mul_zero]
    rw [h1, h2]; ring
  -- Helper: any `k ≠ k0` where every feeding row `row ∉ {r1, r2}` satisfies `W_{row, m} = 0 ∨ W_{row, nA} = 0`
  -- has ZERO `(uY u, uY u)` diagonal in `W'_{k, m} * ω * (W'_{k, nA})ᴴ` for EVERY `u : Qubit`!
  have hDiagZero_of_disj : ∀ (nA : Bus) (k : Bus) (u d1 d2 : Qubit), k ≠ k0 →
      (∀ row, (∃ a c, g (c, k) (a, row) ≠ 0) → row ≠ r1 → row ≠ r2 → (mediatorBlock W row m = 0 ∨ mediatorBlock W row nA = 0)) →
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY u a1) *
        (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY u a2 = 0 :=
    fun nA k u d1 d2 hk0 hDisjK =>
      ab4_split_diagZero_of_disj data hg hk0 hColG1 hColG2 hK0'_m0 hDisjK
  -- Step 1: Exclude `IsMonomialCol g r3` and `IsMonomialCol g r4`!
  have hKillMono : ∀ (rX rY nA nB : Bus) (sA : Qubit) (zB φA ηB ηX ηNX : ℂ) (ψA ψB ψX : Path → ℂ),
      rX ≠ r1 → rX ≠ r2 → rX ≠ rY → m ≠ nA →
      ‖zB‖ = 1 → ‖φA‖ = 1 → ‖ηB‖ = 1 → ‖ηX‖ = 1 → ‖ηNX‖ = 1 →
      (∑ p, star (ψB p) * ψB p = 1) → (∑ p, star (ψX p) * ψX p = 1) → (∑ p, star (ψA p) * ψB p = 0) →
      (∑ x1, ∑ x2, star (ψX x1) * ctx.ω.matrix x1 x2 * ψX x2 = (4 : ℂ)⁻¹) →
      (∀ row, row ≠ r1 → row ≠ r2 → row ≠ rX → mediatorBlock W row m = 0 ∨ mediatorBlock W row nA = 0) →
      (∀ c d x y, W' ((c, d), k0) ((x, y), m) = uY sA c * (if sA = s0 then z00 * η1 * φm * vB d * star (ψA (x, y)) else z01 * η2 * φm * vB d * star (ψA (x, y))) +
        uY (1 - sA) c * (zB * ηB * φm * vB d * star (ψB (x, y)))) →
      (∀ c d x y, W' ((c, d), k0) ((x, y), nA) = uY sA c * (if sA = s0 then z00 * ηN01 * φ0 * vBp d * star (ψA (x, y)) else z01 * ηN12 * φ1 * vBp d * star (ψA (x, y)))) →
      (∀ q, q ≠ m → q ≠ nA → q ≠ nB → mediatorBlock W' k0 q = 0) →
      (∀ x y c d, W ((c, d), rX) ((x, y), m) = ηX * (φm * uY t0 c) * vB d * star (ψX (x, y))) →
      (∀ x y c d, W ((c, d), rX) ((x, y), nA) = ηNX * (φA * uY t0 c) * vBp d * star (ψX (x, y))) →
      mediatorBlock W rX nB = 0 →
      ¬ IsMonomialCol g rX := by
    intro rX rY nA nB sA zB φA ηB ηX ηNX ψA ψB ψX hX1 hX2 _ hmnA hzB hφA hηB hηX hηNX
      hψB hψX hψAB hPX hDisjA hK0m' hK0nA hK0ext hWmX hWnAX hWnBX ⟨lX, UX, hUXL, hUXR, hCGX⟩
    have hk0_lX : k0 ≠ lX := by
      intro hEq; subst hEq
      have hnz : g (0, k0) (0, rX) ≠ 0 ∨ g (1, k0) (0, rX) ≠ 0 := by
        by_contra h; push_neg at h
        have h1 := congrFun (congrFun hUXL 0) 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Fin.sum_univ_two] at h1
        have h00 : UX 0 0 = 0 := by simpa [if_pos rfl] using (hCGX 0 0 k0).symm.trans h.1
        have h10 : UX 1 0 = 0 := by simpa [if_pos rfl] using (hCGX 0 1 k0).symm.trans h.2
        simp [h00, h10] at h1
      rcases hnz with h | h <;> (rcases hRowGk0 0 _ rX h with h' | h'; exact hX1 h'; exact hX2 h')
    have hLX : ∀ x y c d q, W' ((c, d), lX) ((x, y), q) = ∑ a', UX c a' * W ((a', d), rX) ((x, y), q) := fun x y c d q => by
      change (localLiftA g * W) ((c, d), lX) ((x, y), q) = _
      rw [localLiftA_mul_apply, Finset.sum_eq_single rX]
      · refine Finset.sum_congr rfl fun a' _ => by rw [hCGX a' c lX, if_pos rfl]
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
        rw [isMonomialCol_row_zero hgUnitR hUXR hCGX a' c r' hr', zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    -- From `(uY (1 - sA), uY (1 - sA))` of `ctx.hAnn W' (matUnit m nA) = 0`: `UX *ᵥ uY t0 = γ • uY sA`!
    have hUX_align : ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ c, UX.mulVec (uY t0) c = γ * uY sA c := by
      have hAnnA := (ctx.hAnn W' hW'mem (matUnit m nA) (data.hB1 m nA hmnA)).1
      rw [partialTraceRight_mul_matUnit] at hAnnA
      obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
      have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
          (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY (1 - sA) a2 = 0 := by
        have h0 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - sA) a1) *
            (∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY (1 - sA) a2 = 0 := by
          rw [hAnnA]; simp
        rw [← h0]
        have hS : ∀ a1 a2, star (uY (1 - sA) a1) *
            (∑ k : Bus, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY (1 - sA) a2 =
            ∑ k : Bus, star (uY (1 - sA) a1) *
              (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k nA)ᴴ) (a1, d1) (a2, d2) * uY (1 - sA) a2 := fun a1 a2 => by
          simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        simp_rw [hS]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_eq_single lX] at hSand
      · have hW'lX_m : ∀ x y c d, W' ((c, d), lX) ((x, y), m) = (ηX * φm) * UX.mulVec (uY t0) c * vB d * star (ψX (x, y)) := fun x y c d => by
          rw [hLX]; simp_rw [hWmX]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hW'lX_n : ∀ x y c d, W' ((c, d), lX) ((x, y), nA) = (ηNX * φA) * UX.mulVec (uY t0) c * vBp d * star (ψX (x, y)) := fun x y c d => by
          rw [hLX]; simp_rw [hWnAX]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have hT : ∀ a1 a2, (mediatorBlock W' lX m * ctx.ω.matrix * (mediatorBlock W' lX nA)ᴴ) (a1, d1) (a2, d2) =
            (4 : ℂ)⁻¹ * ((ηX * φm) * star (ηNX * φA)) * (UX.mulVec (uY t0) a1 * star (UX.mulVec (uY t0) a2)) * (vB d1 * star (vBp d2)) :=
          fun a1 a2 => ab4_rank1_matter_term hPX hW'lX_m hW'lX_n a1 d1 a2 d2
        simp_rw [hT] at hSand
        let α : ℂ := ∑ a1, star (uY (1 - sA) a1) * UX.mulVec (uY t0) a1
        have hSep : ((4 : ℂ)⁻¹ * ((ηX * φm) * star (ηNX * φA)) * (vB d1 * star (vBp d2))) * (α * star α) = 0 := by
          dsimp only [α]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star] at hSand ⊢; linear_combination hSand
        have hα0 : α = 0 := by
          have h1 := (mul_eq_zero.mp hSep).resolve_left
            (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηX) (norm_one_ne_zero hφm))
              (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hηNX) (norm_one_ne_zero hφA))))) (mul_ne_zero hd1 (star_ne_zero.mpr hd2)))
          rcases mul_eq_zero.mp h1 with h | h; exact h; exact star_eq_zero.mp h
        have h1s : (1 : Qubit) - sA ≠ sA := by rcases qubit_cases sA with rfl | rfl <;> decide
        exact unit_orth_vec_eq_smul (huY_self (1 - sA)) (huY_self sA) (unit_mulVec_unit hUXL (huY_self t0))
          (by simpa [h1s] using uY_orth (1 - sA) sA) hα0
      · intro k _ hkl
        by_cases hk0 : k = k0
        · rw [hk0]
          have hK0Z : ∀ a1 a2, (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 nA)ᴴ) (a1, d1) (a2, d2) =
              star (uY sA a2) * (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 *
                star (if sA = s0 then z00 * ηN01 * φ0 * vBp d2 * star (ψA x2) else z01 * ηN12 * φ1 * vBp d2 * star (ψA x2))) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
            have h2 : ∀ p : Path, star (W' ((a2, d2), k0) (p, nA)) =
                star (uY sA a2) * star (if sA = s0 then z00 * ηN01 * φ0 * vBp d2 * star (ψA p) else z01 * ηN12 * φ1 * vBp d2 * star (ψA p)) := fun ⟨x, y⟩ => by
              rw [hK0nA, star_mul']
            simp_rw [h2, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
          simp_rw [hK0Z]
          have hSep : ∑ a1, ∑ a2, star (uY (1 - sA) a1) * (star (uY sA a2) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 *
                star (if sA = s0 then z00 * ηN01 * φ0 * vBp d2 * star (ψA x2) else z01 * ηN12 * φ1 * vBp d2 * star (ψA x2)))) * uY (1 - sA) a2 =
              (∑ a2, star (uY sA a2) * uY (1 - sA) a2) *
              (∑ a1, star (uY (1 - sA) a1) * (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 *
                star (if sA = s0 then z00 * ηN01 * φ0 * vBp d2 * star (ψA x2) else z01 * ηN12 * φ1 * vBp d2 * star (ψA x2)))) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSep, huY_orth_ne sA, zero_mul]
        · refine hDiagZero_of_disj nA k (1 - sA) d1 d2 hk0 fun row ⟨a, c, hnz⟩ h1 h2 => ?_
          have hrX : row ≠ rX := fun h => by subst h; exact hnz (by rw [hCGX a c k, if_neg hkl])
          exact hDisjA row h1 h2 hrX
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    -- Now `⟨ψB | ctx.hAnn W'ᴴ (matUnit k0 lX) | ψX⟩ = 0` has SINGLETON `m` (`nA` misses `ψB`, `nB` misses `lX`)!
    obtain ⟨γ, hγ, hUX_eq⟩ := hUX_align
    have hAdj := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 lX) (data.hB1 k0 lX hk0_lX)).1
    rw [partialTraceRight_mul_matUnit] at hAdj
    have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
    have hAdj' : ∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' lX c = 0 := by
      simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hAdj
    have hSand : ∑ c : Bus, star ψB ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' lX c).mulVec ψX = 0 := by
      have h0 : star ψB ⬝ᵥ (∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' lX c).mulVec ψX = 0 := by
        rw [hAdj', Matrix.zero_mulVec, dotProduct_zero]
      rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
    rw [Finset.sum_eq_single m] at hSand
    · have hV1 : ∀ c d, (mediatorBlock W' k0 m *ᵥ ψB) (c, d) = uY (1 - sA) c * zB * ηB * φm * vB d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hStep : ∀ p : Path, W' ((c, d), k0) (p, m) * ψB p =
            (uY sA c * (if sA = s0 then z00 * η1 * φm * vB d else z01 * η2 * φm * vB d)) * (star (ψA p) * ψB p) +
            (uY (1 - sA) c * zB * ηB * φm * vB d) * (star (ψB p) * ψB p) := fun ⟨x, y⟩ => by
          rw [hK0m']; split_ifs <;> ring
        simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψAB, hψB]; ring
      have hV2 : ∀ c d, (mediatorBlock W' lX m *ᵥ ψX) (c, d) = γ * ηX * φm * uY sA c * vB d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hStep : ∀ p : Path, W' ((c, d), lX) (p, m) * ψX p =
            (γ * ηX * φm * uY sA c * vB d) * (star (ψX p) * ψX p) := fun ⟨x, y⟩ => by
          rw [hLX]; simp_rw [hWmX]
          have hS : ∑ a', UX c a' * (ηX * (φm * uY t0 a') * vB d * star (ψX (x, y))) =
              UX.mulVec (uY t0) c * (ηX * φm * vB d * star (ψX (x, y))) := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          rw [hS, hUX_eq c]; ring
        simp_rw [hStep, ← Finset.mul_sum, hψX]; ring
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot] at hSand
      have hLHS : star (mediatorBlock W' k0 m *ᵥ ψB) ⬝ᵥ ctx.ω.matrix.mulVec (mediatorBlock W' lX m *ᵥ ψX) =
          (star zB * star ηB * γ * ηX * (star φm * φm)) *
            (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (1 - sA) sA).mulVec vB) := by
        have h1 : ∀ a1 d1, star ((mediatorBlock W' k0 m *ᵥ ψB) (a1, d1)) =
            star (uY (1 - sA) a1) * star zB * star ηB * star φm * star (vB d1) := fun a1 d1 => by
          rw [hV1 a1 d1]; simp only [star_mul']
        have h2 : ∀ a1 d1, (ctx.ω.matrix.mulVec (mediatorBlock W' lX m *ᵥ ψX)) (a1, d1) =
            ∑ a2, ∑ d2, ctx.ω.matrix (a1, d1) (a2, d2) * (γ * ηX * φm * uY sA a2 * vB d2) := fun a1 d1 => by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun d2 _ => by rw [hV2 a2 d2]
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, omegaBlockB, h1, h2]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]; ring
      rw [hLHS, mul_comm (star φm) φm, norm_one_mul_star hφm, mul_one] at hSand
      have hd0 : star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix (1 - sA) sA).mulVec vB = 0 :=
        (mul_eq_zero.mp hSand).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hzB)) (star_ne_zero.mpr (norm_one_ne_zero hηB)))
            (norm_one_ne_zero hγ)) (norm_one_ne_zero hηX))
      obtain ⟨d0, hd0'⟩ := unit_vec_ne_zero hvB
      have hPos := typeII_M01_quad_re_pos data (1 - sA) sA (v := vB) (fun h0 => hd0' (congrFun h0 d0))
      rw [hd0, Complex.zero_re] at hPos; linarith
    · intro c _ hcm
      by_cases hcA : c = nA
      · rw [hcA]
        have hL0 : (mediatorBlock W' k0 nA).mulVec ψB = 0 := by
          ext ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
          have hStep : ∀ p : Path, W' ((a, d), k0) (p, nA) * ψB p =
              (uY sA a * (if sA = s0 then z00 * ηN01 * φ0 * vBp d else z01 * ηN12 * φ1 * vBp d)) * (star (ψA p) * ψB p) := fun ⟨x, y⟩ => by
            rw [hK0nA]; split_ifs <;> ring
          simp_rw [hStep, ← Finset.mul_sum, hψAB, mul_zero]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAdjDot, hL0, star_zero, zero_dotProduct]
      · by_cases hcB : c = nB
        · rw [hcB]
          have hz : mediatorBlock W' lX nB = 0 := by
            ext ⟨a, d⟩ ⟨x, y⟩; change W' ((a, d), lX) ((x, y), nB) = 0; rw [hLX]
            apply Finset.sum_eq_zero; intro a' _
            have h := congrFun (congrFun hWnBX (a', d)) (x, y); change W ((a', d), rX) ((x, y), nB) = 0 at h
            rw [h, mul_zero]
          rw [hz, Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero]
        · rw [hK0ext c hcm hcA hcB, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hNotM3 : ¬ IsMonomialCol g r3 :=
    hKillMono r3 r4 n0 n1 s0 z01 φ0 η2 η3 ηN03 ψ1 ψ2 ψ3 hr13.symm hr23.symm hr34 hmn0 hz01 hφ0 hη2 hη3 hηN03
      hψ2 hψ3 hψ12 hP3
      (fun row h1 h2 h3 => by by_cases h4 : row = r4; exact Or.inr (h4 ▸ hWn0_4); exact Or.inl (hSuppM row h1 h2 h3 h4))
      (by simpa using hK0_m) (by simpa using hK0_n0) hK0_ext0 hWm3 hWn0_3 hWn1_3
  have hNotM4 : ¬ IsMonomialCol g r4 := by
    have hψ21 : ∑ p, star (ψ2 p) * ψ1 p = 0 := by
      have hs := congrArg star hψ12; simp only [star_sum, star_mul', star_star, star_zero] at hs
      rw [← hs]; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    have h1s : (1 : Qubit) - (1 - s0) = s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
    have h1s_ne : (1 : Qubit) - s0 ≠ s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
    exact hKillMono r4 r3 n1 n0 (1 - s0) z00 φ1 η1 η4 ηN14 ψ2 ψ1 ψ4 hr14.symm hr24.symm hr34.symm hmn1 hz00 hφ1 hη1 hη4 hηN14
      hψ1 hψ4 hψ21 hP4
      (fun row h1 h2 h4 => by by_cases h3 : row = r3; exact Or.inr (h3 ▸ hWn1_3); exact Or.inl (hSuppM row h1 h2 h3 h4))
      (fun c d x y => by rw [hK0_m, if_neg h1s_ne, h1s]; ring)
      (fun c d x y => by rw [hK0_n1, if_neg h1s_ne])
      (fun q hqm hqn1 hqn0 => hK0_ext0 q hqm hqn0 hqn1) hWm4 hWn1_4 hWn0_4
  -- Step 2: Both `r3` and `r4` are `PairA`! Normalize their `t` axes to `t0`!
  have hNormPair : ∀ (ra rb : Bus) (ka kb : Bus) (sa ta : Qubit) (za0 za1 zb0 zb1 : ℂ),
      ka ≠ kb → ‖za0‖ = 1 → ‖za1‖ = 1 → ‖zb0‖ = 1 → ‖zb1‖ = 1 →
      (∀ a c m', g (c, m') (a, ra) = uY sa c * (if m' = ka then za0 * star (uY ta a) else if m' = kb then za1 * star (uY (1 - ta) a) else 0)) →
      (∀ a c m', g (c, m') (a, rb) = uY (1 - sa) c * (if m' = ka then zb0 * star (uY ta a) else if m' = kb then zb1 * star (uY (1 - ta) a) else 0)) →
      (∀ a c i', g (c, ka) (a, i') ≠ 0 → i' = ra ∨ i' = rb) →
      (∀ a c i', g (c, kb) (a, i') ≠ 0 → i' = ra ∨ i' = rb) →
      ∃ (ka' kb' : Bus) (za0' za1' zb0' zb1' : ℂ),
        ka' ≠ kb' ∧ ‖za0'‖ = 1 ∧ ‖za1'‖ = 1 ∧ ‖zb0'‖ = 1 ∧ ‖zb1'‖ = 1 ∧
        (∀ a c m', g (c, m') (a, ra) = uY sa c * (if m' = ka' then za0' * star (uY t0 a) else if m' = kb' then za1' * star (uY (1 - t0) a) else 0)) ∧
        (∀ a c m', g (c, m') (a, rb) = uY (1 - sa) c * (if m' = ka' then zb0' * star (uY t0 a) else if m' = kb' then zb1' * star (uY (1 - t0) a) else 0)) ∧
        (∀ a c i', g (c, ka') (a, i') ≠ 0 → i' = ra ∨ i' = rb) ∧
        (∀ a c i', g (c, kb') (a, i') ≠ 0 → i' = ra ∨ i' = rb) := by
    intro ra rb ka kb sa ta za0 za1 zb0 zb1 hkab hza0 hza1 hzb0 hzb1 hCa hCb hRa hRb
    by_cases ht : ta = t0
    · subst ht; exact ⟨ka, kb, za0, za1, zb0, zb1, hkab, hza0, hza1, hzb0, hzb1, hCa, hCb, hRa, hRb⟩
    · have ht1 : ta = 1 - t0 := qubit_eq_one_sub_of_ne ht
      have ht2 : 1 - ta = t0 := by rw [ht1]; rcases qubit_cases t0 with rfl | rfl <;> decide
      refine ⟨kb, ka, za1, za0, zb1, zb0, hkab.symm, hza1, hza0, hzb1, hzb0, ?_, ?_, hRb, hRa⟩
      · intro a c m'; rw [hCa, ht2, ht1]
        by_cases h1 : m' = kb
        · rw [if_pos h1, if_neg (h1 ▸ hkab.symm), if_pos h1]
        · by_cases h2 : m' = ka
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      · intro a c m'; rw [hCb, ht2, ht1]
        by_cases h1 : m' = kb
        · rw [if_pos h1, if_neg (h1 ▸ hkab.symm), if_pos h1]
        · by_cases h2 : m' = ka
          · rw [if_pos h2, if_neg h1, if_pos h2]
          · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
  rcases (hgDich r3).resolve_left hNotM3 with
    ⟨r', k1, k1', s1, t1, w00, w10, w01, w11, hr'_ne, hk1ne, hw00, hw10, hw01, hw11,
     _, hCG3, hCG', hRG1, hRG1'⟩
  obtain ⟨k1, k1', w00, w10, w01, w11, hk1ne, hw00, hw10, hw01, hw11, hCG3, hCG', hRG1, hRG1'⟩ :=
    hNormPair r3 r' k1 k1' s1 t1 w00 w10 w01 w11 hk1ne hw00 hw10 hw01 hw11 hCG3 hCG' hRG1 hRG1'
  have hr'_ne1 : r' ≠ r1 := by
    intro hEq
    have hnz : g (0, k1) (0, r1) ≠ 0 := by
      rw [← hEq, hCG' 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _)))
    have hk_in : k1 = k0 ∨ k1 = k0' := by
      by_contra h; push_neg at h; exact hnz (by rw [hColG1 0 0 k1, if_neg h.1, if_neg h.2, mul_zero])
    have hnz3 : g (0, k1) (0, r3) ≠ 0 := by
      rw [hCG3 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hk_in with rfl | rfl
    · rcases hRowGk0 0 0 r3 hnz3 with h | h; exact hr13 h.symm; exact hr23 h.symm
    · rcases hRowGk0' 0 0 r3 hnz3 with h | h; exact hr13 h.symm; exact hr23 h.symm
  have hr'_ne2 : r' ≠ r2 := by
    intro hEq
    have hnz : g (0, k1) (0, r2) ≠ 0 := by
      rw [← hEq, hCG' 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _)))
    have hk_in : k1 = k0 ∨ k1 = k0' := by
      by_contra h; push_neg at h; exact hnz (by rw [hColG2 0 0 k1, if_neg h.1, if_neg h.2, mul_zero])
    have hnz3 : g (0, k1) (0, r3) ≠ 0 := by
      rw [hCG3 0 0 k1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hk_in with rfl | rfl
    · rcases hRowGk0 0 0 r3 hnz3 with h | h; exact hr13 h.symm; exact hr23 h.symm
    · rcases hRowGk0' 0 0 r3 hnz3 with h | h; exact hr13 h.symm; exact hr23 h.symm
  have hk0_k1 : k0 ≠ k1 := by
    intro hEq; subst hEq
    have hnz3 : g (0, k0) (0, r3) ≠ 0 := by
      rw [hCG3 0 0 k0, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowGk0 0 0 r3 hnz3 with h | h; exact hr13 h.symm; exact hr23 h.symm
  obtain ⟨hK1, _⟩ := localLiftA_mul_row_pair g W hk1ne hr'_ne hCG3 hCG' hRG1 hRG1'
  -- Case split: either `r' = r4` (Full `{r3, r4}` pairing → singleton `m` on `⟨ψ1 | S(k0, k1) | ψ4⟩ = 0`!),
  -- OR `r' ≠ r4` (Two external `PairA` → `s1 = s0`, `s2 = 1 - s0` + `L3-MixedExt-V11` Application II!)!
  by_cases hr'4 : r' = r4
  · subst hr'4
    have hAdj := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k1) (data.hB1 k0 k1 hk0_k1)).1
    rw [partialTraceRight_mul_matUnit] at hAdj
    have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
    have hAdj' : ∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c = 0 := by
      simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hAdj
    have hSand : ∑ c : Bus, star ψ1 ⬝ᵥ ((mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ4 = 0 := by
      have h0 : star ψ1 ⬝ᵥ (∑ c : Bus, (mediatorBlock W' k0 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c).mulVec ψ4 = 0 := by
        rw [hAdj', Matrix.zero_mulVec, dotProduct_zero]
      rw [← h0, Matrix.sum_mulVec, dotProduct_sum]
    rw [Finset.sum_eq_single m] at hSand
    · have hV1 : ∀ c d, (mediatorBlock W' k0 m *ᵥ ψ1) (c, d) = uY s0 c * z00 * η1 * φm * vB d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hψ21 : ∑ p, star (ψ2 p) * ψ1 p = 0 := by
          have hs := congrArg star hψ12; simp only [star_sum, star_mul', star_star, star_zero] at hs
          rw [← hs]; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        have hStep : ∀ p : Path, W' ((c, d), k0) (p, m) * ψ1 p =
            (uY s0 c * z00 * η1 * φm * vB d) * (star (ψ1 p) * ψ1 p) +
            (uY (1 - s0) c * z01 * η2 * φm * vB d) * (star (ψ2 p) * ψ1 p) := fun ⟨x, y⟩ => by rw [hK0_m]; ring
        simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψ1, hψ21]; ring
      have hV2 : ∀ c d, (mediatorBlock W' k1 m *ᵥ ψ4) (c, d) = uY (1 - s1) c * w01 * η4 * φm * vB d := fun c d => by
        simp only [Matrix.mulVec, dotProduct, mediatorBlock]
        have hStep : ∀ p : Path, W' ((c, d), k1) (p, m) * ψ4 p =
            (uY s1 c * w00 * η3 * φm * vB d) * (star (ψ3 p) * ψ4 p) +
            (uY (1 - s1) c * w01 * η4 * φm * vB d) * (star (ψ4 p) * ψ4 p) := fun ⟨x, y⟩ => by
          change (localLiftA g * W) ((c, d), k1) ((x, y), m) * ψ4 (x, y) = _; rw [hK1]; simp_rw [hWm3, hWm4]
          have hS3 : ∑ a', star (uY t0 a') * (η3 * (φm * uY t0 a') * vB d * star (ψ3 (x, y))) = η3 * φm * vB d * star (ψ3 (x, y)) := by
            have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η3 * φm * vB d * star (ψ3 (x, y))) * h
          have hS4 : ∑ a', star (uY t0 a') * (η4 * (φm * uY t0 a') * vB d * star (ψ4 (x, y))) = η4 * φm * vB d * star (ψ4 (x, y)) := by
            have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢; linear_combination (η4 * φm * vB d * star (ψ4 (x, y))) * h
          rw [hS3, hS4]; ring
        simp_rw [hStep, Finset.sum_add_distrib, ← Finset.mul_sum, hψ34, hψ4]; ring
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot] at hSand
      have hLHS : star (mediatorBlock W' k0 m *ᵥ ψ1) ⬝ᵥ ctx.ω.matrix.mulVec (mediatorBlock W' k1 m *ᵥ ψ4) =
          (star z00 * star η1 * w01 * η4 * (star φm * φm)) *
            (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s0 (1 - s1)).mulVec vB) := by
        have h1 : ∀ a1 d1, star ((mediatorBlock W' k0 m *ᵥ ψ1) (a1, d1)) =
            star (uY s0 a1) * star z00 * star η1 * star φm * star (vB d1) := fun a1 d1 => by rw [hV1 a1 d1]; simp only [star_mul']
        have h2 : ∀ a1 d1, (ctx.ω.matrix.mulVec (mediatorBlock W' k1 m *ᵥ ψ4)) (a1, d1) =
            ∑ a2, ∑ d2, ctx.ω.matrix (a1, d1) (a2, d2) * (uY (1 - s1) a2 * w01 * η4 * φm * vB d2) := fun a1 d1 => by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun d2 _ => by rw [hV2 a2 d2]
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, omegaBlockB, h1, h2]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]; ring
      rw [hLHS, mul_comm (star φm) φm, norm_one_mul_star hφm, mul_one] at hSand
      have hd0 : star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s0 (1 - s1)).mulVec vB = 0 :=
        (mul_eq_zero.mp hSand).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (star_ne_zero.mpr (norm_one_ne_zero hη1)))
            (norm_one_ne_zero hw01)) (norm_one_ne_zero hη4))
      obtain ⟨d0, hd0'⟩ := unit_vec_ne_zero hvB
      have hPos := typeII_M01_quad_re_pos data s0 (1 - s1) (v := vB) (fun h0 => hd0' (congrFun h0 d0))
      rw [hd0, Complex.zero_re] at hPos; linarith
    · intro c _ hcm
      by_cases hc0 : c = n0
      · rw [hc0]
        have hR0 : (mediatorBlock W' k1 n0).mulVec ψ4 = 0 := by
          ext ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
          have hStep : ∀ p : Path, W' ((a, d), k1) (p, n0) * ψ4 p =
              (uY s1 a * w00 * ηN03 * φ0 * vBp d) * (star (ψ3 p) * ψ4 p) := fun ⟨x, y⟩ => by
            change (localLiftA g * W) ((a, d), k1) ((x, y), n0) * ψ4 (x, y) = _; rw [hK1]
            have hz : ∀ a', W ((a', d), r') ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_4 (a', d)) (x, y)
            simp_rw [hz]; simp_rw [hWn0_3]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
            have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
            linear_combination (uY s1 a * w00 * ηN03 * φ0 * vBp d * star (ψ3 (x, y)) * ψ4 (x, y)) * h
          simp_rw [hStep, ← Finset.mul_sum, hψ34, mul_zero]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR0, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      · by_cases hc1 : c = n1
        · rw [hc1]
          have hL0 : (mediatorBlock W' k0 n1).mulVec ψ1 = 0 := by
            ext ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock, Pi.zero_apply]
            have hψ21 : ∑ p, star (ψ2 p) * ψ1 p = 0 := by
              have hs := congrArg star hψ12; simp only [star_sum, star_mul', star_star, star_zero] at hs
              rw [← hs]; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
            have hStep : ∀ p : Path, W' ((a, d), k0) (p, n1) * ψ1 p =
                (uY (1 - s0) a * z01 * ηN12 * φ1 * vBp d) * (star (ψ2 p) * ψ1 p) := fun ⟨x, y⟩ => by rw [hK0_n1]; ring
            simp_rw [hStep, ← Finset.mul_sum, hψ21, mul_zero]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAdjDot, hL0, star_zero, zero_dotProduct]
        · rw [hK0_ext0 c hcm hc0 hc1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec, dotProduct_zero]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · -- Two external disjoint `PairA` pairs: `{r3, r'} → {k1, k1'}` and `{r4, r''} → {k2, k2'}`!
    rcases (hgDich r4).resolve_left hNotM4 with
      ⟨r'', k2, k2', s2, t2, u00, u10, u01, u11, hr''_ne, hk2ne, hu00, hu10, hu01, hu11,
       _, hCG4, hCG'', hRG2, hRG2'⟩
    obtain ⟨k2, k2', u00, u10, u01, u11, hk2ne, hu00, hu10, hu01, hu11, hCG4, hCG'', hRG2, hRG2'⟩ :=
      hNormPair r4 r'' k2 k2' s2 t2 u00 u10 u01 u11 hk2ne hu00 hu10 hu01 hu11 hCG4 hCG'' hRG2 hRG2'
    have hr''_ne1 : r'' ≠ r1 := by
      intro hEq
      have hnz : g (0, k2) (0, r1) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k0 ∨ k2 = k0' := by
        by_contra h; push_neg at h; exact hnz (by rw [hColG1 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz4 : g (0, k2) (0, r4) ≠ 0 := by
        rw [hCG4 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRowGk0 0 0 r4 hnz4 with h | h; exact hr14 h.symm; exact hr24 h.symm
      · rcases hRowGk0' 0 0 r4 hnz4 with h | h; exact hr14 h.symm; exact hr24 h.symm
    have hr''_ne2 : r'' ≠ r2 := by
      intro hEq
      have hnz : g (0, k2) (0, r2) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k0 ∨ k2 = k0' := by
        by_contra h; push_neg at h; exact hnz (by rw [hColG2 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz4 : g (0, k2) (0, r4) ≠ 0 := by
        rw [hCG4 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRowGk0 0 0 r4 hnz4 with h | h; exact hr14 h.symm; exact hr24 h.symm
      · rcases hRowGk0' 0 0 r4 hnz4 with h | h; exact hr14 h.symm; exact hr24 h.symm
    have hr''_ne3 : r'' ≠ r3 := by
      intro hEq
      have hnz : g (0, k2) (0, r3) ≠ 0 := by
        rw [← hEq, hCG'' 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu01) (star_ne_zero.mpr (uY_ne_zero _ _)))
      have hk_in : k2 = k1 ∨ k2 = k1' := by
        by_contra h; push_neg at h; exact hnz (by rw [hCG3 0 0 k2, if_neg h.1, if_neg h.2, mul_zero])
      have hnz4 : g (0, k2) (0, r4) ≠ 0 := by
        rw [hCG4 0 0 k2, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hk_in with rfl | rfl
      · rcases hRG1 0 0 r4 hnz4 with h | h; exact hr34 h.symm; exact hr'4 h.symm
      · rcases hRG1' 0 0 r4 hnz4 with h | h; exact hr34 h.symm; exact hr'4 h.symm
    have hk0_k2 : k0 ≠ k2 := by
      intro hEq; subst hEq
      have hnz4 : g (0, k0) (0, r4) ≠ 0 := by
        rw [hCG4 0 0 k0, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hRowGk0 0 0 r4 hnz4 with h | h; exact hr14 h.symm; exact hr24 h.symm
    have hk1_k2 : k1 ≠ k2 := by
      intro hEq; subst hEq
      have hnz4 : g (0, k1) (0, r4) ≠ 0 := by
        rw [hCG4 0 0 k1, if_pos rfl]
        exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hu00) (star_ne_zero.mpr (uY_ne_zero _ _)))
      rcases hRG1 0 0 r4 hnz4 with h | h; exact hr34 h.symm; exact hr'4 h.symm
    obtain ⟨hK2, _⟩ := localLiftA_mul_row_pair g W hk2ne hr''_ne hCG4 hCG'' hRG2 hRG2'
    -- Support of `m` in `W'` is `⊆ {k0, k1, k2}`!
    have hSuppW'm : ∀ k : Bus, k ≠ k0 → k ≠ k1 → k ≠ k2 → mediatorBlock W' k m = 0 := by
      intro k hk0 hk1 hk2; ext ⟨c, d⟩ ⟨x, y⟩; change (localLiftA g * W) ((c, d), k) ((x, y), m) = 0
      rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro row _
      have hKillOrth : ∀ (sX : Qubit) (zX ηX : ℂ) (ψX : Path → ℂ),
          (∀ a', g (c, k) (a', row) = uY sX c * (zX * star (uY (1 - t0) a'))) →
          (∀ a', W ((a', d), row) ((x, y), m) = ηX * (φm * uY t0 a') * vB d * star (ψX (x, y))) →
          ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) = 0 := fun sX zX ηX ψX hG hWm' => by
        have hP : ∑ a', g (c, k) (a', row) * W ((a', d), row) ((x, y), m) =
            (uY sX c * zX * ηX * φm * vB d * star (ψX (x, y))) * ∑ a', star (uY (1 - t0) a') * uY t0 a' := by
          simp_rw [hG, hWm']; simp only [Fin.sum_univ_two]; ring
        rw [hP, huY_orth_ne' t0, mul_zero]
      by_cases h1 : row = r1
      · subst h1; by_cases hk' : k = k0'
        · exact hKillOrth s0 z10 η1 ψ1 (fun a' => by rw [hColG1 a' c k, if_neg hk0, if_pos hk']) (fun a' => hWm1 x y a' d)
        · apply Finset.sum_eq_zero; intro a' _; rw [hColG1, if_neg hk0, if_neg hk', mul_zero, zero_mul]
      · by_cases h2 : row = r2
        · subst h2; by_cases hk' : k = k0'
          · exact hKillOrth (1 - s0) z11 η2 ψ2 (fun a' => by rw [hColG2 a' c k, if_neg hk0, if_pos hk']) (fun a' => hWm2 x y a' d)
          · apply Finset.sum_eq_zero; intro a' _; rw [hColG2, if_neg hk0, if_neg hk', mul_zero, zero_mul]
        · by_cases h3 : row = r3
          · subst h3; by_cases hk' : k = k1'
            · exact hKillOrth s1 w10 η3 ψ3 (fun a' => by rw [hCG3 a' c k, if_neg hk1, if_pos hk']) (fun a' => hWm3 x y a' d)
            · apply Finset.sum_eq_zero; intro a' _; rw [hCG3, if_neg hk1, if_neg hk', mul_zero, zero_mul]
          · by_cases h4 : row = r4
            · subst h4; by_cases hk' : k = k2'
              · exact hKillOrth s2 u10 η4 ψ4 (fun a' => by rw [hCG4 a' c k, if_neg hk2, if_pos hk']) (fun a' => hWm4 x y a' d)
              · apply Finset.sum_eq_zero; intro a' _; rw [hCG4, if_neg hk2, if_neg hk', mul_zero, zero_mul]
            · apply Finset.sum_eq_zero; intro a' _
              have h := congrFun (congrFun (hSuppM row h1 h2 h3 h4) (a', d)) (x, y); change W ((a', d), row) ((x, y), m) = 0 at h
              rw [h, mul_zero]
    have hK1_m : ∀ c d x, mediatorBlock W' k1 m (c, d) x = (w00 * η3 * φm) * uY s1 c * vB d * star (ψ3 x) := fun c d ⟨x, y⟩ => by
      change (localLiftA g * W) ((c, d), k1) ((x, y), m) = _; rw [hK1]
      have hz : ∀ a', W ((a', d), r') ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSuppM r' hr'_ne1 hr'_ne2 hr'_ne hr'4) (a', d)) (x, y)
      simp_rw [hz, hWm3]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
      linear_combination (uY s1 c * w00 * η3 * φm * vB d * star (ψ3 (x, y))) * h
    have hK2_m : ∀ c d x, mediatorBlock W' k2 m (c, d) x = (u00 * η4 * φm) * uY s2 c * vB d * star (ψ4 x) := fun c d ⟨x, y⟩ => by
      change (localLiftA g * W) ((c, d), k2) ((x, y), m) = _; rw [hK2]
      have hz : ∀ a', W ((a', d), r'') ((x, y), m) = 0 := fun a' => congrFun (congrFun (hSuppM r'' hr''_ne1 hr''_ne2 hr''_ne3 hr''_ne) (a', d)) (x, y)
      simp_rw [hz, hWm4]; simp only [mul_zero, Finset.sum_const_zero, add_zero]
      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
      linear_combination (uY s2 c * u00 * η4 * φm * vB d * star (ψ4 (x, y))) * h
    -- Prove `s1 = s0` (from `(uY (1-s0), uY (1-s0))` of `ctx.hAnn W' (matUnit m n0) = 0`) and `s2 = 1 - s0` (from `(uY s0, uY s0)` of `(m, n1)`)!
    have hs1_eq : s1 = s0 := by
      by_contra hne; have hs1' : s1 = 1 - s0 := qubit_eq_one_sub_of_ne hne
      have hAnn0 := (ctx.hAnn W' hW'mem (matUnit m n0) (data.hB1 m n0 hmn0)).1
      rw [partialTraceRight_mul_matUnit] at hAnn0
      obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
      have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - s0) a1) *
          (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * uY (1 - s0) a2 = 0 := by
        have h0 : ∑ a1, ∑ a2, star (uY (1 - s0) a1) *
            (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * uY (1 - s0) a2 = 0 := by
          rw [hAnn0]; simp
        rw [← h0]
        have hS : ∀ a1 a2, star (uY (1 - s0) a1) * (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * uY (1 - s0) a2 =
            ∑ k, star (uY (1 - s0) a1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * uY (1 - s0) a2 := fun a1 a2 => by
          simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        simp_rw [hS]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_eq_single k1] at hSand
      · -- On `k1`, `W' k1 m` is purely `uY (1 - s0)` (from `r3`), and `W' k1 n0` has `uY (1 - s0)` from `r3` + `uY s0` from `r'`!
        -- So projecting onto `(uY (1 - s0), uY (1 - s0))` picks up ONLY the `r3` contribution `(1/4) ≠ 0`!
        have hK1_n0_proj : ∀ p : Path, ∑ a2, star (uY (1 - s0) a2) * W' ((a2, d2), k1) (p, n0) =
            w00 * ηN03 * φ0 * vBp d2 * star (ψ3 p) := fun ⟨x, y⟩ => by
          have h1s : (1 : Qubit) - s1 = s0 := by rw [hs1']; rcases qubit_cases s0 with rfl | rfl <;> decide
          have hStep : ∀ a2, W' ((a2, d2), k1) ((x, y), n0) =
              uY (1 - s0) a2 * (w00 * ηN03 * φ0 * vBp d2 * star (ψ3 (x, y))) +
              uY s0 a2 * (w01 * ∑ a', star (uY t0 a') * W ((a', d2), r') ((x, y), n0)) := fun a2 => by
            change (localLiftA g * W) ((a2, d2), k1) ((x, y), n0) = _; rw [hK1, h1s, hs1']; simp_rw [hWn0_3]
            have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
            linear_combination (uY (1 - s0) a2 * w00 * ηN03 * φ0 * vBp d2 * star (ψ3 (x, y))) * h
          simp_rw [hStep]
          have hS : ∑ a2, star (uY (1 - s0) a2) * (uY (1 - s0) a2 * (w00 * ηN03 * φ0 * vBp d2 * star (ψ3 (x, y))) +
              uY s0 a2 * (w01 * ∑ a', star (uY t0 a') * W ((a', d2), r') ((x, y), n0))) =
              (∑ a2, star (uY (1 - s0) a2) * uY (1 - s0) a2) * (w00 * ηN03 * φ0 * vBp d2 * star (ψ3 (x, y))) +
              (∑ a2, star (uY (1 - s0) a2) * uY s0 a2) * (w01 * ∑ a', star (uY t0 a') * W ((a', d2), r') ((x, y), n0)) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hS, huY_self (1 - s0), huY_orth_ne' s0]; ring
        have hK1_m_proj : ∀ p : Path, ∑ a1, star (uY (1 - s0) a1) * W' ((a1, d1), k1) (p, m) =
            w00 * η3 * φm * vB d1 * star (ψ3 p) := fun p => by
          have h1 : ∀ a1, W' ((a1, d1), k1) (p, m) = (w00 * η3 * φm) * uY (1 - s0) a1 * vB d1 * star (ψ3 p) := fun a1 => by
            simpa [hs1'] using hK1_m a1 d1 p
          simp_rw [h1]
          have hS : ∑ a1, star (uY (1 - s0) a1) * ((w00 * η3 * φm) * uY (1 - s0) a1 * vB d1 * star (ψ3 p)) =
              (w00 * η3 * φm * vB d1 * star (ψ3 p)) * ∑ a1, star (uY (1 - s0) a1) * uY (1 - s0) a1 := by
            simp only [Fin.sum_univ_two]; ring
          rw [hS, huY_self (1 - s0), mul_one]
        have hEval : ∑ a1, ∑ a2, star (uY (1 - s0) a1) *
            (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ) (a1, d1) (a2, d2) * uY (1 - s0) a2 =
            (4 : ℂ)⁻¹ * (η3 * star ηN03) * (φm * star φ0) * (vB d1 * star (vBp d2)) := by
          have h1 : ∀ a1 a2, (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ) (a1, d1) (a2, d2) =
              ∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k1) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k1) (x2, n0)) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          simp_rw [h1]
          have hSwap : ∑ a1, ∑ a2, star (uY (1 - s0) a1) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k1) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k1) (x2, n0))) * uY (1 - s0) a2 =
              ∑ x1 : Path, ∑ x2 : Path, (∑ a1, star (uY (1 - s0) a1) * W' ((a1, d1), k1) (x1, m)) * ctx.ω.matrix x1 x2 *
                star (∑ a2, star (uY (1 - s0) a2) * W' ((a2, d2), k1) (x2, n0)) := by
            have hPull : ∀ x1 x2, (∑ a1, star (uY (1 - s0) a1) * W' ((a1, d1), k1) (x1, m)) * ctx.ω.matrix x1 x2 *
                star (∑ a2, star (uY (1 - s0) a2) * W' ((a2, d2), k1) (x2, n0)) =
                ∑ a1, ∑ a2, star (uY (1 - s0) a1) * (W' ((a1, d1), k1) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k1) (x2, n0))) * uY (1 - s0) a2 := fun x1 x2 => by
              simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            simp_rw [hPull]
            calc _ = ∑ a1, ∑ a2, ∑ x1 : Path, ∑ x2 : Path, star (uY (1 - s0) a1) *
                    (W' ((a1, d1), k1) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k1) (x2, n0))) * uY (1 - s0) a2 := by
                  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
              _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
          rw [hSwap]; simp_rw [hK1_m_proj, hK1_n0_proj]
          have hPull : ∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 *
              star (w00 * ηN03 * φ0 * vBp d2 * star (ψ3 x2)) =
              (w00 * star w00) * (η3 * star ηN03) * (φm * star φ0) * (vB d1 * star (vBp d2)) *
                (∑ x1, ∑ x2, star (ψ3 x1) * ctx.ω.matrix x1 x2 * ψ3 x2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hPull, norm_one_mul_star hw00, hP3]; ring
        rw [hEval] at hSand
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη3) (star_ne_zero.mpr (norm_one_ne_zero hηN03))))
          (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφ0)))) (mul_ne_zero hd1 (star_ne_zero.mpr hd2)) hSand
      · intro k _ hk1
        by_cases hk0 : k = k0
        · rw [hk0]
          have hK0Z : ∀ a1 a2, (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) =
              star (uY s0 a2) * (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 *
                star (z00 * ηN01 * φ0 * vBp d2 * star (ψ1 x2))) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
            have h2 : ∀ p : Path, star (W' ((a2, d2), k0) (p, n0)) = star (uY s0 a2) * star (z00 * ηN01 * φ0 * vBp d2 * star (ψ1 p)) := fun ⟨x, y⟩ => by
              rw [hK0_n0, star_mul']
            simp_rw [h2, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
          simp_rw [hK0Z]
          have hSep : ∑ a1, ∑ a2, star (uY (1 - s0) a1) * (star (uY s0 a2) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (z00 * ηN01 * φ0 * vBp d2 * star (ψ1 x2)))) * uY (1 - s0) a2 =
              (∑ a2, star (uY s0 a2) * uY (1 - s0) a2) * (∑ a1, star (uY (1 - s0) a1) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (z00 * ηN01 * φ0 * vBp d2 * star (ψ1 x2)))) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSep, huY_orth_ne s0, zero_mul]
        · by_cases hk2 : k = k2
          · rw [hk2]
            refine hDiagZero_of_disj n0 k2 (1 - s0) d1 d2 hk0_k2.symm fun row ⟨a, c, hnz⟩ _ _ => ?_
            rcases hRG2 a c row hnz with hr | hr
            · rw [hr]; exact Or.inr hWn0_4
            · rw [hr]; exact Or.inl (hSuppM r'' hr''_ne1 hr''_ne2 hr''_ne3 hr''_ne)
          · rw [hSuppW'm k hk0 hk1 hk2, Matrix.zero_mul, Matrix.zero_mul]; simp
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hs2_eq : s2 = 1 - s0 := by
      by_contra hne
      have hs2' : s2 = s0 := by
        rcases qubit_cases s0 with rfl | rfl <;> rcases qubit_cases s2 with rfl | rfl
        · rfl
        · exact (hne (by decide)).elim
        · exact (hne (by decide)).elim
        · rfl
      have hAnn1 := (ctx.hAnn W' hW'mem (matUnit m n1) (data.hB1 m n1 hmn1)).1
      rw [partialTraceRight_mul_matUnit] at hAnn1
      obtain ⟨d1, hd1⟩ := unit_vec_ne_zero hvB; obtain ⟨d2, hd2⟩ := unit_vec_ne_zero hvBp
      have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY s0 a1) *
          (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * uY s0 a2 = 0 := by
        have h0 : ∑ a1, ∑ a2, star (uY s0 a1) *
            (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * uY s0 a2 = 0 := by
          rw [hAnn1]; simp
        rw [← h0]
        have hS : ∀ a1 a2, star (uY s0 a1) * (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * uY s0 a2 =
            ∑ k, star (uY s0 a1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * uY s0 a2 := fun a1 a2 => by
          simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
        simp_rw [hS]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_eq_single k2] at hSand
      · have hK2_n1_proj : ∀ p : Path, ∑ a2, star (uY s0 a2) * W' ((a2, d2), k2) (p, n1) =
            u00 * ηN14 * φ1 * vBp d2 * star (ψ4 p) := fun ⟨x, y⟩ => by
          have hStep : ∀ a2, W' ((a2, d2), k2) ((x, y), n1) =
              uY s0 a2 * (u00 * ηN14 * φ1 * vBp d2 * star (ψ4 (x, y))) +
              uY (1 - s0) a2 * (u01 * ∑ a', star (uY t0 a') * W ((a', d2), r'') ((x, y), n1)) := fun a2 => by
            change (localLiftA g * W) ((a2, d2), k2) ((x, y), n1) = _; rw [hK2, hs2']; simp_rw [hWn1_4]
            have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
            linear_combination (uY s0 a2 * u00 * ηN14 * φ1 * vBp d2 * star (ψ4 (x, y))) * h
          simp_rw [hStep]
          have hS : ∑ a2, star (uY s0 a2) * (uY s0 a2 * (u00 * ηN14 * φ1 * vBp d2 * star (ψ4 (x, y))) +
              uY (1 - s0) a2 * (u01 * ∑ a', star (uY t0 a') * W ((a', d2), r'') ((x, y), n1))) =
              (∑ a2, star (uY s0 a2) * uY s0 a2) * (u00 * ηN14 * φ1 * vBp d2 * star (ψ4 (x, y))) +
              (∑ a2, star (uY s0 a2) * uY (1 - s0) a2) * (u01 * ∑ a', star (uY t0 a') * W ((a', d2), r'') ((x, y), n1)) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hS, huY_self s0, huY_orth_ne s0]; ring
        have hK2_m_proj : ∀ p : Path, ∑ a1, star (uY s0 a1) * W' ((a1, d1), k2) (p, m) =
            u00 * η4 * φm * vB d1 * star (ψ4 p) := fun p => by
          have h1 : ∀ a1, W' ((a1, d1), k2) (p, m) = (u00 * η4 * φm) * uY s0 a1 * vB d1 * star (ψ4 p) := fun a1 => by
            simpa [hs2'] using hK2_m a1 d1 p
          simp_rw [h1]
          have hS : ∑ a1, star (uY s0 a1) * ((u00 * η4 * φm) * uY s0 a1 * vB d1 * star (ψ4 p)) =
              (u00 * η4 * φm * vB d1 * star (ψ4 p)) * ∑ a1, star (uY s0 a1) * uY s0 a1 := by
            simp only [Fin.sum_univ_two]; ring
          rw [hS, huY_self s0, mul_one]
        have hEval : ∑ a1, ∑ a2, star (uY s0 a1) *
            (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n1)ᴴ) (a1, d1) (a2, d2) * uY s0 a2 =
            (4 : ℂ)⁻¹ * (η4 * star ηN14) * (φm * star φ1) * (vB d1 * star (vBp d2)) := by
          have h1 : ∀ a1 a2, (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n1)ᴴ) (a1, d1) (a2, d2) =
              ∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k2) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k2) (x2, n1)) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          simp_rw [h1]
          have hSwap : ∑ a1, ∑ a2, star (uY s0 a1) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k2) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k2) (x2, n1))) * uY s0 a2 =
              ∑ x1 : Path, ∑ x2 : Path, (∑ a1, star (uY s0 a1) * W' ((a1, d1), k2) (x1, m)) * ctx.ω.matrix x1 x2 *
                star (∑ a2, star (uY s0 a2) * W' ((a2, d2), k2) (x2, n1)) := by
            have hPull : ∀ x1 x2, (∑ a1, star (uY s0 a1) * W' ((a1, d1), k2) (x1, m)) * ctx.ω.matrix x1 x2 *
                star (∑ a2, star (uY s0 a2) * W' ((a2, d2), k2) (x2, n1)) =
                ∑ a1, ∑ a2, star (uY s0 a1) * (W' ((a1, d1), k2) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k2) (x2, n1))) * uY s0 a2 := fun x1 x2 => by
              simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            simp_rw [hPull]
            calc _ = ∑ a1, ∑ a2, ∑ x1 : Path, ∑ x2 : Path, star (uY s0 a1) *
                    (W' ((a1, d1), k2) (x1, m) * ctx.ω.matrix x1 x2 * star (W' ((a2, d2), k2) (x2, n1))) * uY s0 a2 := by
                  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
              _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
          rw [hSwap]; simp_rw [hK2_m_proj, hK2_n1_proj]
          have hPull : ∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 *
              star (u00 * ηN14 * φ1 * vBp d2 * star (ψ4 x2)) =
              (u00 * star u00) * (η4 * star ηN14) * (φm * star φ1) * (vB d1 * star (vBp d2)) *
                (∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
          rw [hPull, norm_one_mul_star hu00, hP4]; ring
        rw [hEval] at hSand
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (norm_one_ne_zero hη4) (star_ne_zero.mpr (norm_one_ne_zero hηN14))))
          (mul_ne_zero (norm_one_ne_zero hφm) (star_ne_zero.mpr (norm_one_ne_zero hφ1)))) (mul_ne_zero hd1 (star_ne_zero.mpr hd2)) hSand
      · intro k _ hk2
        by_cases hk0 : k = k0
        · rw [hk0]
          have hK0Z : ∀ a1 a2, (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n1)ᴴ) (a1, d1) (a2, d2) =
              star (uY (1 - s0) a2) * (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 *
                star (z01 * ηN12 * φ1 * vBp d2 * star (ψ2 x2))) := fun a1 a2 => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
            have h2 : ∀ p : Path, star (W' ((a2, d2), k0) (p, n1)) = star (uY (1 - s0) a2) * star (z01 * ηN12 * φ1 * vBp d2 * star (ψ2 p)) := fun ⟨x, y⟩ => by
              rw [hK0_n1, star_mul']
            simp_rw [h2, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
          simp_rw [hK0Z]
          have hSep : ∑ a1, ∑ a2, star (uY s0 a1) * (star (uY (1 - s0) a2) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (z01 * ηN12 * φ1 * vBp d2 * star (ψ2 x2)))) * uY s0 a2 =
              (∑ a2, star (uY (1 - s0) a2) * uY s0 a2) * (∑ a1, star (uY s0 a1) *
              (∑ x1 : Path, ∑ x2 : Path, W' ((a1, d1), k0) (x1, m) * ctx.ω.matrix x1 x2 * star (z01 * ηN12 * φ1 * vBp d2 * star (ψ2 x2)))) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hSep, huY_orth_ne' s0, zero_mul]
        · by_cases hk1 : k = k1
          · rw [hk1]
            refine hDiagZero_of_disj n1 k1 s0 d1 d2 hk0_k1.symm fun row ⟨a, c, hnz⟩ _ _ => ?_
            rcases hRG1 a c row hnz with hr | hr
            · rw [hr]; exact Or.inr hWn1_3
            · rw [hr]; exact Or.inl (hSuppM r' hr'_ne1 hr'_ne2 hr'_ne hr'4)
          · rw [hSuppW'm k hk0 hk1 hk2, Matrix.zero_mul, Matrix.zero_mul]; simp
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    -- Step 3: Apply `L3-MixedExt-V11` Application II (`typeII_l3_mixed_ext_sandwich_kill` with `S_int = {m}`)!
    have hAdjFull : ∑ c : Bus, (mediatorBlock W' k1 c)ᴴ * ctx.ω.matrix * mediatorBlock W' k2 c = 0 := by
      have hA := (ctx.hAnn W'ᴴ hW'adj (matUnit k1 k2) (data.hB1 k1 k2 hk1_k2)).1
      rw [partialTraceRight_mul_matUnit] at hA
      have hBlk : ∀ c k, mediatorBlock W'ᴴ c k = (mediatorBlock W' k c)ᴴ := fun _ _ => by ext p1 p2; rfl
      simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hA
    -- First prove both left & right external annihilation for EVERY `c ∉ {m, n0, n1}`!
    have hExtOther : ∀ c : Bus, c ≠ m → c ≠ n0 → c ≠ n1 →
        (∀ x : Path, star (ctx.ω.matrix.mulVec ψ3) ⬝ᵥ (fun y => star (mediatorBlock W' k1 c x y)) = 0) ∧
        (∀ x : Path, (mediatorBlock W' k2 c).mulVec (ctx.ω.matrix.mulVec ψ4) x = 0) := by
      intro c hcm hc0 hc1
      refine ab4_shared_pair_mixed_ext_ann data hW'mem hcm.symm hk1_k2
        (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hw00) (norm_one_ne_zero hη3)) (norm_one_ne_zero hφm))
        (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hu00) (norm_one_ne_zero hη4)) (norm_one_ne_zero hφm))
        hvB hSuppW'm (hK0_ext0 c hcm hc0 hc1) (by simpa [hs1_eq] using hK1_m) (by simpa [hs2_eq] using hK2_m) ?_ ?_
      · intro c0 d0' ⟨x, y⟩; simp only [mediatorBlock]
        have hF : ∀ a0, W' ((a0, d0'), k1) ((x, y), c) = uY (1 - s0) a0 * (w01 * ∑ a', star (uY t0 a') * W ((a', d0'), r') ((x, y), c)) := fun a0 => by
          change (localLiftA g * W) ((a0, d0'), k1) ((x, y), c) = _; rw [hK1, hs1_eq, hProj3 c hcm hc0]; ring
        simp_rw [hF]
        have hS : ∑ c1, star (uY (1 - s0) c1) * (uY (1 - s0) c1 * (w01 * ∑ a', star (uY t0 a') * W ((a', d0'), r') ((x, y), c))) =
            (∑ c1, star (uY (1 - s0) c1) * uY (1 - s0) c1) * (w01 * ∑ a', star (uY t0 a') * W ((a', d0'), r') ((x, y), c)) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_self (1 - s0), one_mul]
      · intro c0 d0' ⟨x, y⟩; simp only [mediatorBlock]
        have h1s : (1 : Qubit) - s2 = s0 := by rw [hs2_eq]; rcases qubit_cases s0 with rfl | rfl <;> decide
        have hF : ∀ a0, W' ((a0, d0'), k2) ((x, y), c) = uY s0 a0 * (u01 * ∑ a', star (uY t0 a') * W ((a', d0'), r'') ((x, y), c)) := fun a0 => by
          change (localLiftA g * W) ((a0, d0'), k2) ((x, y), c) = _; rw [hK2, h1s, hProj4 c hcm hc1]; ring
        simp_rw [hF]
        have hS : ∑ c1, star (uY s0 c1) * (uY s0 c1 * (u01 * ∑ a', star (uY t0 a') * W ((a', d0'), r'') ((x, y), c))) =
            (∑ c1, star (uY s0 c1) * uY s0 c1) * (u01 * ∑ a', star (uY t0 a') * W ((a', d0'), r'') ((x, y), c)) := by
          simp only [Fin.sum_univ_two]; ring
        rw [hS, huY_self s0, one_mul]
    -- Helper: if a column `nA` (with `vB = vBp`, `vA = φA • uY t0`) is nonzero on an external `RowRayAB4` row `rExt` (where `W_{rExt, m} = 0`),
    -- then `rExt` has a second column `cExt ≠ m, n0, n1` with `⟨uY t0 | vA(cExt)⟩ ≠ 0` sharing the same bra `⟨ψExt|`!
    have hFindExtCol : ∀ (rExt nA : Bus) (φA : ℂ), ‖φA‖ = 1 →
        mediatorBlock W rExt m = 0 → mediatorBlock W rExt nA ≠ 0 →
        RowRayAB4 W rExt →
        (∃ (ηA : ℂ) (ψExt : Path → ℂ), ‖ηA‖ = 1 ∧ (∑ p, star (ψExt p) * ψExt p = 1) ∧
          (∀ x y c d, W ((c, d), rExt) ((x, y), nA) = ηA * (φA * uY t0 c) * vBp d * star (ψExt (x, y)))) →
        ∃ (cExt : Bus) (ηE : ℂ) (uE wE : Qubit → ℂ) (ψExt : Path → ℂ),
          cExt ≠ m ∧ cExt ≠ n0 ∧ cExt ≠ n1 ∧ ‖ηE‖ = 1 ∧
          (∑ c, star (uE c) * uE c = 1) ∧ (∑ d, star (wE d) * wE d = 1) ∧
          (∑ a', star (uY t0 a') * uE a') ≠ 0 ∧
          (∃ ηA', ‖ηA'‖ = 1 ∧ ∀ x0 y0 c0 d0, W ((c0, d0), rExt) ((x0, y0), nA) = ηA' * (φA * uY t0 c0) * vBp d0 * star (ψExt (x0, y0))) ∧
          (∀ x y c d, W ((c, d), rExt) ((x, y), cExt) = ηE * uE c * wE d * star (ψExt (x, y))) :=
      fun rExt nA φA hφA hExtM hExtN hRowE hExForm =>
        ab4_split_find_ext_col hAuto hφ0 hφ1 hφA hηN01 hηN12 hvBp hψ1 hψ2 hRow1 hRow2 hWn0_1 hWn1_2
          hExtM hExtN hRowE hExForm
    -- Helper: PSD bound `‖⟨ψa | ω | ψb⟩‖ ^ 2 ≤ 1 / 16` when `⟨ψa | ω | ψa⟩ = ⟨ψb | ω | ψb⟩ = 1/4`!
    have hOvLeQuarterSq : ∀ (ψa ψb : Path → ℂ),
        (∑ x1, ∑ x2, star (ψa x1) * ctx.ω.matrix x1 x2 * ψa x2 = (4 : ℂ)⁻¹) →
        (∑ x1, ∑ x2, star (ψb x1) * ctx.ω.matrix x1 x2 * ψb x2 = (4 : ℂ)⁻¹) →
        ‖∑ x1, ∑ x2, star (ψa x1) * ctx.ω.matrix x1 x2 * ψb x2‖ ^ 2 ≤ 1 / 16 := by
      intro ψa ψb hPa hPb
      let ov : ℂ := ∑ x1, ∑ x2, star (ψa x1) * ctx.ω.matrix x1 x2 * ψb x2
      have hov_conj : ∑ x1, ∑ x2, star (ψb x1) * ctx.ω.matrix x1 x2 * ψa x2 = star ov := by
        simp only [ov, star_sum, star_mul', star_star]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        have hH := congrFun (congrFun ctx.ω.positive.1.eq x2) x1
        simp only [Matrix.conjTranspose_apply] at hH; rw [← hH]; ring
      let t : ℂ := 4 * star ov
      let v : Path → ℂ := fun p => ψa p - t * ψb p
      have hNonneg : 0 ≤ (star v ⬝ᵥ ctx.ω.matrix.mulVec v).re := (omega_quad_nonneg v).1
      have hExp : star v ⬝ᵥ ctx.ω.matrix.mulVec v =
          (∑ x1, ∑ x2, star (ψa x1) * ctx.ω.matrix x1 x2 * ψa x2) - t * ov - star t * star ov +
          (star t * t) * (∑ x1, ∑ x2, star (ψb x1) * ctx.ω.matrix x1 x2 * ψb x2) := by
        rw [← hov_conj]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, ov, star_sub, star_mul',
          Finset.mul_sum]
        have h1 : ∀ x1, ∑ x2, (star (ψa x1) - star t * star (ψb x1)) * (ctx.ω.matrix x1 x2 * (ψa x2 - t * ψb x2)) =
            (∑ x2, star (ψa x1) * ctx.ω.matrix x1 x2 * ψa x2) - (∑ x2, t * (star (ψa x1) * ctx.ω.matrix x1 x2 * ψb x2)) -
            (∑ x2, star t * (star (ψb x1) * ctx.ω.matrix x1 x2 * ψa x2)) +
            (∑ x2, star t * t * (star (ψb x1) * ctx.ω.matrix x1 x2 * ψb x2)) := fun x1 => by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x2 _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hExp, hPa, hPb] at hNonneg
      have hSq : star ov * ov = ((‖ov‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hVal : (4 : ℂ)⁻¹ - t * ov - star t * star ov + star t * t * (4 : ℂ)⁻¹ = ((4⁻¹ - 4 * ‖ov‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : t * ov = 4 * (star ov * ov) := by dsimp only [t]; ring
        have h2 : star t * star ov = 4 * (star ov * ov) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
        have h3 : star t * t = 16 * (star ov * ov) := by dsimp only [t]; simp only [star_mul', star_star]; norm_num; ring
        rw [h1, h2, h3, hSq]; push_cast; ring
      rw [hVal, Complex.ofReal_re] at hNonneg; linarith
    -- Helper: extract `u1 ∥ u2`, `v1 ∥ v2`, `ψa ∥ ψb` when two rank-1 product formulas agree on a block!
    have hRank1Match : ∀ (u1 v1 u2 v2 : Qubit → ℂ) (ψa ψb : Path → ℂ) (c1 c2 : ℂ),
        ‖c1‖ = 1 → ‖c2‖ = 1 →
        (∑ c, star (u1 c) * u1 c = 1) → (∑ d, star (v1 d) * v1 d = 1) → (∑ p, star (ψa p) * ψa p = 1) →
        (∑ c, star (u2 c) * u2 c = 1) → (∑ d, star (v2 d) * v2 d = 1) → (∑ p, star (ψb p) * ψb p = 1) →
        (∀ x y c d, c1 * u1 c * v1 d * star (ψa (x, y)) = c2 * u2 c * v2 d * star (ψb (x, y))) →
        (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c, u2 c = γA * u1 c) ∧
        (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d, v2 d = γB * v1 d) ∧
        (∃ γP : ℂ, ‖γP‖ = 1 ∧ ∀ p, ψb p = γP * ψa p) := by
      intro u1 v1 u2 v2 ψa ψb c1 c2 hc1 hc2 hu1 hv1 hψa hu2 hv2 hψb hEq
      have hPA : ∀ a1 a2, u1 a1 * star (u1 a2) = u2 a1 * star (u2 a2) := fun a1 a2 => by
        have hS : ∀ (u v : Qubit → ℂ) (ψ : Path → ℂ) (c0 : ℂ), ‖c0‖ = 1 →
            (∑ d, star (v d) * v d = 1) → (∑ p, star (ψ p) * ψ p = 1) →
            ∑ p : Path, ∑ d : Qubit, (c0 * u a1 * v d * star (ψ p)) * star (c0 * u a2 * v d * star (ψ p)) = u a1 * star (u a2) :=
          fun u v ψ c0 hc0 hv hψ => by
            have h1 : ∀ p : Path, ∑ d : Qubit, (c0 * u a1 * v d * star (ψ p)) * star (c0 * u a2 * v d * star (ψ p)) =
                ((c0 * star c0) * (u a1 * star (u a2)) * (star (ψ p) * ψ p)) * ∑ d, star (v d) * v d := fun p => by
              simp only [Fin.sum_univ_two, star_mul', star_star]; ring
            simp_rw [h1, hv, mul_one, norm_one_mul_star hc0, one_mul, ← Finset.mul_sum, hψ, mul_one]
        rw [← hS u1 v1 ψa c1 hc1 hv1 hψa, ← hS u2 v2 ψb c2 hc2 hv2 hψb]
        exact Finset.sum_congr rfl fun ⟨x, y⟩ _ => Finset.sum_congr rfl fun d _ => by rw [hEq x y a1 d, hEq x y a2 d]
      have hPB : ∀ d1 d2, v1 d1 * star (v1 d2) = v2 d1 * star (v2 d2) := fun d1 d2 => by
        have hS : ∀ (u v : Qubit → ℂ) (ψ : Path → ℂ) (c0 : ℂ), ‖c0‖ = 1 →
            (∑ c, star (u c) * u c = 1) → (∑ p, star (ψ p) * ψ p = 1) →
            ∑ p : Path, ∑ c : Qubit, (c0 * u c * v d1 * star (ψ p)) * star (c0 * u c * v d2 * star (ψ p)) = v d1 * star (v d2) :=
          fun u v ψ c0 hc0 hu hψ => by
            have h1 : ∀ p : Path, ∑ c : Qubit, (c0 * u c * v d1 * star (ψ p)) * star (c0 * u c * v d2 * star (ψ p)) =
                ((c0 * star c0) * (v d1 * star (v d2)) * (star (ψ p) * ψ p)) * ∑ c, star (u c) * u c := fun p => by
              simp only [Fin.sum_univ_two, star_mul', star_star]; ring
            simp_rw [h1, hu, mul_one, norm_one_mul_star hc0, one_mul, ← Finset.mul_sum, hψ, mul_one]
        rw [← hS u1 v1 ψa c1 hc1 hu1 hψa, ← hS u2 v2 ψb c2 hc2 hu2 hψb]
        exact Finset.sum_congr rfl fun ⟨x, y⟩ _ => Finset.sum_congr rfl fun c _ => by rw [hEq x y c d1, hEq x y c d2]
      obtain ⟨γA, hγA, huEq⟩ := unit_vec_eq_smul_of_proj_eq hu1 hu2 hPA
      obtain ⟨γB, hγB, hvEq⟩ := unit_vec_eq_smul_of_proj_eq hv1 hv2 hPB
      refine ⟨⟨γA, hγA, huEq⟩, ⟨γB, hγB, hvEq⟩, ?_⟩
      obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hu1; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hv1
      let γP : ℂ := star (c1 * star (c2 * γA * γB))
      have hγP : ‖γP‖ = 1 := by simp [γP, hc1, hc2, hγA, hγB]
      refine ⟨γP, hγP, fun ⟨x, y⟩ => ?_⟩
      have h0 := hEq x y c0 d0; rw [huEq c0, hvEq d0] at h0
      have hFac : (u1 c0 * v1 d0) * (c1 * star (ψa (x, y)) - (c2 * γA * γB) * star (ψb (x, y))) = 0 := by linear_combination h0
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hc0 hd0))
      have h2 : star (ψb (x, y)) = (c1 * star (c2 * γA * γB)) * star (ψa (x, y)) := by
        have hN : ‖c2 * γA * γB‖ = 1 := by simp [hc2, hγA, hγB]
        have hM := norm_one_mul_star hN
        calc star (ψb (x, y)) = ((c2 * γA * γB) * star (c2 * γA * γB)) * star (ψb (x, y)) := by rw [hM, one_mul]
          _ = star (c2 * γA * γB) * ((c2 * γA * γB) * star (ψb (x, y))) := by ring
          _ = star (c2 * γA * γB) * (c1 * star (ψa (x, y))) := by rw [← h1]
          _ = _ := by ring
      have hs := congrArg star h2; simp only [star_star, star_mul'] at hs; simpa [γP, star_mul'] using hs
    have hNoTwoCols : ∀ (r c1 c2 : Bus), RowRayAB4 W r →
        (∀ c : Bus, c ≠ c1 → c ≠ c2 → mediatorBlock W r c = 0) → False := by
      intro r c1 c2 hR hSupp2
      obtain ⟨q0, q1, q2, _, h01, h02, _, h12, _, _, hz0, hz1, hz2, _⟩ := ab4_row_has_four_nonzero_cols hR
      have hIn : ∀ c, mediatorBlock W r c ≠ 0 → c = c1 ∨ c = c2 := fun c hc => by
        by_contra h; push_neg at h; exact hc (hSupp2 c h.1 h.2)
      rcases hIn q0 hz0 with rfl | rfl <;> rcases hIn q1 hz1 with h1' | h1' <;> rcases hIn q2 hz2 with h2' | h2'
      all_goals first | exact h01 h1'.symm | exact h02 h2'.symm | exact h12 (h1'.trans h2'.symm)
    -- Apply `typeII_l3_mixed_ext_sandwich_kill` with `S_int = {m}`!
    refine typeII_l3_mixed_ext_sandwich_kill (ψa := ψ3) (ψb := ψ4) ({m} : Finset Bus) hAdjFull ?_ ?_
    · intro c hc; rw [Finset.mem_singleton] at hc
      by_cases hc0 : c = n0
      · rw [hc0]; right
        -- Right annihilation of `n0` on `k2`: if `W_{r'', n0} = 0` then `W' k2 n0 = 0`; else split on `RowRayAB4 W r''`!
        by_cases hnz : mediatorBlock W r'' n0 = 0
        · intro ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct, mediatorBlock]
          apply Finset.sum_eq_zero; intro ⟨x, y⟩ _
          have hz : W' ((a, d), k2) ((x, y), n0) = 0 := by
            change (localLiftA g * W) ((a, d), k2) ((x, y), n0) = _; rw [hK2]
            have h1 : ∀ a', W ((a', d), r4) ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_4 (a', d)) (x, y)
            have h2 : ∀ a', W ((a', d), r'') ((x, y), n0) = 0 := fun a' => congrFun (congrFun hnz (a', d)) (x, y)
            simp [h1, h2]
          rw [hz, zero_mul]
        · have h1s : (1 : Qubit) - s2 = s0 := by rw [hs2_eq]; rcases qubit_cases s0 with rfl | rfl <;> decide
          by_cases hRowE : RowRayAB4 W r''
          · have hExForm := ab4_split_col_vAB_match hAuto hRow1 hRowE hφ0 hηN01 hvBp hψ1 hWn0_1 hnz
            obtain ⟨cExt, ηE, uE, wE, ψExt, hcmE, hc0E, hc1E, hηE, huE, hwE, hAlignE, hN0Form, hWce⟩ :=
              hFindExtCol r'' n0 φ0 hφ0 (hSuppM r'' hr''_ne1 hr''_ne2 hr''_ne3 hr''_ne) hnz hRowE hExForm
            have hRightE := (hExtOther cExt hcmE hc0E hc1E).2
            have hPsiOrth : ∑ x : Path, star (ψExt x) * ctx.ω.matrix.mulVec ψ4 x = 0 := by
              obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hwE
              have hAt := hRightE (0, d0)
              have hWce' : ∀ x : Path, mediatorBlock W' k2 cExt (0, d0) x =
                  (uY s0 0 * u01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) * star (ψExt x) := fun ⟨x, y⟩ => by
                change (localLiftA g * W) ((0, d0), k2) ((x, y), cExt) = _
                rw [hK2, h1s, hProj4 cExt hcmE hc1E]; simp_rw [hWce]; simp only [Fin.sum_univ_two]; ring
              have hAt' : (uY s0 0 * u01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) *
                  ∑ x : Path, star (ψExt x) * ctx.ω.matrix.mulVec ψ4 x = 0 := by
                rw [Finset.mul_sum]
                calc ∑ x : Path, (uY s0 0 * u01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) * (star (ψExt x) * ctx.ω.matrix.mulVec ψ4 x)
                    = ∑ x : Path, mediatorBlock W' k2 cExt (0, d0) x * ctx.ω.matrix.mulVec ψ4 x :=
                      Finset.sum_congr rfl fun x _ => by rw [hWce' x]; ring
                  _ = 0 := hAt
              exact (mul_eq_zero.mp hAt').resolve_left
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero _ _) (norm_one_ne_zero hu01)) (norm_one_ne_zero hηE)) hAlignE) hd0)
            obtain ⟨ηA', _, hWN0''⟩ := hN0Form
            intro ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct]
            have hWN0' : ∀ x : Path, mediatorBlock W' k2 n0 (a, d) x =
                (uY s0 a * u01 * ηA' * φ0 * vBp d) * star (ψExt x) := fun ⟨x, y⟩ => by
              change (localLiftA g * W) ((a, d), k2) ((x, y), n0) = _; rw [hK2, h1s]
              have hz4 : ∀ a', W ((a', d), r4) ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_4 (a', d)) (x, y)
              simp_rw [hz4, hWN0'']; simp only [mul_zero, Finset.sum_const_zero, zero_add]
              have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
              linear_combination (uY s0 a * u01 * ηA' * φ0 * vBp d * star (ψExt (x, y))) * h
            calc ∑ x : Path, mediatorBlock W' k2 n0 (a, d) x * (ctx.ω.matrix *ᵥ ψ4) x
                = (uY s0 a * u01 * ηA' * φ0 * vBp d) * ∑ x : Path, star (ψExt x) * (ctx.ω.matrix *ᵥ ψ4) x := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hWN0' x, mul_assoc]
              _ = 0 := by rw [hPsiOrth, mul_zero]
          · -- `¬ RowRayAB4 W r''`: `n0` must be `ColHalfMergeA` or `ColHalfMergeB` with `r'' = k0_n`!
            have hN0_1_nz : mediatorBlock W r1 n0 ≠ 0 := by
              intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
              have hp : ∃ p, ψ1 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1
              obtain ⟨⟨x, y⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r1) ((x, y), n0) = 0 at hAt; rw [hWn0_1] at hAt
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN01) (mul_ne_zero (norm_one_ne_zero hφ0) hc')) hd') (star_ne_zero.mpr hxy) hAt
            have hN0_3_nz : mediatorBlock W r3 n0 ≠ 0 := by
              intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
              have hp : ∃ p, ψ3 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ3
              obtain ⟨⟨x, y⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r3) ((x, y), n0) = 0 at hAt; rw [hWn0_3] at hAt
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN03) (mul_ne_zero (norm_one_ne_zero hφ0) hc')) hd') (star_ne_zero.mpr hxy) hAt
            have hu0_u : ∑ c' : Qubit, star (φ0 * uY t0 c') * (φ0 * uY t0 c') = 1 := by
              have h1 : ∑ c', star (φ0 * uY t0 c') * (φ0 * uY t0 c') = (φ0 * star φ0) * ∑ c', star (uY t0 c') * uY t0 c' := by simp only [Fin.sum_univ_two, star_mul']; ring
              rw [h1, norm_one_mul_star hφ0, huY_self t0, mul_one]
            rcases ab4_row_to_colAB4_or_hm hAuto hRow1 hN0_1_nz with hCol0 | hHMA0 | hHMB0
            · exfalso; obtain ⟨r0, _, _, _, _, _, _, _, _, _, _, _, _, _, hS0, _, _, _, _, _, hRow0, _⟩ := hCol0
              have hIn : ∃ i j, r'' = r0 i j := by by_contra h; push_neg at h; exact hnz (hS0 r'' h)
              obtain ⟨i, j, rfl⟩ := hIn; exact hRowE (hRow0 i j)
            · -- `ColHalfMergeA W n0` with `r'' = k0_n`: kill via `(hExtOther mB_n).2` + `V0_nᴴ *ᵥ wA_n = star α • wA_n`!
              obtain ⟨mBn, mA1n, k0n, l0n, l1n, wAn, wApn, vBn, vBpn, vBAn, L0n, V0n,
                η0n, η1n, ηB0n, ηB1n, ηA0n, ηA1n, ψ0n, ψ1n,
                hmBn, hmA1n, hmBA1n, hk0l0n, hk0l1n, hl01n,
                hwAn, hwApn, hwAon, hvBn, hvBpn, hvBon, hvBAn,
                hL0n, hV0Ln, hV0Rn, hη0n, hη1n, hηB0n, hηB1n, hηA0n, hηA1n,
                hψ0n, hψ1n, hψ01n, hL0ψ0n, hL0ψ1n, hRowl0n, hRowl1n,
                hSuppn, hSuppK0n, hWk0m, hWk0B, hWl0m, hWl1m, hWl0B, hWl1B, hWl0A, hWl1A, hSignAn, hLamBn⟩ := hHMA0
              have hr''_eq : r'' = k0n := by
                have hIn : r'' = k0n ∨ r'' = l0n ∨ r'' = l1n := by
                  by_contra h; push_neg at h; exact hnz (hSuppn r'' h.1 h.2.1 h.2.2).1
                rcases hIn with h | h | h
                · exact h
                · exact (hRowE (h ▸ hRowl0n)).elim
                · exact (hRowE (h ▸ hRowl1n)).elim
              have hr1_in : r1 = l0n ∨ r1 = l1n := by
                have hIn : r1 = k0n ∨ r1 = l0n ∨ r1 = l1n := by
                  by_contra h; push_neg at h; exact hN0_1_nz (hSuppn r1 h.1 h.2.1 h.2.2).1
                exact hIn.resolve_left fun h => hNoTwoCols r1 n0 mBn hRow1 (h ▸ hSuppK0n)
              obtain ⟨⟨γA, hγA, hwAn_eq⟩, ⟨γB, hγB, hvBn_eq⟩, _⟩ :
                  (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c', wAn c' = γA * (φ0 * uY t0 c')) ∧
                  (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d', vBn d' = γB * vBp d') ∧
                  (∃ γP : ℂ, ‖γP‖ = 1 ∧ ∀ p, (if r1 = l0n then ψ0n p else ψ1n p) = γP * ψ1 p) := by
                rcases hr1_in with h1eq | h1eq
                · simpa [h1eq] using hRank1Match (fun c' => φ0 * uY t0 c') vBp wAn vBn ψ1 ψ0n ηN01 η0n
                    hηN01 hη0n hu0_u hvBp hψ1 hwAn hvBn hψ0n (fun x y c' d' => (hWn0_1 x y c' d').symm.trans (h1eq ▸ hWl0m x y c' d'))
                · have hne : r1 ≠ l0n := fun h => hl01n (h.symm.trans h1eq)
                  simpa [hne] using hRank1Match (fun c' => φ0 * uY t0 c') vBp wAn vBn ψ1 ψ1n ηN01 η1n
                    hηN01 hη1n hu0_u hvBp hψ1 hwAn hvBn hψ1n (fun x y c' d' => (hWn0_1 x y c' d').symm.trans (h1eq ▸ hWl1m x y c' d'))
              obtain ⟨_, _, _, αn, hαn, _, hV0Hwn, _, _⟩ := colHalfMergeA_L0_omega_rank1 data hW
                hmBn hmA1n hmBA1n hk0l0n hk0l1n hl01n hwAn hwApn hwAon hvBn hvBpn hvBAn hL0n hV0Ln hV0Rn
                hη0n hη1n hηB0n hηB1n hηA0n hηA1n hψ0n hψ1n hψ01n hL0ψ0n hL0ψ1n
                hSuppn hSuppK0n hWk0m hWk0B hWl0m hWl1m hWl0B hWl1B hWl0A hWl1A hSignAn hLamBn
              have hmBn_ne_m : mBn ≠ m := by
                intro hEq; subst hEq
                have hM0 := hSuppM r'' hr''_ne1 hr''_ne2 hr''_ne3 hr''_ne; rw [hr''_eq] at hM0
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBpn
                have hVL_u : (V0n * L0n) * (V0n * L0n)ᴴ = 1 := by
                  calc (V0n * L0n) * (V0n * L0n)ᴴ = V0n * (L0n * L0nᴴ) * V0nᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                    _ = 1 := by rw [hL0n, Matrix.mul_one, hV0Rn]
                have hEx : ∃ p : Path, (V0n * L0n) 0 p ≠ 0 := by
                  by_contra h; push_neg at h
                  have h1 := congrFun (congrFun hVL_u 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
                obtain ⟨⟨x0, y0⟩, hxy0⟩ := hEx
                have hAt := congrFun (congrFun hM0 (0, d0)) (x0, y0); change W ((0, d0), k0n) ((x0, y0), mBn) = 0 at hAt
                rw [hWk0B] at hAt; exact mul_ne_zero hd0 hxy0 hAt
              have hmBn_ne_n1 : mBn ≠ n1 := by
                intro hEq; subst hEq
                have hN1_2_nz : mediatorBlock W r2 mBn ≠ 0 := by
                  intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
                  have hp : ∃ p, ψ2 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ2
                  obtain ⟨⟨x, y⟩, hxy⟩ := hp
                  have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r2) ((x, y), mBn) = 0 at hAt; rw [hWn1_2] at hAt
                  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN12) (mul_ne_zero (norm_one_ne_zero hφ1) hc')) hd') (star_ne_zero.mpr hxy) hAt
                have hr2_in : r2 = l0n ∨ r2 = l1n := by
                  have hIn : r2 = k0n ∨ r2 = l0n ∨ r2 = l1n := by
                    by_contra h; push_neg at h; exact hN1_2_nz (hSuppn r2 h.1 h.2.1 h.2.2).2
                  exact hIn.resolve_left fun h => hNoTwoCols r2 n0 mBn hRow2 (h ▸ hSuppK0n)
                have hu1_u : ∑ c' : Qubit, star (φ1 * uY t0 c') * (φ1 * uY t0 c') = 1 := by
                  have h1 : ∑ c', star (φ1 * uY t0 c') * (φ1 * uY t0 c') = (φ1 * star φ1) * ∑ c', star (uY t0 c') * uY t0 c' := by simp only [Fin.sum_univ_two, star_mul']; ring
                  rw [h1, norm_one_mul_star hφ1, huY_self t0, mul_one]
                obtain ⟨_, ⟨γBp, hγBp, hvBpEq⟩, _⟩ :
                    (∃ γA' : ℂ, ‖γA'‖ = 1 ∧ ∀ c', wAn c' = γA' * (φ1 * uY t0 c')) ∧
                    (∃ γBp : ℂ, ‖γBp‖ = 1 ∧ ∀ d', vBpn d' = γBp * vBp d') ∧
                    (∃ γP' : ℂ, ‖γP'‖ = 1 ∧ ∀ p, (if r2 = l0n then ψ0n p else ψ1n p) = γP' * ψ2 p) := by
                  rcases hr2_in with h2eq | h2eq
                  · simpa [h2eq] using hRank1Match (fun c' => φ1 * uY t0 c') vBp wAn vBpn ψ2 ψ0n ηN12 ηB0n
                      hηN12 hηB0n hu1_u hvBp hψ2 hwAn hvBpn hψ0n (fun x y c' d' => (hWn1_2 x y c' d').symm.trans (h2eq ▸ hWl0B x y c' d'))
                  · have hne : r2 ≠ l0n := fun h => hl01n (h.symm.trans h2eq)
                    simpa [hne] using hRank1Match (fun c' => φ1 * uY t0 c') vBp wAn vBpn ψ2 ψ1n ηN12 ηB1n
                      hηN12 hηB1n hu1_u hvBp hψ2 hwAn hvBpn hψ1n (fun x y c' d' => (hWn1_2 x y c' d').symm.trans (h2eq ▸ hWl1B x y c' d'))
                have hO : ∑ d', star (vBn d') * vBpn d' = star γB * γBp := by
                  calc ∑ d', star (vBn d') * vBpn d' = (star γB * γBp) * ∑ d', star (vBp d') * vBp d' := by
                        simp_rw [hvBn_eq, hvBpEq]; simp only [Fin.sum_univ_two, star_mul']; ring
                    _ = star γB * γBp := by rw [hvBp, mul_one]
                rw [hvBon] at hO; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hγB)) (norm_one_ne_zero hγBp) hO.symm
              have hRightB := (hExtOther mBn hmBn_ne_m hmBn hmBn_ne_n1).2
              -- Relate `⟨uY t0 | (V0n * L0n) p⟩ = αn * ⟨uY t0 | L0n p⟩` via `V0nᴴ *ᵥ wAn = star αn • wAn`!
              have hVL_rel : ∀ p : Path, ∑ a', star (uY t0 a') * (V0n * L0n) a' p = αn * ∑ a', star (uY t0 a') * L0n a' p := by
                intro p
                have hS : ∀ (M : CMatrix Qubit Path), ∑ a', star (wAn a') * M a' p = star (γA * φ0) * ∑ a', star (uY t0 a') * M a' p := fun M => by
                  simp_rw [hwAn_eq]; simp only [Fin.sum_univ_two, star_mul']; ring
                have h1 : ∑ a', star (wAn a') * (V0n * L0n) a' p = αn * ∑ a', star (wAn a') * L0n a' p := by
                  calc ∑ a', star (wAn a') * (V0n * L0n) a' p
                      = ∑ b', star (V0nᴴ.mulVec wAn b') * L0n b' p := by
                        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                          Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                    _ = ∑ b', star (star αn * wAn b') * L0n b' p := by simp_rw [hV0Hwn]
                    _ = αn * ∑ b', star (wAn b') * L0n b' p := by simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                rw [hS (V0n * L0n), hS L0n] at h1
                have hFac : star (γA * φ0) * ((∑ a', star (uY t0 a') * (V0n * L0n) a' p) - αn * ∑ a', star (uY t0 a') * L0n a' p) = 0 := by linear_combination h1
                exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hγA) (norm_one_ne_zero hφ0))))
              have hL0ω : ∑ p : Path, (∑ a', star (uY t0 a') * L0n a' p) * (ctx.ω.matrix *ᵥ ψ4) p = 0 := by
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBpn
                have hAt := hRightB (0, d0)
                have hW'B : ∀ p : Path, mediatorBlock W' k2 mBn (0, d0) p =
                    (uY s0 0 * u01 * αn * vBpn d0) * ∑ a', star (uY t0 a') * L0n a' p := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((0, d0), k2) ((x, y), mBn) = _
                  rw [hK2, h1s, hProj4 mBn hmBn_ne_m hmBn_ne_n1, hr''_eq]; simp_rw [hWk0B]
                  have hPull : ∑ a', star (uY t0 a') * (vBpn d0 * (V0n * L0n) a' (x, y)) =
                      vBpn d0 * ∑ a', star (uY t0 a') * (V0n * L0n) a' (x, y) := by simp only [Fin.sum_univ_two]; ring
                  rw [hPull, hVL_rel (x, y)]; ring
                have hAt' : (uY s0 0 * u01 * αn * vBpn d0) *
                    ∑ p : Path, (∑ a', star (uY t0 a') * L0n a' p) * (ctx.ω.matrix *ᵥ ψ4) p = 0 := by
                  rw [Finset.mul_sum]
                  calc _ = ∑ p : Path, mediatorBlock W' k2 mBn (0, d0) p * (ctx.ω.matrix *ᵥ ψ4) p :=
                        Finset.sum_congr rfl fun p _ => by rw [hW'B p]; ring
                    _ = 0 := hAt
                exact (mul_eq_zero.mp hAt').resolve_left
                  (mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero _ _) (norm_one_ne_zero hu01)) (norm_one_ne_zero hαn)) hd0)
              intro ⟨a, d⟩; simp only [Matrix.mulVec, dotProduct]
              have hW'N0 : ∀ p : Path, mediatorBlock W' k2 n0 (a, d) p =
                  (uY s0 a * u01 * vBn d) * ∑ a', star (uY t0 a') * L0n a' p := fun ⟨x, y⟩ => by
                change (localLiftA g * W) ((a, d), k2) ((x, y), n0) = _; rw [hK2, h1s, hr''_eq]
                have hz4 : ∀ a', W ((a', d), r4) ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_4 (a', d)) (x, y)
                simp_rw [hz4, hWk0m]; simp only [mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]; ring
              calc ∑ p : Path, mediatorBlock W' k2 n0 (a, d) p * (ctx.ω.matrix *ᵥ ψ4) p
                  = (uY s0 a * u01 * vBn d) * ∑ p : Path, (∑ a', star (uY t0 a') * L0n a' p) * (ctx.ω.matrix *ᵥ ψ4) p := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hW'N0 p, mul_assoc]
                _ = 0 := by rw [hL0ω, mul_zero]
            · -- `ColHalfMergeB W n0` with `r'' = k0_n`: direct `1/8 ≤ 1/16` contradiction from `fwd mat (m, n0) = 0` on `W'`!
              exfalso
              obtain ⟨mAn, mB1n, k0n, l0n, l1n, wBn, wBpn, vAn, vApn, vABn, R0n, U0n,
                η0n, η1n, ηA0n, ηA1n, ηB0n, ηB1n, ψ0n, ψ1n,
                hmAn, hmB1n, hmAB1n, hk0l0n, hk0l1n, hl01n,
                hwBn, hwBpn, hwBon, hvAn, hvApn, hvAon, hvABn,
                hR0n, hU0Ln, hU0Rn, hη0n, hη1n, hηA0n, hηA1n, hηB0n, hηB1n,
                hψ0n, hψ1n, hψ01n, hR0ψ0n, hR0ψ1n, hRowl0n, hRowl1n,
                hSuppn, hSuppK0n, hWk0m, hWk0A, hWl0m, hWl1m, hWl0A, hWl1A, hWl0B, hWl1B, hSignBn, hLamAn⟩ := hHMB0
              have hr''_eq : r'' = k0n := by
                have hIn : r'' = k0n ∨ r'' = l0n ∨ r'' = l1n := by
                  by_contra h; push_neg at h
                  have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r'' h.1 h.2.1 h.2.2).1
                  rw [swapWholeMatrix_involutive] at hz; exact hnz hz
                rcases hIn with h | h | h
                · exact h
                · exact (hRowE (rowRayAB4_swap.mp (h ▸ hRowl0n))).elim
                · exact (hRowE (rowRayAB4_swap.mp (h ▸ hRowl1n))).elim
              have hNoTwoSw : ∀ r, RowRayAB4 W r → r ≠ k0n := fun r hRr hEq =>
                hNoTwoCols r n0 mAn hRr fun q h1 h2 => by
                  have hz := mediatorBlock_swapWholeMatrix_zero (hSuppK0n q h1 h2)
                  simpa [swapWholeMatrix_involutive, hEq] using hz
              have hr1_in : r1 = l0n ∨ r1 = l1n := by
                have hIn : r1 = k0n ∨ r1 = l0n ∨ r1 = l1n := by
                  by_contra h; push_neg at h
                  have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r1 h.1 h.2.1 h.2.2).1
                  rw [swapWholeMatrix_involutive] at hz; exact hN0_1_nz hz
                exact hIn.resolve_left (hNoTwoSw r1 hRow1)
              have hr3_in : r3 = l0n ∨ r3 = l1n := by
                have hIn : r3 = k0n ∨ r3 = l0n ∨ r3 = l1n := by
                  by_contra h; push_neg at h
                  have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r3 h.1 h.2.1 h.2.2).1
                  rw [swapWholeMatrix_involutive] at hz; exact hN0_3_nz hz
                exact hIn.resolve_left (hNoTwoSw r3 hRow3)
              let R0s : CMatrix Qubit Path := fun d p => R0n d p.swap
              have hR0s_u : R0s * R0sᴴ = 1 := by
                ext d1 d2; simp only [R0s, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
                have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d1 p * star (R0n d2 p))
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hSw.trans (congrFun (congrFun hR0n d1) d2)
              have hWswap : swapWholeMatrix W ∈ ctx.swap.G := by simpa [QuantumContext.swap, swapWholeMatrix_involutive] using hW
              have hR0ω_sw := (colHalfMergeA_L0_omega_rank1 data.swap hWswap
                hmAn hmB1n hmAB1n hk0l0n hk0l1n hl01n hwBn hwBpn hwBon hvAn hvApn hvABn hR0n hU0Ln hU0Rn
                hη0n hη1n hηA0n hηA1n hηB0n hηB1n hψ0n hψ1n hψ01n hR0ψ0n hR0ψ1n
                hSuppn hSuppK0n hWk0m hWk0A hWl0m hWl1m hWl0A hWl1A hWl0B hWl1B hSignBn hLamAn).2.2.1
              have hR0s_ω : R0s * ctx.ω.matrix * R0sᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wBn (star wBn) := by
                rw [← hR0ω_sw]; ext d1 d2
                have hSwM : ∀ p1 p2 : Path, ctx.swap.ω.matrix p1 p2 = ctx.ω.matrix p1.swap p2.swap := fun _ _ => rfl
                simp only [R0s, Matrix.mul_apply, Matrix.conjTranspose_apply, hSwM]
                have h1 : ∀ p2 : Path, ∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2 * star (R0n d2 p2.swap) =
                    ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap) := fun p2 => by
                  simpa using Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p1 : Path => R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap))
                calc ∑ p2 : Path, (∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2) * star (R0n d2 p2.swap)
                    = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2 * star (R0n d2 p2.swap) :=
                      Finset.sum_congr rfl fun p2 _ => Finset.sum_mul ..
                  _ = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap) :=
                      Finset.sum_congr rfl fun p2 _ => h1 p2
                  _ = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2.swap * star (R0n d2 p2) := by
                      simpa using Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p2 : Path => ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2.swap * star (R0n d2 p2))
                  _ = _ := Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul ..).symm
              have hψ0s : ∑ p : Path, star (ψ0n p.swap) * ψ0n p.swap = 1 := by
                simpa using (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ0n p) * ψ0n p)).trans hψ0n
              have hψ1s : ∑ p : Path, star (ψ1n p.swap) * ψ1n p.swap = 1 := by
                simpa using (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ1n p) * ψ1n p)).trans hψ1n
              have hWls0 : ∀ x y c' d', W ((c', d'), l0n) ((x, y), n0) = η0n * vAn c' * wBn d' * star (ψ0n (y, x)) := fun x y c' d' => by
                have h := hWl0m y x d' c'; change W ((c', d'), l0n) ((x, y), n0) = _ at h; linear_combination h
              have hWls1 : ∀ x y c' d', W ((c', d'), l1n) ((x, y), n0) = η1n * vAn c' * wBn d' * star (ψ1n (y, x)) := fun x y c' d' => by
                have h := hWl1m y x d' c'; change W ((c', d'), l1n) ((x, y), n0) = _ at h; linear_combination h
              have hR0sψ : ∀ (ψt : Path → ℂ) (rowt : Bus) (ηt : ℂ), ‖ηt‖ = 1 → (∑ p, star (ψt p) * ψt p = 1) →
                  (rowt = l0n ∨ rowt = l1n) →
                  (∀ x y c' d', W ((c', d'), rowt) ((x, y), n0) = ηt * (φ0 * uY t0 c') * vBp d' * star (ψt (x, y))) →
                  (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c', vAn c' = γA * (φ0 * uY t0 c')) ∧
                  (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d', wBn d' = γB * vBp d') ∧
                  R0s.mulVec ψt = 0 := by
                intro ψt rowt ηt hηt hψt hIn hWt
                rcases hIn with rfl | rfl
                · obtain ⟨hA, hB, ⟨γP, hγP, hPeq⟩⟩ := hRank1Match (fun c' => φ0 * uY t0 c') vBp vAn wBn ψt (fun p => ψ0n p.swap) ηt η0n
                    hηt hη0n hu0_u hvBp hψt hvAn hwBn hψ0s (fun x y c' d' => (hWt x y c' d').symm.trans (hWls0 x y c' d'))
                  refine ⟨hA, hB, ?_⟩; ext d
                  have h1 : R0s.mulVec (fun p => ψ0n p.swap) d = 0 := by
                    simp only [R0s, Matrix.mulVec, dotProduct]
                    have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d p * ψ0n p)
                    simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ0n d)
                  have h2 : R0s.mulVec (fun p => ψ0n p.swap) d = γP * R0s.mulVec ψt d := by
                    simp only [Matrix.mulVec, dotProduct, hPeq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  rw [h2] at h1; exact (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hγP)
                · obtain ⟨hA, hB, ⟨γP, hγP, hPeq⟩⟩ := hRank1Match (fun c' => φ0 * uY t0 c') vBp vAn wBn ψt (fun p => ψ1n p.swap) ηt η1n
                    hηt hη1n hu0_u hvBp hψt hvAn hwBn hψ1s (fun x y c' d' => (hWt x y c' d').symm.trans (hWls1 x y c' d'))
                  refine ⟨hA, hB, ?_⟩; ext d
                  have h1 : R0s.mulVec (fun p => ψ1n p.swap) d = 0 := by
                    simp only [R0s, Matrix.mulVec, dotProduct]
                    have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d p * ψ1n p)
                    simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ1n d)
                  have h2 : R0s.mulVec (fun p => ψ1n p.swap) d = γP * R0s.mulVec ψt d := by
                    simp only [Matrix.mulVec, dotProduct, hPeq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  rw [h2] at h1; exact (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hγP)
              obtain ⟨⟨γA, hγA, hvAn_eq⟩, ⟨γB, hγB, hwBn_eq⟩, hR0sψ1⟩ := hR0sψ ψ1 r1 ηN01 hηN01 hψ1 hr1_in hWn0_1
              obtain ⟨_, _, hR0sψ3⟩ := hR0sψ ψ3 r3 ηN03 hηN03 hψ3 hr3_in hWn0_3
              have hNorm18 := colHalfMergeB_R0_omega_norm_sq hψ1 hψ2 hψ3 hψ4 hψ12 hψ13 hψ14 hψ23 hψ24 hψ34
                hP2 hP4 hwBn hR0s_u hR0sψ1 hR0sψ3 hR0s_ω
              -- Evaluate `fwd mat (m, n0) = 0` on `W'` at `⟨uY (1-s0), vB | ... | uY s0, wBn⟩`!
              have hAnn0 := (ctx.hAnn W' hW'mem (matUnit m n0) (data.hB1 m n0 hmn0)).1
              rw [partialTraceRight_mul_matUnit] at hAnn0
              have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ d1 : Qubit, ∑ a2 : Qubit, ∑ d2 : Qubit,
                  star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) *
                  (uY s0 a2 * wBn d2) = 0 := by
                have h0 : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                    (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) = 0 := by
                  rw [hAnn0]; simp
                rw [← h0]
                have hPull : ∀ a1 d1 a2 d2, star (uY (1 - s0) a1 * vB d1) *
                    (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) =
                    ∑ k, star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) :=
                  fun a1 d1 a2 d2 => by simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
                simp_rw [hPull]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              have hSub : ∑ k : Bus, ∑ a1, ∑ d1, ∑ a2, ∑ d2,
                  star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) *
                  (uY s0 a2 * wBn d2) =
                  (∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2)) +
                  (∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2)) := by
                have hS := Finset.sum_subset (f := fun k : Bus => ∑ a1, ∑ d1, ∑ a2, ∑ d2,
                    star (uY (1 - s0) a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2))
                    (Finset.subset_univ ({k0, k2} : Finset Bus)) fun k _ hk => by
                  dsimp only; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                  by_cases hk1 : k = k1
                  · rw [hk1]
                    have hZ : ∀ a1 d1 a2 d2, (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n0)ᴴ) (a1, d1) (a2, d2) =
                        uY s0 a1 * (∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k1 n0 (a2, d2) x2)) := fun a1 d1 a2 d2 => by
                      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                      simp_rw [hK1_m, hs1_eq, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                    simp_rw [hZ]
                    have hF : ∀ d1 a2 d2, ∑ a1, star (uY (1 - s0) a1 * vB d1) *
                        (uY s0 a1 * (∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k1 n0 (a2, d2) x2))) *
                        (uY s0 a2 * wBn d2) =
                        (∑ a1, star (uY (1 - s0) a1) * uY s0 a1) * (star (vB d1) *
                        (∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k1 n0 (a2, d2) x2)) * (uY s0 a2 * wBn d2)) := fun d1 a2 d2 => by
                      simp only [Fin.sum_univ_two, star_mul']; ring
                    calc ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                          (uY s0 a1 * (∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k1 n0 (a2, d2) x2))) * (uY s0 a2 * wBn d2)
                        = ∑ d1, ∑ a2, ∑ d2, ∑ a1, star (uY (1 - s0) a1 * vB d1) *
                          (uY s0 a1 * (∑ x1, ∑ x2, (w00 * η3 * φm * vB d1 * star (ψ3 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k1 n0 (a2, d2) x2))) * (uY s0 a2 * wBn d2) := by
                          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = 0 := by simp_rw [hF, huY_orth_ne' s0]; simp
                  · rw [hSuppW'm k hk.1 hk1 hk.2, Matrix.zero_mul, Matrix.zero_mul]; simp
                rw [← hS, Finset.sum_pair hk0_k2]
              rw [hSub] at hSand
              -- Helper to evaluate quadratic form `⟨u, v | A * ω * Bᴴ | u', v'⟩`!
              have hQuad : ∀ (k : Bus) (A1 A2 : Path → ℂ),
                  (∀ p : Path, ∑ a1, ∑ d1, star (uY (1 - s0) a1 * vB d1) * mediatorBlock W' k m (a1, d1) p = A1 p) →
                  (∀ p : Path, ∑ a2, ∑ d2, star (uY s0 a2 * wBn d2) * mediatorBlock W' k n0 (a2, d2) p = A2 p) →
                  ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                    (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) =
                  ∑ x1 : Path, ∑ x2 : Path, A1 x1 * ctx.ω.matrix x1 x2 * star (A2 x2) := by
                intro k A1 A2 hA1 hA2
                have h1 : ∀ a1 d1 a2 d2, (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n0)ᴴ) (a1, d1) (a2, d2) =
                    ∑ x1 : Path, ∑ x2 : Path, mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n0 (a2, d2) x2) := fun a1 d1 a2 d2 => by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                simp_rw [h1]
                have hPull : ∀ x1 x2, A1 x1 * ctx.ω.matrix x1 x2 * star (A2 x2) =
                    ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                      (mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n0 (a2, d2) x2)) * (uY s0 a2 * wBn d2) := fun x1 x2 => by
                  rw [← hA1 x1, ← hA2 x2]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                simp_rw [hPull]
                calc _ = ∑ a1, ∑ d1, ∑ a2, ∑ d2, ∑ x1 : Path, ∑ x2 : Path, star (uY (1 - s0) a1 * vB d1) *
                        (mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n0 (a2, d2) x2)) * (uY s0 a2 * wBn d2) := by
                      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
                  _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
              have hK0_val : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                  (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) =
                  (z01 * star z00 * η2 * star ηN01 * φm * star φ0 * γB) * (∑ x1, ∑ x2, star (ψ2 x1) * ctx.ω.matrix x1 x2 * ψ1 x2) := by
                rw [hQuad k0 (fun p => z01 * η2 * φm * star (ψ2 p)) (fun p => z00 * ηN01 * φ0 * star γB * star (ψ1 p))]
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
                · intro ⟨x, y⟩; simp only [mediatorBlock, hK0_m]
                  have h1 : ∑ a1, ∑ d1, star (uY (1 - s0) a1 * vB d1) *
                      (uY s0 a1 * (z00 * η1 * φm * vB d1 * star (ψ1 (x, y))) + uY (1 - s0) a1 * (z01 * η2 * φm * vB d1 * star (ψ2 (x, y)))) =
                      (∑ d1, star (vB d1) * vB d1) *
                        ((∑ a1, star (uY (1 - s0) a1) * uY s0 a1) * (z00 * η1 * φm * star (ψ1 (x, y))) +
                         (∑ a1, star (uY (1 - s0) a1) * uY (1 - s0) a1) * (z01 * η2 * φm * star (ψ2 (x, y)))) := by
                    simp only [Fin.sum_univ_two, star_mul']; ring
                  rw [h1, hvB, huY_orth_ne' s0, huY_self (1 - s0)]; ring
                · intro ⟨x, y⟩; simp only [mediatorBlock, hK0_n0]
                  have h1 : ∑ a2, ∑ d2, star (uY s0 a2 * wBn d2) * (uY s0 a2 * (z00 * ηN01 * φ0 * vBp d2 * star (ψ1 (x, y)))) =
                      (∑ a2, star (uY s0 a2) * uY s0 a2) * (star γB * ∑ d2, star (vBp d2) * vBp d2) * (z00 * ηN01 * φ0 * star (ψ1 (x, y))) := by
                    simp_rw [hwBn_eq]; simp only [Fin.sum_univ_two, star_mul']; ring
                  rw [h1, huY_self s0, hvBp]; ring
              have hK2_val : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY (1 - s0) a1 * vB d1) *
                  (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n0)ᴴ) (a1, d1) (a2, d2) * (uY s0 a2 * wBn d2) =
                  (u00 * star u01 * η4 * φm * star (γA * φ0)) * star (∑ x1, ∑ x2, star (R0sᴴ.mulVec wBn x1) * ctx.ω.matrix x1 x2 * ψ4 x2) := by
                rw [hQuad k2 (fun p => u00 * η4 * φm * star (ψ4 p)) (fun p => u01 * γA * φ0 * star (R0sᴴ.mulVec wBn p))]
                · simp only [star_sum, star_mul', star_star]; rw [Finset.mul_sum, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
                  have hH := congrFun (congrFun ctx.ω.positive.1.eq x2) x1; simp only [Matrix.conjTranspose_apply] at hH; rw [← hH]; ring
                · intro p; simp only [hK2_m, hs2_eq]
                  have h1 : ∑ a1, ∑ d1, star (uY (1 - s0) a1 * vB d1) * ((u00 * η4 * φm) * uY (1 - s0) a1 * vB d1 * star (ψ4 p)) =
                      (∑ a1, star (uY (1 - s0) a1) * uY (1 - s0) a1) * (∑ d1, star (vB d1) * vB d1) * (u00 * η4 * φm * star (ψ4 p)) := by
                    simp only [Fin.sum_univ_two, star_mul']; ring
                  rw [h1, huY_self (1 - s0), hvB]; ring
                · intro ⟨x, y⟩
                  have hW'k2 : ∀ a2 d2, mediatorBlock W' k2 n0 (a2, d2) (x, y) = uY s0 a2 * (u01 * γA * φ0 * R0s d2 (x, y)) := fun a2 d2 => by
                    change (localLiftA g * W) ((a2, d2), k2) ((x, y), n0) = _; rw [hK2, h1s, hr''_eq]
                    have hz4 : ∀ a', W ((a', d2), r4) ((x, y), n0) = 0 := fun a' => congrFun (congrFun hWn0_4 (a', d2)) (x, y)
                    have hk0 : ∀ a', W ((a', d2), k0n) ((x, y), n0) = vAn a' * R0s d2 (x, y) := fun a' => by
                      have h := hWk0m y x d2 a'; change W ((a', d2), k0n) ((x, y), n0) = _ at h; exact h
                    simp_rw [hz4, hk0, hvAn_eq]; simp only [mul_zero, Finset.sum_const_zero, zero_add]
                    have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
                    linear_combination (uY s0 a2 * u01 * γA * φ0 * R0s d2 (x, y)) * h
                  simp_rw [hW'k2]
                  have h1 : ∑ a2, ∑ d2, star (uY s0 a2 * wBn d2) * (uY s0 a2 * (u01 * γA * φ0 * R0s d2 (x, y))) =
                      (∑ a2, star (uY s0 a2) * uY s0 a2) * (u01 * γA * φ0 * star (R0sᴴ.mulVec wBn (x, y))) := by
                    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                  rw [h1, huY_self s0, one_mul]
              rw [hK0_val, hK2_val] at hSand
              have hEqNorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) (eq_neg_of_add_eq_zero_right hSand)
              simp only [norm_neg, norm_mul, norm_star, hz00, hz01, hu00, hu01, hη2, hη4, hηN01, hφm, hφ0, hγA, hγB,
                one_mul, mul_one] at hEqNorm
              have hLe := hOvLeQuarterSq ψ2 ψ1 hP2 hP1
              linarith
      · by_cases hc1 : c = n1
        · rw [hc1]; left
          -- Left annihilation of `n1` on `k1`: symmetric!
          by_cases hnz : mediatorBlock W r' n1 = 0
          · intro ⟨a, d⟩; simp only [dotProduct]
            apply Finset.sum_eq_zero; intro ⟨x, y⟩ _
            have hz : W' ((a, d), k1) ((x, y), n1) = 0 := by
              change (localLiftA g * W) ((a, d), k1) ((x, y), n1) = _; rw [hK1]
              have h1 : ∀ a', W ((a', d), r3) ((x, y), n1) = 0 := fun a' => congrFun (congrFun hWn1_3 (a', d)) (x, y)
              have h2 : ∀ a', W ((a', d), r') ((x, y), n1) = 0 := fun a' => congrFun (congrFun hnz (a', d)) (x, y)
              simp [h1, h2]
            rw [show mediatorBlock W' k1 n1 (a, d) (x, y) = 0 from hz, star_zero, mul_zero]
          · by_cases hRowE : RowRayAB4 W r'
            · have hExForm := ab4_split_col_vAB_match hAuto hRow2 hRowE hφ1 hηN12 hvBp hψ2 hWn1_2 hnz
              obtain ⟨cExt, ηE, uE, wE, ψExt, hcmE, hc0E, hc1E, hηE, huE, hwE, hAlignE, hN1Form, hWce⟩ :=
                hFindExtCol r' n1 φ1 hφ1 (hSuppM r' hr'_ne1 hr'_ne2 hr'_ne hr'4) hnz hRowE hExForm
              have hLeftE := (hExtOther cExt hcmE hc0E hc1E).1
              have hPsiOrth : ∑ x : Path, star (ctx.ω.matrix.mulVec ψ3 x) * ψExt x = 0 := by
                obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hwE
                have hAt := hLeftE (0, d0)
                have hWce' : ∀ x : Path, star (mediatorBlock W' k1 cExt (0, d0) x) =
                    star (uY (1 - s0) 0 * w01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) * ψExt x := fun ⟨x, y⟩ => by
                  have h1 : mediatorBlock W' k1 cExt (0, d0) (x, y) =
                      (uY (1 - s0) 0 * w01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) * star (ψExt (x, y)) := by
                    change (localLiftA g * W) ((0, d0), k1) ((x, y), cExt) = _
                    rw [hK1, hs1_eq, hProj3 cExt hcmE hc0E]; simp_rw [hWce]; simp only [Fin.sum_univ_two]; ring
                  rw [h1, star_mul', star_star]
                have hAt' : star (uY (1 - s0) 0 * w01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) *
                    ∑ y : Path, star (ctx.ω.matrix.mulVec ψ3 y) * ψExt y = 0 := by
                  rw [Finset.mul_sum]
                  calc ∑ y : Path, star (uY (1 - s0) 0 * w01 * ηE * (∑ a', star (uY t0 a') * uE a') * wE d0) * (star (ctx.ω.matrix.mulVec ψ3 y) * ψExt y)
                      = ∑ y : Path, star (ctx.ω.matrix.mulVec ψ3 y) * star (mediatorBlock W' k1 cExt (0, d0) y) :=
                        Finset.sum_congr rfl fun y _ => by rw [hWce' y, mul_left_comm]
                    _ = 0 := hAt
                exact (mul_eq_zero.mp hAt').resolve_left (star_ne_zero.mpr
                  (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero _ _) (norm_one_ne_zero hw01)) (norm_one_ne_zero hηE)) hAlignE) hd0))
              obtain ⟨ηA', _, hWN1'⟩ := hN1Form
              intro ⟨a, d⟩; simp only [dotProduct, Pi.star_apply]
              have hWN1'' : ∀ x : Path, star (mediatorBlock W' k1 n1 (a, d) x) =
                  star (uY (1 - s0) a * w01 * ηA' * φ1 * vBp d) * ψExt x := fun ⟨x, y⟩ => by
                have h1 : mediatorBlock W' k1 n1 (a, d) (x, y) = (uY (1 - s0) a * w01 * ηA' * φ1 * vBp d) * star (ψExt (x, y)) := by
                  change (localLiftA g * W) ((a, d), k1) ((x, y), n1) = _; rw [hK1, hs1_eq]
                  have hz3 : ∀ a', W ((a', d), r3) ((x, y), n1) = 0 := fun a' => congrFun (congrFun hWn1_3 (a', d)) (x, y)
                  simp_rw [hz3, hWN1']; simp only [mul_zero, Finset.sum_const_zero, zero_add]
                  have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
                  linear_combination (uY (1 - s0) a * w01 * ηA' * φ1 * vBp d * star (ψExt (x, y))) * h
                rw [h1, star_mul', star_star]
              calc ∑ y : Path, star (ctx.ω.matrix.mulVec ψ3 y) * star (mediatorBlock W' k1 n1 (a, d) y)
                  = star (uY (1 - s0) a * w01 * ηA' * φ1 * vBp d) * ∑ y : Path, star (ctx.ω.matrix.mulVec ψ3 y) * ψExt y := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [hWN1'' y, mul_left_comm]
                _ = 0 := by rw [hPsiOrth, mul_zero]
            · -- `¬ RowRayAB4 W r'`: `n1` must be `ColHalfMergeA` or `ColHalfMergeB` with `r' = k0_n`!
              have hN1_2_nz : mediatorBlock W r2 n1 ≠ 0 := by
                intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
                have hp : ∃ p, ψ2 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ2
                obtain ⟨⟨x, y⟩, hxy⟩ := hp
                have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r2) ((x, y), n1) = 0 at hAt; rw [hWn1_2] at hAt
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN12) (mul_ne_zero (norm_one_ne_zero hφ1) hc')) hd') (star_ne_zero.mpr hxy) hAt
              have hN1_4_nz : mediatorBlock W r4 n1 ≠ 0 := by
                intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
                have hp : ∃ p, ψ4 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ4
                obtain ⟨⟨x, y⟩, hxy⟩ := hp
                have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r4) ((x, y), n1) = 0 at hAt; rw [hWn1_4] at hAt
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN14) (mul_ne_zero (norm_one_ne_zero hφ1) hc')) hd') (star_ne_zero.mpr hxy) hAt
              have hu1_u : ∑ c' : Qubit, star (φ1 * uY t0 c') * (φ1 * uY t0 c') = 1 := by
                have h1 : ∑ c', star (φ1 * uY t0 c') * (φ1 * uY t0 c') = (φ1 * star φ1) * ∑ c', star (uY t0 c') * uY t0 c' := by simp only [Fin.sum_univ_two, star_mul']; ring
                rw [h1, norm_one_mul_star hφ1, huY_self t0, mul_one]
              rcases ab4_row_to_colAB4_or_hm hAuto hRow2 hN1_2_nz with hCol1 | hHMA1 | hHMB1
              · exfalso; obtain ⟨r0, _, _, _, _, _, _, _, _, _, _, _, _, _, hS0, _, _, _, _, _, hRow0, _⟩ := hCol1
                have hIn : ∃ i j, r' = r0 i j := by by_contra h; push_neg at h; exact hnz (hS0 r' h)
                obtain ⟨i, j, rfl⟩ := hIn; exact hRowE (hRow0 i j)
              · -- `ColHalfMergeA W n1` with `r' = k0_n`: kill via `(hExtOther mB_n).1` + `V0_nᴴ *ᵥ wA_n = star α • wA_n`!
                obtain ⟨mBn, mA1n, k0n, l0n, l1n, wAn, wApn, vBn, vBpn, vBAn, L0n, V0n,
                  η0n, η1n, ηB0n, ηB1n, ηA0n, ηA1n, ψ0n, ψ1n,
                  hmBn, hmA1n, hmBA1n, hk0l0n, hk0l1n, hl01n,
                  hwAn, hwApn, hwAon, hvBn, hvBpn, hvBon, hvBAn,
                  hL0n, hV0Ln, hV0Rn, hη0n, hη1n, hηB0n, hηB1n, hηA0n, hηA1n,
                  hψ0n, hψ1n, hψ01n, hL0ψ0n, hL0ψ1n, hRowl0n, hRowl1n,
                  hSuppn, hSuppK0n, hWk0m, hWk0B, hWl0m, hWl1m, hWl0B, hWl1B, hWl0A, hWl1A, hSignAn, hLamBn⟩ := hHMA1
                have hr'_eq : r' = k0n := by
                  have hIn : r' = k0n ∨ r' = l0n ∨ r' = l1n := by
                    by_contra h; push_neg at h; exact hnz (hSuppn r' h.1 h.2.1 h.2.2).1
                  rcases hIn with h | h | h
                  · exact h
                  · exact (hRowE (h ▸ hRowl0n)).elim
                  · exact (hRowE (h ▸ hRowl1n)).elim
                have hr2_in : r2 = l0n ∨ r2 = l1n := by
                  have hIn : r2 = k0n ∨ r2 = l0n ∨ r2 = l1n := by
                    by_contra h; push_neg at h; exact hN1_2_nz (hSuppn r2 h.1 h.2.1 h.2.2).1
                  exact hIn.resolve_left fun h => hNoTwoCols r2 n1 mBn hRow2 (h ▸ hSuppK0n)
                obtain ⟨⟨γA, hγA, hwAn_eq⟩, ⟨γB, hγB, hvBn_eq⟩, _⟩ :
                    (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c', wAn c' = γA * (φ1 * uY t0 c')) ∧
                    (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d', vBn d' = γB * vBp d') ∧
                    (∃ γP : ℂ, ‖γP‖ = 1 ∧ ∀ p, (if r2 = l0n then ψ0n p else ψ1n p) = γP * ψ2 p) := by
                  rcases hr2_in with h2eq | h2eq
                  · simpa [h2eq] using hRank1Match (fun c' => φ1 * uY t0 c') vBp wAn vBn ψ2 ψ0n ηN12 η0n
                      hηN12 hη0n hu1_u hvBp hψ2 hwAn hvBn hψ0n (fun x y c' d' => (hWn1_2 x y c' d').symm.trans (h2eq ▸ hWl0m x y c' d'))
                  · have hne : r2 ≠ l0n := fun h => hl01n (h.symm.trans h2eq)
                    simpa [hne] using hRank1Match (fun c' => φ1 * uY t0 c') vBp wAn vBn ψ2 ψ1n ηN12 η1n
                      hηN12 hη1n hu1_u hvBp hψ2 hwAn hvBn hψ1n (fun x y c' d' => (hWn1_2 x y c' d').symm.trans (h2eq ▸ hWl1m x y c' d'))
                obtain ⟨_, _, _, αn, hαn, _, hV0Hwn, _, _⟩ := colHalfMergeA_L0_omega_rank1 data hW
                  hmBn hmA1n hmBA1n hk0l0n hk0l1n hl01n hwAn hwApn hwAon hvBn hvBpn hvBAn hL0n hV0Ln hV0Rn
                  hη0n hη1n hηB0n hηB1n hηA0n hηA1n hψ0n hψ1n hψ01n hL0ψ0n hL0ψ1n
                  hSuppn hSuppK0n hWk0m hWk0B hWl0m hWl1m hWl0B hWl1B hWl0A hWl1A hSignAn hLamBn
                have hmBn_ne_m : mBn ≠ m := by
                  intro hEq; subst hEq
                  have hM0 := hSuppM r' hr'_ne1 hr'_ne2 hr'_ne hr'4; rw [hr'_eq] at hM0
                  obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBpn
                  have hVL_u : (V0n * L0n) * (V0n * L0n)ᴴ = 1 := by
                    calc (V0n * L0n) * (V0n * L0n)ᴴ = V0n * (L0n * L0nᴴ) * V0nᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                      _ = 1 := by rw [hL0n, Matrix.mul_one, hV0Rn]
                  have hEx : ∃ p : Path, (V0n * L0n) 0 p ≠ 0 := by
                    by_contra h; push_neg at h
                    have h1 := congrFun (congrFun hVL_u 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
                  obtain ⟨⟨x0, y0⟩, hxy0⟩ := hEx
                  have hAt := congrFun (congrFun hM0 (0, d0)) (x0, y0); change W ((0, d0), k0n) ((x0, y0), mBn) = 0 at hAt
                  rw [hWk0B] at hAt; exact mul_ne_zero hd0 hxy0 hAt
                have hmBn_ne_n0 : mBn ≠ n0 := by
                  intro hEq; subst hEq
                  have hN0_1_nz : mediatorBlock W r1 mBn ≠ 0 := by
                    intro h0; obtain ⟨c', hc'⟩ := unit_vec_ne_zero (huY_self t0); obtain ⟨d', hd'⟩ := unit_vec_ne_zero hvBp
                    have hp : ∃ p, ψ1 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1
                    obtain ⟨⟨x, y⟩, hxy⟩ := hp
                    have hAt := congrFun (congrFun h0 (c', d')) (x, y); change W ((c', d'), r1) ((x, y), mBn) = 0 at hAt; rw [hWn0_1] at hAt
                    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hηN01) (mul_ne_zero (norm_one_ne_zero hφ0) hc')) hd') (star_ne_zero.mpr hxy) hAt
                  have hr1_in : r1 = l0n ∨ r1 = l1n := by
                    have hIn : r1 = k0n ∨ r1 = l0n ∨ r1 = l1n := by
                      by_contra h; push_neg at h; exact hN0_1_nz (hSuppn r1 h.1 h.2.1 h.2.2).2
                    exact hIn.resolve_left fun h => hNoTwoCols r1 n1 mBn hRow1 (h ▸ hSuppK0n)
                  have hu0_u : ∑ c' : Qubit, star (φ0 * uY t0 c') * (φ0 * uY t0 c') = 1 := by
                    have h1 : ∑ c', star (φ0 * uY t0 c') * (φ0 * uY t0 c') = (φ0 * star φ0) * ∑ c', star (uY t0 c') * uY t0 c' := by simp only [Fin.sum_univ_two, star_mul']; ring
                    rw [h1, norm_one_mul_star hφ0, huY_self t0, mul_one]
                  obtain ⟨_, ⟨γBp, hγBp, hvBpEq⟩, _⟩ :
                      (∃ γA' : ℂ, ‖γA'‖ = 1 ∧ ∀ c', wAn c' = γA' * (φ0 * uY t0 c')) ∧
                      (∃ γBp : ℂ, ‖γBp‖ = 1 ∧ ∀ d', vBpn d' = γBp * vBp d') ∧
                      (∃ γP' : ℂ, ‖γP'‖ = 1 ∧ ∀ p, (if r1 = l0n then ψ0n p else ψ1n p) = γP' * ψ1 p) := by
                    rcases hr1_in with h1eq | h1eq
                    · simpa [h1eq] using hRank1Match (fun c' => φ0 * uY t0 c') vBp wAn vBpn ψ1 ψ0n ηN01 ηB0n
                        hηN01 hηB0n hu0_u hvBp hψ1 hwAn hvBpn hψ0n (fun x y c' d' => (hWn0_1 x y c' d').symm.trans (h1eq ▸ hWl0B x y c' d'))
                    · have hne : r1 ≠ l0n := fun h => hl01n (h.symm.trans h1eq)
                      simpa [hne] using hRank1Match (fun c' => φ0 * uY t0 c') vBp wAn vBpn ψ1 ψ1n ηN01 ηB1n
                        hηN01 hηB1n hu0_u hvBp hψ1 hwAn hvBpn hψ1n (fun x y c' d' => (hWn0_1 x y c' d').symm.trans (h1eq ▸ hWl1B x y c' d'))
                  have hO : ∑ d', star (vBn d') * vBpn d' = star γB * γBp := by
                    calc ∑ d', star (vBn d') * vBpn d' = (star γB * γBp) * ∑ d', star (vBp d') * vBp d' := by
                          simp_rw [hvBn_eq, hvBpEq]; simp only [Fin.sum_univ_two, star_mul']; ring
                      _ = star γB * γBp := by rw [hvBp, mul_one]
                  rw [hvBon] at hO; exact mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hγB)) (norm_one_ne_zero hγBp) hO.symm
                have hLeftB := (hExtOther mBn hmBn_ne_m hmBn_ne_n0 hmBn).1
                have hVL_rel : ∀ p : Path, ∑ a', star (uY t0 a') * (V0n * L0n) a' p = αn * ∑ a', star (uY t0 a') * L0n a' p := by
                  intro p
                  have hS : ∀ (M : CMatrix Qubit Path), ∑ a', star (wAn a') * M a' p = star (γA * φ1) * ∑ a', star (uY t0 a') * M a' p := fun M => by
                    simp_rw [hwAn_eq]; simp only [Fin.sum_univ_two, star_mul']; ring
                  have h1 : ∑ a', star (wAn a') * (V0n * L0n) a' p = αn * ∑ a', star (wAn a') * L0n a' p := by
                    calc ∑ a', star (wAn a') * (V0n * L0n) a' p
                        = ∑ b', star (V0nᴴ.mulVec wAn b') * L0n b' p := by
                          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                            Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                      _ = ∑ b', star (star αn * wAn b') * L0n b' p := by simp_rw [hV0Hwn]
                      _ = αn * ∑ b', star (wAn b') * L0n b' p := by simp only [Fin.sum_univ_two, star_mul', star_star]; ring
                  rw [hS (V0n * L0n), hS L0n] at h1
                  have hFac : star (γA * φ1) * ((∑ a', star (uY t0 a') * (V0n * L0n) a' p) - αn * ∑ a', star (uY t0 a') * L0n a' p) = 0 := by linear_combination h1
                  exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hγA) (norm_one_ne_zero hφ1))))
                have hL0ω : ∑ p : Path, star (ctx.ω.matrix.mulVec ψ3 p) * star (∑ a', star (uY t0 a') * L0n a' p) = 0 := by
                  obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBpn
                  have hAt := hLeftB (0, d0)
                  have hW'B : ∀ p : Path, star (mediatorBlock W' k1 mBn (0, d0) p) =
                      star (uY (1 - s0) 0 * w01 * αn * vBpn d0) * star (∑ a', star (uY t0 a') * L0n a' p) := fun ⟨x, y⟩ => by
                    have h1 : mediatorBlock W' k1 mBn (0, d0) (x, y) = (uY (1 - s0) 0 * w01 * αn * vBpn d0) * ∑ a', star (uY t0 a') * L0n a' (x, y) := by
                      change (localLiftA g * W) ((0, d0), k1) ((x, y), mBn) = _
                      rw [hK1, hs1_eq, hProj3 mBn hmBn_ne_m hmBn_ne_n0, hr'_eq]; simp_rw [hWk0B]
                      have hPull : ∑ a', star (uY t0 a') * (vBpn d0 * (V0n * L0n) a' (x, y)) =
                          vBpn d0 * ∑ a', star (uY t0 a') * (V0n * L0n) a' (x, y) := by simp only [Fin.sum_univ_two]; ring
                      rw [hPull, hVL_rel (x, y)]; ring
                    rw [h1, star_mul']
                  have hAt' : star (uY (1 - s0) 0 * w01 * αn * vBpn d0) *
                      ∑ p : Path, star (ctx.ω.matrix.mulVec ψ3 p) * star (∑ a', star (uY t0 a') * L0n a' p) = 0 := by
                    rw [Finset.mul_sum]
                    calc _ = ∑ p : Path, star (ctx.ω.matrix.mulVec ψ3 p) * star (mediatorBlock W' k1 mBn (0, d0) p) :=
                          Finset.sum_congr rfl fun p _ => by rw [hW'B p, mul_left_comm]
                      _ = 0 := hAt
                  exact (mul_eq_zero.mp hAt').resolve_left (star_ne_zero.mpr
                    (mul_ne_zero (mul_ne_zero (mul_ne_zero (uY_ne_zero _ _) (norm_one_ne_zero hw01)) (norm_one_ne_zero hαn)) hd0))
                intro ⟨a, d⟩; simp only [dotProduct, Pi.star_apply]
                have hW'N1 : ∀ p : Path, star (mediatorBlock W' k1 n1 (a, d) p) =
                    star (uY (1 - s0) a * w01 * vBn d) * star (∑ a', star (uY t0 a') * L0n a' p) := fun ⟨x, y⟩ => by
                  have h1 : mediatorBlock W' k1 n1 (a, d) (x, y) = (uY (1 - s0) a * w01 * vBn d) * ∑ a', star (uY t0 a') * L0n a' (x, y) := by
                    change (localLiftA g * W) ((a, d), k1) ((x, y), n1) = _; rw [hK1, hs1_eq, hr'_eq]
                    have hz3 : ∀ a', W ((a', d), r3) ((x, y), n1) = 0 := fun a' => congrFun (congrFun hWn1_3 (a', d)) (x, y)
                    simp_rw [hz3, hWk0m]; simp only [mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_two]; ring
                  rw [h1, star_mul']
                calc ∑ p : Path, star (ctx.ω.matrix.mulVec ψ3 p) * star (mediatorBlock W' k1 n1 (a, d) p)
                    = star (uY (1 - s0) a * w01 * vBn d) * ∑ p : Path, star (ctx.ω.matrix.mulVec ψ3 p) * star (∑ a', star (uY t0 a') * L0n a' p) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hW'N1 p, mul_left_comm]
                  _ = 0 := by rw [hL0ω, mul_zero]
              · -- `ColHalfMergeB W n1` with `r' = k0_n`: direct `1/8 ≤ 1/16` contradiction from `fwd mat (m, n1) = 0` on `W'`!
                exfalso
                obtain ⟨mAn, mB1n, k0n, l0n, l1n, wBn, wBpn, vAn, vApn, vABn, R0n, U0n,
                  η0n, η1n, ηA0n, ηA1n, ηB0n, ηB1n, ψ0n, ψ1n,
                  hmAn, hmB1n, hmAB1n, hk0l0n, hk0l1n, hl01n,
                  hwBn, hwBpn, hwBon, hvAn, hvApn, hvAon, hvABn,
                  hR0n, hU0Ln, hU0Rn, hη0n, hη1n, hηA0n, hηA1n, hηB0n, hηB1n,
                  hψ0n, hψ1n, hψ01n, hR0ψ0n, hR0ψ1n, hRowl0n, hRowl1n,
                  hSuppn, hSuppK0n, hWk0m, hWk0A, hWl0m, hWl1m, hWl0A, hWl1A, hWl0B, hWl1B, hSignBn, hLamAn⟩ := hHMB1
                have hr'_eq : r' = k0n := by
                  have hIn : r' = k0n ∨ r' = l0n ∨ r' = l1n := by
                    by_contra h; push_neg at h
                    have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r' h.1 h.2.1 h.2.2).1
                    rw [swapWholeMatrix_involutive] at hz; exact hnz hz
                  rcases hIn with h | h | h
                  · exact h
                  · exact (hRowE (rowRayAB4_swap.mp (h ▸ hRowl0n))).elim
                  · exact (hRowE (rowRayAB4_swap.mp (h ▸ hRowl1n))).elim
                have hNoTwoSw : ∀ r, RowRayAB4 W r → r ≠ k0n := fun r hRr hEq =>
                  hNoTwoCols r n1 mAn hRr fun q h1 h2 => by
                    have hz := mediatorBlock_swapWholeMatrix_zero (hSuppK0n q h1 h2)
                    simpa [swapWholeMatrix_involutive, hEq] using hz
                have hr2_in : r2 = l0n ∨ r2 = l1n := by
                  have hIn : r2 = k0n ∨ r2 = l0n ∨ r2 = l1n := by
                    by_contra h; push_neg at h
                    have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r2 h.1 h.2.1 h.2.2).1
                    rw [swapWholeMatrix_involutive] at hz; exact hN1_2_nz hz
                  exact hIn.resolve_left (hNoTwoSw r2 hRow2)
                have hr4_in : r4 = l0n ∨ r4 = l1n := by
                  have hIn : r4 = k0n ∨ r4 = l0n ∨ r4 = l1n := by
                    by_contra h; push_neg at h
                    have hz := mediatorBlock_swapWholeMatrix_zero (hSuppn r4 h.1 h.2.1 h.2.2).1
                    rw [swapWholeMatrix_involutive] at hz; exact hN1_4_nz hz
                  exact hIn.resolve_left (hNoTwoSw r4 hRow4)
                let R0s : CMatrix Qubit Path := fun d p => R0n d p.swap
                have hR0s_u : R0s * R0sᴴ = 1 := by
                  ext d1 d2; simp only [R0s, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
                  have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d1 p * star (R0n d2 p))
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hSw.trans (congrFun (congrFun hR0n d1) d2)
                have hWswap : swapWholeMatrix W ∈ ctx.swap.G := by simpa [QuantumContext.swap, swapWholeMatrix_involutive] using hW
                have hR0ω_sw := (colHalfMergeA_L0_omega_rank1 data.swap hWswap
                  hmAn hmB1n hmAB1n hk0l0n hk0l1n hl01n hwBn hwBpn hwBon hvAn hvApn hvABn hR0n hU0Ln hU0Rn
                  hη0n hη1n hηA0n hηA1n hηB0n hηB1n hψ0n hψ1n hψ01n hR0ψ0n hR0ψ1n
                  hSuppn hSuppK0n hWk0m hWk0A hWl0m hWl1m hWl0A hWl1A hWl0B hWl1B hSignBn hLamAn).2.2.1
                have hR0s_ω : R0s * ctx.ω.matrix * R0sᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wBn (star wBn) := by
                  rw [← hR0ω_sw]; ext d1 d2
                  have hSwM : ∀ p1 p2 : Path, ctx.swap.ω.matrix p1 p2 = ctx.ω.matrix p1.swap p2.swap := fun _ _ => rfl
                  simp only [R0s, Matrix.mul_apply, Matrix.conjTranspose_apply, hSwM]
                  have h1 : ∀ p2 : Path, ∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2 * star (R0n d2 p2.swap) =
                      ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap) := fun p2 => by
                    simpa using Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p1 : Path => R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap))
                  calc ∑ p2 : Path, (∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2) * star (R0n d2 p2.swap)
                      = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1.swap * ctx.ω.matrix p1 p2 * star (R0n d2 p2.swap) :=
                        Finset.sum_congr rfl fun p2 _ => Finset.sum_mul ..
                    _ = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2 * star (R0n d2 p2.swap) :=
                        Finset.sum_congr rfl fun p2 _ => h1 p2
                    _ = ∑ p2 : Path, ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2.swap * star (R0n d2 p2) := by
                        simpa using Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p2 : Path => ∑ p1 : Path, R0n d1 p1 * ctx.ω.matrix p1.swap p2.swap * star (R0n d2 p2))
                    _ = _ := Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul ..).symm
                have hψ0s : ∑ p : Path, star (ψ0n p.swap) * ψ0n p.swap = 1 := by
                  simpa using (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ0n p) * ψ0n p)).trans hψ0n
                have hψ1s : ∑ p : Path, star (ψ1n p.swap) * ψ1n p.swap = 1 := by
                  simpa using (Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => star (ψ1n p) * ψ1n p)).trans hψ1n
                have hWls0 : ∀ x y c' d', W ((c', d'), l0n) ((x, y), n1) = η0n * vAn c' * wBn d' * star (ψ0n (y, x)) := fun x y c' d' => by
                  have h := hWl0m y x d' c'; change W ((c', d'), l0n) ((x, y), n1) = _ at h; linear_combination h
                have hWls1 : ∀ x y c' d', W ((c', d'), l1n) ((x, y), n1) = η1n * vAn c' * wBn d' * star (ψ1n (y, x)) := fun x y c' d' => by
                  have h := hWl1m y x d' c'; change W ((c', d'), l1n) ((x, y), n1) = _ at h; linear_combination h
                have hR0sψ : ∀ (ψt : Path → ℂ) (rowt : Bus) (ηt : ℂ), ‖ηt‖ = 1 → (∑ p, star (ψt p) * ψt p = 1) →
                    (rowt = l0n ∨ rowt = l1n) →
                    (∀ x y c' d', W ((c', d'), rowt) ((x, y), n1) = ηt * (φ1 * uY t0 c') * vBp d' * star (ψt (x, y))) →
                    (∃ γA : ℂ, ‖γA‖ = 1 ∧ ∀ c', vAn c' = γA * (φ1 * uY t0 c')) ∧
                    (∃ γB : ℂ, ‖γB‖ = 1 ∧ ∀ d', wBn d' = γB * vBp d') ∧
                    R0s.mulVec ψt = 0 := by
                  intro ψt rowt ηt hηt hψt hIn hWt
                  rcases hIn with rfl | rfl
                  · obtain ⟨hA, hB, ⟨γP, hγP, hPeq⟩⟩ := hRank1Match (fun c' => φ1 * uY t0 c') vBp vAn wBn ψt (fun p => ψ0n p.swap) ηt η0n
                      hηt hη0n hu1_u hvBp hψt hvAn hwBn hψ0s (fun x y c' d' => (hWt x y c' d').symm.trans (hWls0 x y c' d'))
                    refine ⟨hA, hB, ?_⟩; ext d
                    have h1 : R0s.mulVec (fun p => ψ0n p.swap) d = 0 := by
                      simp only [R0s, Matrix.mulVec, dotProduct]
                      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d p * ψ0n p)
                      simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ0n d)
                    have h2 : R0s.mulVec (fun p => ψ0n p.swap) d = γP * R0s.mulVec ψt d := by
                      simp only [Matrix.mulVec, dotProduct, hPeq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                    rw [h2] at h1; exact (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hγP)
                  · obtain ⟨hA, hB, ⟨γP, hγP, hPeq⟩⟩ := hRank1Match (fun c' => φ1 * uY t0 c') vBp vAn wBn ψt (fun p => ψ1n p.swap) ηt η1n
                      hηt hη1n hu1_u hvBp hψt hvAn hwBn hψ1s (fun x y c' d' => (hWt x y c' d').symm.trans (hWls1 x y c' d'))
                    refine ⟨hA, hB, ?_⟩; ext d
                    have h1 : R0s.mulVec (fun p => ψ1n p.swap) d = 0 := by
                      simp only [R0s, Matrix.mulVec, dotProduct]
                      have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0n d p * ψ1n p)
                      simpa [Matrix.mulVec, dotProduct] using hSw.trans (congrFun hR0ψ1n d)
                    have h2 : R0s.mulVec (fun p => ψ1n p.swap) d = γP * R0s.mulVec ψt d := by
                      simp only [Matrix.mulVec, dotProduct, hPeq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                    rw [h2] at h1; exact (mul_eq_zero.mp h1).resolve_left (norm_one_ne_zero hγP)
                obtain ⟨⟨γA, hγA, hvAn_eq⟩, ⟨γB, hγB, hwBn_eq⟩, hR0sψ2⟩ := hR0sψ ψ2 r2 ηN12 hηN12 hψ2 hr2_in hWn1_2
                obtain ⟨_, _, hR0sψ4⟩ := hR0sψ ψ4 r4 ηN14 hηN14 hψ4 hr4_in hWn1_4
                have hConj : ∀ f g : Path → ℂ, (∑ p, star (f p) * g p = 0) → ∑ p, star (g p) * f p = 0 := fun f g h => by
                  have hs := congrArg star h; simp only [star_sum, star_mul', star_star, star_zero] at hs
                  rw [← hs]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _
                have hNorm18 := colHalfMergeB_R0_omega_norm_sq hψ2 hψ1 hψ4 hψ3
                  (hConj _ _ hψ12) hψ24 hψ23 hψ14 hψ13 (hConj _ _ hψ34)
                  hP1 hP3 hwBn hR0s_u hR0sψ2 hR0sψ4 hR0s_ω
                have hAnn1 := (ctx.hAnn W' hW'mem (matUnit m n1) (data.hB1 m n1 hmn1)).1
                rw [partialTraceRight_mul_matUnit] at hAnn1
                have hSand : ∑ k : Bus, ∑ a1 : Qubit, ∑ d1 : Qubit, ∑ a2 : Qubit, ∑ d2 : Qubit,
                    star (uY s0 a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) *
                    (uY (1 - s0) a2 * wBn d2) = 0 := by
                  have h0 : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                      (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) = 0 := by
                    rw [hAnn1]; simp
                  rw [← h0]
                  have hPull : ∀ a1 d1 a2 d2, star (uY s0 a1 * vB d1) *
                      (∑ k, mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) =
                      ∑ k, star (uY s0 a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) :=
                    fun a1 d1 a2 d2 => by simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
                  simp_rw [hPull]
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                have hSub : ∑ k : Bus, ∑ a1, ∑ d1, ∑ a2, ∑ d2,
                    star (uY s0 a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) *
                    (uY (1 - s0) a2 * wBn d2) =
                    (∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) * (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2)) +
                    (∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) * (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2)) := by
                  have hS := Finset.sum_subset (f := fun k : Bus => ∑ a1, ∑ d1, ∑ a2, ∑ d2,
                      star (uY s0 a1 * vB d1) * (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2))
                      (Finset.subset_univ ({k0, k1} : Finset Bus)) fun k _ hk => by
                    dsimp only; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                    by_cases hk2 : k = k2
                    · rw [hk2]
                      have hZ : ∀ a1 d1 a2 d2, (mediatorBlock W' k2 m * ctx.ω.matrix * (mediatorBlock W' k2 n1)ᴴ) (a1, d1) (a2, d2) =
                          uY (1 - s0) a1 * (∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k2 n1 (a2, d2) x2)) := fun a1 d1 a2 d2 => by
                        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
                        simp_rw [hK2_m, hs2_eq, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                      simp_rw [hZ]
                      have hF : ∀ d1 a2 d2, ∑ a1, star (uY s0 a1 * vB d1) *
                          (uY (1 - s0) a1 * (∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k2 n1 (a2, d2) x2))) *
                          (uY (1 - s0) a2 * wBn d2) =
                          (∑ a1, star (uY s0 a1) * uY (1 - s0) a1) * (star (vB d1) *
                          (∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k2 n1 (a2, d2) x2)) * (uY (1 - s0) a2 * wBn d2)) := fun d1 a2 d2 => by
                        simp only [Fin.sum_univ_two, star_mul']; ring
                      calc ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                            (uY (1 - s0) a1 * (∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k2 n1 (a2, d2) x2))) * (uY (1 - s0) a2 * wBn d2)
                          = ∑ d1, ∑ a2, ∑ d2, ∑ a1, star (uY s0 a1 * vB d1) *
                            (uY (1 - s0) a1 * (∑ x1, ∑ x2, (u00 * η4 * φm * vB d1 * star (ψ4 x1)) * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k2 n1 (a2, d2) x2))) * (uY (1 - s0) a2 * wBn d2) := by
                            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                        _ = 0 := by simp_rw [hF, huY_orth_ne s0]; simp
                    · rw [hSuppW'm k hk.1 hk.2 hk2, Matrix.zero_mul, Matrix.zero_mul]; simp
                  rw [← hS, Finset.sum_pair hk0_k1]
                rw [hSub] at hSand
                have hQuad : ∀ (k : Bus) (A1 A2 : Path → ℂ),
                    (∀ p : Path, ∑ a1, ∑ d1, star (uY s0 a1 * vB d1) * mediatorBlock W' k m (a1, d1) p = A1 p) →
                    (∀ p : Path, ∑ a2, ∑ d2, star (uY (1 - s0) a2 * wBn d2) * mediatorBlock W' k n1 (a2, d2) p = A2 p) →
                    ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                      (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) =
                    ∑ x1 : Path, ∑ x2 : Path, A1 x1 * ctx.ω.matrix x1 x2 * star (A2 x2) := by
                  intro k A1 A2 hA1 hA2
                  have h1 : ∀ a1 d1 a2 d2, (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k n1)ᴴ) (a1, d1) (a2, d2) =
                      ∑ x1 : Path, ∑ x2 : Path, mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n1 (a2, d2) x2) := fun a1 d1 a2 d2 => by
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  simp_rw [h1]
                  have hPull : ∀ x1 x2, A1 x1 * ctx.ω.matrix x1 x2 * star (A2 x2) =
                      ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                        (mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n1 (a2, d2) x2)) * (uY (1 - s0) a2 * wBn d2) := fun x1 x2 => by
                    rw [← hA1 x1, ← hA2 x2]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                  simp_rw [hPull]
                  calc _ = ∑ a1, ∑ d1, ∑ a2, ∑ d2, ∑ x1 : Path, ∑ x2 : Path, star (uY s0 a1 * vB d1) *
                          (mediatorBlock W' k m (a1, d1) x1 * ctx.ω.matrix x1 x2 * star (mediatorBlock W' k n1 (a2, d2) x2)) * (uY (1 - s0) a2 * wBn d2) := by
                        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
                    _ = _ := by simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
                have hK0_val : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                    (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) =
                    (z00 * star z01 * η1 * star ηN12 * φm * star φ1 * γB) * (∑ x1, ∑ x2, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ2 x2) := by
                  rw [hQuad k0 (fun p => z00 * η1 * φm * star (ψ1 p)) (fun p => z01 * ηN12 * φ1 * star γB * star (ψ2 p))]
                  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_; simp only [star_mul', star_star]; ring
                  · intro ⟨x, y⟩; simp only [mediatorBlock, hK0_m]
                    have h1 : ∑ a1, ∑ d1, star (uY s0 a1 * vB d1) *
                        (uY s0 a1 * (z00 * η1 * φm * vB d1 * star (ψ1 (x, y))) + uY (1 - s0) a1 * (z01 * η2 * φm * vB d1 * star (ψ2 (x, y)))) =
                        (∑ d1, star (vB d1) * vB d1) *
                          ((∑ a1, star (uY s0 a1) * uY s0 a1) * (z00 * η1 * φm * star (ψ1 (x, y))) +
                           (∑ a1, star (uY s0 a1) * uY (1 - s0) a1) * (z01 * η2 * φm * star (ψ2 (x, y)))) := by
                      simp only [Fin.sum_univ_two, star_mul']; ring
                    rw [h1, hvB, huY_orth_ne s0, huY_self s0]; ring
                  · intro ⟨x, y⟩; simp only [mediatorBlock, hK0_n1]
                    have h1 : ∑ a2, ∑ d2, star (uY (1 - s0) a2 * wBn d2) * (uY (1 - s0) a2 * (z01 * ηN12 * φ1 * vBp d2 * star (ψ2 (x, y)))) =
                        (∑ a2, star (uY (1 - s0) a2) * uY (1 - s0) a2) * (star γB * ∑ d2, star (vBp d2) * vBp d2) * (z01 * ηN12 * φ1 * star (ψ2 (x, y))) := by
                      simp_rw [hwBn_eq]; simp only [Fin.sum_univ_two, star_mul']; ring
                    rw [h1, huY_self (1 - s0), hvBp]; ring
                have hK1_val : ∑ a1, ∑ d1, ∑ a2, ∑ d2, star (uY s0 a1 * vB d1) *
                    (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 n1)ᴴ) (a1, d1) (a2, d2) * (uY (1 - s0) a2 * wBn d2) =
                    (w00 * star w01 * η3 * φm * star (γA * φ1)) * star (∑ x1, ∑ x2, star (R0sᴴ.mulVec wBn x1) * ctx.ω.matrix x1 x2 * ψ3 x2) := by
                  rw [hQuad k1 (fun p => w00 * η3 * φm * star (ψ3 p)) (fun p => w01 * γA * φ1 * star (R0sᴴ.mulVec wBn p))]
                  · simp only [star_sum, star_mul', star_star]; rw [Finset.mul_sum, Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x1 _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
                    have hH := congrFun (congrFun ctx.ω.positive.1.eq x2) x1; simp only [Matrix.conjTranspose_apply] at hH; rw [← hH]; ring
                  · intro p; simp only [hK1_m, hs1_eq]
                    have h1 : ∑ a1, ∑ d1, star (uY s0 a1 * vB d1) * ((w00 * η3 * φm) * uY s0 a1 * vB d1 * star (ψ3 p)) =
                        (∑ a1, star (uY s0 a1) * uY s0 a1) * (∑ d1, star (vB d1) * vB d1) * (w00 * η3 * φm * star (ψ3 p)) := by
                      simp only [Fin.sum_univ_two, star_mul']; ring
                    rw [h1, huY_self s0, hvB]; ring
                  · intro ⟨x, y⟩
                    have hW'k1 : ∀ a2 d2, mediatorBlock W' k1 n1 (a2, d2) (x, y) = uY (1 - s0) a2 * (w01 * γA * φ1 * R0s d2 (x, y)) := fun a2 d2 => by
                      change (localLiftA g * W) ((a2, d2), k1) ((x, y), n1) = _; rw [hK1, hs1_eq, hr'_eq]
                      have hz3 : ∀ a', W ((a', d2), r3) ((x, y), n1) = 0 := fun a' => congrFun (congrFun hWn1_3 (a', d2)) (x, y)
                      have hk0 : ∀ a', W ((a', d2), k0n) ((x, y), n1) = vAn a' * R0s d2 (x, y) := fun a' => by
                        have h := hWk0m y x d2 a'; change W ((a', d2), k0n) ((x, y), n1) = _ at h; exact h
                      simp_rw [hz3, hk0, hvAn_eq]; simp only [mul_zero, Finset.sum_const_zero, zero_add]
                      have h := huY_self t0; simp only [Fin.sum_univ_two] at h ⊢
                      linear_combination (uY (1 - s0) a2 * w01 * γA * φ1 * R0s d2 (x, y)) * h
                    simp_rw [hW'k1]
                    have h1 : ∑ a2, ∑ d2, star (uY (1 - s0) a2 * wBn d2) * (uY (1 - s0) a2 * (w01 * γA * φ1 * R0s d2 (x, y))) =
                        (∑ a2, star (uY (1 - s0) a2) * uY (1 - s0) a2) * (w01 * γA * φ1 * star (R0sᴴ.mulVec wBn (x, y))) := by
                      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
                    rw [h1, huY_self (1 - s0), one_mul]
                rw [hK0_val, hK1_val] at hSand
                have hEqNorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) (eq_neg_of_add_eq_zero_right hSand)
                simp only [norm_neg, norm_mul, norm_star, hz00, hz01, hw00, hw01, hη1, hη3, hηN12, hφm, hφ1, hγA, hγB,
                  one_mul, mul_one] at hEqNorm
                have hLe := hOvLeQuarterSq ψ1 ψ2 hP1 hP2
                linarith
        · exact Or.inl (hExtOther c hc hc0 hc1).1
    · -- Internal sum over `{m}` is `((16)⁻¹ * star w00 * u00) * (star η3 * η4) * d(vB) ≠ 0`!
      rw [Finset.sum_singleton]
      have hV1 : ∀ a d, (mediatorBlock W' k1 m *ᵥ ctx.ω.matrix.mulVec ψ3) (a, d) =
          (4 : ℂ)⁻¹ * (w00 * η3 * φm) * uY s0 a * vB d := fun a d => by
        simp only [Matrix.mulVec, dotProduct, hK1_m, hs1_eq]
        have hP' : ∑ x1, ((w00 * η3 * φm) * uY s0 a * vB d * star (ψ3 x1)) * ∑ x2, ctx.ω.matrix x1 x2 * ψ3 x2 =
            ((w00 * η3 * φm) * uY s0 a * vB d) * ∑ x1, ∑ x2, star (ψ3 x1) * ctx.ω.matrix x1 x2 * ψ3 x2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by ring
        rw [hP', hP3]; ring
      have hV2 : ∀ a d, (mediatorBlock W' k2 m *ᵥ ctx.ω.matrix.mulVec ψ4) (a, d) =
          (4 : ℂ)⁻¹ * (u00 * η4 * φm) * uY (1 - s0) a * vB d := fun a d => by
        simp only [Matrix.mulVec, dotProduct, hK2_m, hs2_eq]
        have hP' : ∑ x1, ((u00 * η4 * φm) * uY (1 - s0) a * vB d * star (ψ4 x1)) * ∑ x2, ctx.ω.matrix x1 x2 * ψ4 x2 =
            ((u00 * η4 * φm) * uY (1 - s0) a * vB d) * ∑ x1, ∑ x2, star (ψ4 x1) * ctx.ω.matrix x1 x2 * ψ4 x2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => by ring
        rw [hP', hP4]; ring
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAdjDot]
      have hLHS : star (mediatorBlock W' k1 m *ᵥ ctx.ω.matrix.mulVec ψ3) ⬝ᵥ
          ctx.ω.matrix.mulVec (mediatorBlock W' k2 m *ᵥ ctx.ω.matrix.mulVec ψ4) =
          ((16 : ℂ)⁻¹ * (star w00 * u00) * (star η3 * η4)) * (star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s0 (1 - s0)).mulVec vB) := by
        have h1 : ∀ a1 d1, star ((mediatorBlock W' k1 m *ᵥ ctx.ω.matrix.mulVec ψ3) (a1, d1)) =
            (4 : ℂ)⁻¹ * (star w00 * star η3 * star φm) * star (uY s0 a1) * star (vB d1) := fun a1 d1 => by
          rw [hV1 a1 d1]; simp only [star_mul', show star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ by norm_num]
        have h2 : ∀ a1 d1, (ctx.ω.matrix.mulVec (mediatorBlock W' k2 m *ᵥ ctx.ω.matrix.mulVec ψ4)) (a1, d1) =
            ∑ a2, ∑ d2, ctx.ω.matrix (a1, d1) (a2, d2) * ((4 : ℂ)⁻¹ * (u00 * η4 * φm) * uY (1 - s0) a2 * vB d2) := fun a1 d1 => by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun d2 _ => by rw [hV2 a2 d2]
        simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, omegaBlockB, h1, h2]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hφ1 : star φm * φm = 1 := by rw [mul_comm]; exact norm_one_mul_star hφm
        calc _ = (star φm * φm) * (((16 : ℂ)⁻¹ * (star w00 * u00) * (star η3 * η4)) *
              ∑ d1, star (vB d1) * ∑ d2, (∑ a1, ∑ a2, star (uY s0 a1) * ctx.ω.matrix (a1, d1) (a2, d2) * uY (1 - s0) a2) * vB d2) := by
              simp only [Fin.sum_univ_two]; ring
          _ = _ := by rw [hφ1, one_mul]
      rw [hLHS]
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
      have hPos := typeII_M01_quad_re_pos data s0 (1 - s0) (v := vB) (fun h0 => hd0 (congrFun h0 d0))
      have hdNe : star vB ⬝ᵥ (omegaBlockB ctx.ω.matrix s0 (1 - s0)).mulVec vB ≠ 0 := fun h0 => by
        rw [h0, Complex.zero_re] at hPos; linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hw00)) (norm_one_ne_zero hu00)))
        (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hη3)) (norm_one_ne_zero hη4))) hdNe

end B1TypeIIRankGe3RayAB4Shared2

end SixBirdsQGGR.Verdict
