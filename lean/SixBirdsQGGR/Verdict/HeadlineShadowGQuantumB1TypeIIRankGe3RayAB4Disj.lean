import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Shared2

/-!
# Diagonal B1 Type II — `ColRayAB4` Disjoint-Pair Step (`colRayAB4_stepA_no_shared_pair`)

Handles `localLiftA g * W` on `ColRayAB4 W m` when NO two distinct nonzero rows of `m`
share an output row of `g` (`hNoShared`), across ALL 6 states of `AutoStateRankGe3 W`
and ALL `rank(ω) ∈ {3, 4}`:
1. Universal PSD kernel helper `omega_mulVec_zero_of_quad_zero`, 4-unit-sum factorization
   `four_unit_sum_zero_exists_neg`, `four_unit_orth_triple_false`, `uY`-diagonal `r'` cancellation
   `pairA_col_uY_diag_r'_zero`, `ab4_pairA_mA_omega_zero`, and `col_align_of_pairA_zero_partner`.
2. Elimination of all 12 invalid `Disjoint PairA` subsets `S_P` (both `mA 0 ≠ mA 1` and
   `mA 0 = mA 1` with `|M| ∈ {1, 2, 3}`).
3. Reconstruction of `ColRayAB4 (localLiftA g * W) m` in all 4 surviving subsets (all-`MonoA`
   via `ab4_l3_mono`, half-`MonoA` + half-`PairA` `{0 b, 1 b}`, and all-`PairA`).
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

section B1TypeIIRankGe3RayAB4Disj

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: Universal Linear-Algebra, PSD Kernel, `uY`-Diagonal & 6-State Alignment Helpers -/

/-- PSD kernel characterization: if `⟨v | ω | v⟩ = 0` for `ctx.ω`, then `ω *ᵥ v = 0`. -/
lemma omega_mulVec_zero_of_quad_zero
    {ctx : QuantumContext B} {v : Path → ℂ}
    (hQ : star v ⬝ᵥ ctx.ω.matrix.mulVec v = 0) :
    ctx.ω.matrix.mulVec v = 0 := by
  set u : Path → ℂ := ctx.ω.matrix.mulVec v
  have hHerm : ∀ x1 x2 : Path, star (ctx.ω.matrix x2 x1) = ctx.ω.matrix x1 x2 := fun x1 x2 => by
    have h := congrFun (congrFun ctx.ω.positive.1.eq x1) x2
    simpa [Matrix.conjTranspose_apply] using h
  have hCross : star u ⬝ᵥ ctx.ω.matrix.mulVec v = star u ⬝ᵥ u := rfl
  have hCross' : star v ⬝ᵥ ctx.ω.matrix.mulVec u = star u ⬝ᵥ u := by
    have h1 : star v ⬝ᵥ ctx.ω.matrix.mulVec u =
        ∑ p2 : Path, (∑ p1 : Path, star (v p1) * ctx.ω.matrix p1 p2) * u p2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    have h2 : ∀ p2 : Path, (∑ p1 : Path, star (v p1) * ctx.ω.matrix p1 p2) = star (u p2) := by
      intro p2
      simp only [u, Matrix.mulVec, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun p1 _ => by rw [hHerm p1 p2, mul_comm]
    rw [h1]; simp_rw [h2]; rfl
  have huNorm_re : (star u ⬝ᵥ u).re = ∑ p : Path, ‖u p‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  set s : ℝ := ∑ p : Path, ‖u p‖ ^ 2
  set c : ℝ := (star u ⬝ᵥ ctx.ω.matrix.mulVec u).re
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hc0 : 0 ≤ c := (omega_quad_nonneg (ctx := ctx) u).1
  have hQuadReal : ∀ t : ℝ, 0 ≤ 2 * t * s + t ^ 2 * c := by
    intro t
    have hNonneg := (omega_quad_nonneg (ctx := ctx) (fun p => v p + (t : ℂ) * u p)).1
    have hExp : star (fun p => v p + (t : ℂ) * u p) ⬝ᵥ
          ctx.ω.matrix.mulVec (fun p => v p + (t : ℂ) * u p) =
        (star v ⬝ᵥ ctx.ω.matrix.mulVec v) + (t : ℂ) * (star v ⬝ᵥ ctx.ω.matrix.mulVec u) +
        (t : ℂ) * (star u ⬝ᵥ ctx.ω.matrix.mulVec v) +
        ((t : ℂ) ^ 2) * (star u ⬝ᵥ ctx.ω.matrix.mulVec u) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_add, star_mul',
        Complex.star_def, Complex.conj_ofReal, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hExp, hQ, hCross, hCross'] at hNonneg
    have hRe : ((0 : ℂ) + (t : ℂ) * (star u ⬝ᵥ u) + (t : ℂ) * (star u ⬝ᵥ u) +
        (t : ℂ) ^ 2 * (star u ⬝ᵥ ctx.ω.matrix.mulVec u)).re = 2 * t * s + t ^ 2 * c := by
      rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
      simp only [zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, huNorm_re]
      dsimp only [s, c]; ring
    linarith
  have hs_eq : s = 0 := by
    by_contra hne
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hne)
    have h1 := hQuadReal (-(s / (c + 1)))
    have hden : (0 : ℝ) < c + 1 := by linarith
    have hNeg : 2 * (-(s / (c + 1))) * s + (-(s / (c + 1))) ^ 2 * c < 0 := by
      have hId : 2 * (-(s / (c + 1))) * s + (-(s / (c + 1))) ^ 2 * c =
          -(s ^ 2 * (c + 2) / (c + 1) ^ 2) := by field_simp [ne_of_gt hden]; ring
      rw [hId]
      have hNum : 0 < s ^ 2 * (c + 2) := mul_pos (sq_pos_of_pos hs_pos) (by linarith)
      have hDen2 : 0 < (c + 1) ^ 2 := sq_pos_of_pos hden
      linarith [div_pos hNum hDen2]
    linarith
  ext p
  have hp0 : ‖u p‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg _)).mp hs_eq p (Finset.mem_univ p)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Four unit complex numbers summing to zero contain an antipodal pair among the first three. -/
lemma four_unit_sum_zero_exists_neg {w0 w1 w2 w3 : ℂ}
    (h0 : ‖w0‖ = 1) (h1 : ‖w1‖ = 1) (h2 : ‖w2‖ = 1) (h3 : ‖w3‖ = 1)
    (hSum : w0 + w1 + w2 + w3 = 0) :
    w0 = -w1 ∨ w0 = -w2 ∨ w1 = -w2 := by
  have hw0 := norm_one_mul_star h0; have hw1 := norm_one_mul_star h1
  have hw2 := norm_one_mul_star h2; have hw3 := norm_one_mul_star h3
  have hw3_eq : w3 = -(w0 + w1 + w2) := by linear_combination hSum
  have hProd : (w0 + w1) * (w0 + w2) * (w1 + w2) * (star w0 * star w1 * star w2) = 0 := by
    have h1' : (w0 + w1 + w2) * (star w0 + star w1 + star w2) - 1 = 0 := by
      have : (w0 + w1 + w2) * (star w0 + star w1 + star w2) = w3 * star w3 := by
        rw [hw3_eq, star_neg, star_add, star_add]; ring
      rw [this, hw3, sub_self]
    have h2' : (w0 + w1) * (w0 + w2) * (w1 + w2) * (star w0 * star w1 * star w2) =
        (w0 * star w0) * (w1 * star w1) * (w2 * star w2) * 2 +
        (w0 * star w0) * (w1 * star w1) * (w0 * star w2 + w1 * star w2) +
        (w0 * star w0) * (w2 * star w2) * (w0 * star w1 + w2 * star w1) +
        (w1 * star w1) * (w2 * star w2) * (w1 * star w0 + w2 * star w0) := by ring
    rw [h2', hw0, hw1, hw2]
    have h3' : (w0 + w1 + w2) * (star w0 + star w1 + star w2) - 1 =
        (w0 * star w0) + (w1 * star w1) + (w2 * star w2) - 1 +
        (w0 * star w1 + w1 * star w0) + (w0 * star w2 + w2 * star w0) +
        (w1 * star w2 + w2 * star w1) := by ring
    rw [h3', hw0, hw1, hw2] at h1'
    linear_combination h1'
  have hNe : star w0 * star w1 * star w2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · intro hz; rw [hz, mul_zero] at hw0; norm_num at hw0
    · intro hz; rw [hz, mul_zero] at hw1; norm_num at hw1
    · intro hz; rw [hz, mul_zero] at hw2; norm_num at hw2
  have hZero : (w0 + w1) * (w0 + w2) * (w1 + w2) = 0 := (mul_eq_zero.mp hProd).resolve_right hNe
  rcases mul_eq_zero.mp hZero with h012 | h12
  · rcases mul_eq_zero.mp h012 with h01 | h02
    · exact Or.inl (by linear_combination h01)
    · exact Or.inr (Or.inl (by linear_combination h02))
  · exact Or.inr (Or.inr (by linear_combination h12))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Frobenius norm of a `2×2` rank-1 outer product `|u⟩⟨v|` with unit vectors `u, v` is `1`. -/
lemma outer_unit_frob_one {u v : Qubit → ℂ}
    (hu : ∑ i : Qubit, star (u i) * u i = 1) (hv : ∑ j : Qubit, star (v j) * v j = 1) :
    ∑ i : Qubit, ∑ j : Qubit, ‖u i * star (v j)‖ ^ 2 = 1 := by
  have hSum : ∀ w : Qubit → ℂ, ∑ i : Qubit, star (w i) * w i = 1 → ∑ i : Qubit, ‖w i‖ ^ 2 = 1 := by
    intro w hw
    have hRe := congrArg Complex.re hw
    simp only [Complex.re_sum, Complex.one_re] at hRe
    rw [← hRe]
    refine Finset.sum_congr rfl fun i _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc ∑ i : Qubit, ∑ j : Qubit, ‖u i * star (v j)‖ ^ 2
      = ∑ i : Qubit, ‖u i‖ ^ 2 * ∑ j : Qubit, ‖v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star, mul_pow]
    _ = (∑ i : Qubit, ‖u i‖ ^ 2) * (∑ j : Qubit, ‖v j‖ ^ 2) := by rw [← Finset.sum_mul]
    _ = 1 * 1 := by rw [hSum u hu, hSum v hv]
    _ = 1 := one_mul 1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Universal `|M| = 3` Kill (`four_unit_orth_triple_false`):**
Two orthogonal unit-modulus 4-tuples `u, v : Fin 4 → ℂ` cannot both annihilate 3 unit-Frobenius
`2×2` matrices `X0, X1, X2`. -/
lemma four_unit_orth_triple_false
    {u v : Fin 4 → ℂ} {X0 X1 X2 : CMatrix Qubit Qubit}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hOrth : ∑ i : Fin 4, u i * star (v i) = 0)
    (hX0 : ∑ i : Qubit, ∑ j : Qubit, ‖X0 i j‖ ^ 2 = 1)
    (hX1 : ∑ i : Qubit, ∑ j : Qubit, ‖X1 i j‖ ^ 2 = 1)
    (hX2 : ∑ i : Qubit, ∑ j : Qubit, ‖X2 i j‖ ^ 2 = 1)
    (hEqU : u 0 • X0 + u 1 • X1 + u 2 • X2 = 0)
    (hEqV : v 0 • X0 + v 1 • X1 + v 2 • X2 = 0) :
    False := by
  let w : Fin 4 → ℂ := fun i => u i * star (v i)
  have hw : ∀ i, ‖w i‖ = 1 := fun i => by simp [w, hu i, hv i]
  have hwSum : w 0 + w 1 + w 2 + w 3 = 0 := by
    simpa [w, Fin.sum_univ_four, add_assoc] using hOrth
  have hKill : ∀ (c0 c1 c2 : ℂ) (Y0 Y1 Y2 : CMatrix Qubit Qubit),
      ‖c0‖ = 1 → ‖c1‖ = 1 → ‖c2‖ = 1 → c0 = -c1 →
      (∑ i, ∑ j, ‖Y0 i j‖ ^ 2 = 1) → (∑ i, ∑ j, ‖Y1 i j‖ ^ 2 = 1) → (∑ i, ∑ j, ‖Y2 i j‖ ^ 2 = 1) →
      Y0 + Y1 + Y2 = 0 → c0 • Y0 + c1 • Y1 + c2 • Y2 = 0 → False := by
    intro c0 c1 c2 Y0 Y1 Y2 hc0 _hc1 hc2 hNeg hY0 hY1 hY2 hS1 hS2
    let lam : ℂ := c2 * star c0
    have hlam : ‖lam‖ = 1 := by simp [lam, hc0, hc2]
    have hS2' : Y0 - Y1 + lam • Y2 = 0 := by
      have h := congrArg (fun M => star c0 • M) hS2
      simp only [smul_add, smul_smul, smul_zero] at h
      have hc0s : star c0 * c0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hc0
      have hc1_eq : c1 = -c0 := by linear_combination hNeg
      have h' : (star c0 * c0) • Y0 + (star c0 * (-c0)) • Y1 + (star c0 * c2) • Y2 = 0 := by
        simpa [hc1_eq] using h
      rw [hc0s, show star c0 * -c0 = -1 by rw [mul_neg, hc0s],
        show star c0 * c2 = lam by dsimp only [lam]; ring] at h'
      ext i j
      have hij := congrFun (congrFun h' i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, one_mul, neg_mul, sub_eq_add_neg] at hij ⊢
      exact hij
    -- Add `hS1 + hS2'`: `2 • Y0 = -(1 + lam) • Y2`
    have hAdd : (2 : ℂ) • Y0 = -(1 + lam) • Y2 := by
      ext i j
      have h1 := congrFun (congrFun hS1 i) j
      have h2 := congrFun (congrFun hS2' i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at h1 h2 ⊢
      linear_combination h1 + h2
    -- Compare squared Frobenius norms: `4 = ‖1 + lam‖ ^ 2`
    have hNormEq : (4 : ℝ) = ‖1 + lam‖ ^ 2 := by
      have hL : ∑ i : Qubit, ∑ j : Qubit, ‖((2 : ℂ) • Y0) i j‖ ^ 2 = 4 := by
        have : ∑ i : Qubit, ∑ j : Qubit, ‖((2 : ℂ) • Y0) i j‖ ^ 2 =
            4 * ∑ i : Qubit, ∑ j : Qubit, ‖Y0 i j‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]; ring
        rw [this, hY0, mul_one]
      have hR : ∑ i : Qubit, ∑ j : Qubit, ‖(-(1 + lam) • Y2) i j‖ ^ 2 = ‖1 + lam‖ ^ 2 := by
        have : ∑ i : Qubit, ∑ j : Qubit, ‖(-(1 + lam) • Y2) i j‖ ^ 2 =
            ‖1 + lam‖ ^ 2 * ∑ i : Qubit, ∑ j : Qubit, ‖Y2 i j‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, mul_pow]
        rw [this, hY2, mul_one]
      rw [← hL, ← hR, hAdd]
    have hLamOne : lam = 1 := by
      have hRe : (1 + lam).re ^ 2 + (1 + lam).im ^ 2 = 4 := by
        have hsq := Complex.sq_norm (1 + lam)
        rw [Complex.normSq_apply] at hsq
        nlinarith [hNormEq]
      have hLamSq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
        have hsq := Complex.sq_norm lam
        rw [hlam, Complex.normSq_apply] at hsq
        nlinarith
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at hRe
      have hRe1 : lam.re = 1 := by nlinarith
      have hIm0 : lam.im = 0 := by nlinarith
      exact Complex.ext hRe1 hIm0
    -- Subtract `hS1 - hS2'`: `2 • Y1 + (1 - lam) • Y2 = 0`, so `Y1 = 0`!
    have hY1_zero : Y1 = 0 := by
      ext i j
      have h1 := congrFun (congrFun hS1 i) j
      have h2 := congrFun (congrFun hS2' i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, hLamOne, one_mul] at h1 h2 ⊢
      have h2Y1 : (2 : ℂ) * Y1 i j = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp h2Y1).resolve_left (by norm_num)
    rw [hY1_zero] at hY1
    simp at hY1
  let Y0 : CMatrix Qubit Qubit := v 0 • X0
  let Y1 : CMatrix Qubit Qubit := v 1 • X1
  let Y2 : CMatrix Qubit Qubit := v 2 • X2
  have hFrobSmul : ∀ (c : ℂ) (X : CMatrix Qubit Qubit), ‖c‖ = 1 →
      (∑ i, ∑ j, ‖X i j‖ ^ 2 = 1) → (∑ i, ∑ j, ‖(c • X) i j‖ ^ 2 = 1) := by
    intro c X hc hX
    have : ∑ i, ∑ j, ‖(c • X) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [this, hc, hX]; ring
  have hY0 : ∑ i, ∑ j, ‖Y0 i j‖ ^ 2 = 1 := hFrobSmul (v 0) X0 (hv 0) hX0
  have hY1 : ∑ i, ∑ j, ‖Y1 i j‖ ^ 2 = 1 := hFrobSmul (v 1) X1 (hv 1) hX1
  have hY2 : ∑ i, ∑ j, ‖Y2 i j‖ ^ 2 = 1 := hFrobSmul (v 2) X2 (hv 2) hX2
  have hEqW : w 0 • Y0 + w 1 • Y1 + w 2 • Y2 = 0 := by
    have hmul : ∀ i : Fin 4, w i * v i = u i := fun i => by
      dsimp only [w]; rw [mul_assoc, show star (v i) * v i = 1 by rw [mul_comm]; exact norm_one_mul_star (hv i), mul_one]
    simpa [Y0, Y1, Y2, smul_smul, hmul] using hEqU
  rcases four_unit_sum_zero_exists_neg (hw 0) (hw 1) (hw 2) (hw 3) hwSum with h01 | h02 | h12
  · exact hKill (w 0) (w 1) (w 2) Y0 Y1 Y2 (hw 0) (hw 1) (hw 2) h01 hY0 hY1 hY2 hEqV hEqW
  · exact hKill (w 0) (w 2) (w 1) Y0 Y2 Y1 (hw 0) (hw 2) (hw 1) h02 hY0 hY2 hY1
      (by ext i j; have h := congrFun (congrFun hEqV i) j; simp [Y0, Y1, Y2] at h ⊢; linear_combination h)
      (by ext i j; have h := congrFun (congrFun hEqW i) j; simp [Y0, Y1, Y2] at h ⊢; linear_combination h)
  · exact hKill (w 1) (w 2) (w 0) Y1 Y2 Y0 (hw 1) (hw 2) (hw 0) h12 hY1 hY2 hY0
      (by ext i j; have h := congrFun (congrFun hEqV i) j; simp [Y0, Y1, Y2] at h ⊢; linear_combination h)
      (by ext i j; have h := congrFun (congrFun hEqW i) j; simp [Y0, Y1, Y2] at h ⊢; linear_combination h)

/-- **Universal `PairA` `mA` Annihilation (`ab4_pairA_mA_omega_zero`):**
In `ColRayAB4 W m` with `vA = φ • uY t0`, `vAperp = φp • uY (1 - t0)`, if `r a b` is paired by `g`
with `r' ≠ r a b` into `{k, k'}` (where `r'` misses all 4 rows of `m`, and `k` is the `t0` output
row so `W'_{k, m}` carries `uY s`), then for ANY `b0 : Qubit` (and ALL 6 states of `mA b0`),
`mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k (mA b0))ᴴ = 0`! -/
lemma ab4_pairA_mA_omega_zero
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat}
    {qA r0 r' k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φp : ℂ}
    {vBA : Qubit → ℂ} {ηA : ℂ} {ψ0 : Path → ℂ} {rA : Bus}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hφp : ‖φp‖ = 1) (hvBA : ∑ d : Qubit, star (vBA d) * vBA d = 1)
    (hηA : ‖ηA‖ = 1) (hψ0 : ∑ p : Path, star (ψ0 p) * ψ0 p = 1)
    (hRowA : RowRayAB4 W rA)
    (hWA_rA : ∀ x y c d, W ((c, d), rA) ((x, y), qA) = ηA * (φp * uY (1 - t0) c) * vBA d * star (ψ0 (x, y)))
    (hColG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hW_r0_qA : mediatorBlock W r0 qA = 0 ∨
      ∃ (ηA0 : ℂ) (vBA0 : Qubit → ℂ) (ψA0 : Path → ℂ),
        ∀ x y c d, W ((c, d), r0) ((x, y), qA) = ηA0 * (φp * uY (1 - t0) c) * vBA0 d * star (ψA0 (x, y))) :
    ctx.ω.matrix * (mediatorBlock (localLiftA g * W) k0 qA)ᴴ = 0 := by
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have huY_orth : ∑ a : Qubit, star (uY t0 a) * uY (1 - t0) a = 0 := by
    simpa [ht_ne] using uY_orth t0 (1 - t0)
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk01 hr' hColG0 hColG0' hRowG0 hRowG1
  -- First show the `r0` part of `W'_{k0, qA}` is always 0!
  have hR0_zero : ∀ d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r0) ((x, y), qA) = 0 := by
    intro d x y
    rcases hW_r0_qA with hZ | ⟨ηA0, vBA0, ψA0, hF⟩
    · apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), r0) ((x, y), qA) = 0 := congrFun (congrFun hZ (a', d)) (x, y)
      rw [hz, mul_zero]
    · simp_rw [hF]
      calc ∑ a' : Qubit, star (uY t0 a') * (ηA0 * (φp * uY (1 - t0) a') * vBA0 d * star (ψA0 (x, y)))
          = (∑ a' : Qubit, star (uY t0 a') * uY (1 - t0) a') * (ηA0 * φp * vBA0 d * star (ψA0 (x, y))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
        _ = 0 := by rw [huY_orth, zero_mul]
  -- Nonzero witness on `(rA, qA)`:
  have hNZ_rA : mediatorBlock W rA qA ≠ 0 := by
    intro hZ
    obtain ⟨c, hc⟩ := unit_vec_ne_zero (show ∑ a : Qubit, star (uY (1 - t0) a) * uY (1 - t0) a = 1 by
      simpa using uY_orth (1 - t0) (1 - t0))
    obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBA
    have hψne : ∃ p : Path, ψ0 p ≠ 0 := by
      by_contra h; push_neg at h; simp [h] at hψ0
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have h0 : W ((c, d), rA) ((x, y), qA) = 0 := congrFun (congrFun hZ (c, d)) (x, y)
    rw [hWA_rA] at h0
    have hηne : ηA ≠ 0 := fun h => by rw [h, norm_zero] at hηA; norm_num at hηA
    have hφne : φp ≠ 0 := fun h => by rw [h, norm_zero] at hφp; norm_num at hφp
    have hSne : star (ψ0 (x, y)) ≠ 0 := fun h => hxy (star_eq_zero.mp h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hηne (mul_ne_zero hφne hc)) hd) hSne h0
  -- Helper: if `W_{r', qA}` has Alice ray proportional to `uY (1 - t0)`, then `W'_{k0, qA} = 0`!
  have hOfAligned : (∀ d x y, ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r') ((x, y), qA) = 0) →
      ctx.ω.matrix * (mediatorBlock (localLiftA g * W) k0 qA)ᴴ = 0 := by
    intro hR'
    have hBlkZ : mediatorBlock (localLiftA g * W) k0 qA = 0 := by
      ext ⟨c, d⟩ ⟨x, y⟩
      change (localLiftA g * W) ((c, d), k0) ((x, y), qA) = 0
      rw [hK0, hR0_zero, hR']; simp
    rw [hBlkZ, Matrix.conjTranspose_zero, Matrix.mul_zero]
  -- Extract Alice-ray alignment from `qA` being `ColRayAB4 | ColHalfMergeA | ColHalfMergeB`:
  have hRayEq : ∀ (vA_q : Qubit → ℂ), (∑ c : Qubit, star (vA_q c) * vA_q c = 1) →
      (∃ (η' : ℂ) (vB' : Qubit → ℂ) (ψ' : Path → ℂ),
        (∑ d : Qubit, star (vB' d) * vB' d = 1) ∧ (∑ p : Path, star (ψ' p) * ψ' p = 1) ∧ ‖η'‖ = 1 ∧
        ∀ x y c d, W ((c, d), rA) ((x, y), qA) = η' * vA_q c * vB' d * star (ψ' (x, y))) →
      ∑ a' : Qubit, star (uY t0 a') * vA_q a' = 0 := by
    intro vA_q hvAq ⟨η', vB', ψ', hvB', hψ', hη', hF'⟩
    obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB'
    have hψne : ∃ p : Path, ψ' p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ'
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have hη'ne : η' ≠ 0 := fun h => by rw [h, norm_zero] at hη'; norm_num at hη'
    have hSne : star (ψ' (x, y)) ≠ 0 := fun h => hxy (star_eq_zero.mp h)
    have hScale : ∀ c : Qubit, (η' * vB' d * star (ψ' (x, y))) * vA_q c =
        (ηA * φp * vBA d * star (ψ0 (x, y))) * uY (1 - t0) c := by
      intro c
      have hEq := (hF' x y c d).symm.trans (hWA_rA x y c d)
      linear_combination hEq
    have hDen : η' * vB' d * star (ψ' (x, y)) ≠ 0 := mul_ne_zero (mul_ne_zero hη'ne hd) hSne
    have hMul : (η' * vB' d * star (ψ' (x, y))) * ∑ a' : Qubit, star (uY t0 a') * vA_q a' = 0 := by
      rw [Finset.mul_sum]
      calc ∑ a' : Qubit, (η' * vB' d * star (ψ' (x, y))) * (star (uY t0 a') * vA_q a')
          = ∑ a' : Qubit, star (uY t0 a') * ((η' * vB' d * star (ψ' (x, y))) * vA_q a') :=
              Finset.sum_congr rfl fun a' _ => by ring
        _ = ∑ a' : Qubit, star (uY t0 a') * ((ηA * φp * vBA d * star (ψ0 (x, y))) * uY (1 - t0) a') :=
              Finset.sum_congr rfl fun a' _ => by rw [hScale a']
        _ = (ηA * φp * vBA d * star (ψ0 (x, y))) * ∑ a' : Qubit, star (uY t0 a') * uY (1 - t0) a' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
        _ = 0 := by rw [huY_orth, mul_zero]
    exact (mul_eq_zero.mp hMul).resolve_left hDen
  -- Now inspect the state of `qA`:
  rcases ab4_row_to_colAB4_or_hm hAuto hRowA hNZ_rA with hAB4 | hHMA | hHMB
  · -- `ColRayAB4 W qA`: constant Alice ray `vAq` on ALL nonzero rows of `qA`!
    rcases hAB4 with ⟨rQ, vAq, vBq, ηq, ψq, _, _, _, _, _, _, _, _, _, hSuppQ, hvAq, hvBq, hηq, hψq, hWq, _⟩
    have hrA_in : ∃ a b, rA = rQ a b := by
      by_contra h; push_neg at h; exact hNZ_rA (hSuppQ rA h)
    obtain ⟨aA, bA, hrA_eq⟩ := hrA_in
    have hOrth_vAq : ∑ a' : Qubit, star (uY t0 a') * vAq a' = 0 :=
      hRayEq vAq hvAq ⟨ηq aA bA, vBq, ψq aA bA, hvBq, by simpa using hψq aA bA aA bA, hηq aA bA,
        fun x y c d => by rw [hrA_eq]; exact hWq aA bA x y c d⟩
    apply hOfAligned; intro d x y
    by_cases hIn : ∃ a b, r' = rQ a b
    · obtain ⟨a', b', hr'_eq⟩ := hIn
      simp_rw [hr'_eq, hWq a' b']
      calc ∑ c' : Qubit, star (uY t0 c') * (ηq a' b' * vAq c' * vBq d * star (ψq a' b' (x, y)))
          = (∑ c' : Qubit, star (uY t0 c') * vAq c') * (ηq a' b' * vBq d * star (ψq a' b' (x, y))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => by ring
        _ = 0 := by rw [hOrth_vAq, zero_mul]
    · push_neg at hIn
      have hZ := hSuppQ r' hIn
      apply Finset.sum_eq_zero; intro a' _
      have hz : W ((a', d), r') ((x, y), qA) = 0 := congrFun (congrFun hZ (a', d)) (x, y)
      rw [hz, mul_zero]
  · -- `ColHalfMergeA W qA`: `l0, l1` carry `wA ⊥ uY t0`, and `k0_hm` has `L0ᴴ *ᵥ uY t0 ∈ ker(ω)`!
    rcases hHMA with ⟨mB_h, mA1_h, k0_h, l0_h, l1_h, wA_h, wAp_h, vB_h, vBp_h, vBA_h,
      L0_h, V0_h, η0_h, η1_h, ηB0_h, ηB1_h, ηA0_h, ηA1_h, ψ0_h, ψ1_h,
      hmB_h, hmA1_h, hmBA1_h, hk0l0_h, hk0l1_h, hl01_h,
      hwA_h, hwAp_h, hwAorth_h, hvB_h, hvBp_h, _hvBorth_h, hvBA_h,
      hL0_h, hV0L_h, hV0R_h, hη0_h, hη1_h, hηB0_h, hηB1_h, hηA0_h, hηA1_h,
      hψ0_h, hψ1_h, hψ01_h, hL0ψ0_h, hL0ψ1_h, _hRl0, _hRl1,
      hSupp_h, hSuppK0_h, hWk0m_h, hWk0B_h, hWl0m_h, hWl1m_h, hWl0B_h, hWl1B_h,
      hWl0A_h, hWl1A_h, hSignA_h, hLamB_h⟩
    -- First show `rA ∈ {l0_h, l1_h}` (cannot be `k0_h`, since `k0_h` has rank 2 on `qA`, whereas `W_{rA, qA}` has rank 1)!
    have hrA_ne_k0 : rA ≠ k0_h := by
      intro hEq; subst hEq
      -- On `k0_h`, `W ((c, d), k0_h) ((x, y), qA) = vB_h d * L0_h c (x, y)` has `L0_h * L0_hᴴ = 1` (rank 2),
      -- while `hWA_rA` has Alice ray `uY (1 - t0)` so `∑ a, star (uY t0 a) * W ((a, d), k0_h) = 0`!
      have hZeroRow : ∀ x y, ∑ a' : Qubit, star (uY t0 a') * L0_h a' (x, y) = 0 := by
        obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB_h
        intro x y
        have h1 : vB_h d0 * ∑ a' : Qubit, star (uY t0 a') * L0_h a' (x, y) = 0 := by
          rw [Finset.mul_sum]
          calc ∑ a' : Qubit, vB_h d0 * (star (uY t0 a') * L0_h a' (x, y))
              = ∑ a' : Qubit, star (uY t0 a') * W ((a', d0), rA) ((x, y), qA) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hWk0m_h]; ring
            _ = ∑ a' : Qubit, star (uY t0 a') * (ηA * (φp * uY (1 - t0) a') * vBA d0 * star (ψ0 (x, y))) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hWA_rA]
            _ = (∑ a' : Qubit, star (uY t0 a') * uY (1 - t0) a') * (ηA * φp * vBA d0 * star (ψ0 (x, y))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [huY_orth, zero_mul]
        exact (mul_eq_zero.mp h1).resolve_left hd0
      -- Contradicts `L0_h * L0_hᴴ = 1` applied to `uY t0`!
      have hNorm : ∑ p : Path, (∑ a' : Qubit, star (uY t0 a') * L0_h a' p) *
          star (∑ a' : Qubit, star (uY t0 a') * L0_h a' p) = 1 := by
        have h1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t0 a1) * (L0_h * L0_hᴴ) a1 a2 * uY t0 a2 = 1 := by
          rw [hL0_h]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]; simpa using uY_orth t0 t0
        rw [← h1]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hZeroRow, zero_mul, Finset.sum_const_zero] at hNorm
      norm_num at hNorm
    have hrA_in : rA = l0_h ∨ rA = l1_h := by
      by_contra h; push_neg at h
      exact hNZ_rA (hSupp_h rA hrA_ne_k0 h.1 h.2).1
    have hOrth_wA : ∑ a' : Qubit, star (uY t0 a') * wA_h a' = 0 := by
      rcases hrA_in with rfl | rfl
      · exact hRayEq wA_h hwA_h ⟨η0_h, vB_h, ψ0_h, hvB_h, hψ0_h, hη0_h, hWl0m_h⟩
      · exact hRayEq wA_h hwA_h ⟨η1_h, vB_h, ψ1_h, hvB_h, hψ1_h, hη1_h, hWl1m_h⟩
    by_cases hr'_k0 : r' = k0_h
    · -- **`r' = k0_h`:** `L0_hᴴ *ᵥ uY t0 ∈ ker(ω)` via `colHalfMergeA_L0_omega_rank1`!
      subst hr'_k0
      obtain ⟨_, _, hL0ω, _⟩ := colHalfMergeA_L0_omega_rank1 data hW hmB_h hmA1_h hmBA1_h
        hk0l0_h hk0l1_h hl01_h hwA_h hwAp_h hwAorth_h hvB_h hvBp_h hvBA_h hL0_h hV0L_h hV0R_h
        hη0_h hη1_h hηB0_h hηB1_h hηA0_h hηA1_h hψ0_h hψ1_h hψ01_h hL0ψ0_h hL0ψ1_h
        hSupp_h hSuppK0_h hWk0m_h hWk0B_h hWl0m_h hWl1m_h hWl0B_h hWl1B_h hWl0A_h hWl1A_h hSignA_h hLamB_h
      let ξ : Path → ℂ := L0_hᴴ.mulVec (uY t0)
      have hQuad0 : star ξ ⬝ᵥ ctx.ω.matrix.mulVec ξ = 0 := by
        have hCalc : star ξ ⬝ᵥ ctx.ω.matrix.mulVec ξ =
            star (uY t0) ⬝ᵥ (L0_h * ctx.ω.matrix * L0_hᴴ).mulVec (uY t0) := by
          simp only [ξ, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [hCalc, hL0ω]
        have hCalc2 : star (uY t0) ⬝ᵥ (((2 : ℂ)⁻¹ • Matrix.vecMulVec wA_h (star wA_h)).mulVec (uY t0)) =
            (2 : ℂ)⁻¹ * (∑ a : Qubit, star (uY t0 a) * wA_h a) * star (∑ a : Qubit, star (uY t0 a) * wA_h a) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
            Pi.star_apply, smul_eq_mul, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [hCalc2, hOrth_wA, mul_zero, zero_mul]
      have hKer : ctx.ω.matrix.mulVec ξ = 0 := omega_mulVec_zero_of_quad_zero hQuad0
      ext p ⟨c, d⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
      change ∑ q : Path, ctx.ω.matrix p q * star ((localLiftA g * W) ((c, d), k0) (q, qA)) = 0
      have hEnt : ∀ q : Path, star ((localLiftA g * W) ((c, d), k0) (q, qA)) =
          star (uY (1 - s) c * z01 * vB_h d) * ξ q := by
        intro ⟨x, y⟩
        rw [hK0, hR0_zero, mul_zero, zero_add]
        simp_rw [hWk0m_h]
        have hSum : (∑ a' : Qubit, star (uY t0 a') * (vB_h d * L0_h a' (x, y))) =
            vB_h d * star (ξ (x, y)) := by
          simp only [ξ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
        rw [hSum]; simp only [star_mul', star_star]; ring
      simp_rw [hEnt]
      calc ∑ q : Path, ctx.ω.matrix p q * (star (uY (1 - s) c * z01 * vB_h d) * ξ q)
          = star (uY (1 - s) c * z01 * vB_h d) * (ctx.ω.matrix.mulVec ξ p) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
        _ = 0 := by rw [hKer, Pi.zero_apply, mul_zero]
    · -- `r' ≠ k0_h`: either `r' ∈ {l0_h, l1_h}` (`wA_h ⊥ uY t0`) or `W_{r', qA} = 0`!
      apply hOfAligned; intro d x y
      by_cases h1 : r' = l0_h
      · subst h1; simp_rw [hWl0m_h]
        calc ∑ a' : Qubit, star (uY t0 a') * (η0_h * wA_h a' * vB_h d * star (ψ0_h (x, y)))
            = (∑ a' : Qubit, star (uY t0 a') * wA_h a') * (η0_h * vB_h d * star (ψ0_h (x, y))) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
          _ = 0 := by rw [hOrth_wA, zero_mul]
      · by_cases h2 : r' = l1_h
        · subst h2; simp_rw [hWl1m_h]
          calc ∑ a' : Qubit, star (uY t0 a') * (η1_h * wA_h a' * vB_h d * star (ψ1_h (x, y)))
              = (∑ a' : Qubit, star (uY t0 a') * wA_h a') * (η1_h * vB_h d * star (ψ1_h (x, y))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [hOrth_wA, zero_mul]
        · have hZ := (hSupp_h r' hr'_k0 h1 h2).1
          apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r') ((x, y), qA) = 0 := congrFun (congrFun hZ (a', d)) (x, y)
          rw [hz, mul_zero]
  · -- `ColHalfMergeB W qA`: ALL 3 rows (`k0, l0, l1`) share the EXACT SAME Alice ray `vA_h`!
    rcases hHMB with ⟨mA_h, mB1_h, k0_h, l0_h, l1_h, wB_h, wBp_h, vA_h, vAp_h, vAB_h,
      R0_h, V0_h, η0_h, η1_h, ηA0_h, ηA1_h, ηB0_h, ηB1_h, ψ0_h, ψ1_h,
      _, _, _, _, _, _, _, _, _, hvA_h, _, _, _, hR0_h, _, _,
      hη0_h, hη1_h, _, _, _, _, hψ0_h, hψ1_h, _, _, _, _, _,
      hSupp_h, _, hWk0m_h, _, hWl0m_h, hWl1m_h, _, _, _, _, _, _⟩
    -- Notice `vA_h` is the Alice ray on `k0_h`, `l0_h`, AND `l1_h`!
    -- Show `∑ a', star (uY t0 a') * vA_h a' = 0` directly from `rA`!
    have hOrth_vA : ∑ a' : Qubit, star (uY t0 a') * vA_h a' = 0 := by
      by_cases h1 : rA = k0_h
      · subst h1
        have hRowK0 : ∀ x y c d, W ((c, d), rA) ((x, y), qA) = vA_h c * R0_h d (y, x) := by
          intro x y c d; exact hWk0m_h y x d c
        have hR0_ne : ∃ d x y, R0_h d (y, x) ≠ 0 := by
          by_contra h; push_neg at h
          have h1 := congrFun (congrFun hR0_h 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Fintype.sum_prod_type] at h1
          have hz : ∑ a : Qubit, ∑ b : Qubit, R0_h 0 (a, b) * star (R0_h 0 (a, b)) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [h 0 b a, zero_mul]
          rw [hz] at h1; norm_num at h1
        obtain ⟨d, x, y, hne⟩ := hR0_ne
        have hMul : R0_h d (y, x) * ∑ a' : Qubit, star (uY t0 a') * vA_h a' = 0 := by
          rw [Finset.mul_sum]
          calc ∑ a' : Qubit, R0_h d (y, x) * (star (uY t0 a') * vA_h a')
              = ∑ a' : Qubit, star (uY t0 a') * W ((a', d), rA) ((x, y), qA) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hRowK0]; ring
            _ = ∑ a' : Qubit, star (uY t0 a') * (ηA * (φp * uY (1 - t0) a') * vBA d * star (ψ0 (x, y))) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hWA_rA]
            _ = (∑ a' : Qubit, star (uY t0 a') * uY (1 - t0) a') * (ηA * φp * vBA d * star (ψ0 (x, y))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [huY_orth, zero_mul]
        exact (mul_eq_zero.mp hMul).resolve_left hne
      · by_cases h2 : rA = l0_h
        · subst h2
          exact hRayEq vA_h hvA_h ⟨η0_h, wB_h, fun p => ψ0_h p.swap, by assumption,
            by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ0_h,
            hη0_h, fun x y c d => by
              have h : W ((c, d), rA) ((x, y), qA) = η0_h * wB_h d * vA_h c * star (ψ0_h (y, x)) := hWl0m_h y x d c
              dsimp only [Prod.swap]; rw [h]; ring⟩
        · by_cases h3 : rA = l1_h
          · subst h3
            exact hRayEq vA_h hvA_h ⟨η1_h, wB_h, fun p => ψ1_h p.swap, by assumption,
              by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ1_h,
              hη1_h, fun x y c d => by
                have h : W ((c, d), rA) ((x, y), qA) = η1_h * wB_h d * vA_h c * star (ψ1_h (y, x)) := hWl1m_h y x d c
                dsimp only [Prod.swap]; rw [h]; ring⟩
          · exact (hNZ_rA (by
              have hZ := (hSupp_h rA h1 h2 h3).1
              ext ⟨c, d⟩ ⟨x, y⟩; exact congrFun (congrFun hZ (d, c)) (y, x))).elim
    apply hOfAligned; intro d x y
    by_cases h1 : r' = k0_h
    · subst h1
      have hRowK0 : ∀ c, W ((c, d), r') ((x, y), qA) = vA_h c * R0_h d (y, x) := fun c => hWk0m_h y x d c
      simp_rw [hRowK0]
      calc ∑ a' : Qubit, star (uY t0 a') * (vA_h a' * R0_h d (y, x))
          = (∑ a' : Qubit, star (uY t0 a') * vA_h a') * R0_h d (y, x) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
        _ = 0 := by rw [hOrth_vA, zero_mul]
    · by_cases h2 : r' = l0_h
      · subst h2
        have hRowL0 : ∀ c, W ((c, d), r') ((x, y), qA) = η0_h * vA_h c * wB_h d * star (ψ0_h (y, x)) := fun c => by
          have h : W ((c, d), r') ((x, y), qA) = η0_h * wB_h d * vA_h c * star (ψ0_h (y, x)) := hWl0m_h y x d c
          rw [h]; ring
        simp_rw [hRowL0]
        calc ∑ a' : Qubit, star (uY t0 a') * (η0_h * vA_h a' * wB_h d * star (ψ0_h (y, x)))
            = (∑ a' : Qubit, star (uY t0 a') * vA_h a') * (η0_h * wB_h d * star (ψ0_h (y, x))) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
          _ = 0 := by rw [hOrth_vA, zero_mul]
      · by_cases h3 : r' = l1_h
        · subst h3
          have hRowL1 : ∀ c, W ((c, d), r') ((x, y), qA) = η1_h * vA_h c * wB_h d * star (ψ1_h (y, x)) := fun c => by
            have h : W ((c, d), r') ((x, y), qA) = η1_h * wB_h d * vA_h c * star (ψ1_h (y, x)) := hWl1m_h y x d c
            rw [h]; ring
          simp_rw [hRowL1]
          calc ∑ a' : Qubit, star (uY t0 a') * (η1_h * vA_h a' * wB_h d * star (ψ1_h (y, x)))
              = (∑ a' : Qubit, star (uY t0 a') * vA_h a') * (η1_h * wB_h d * star (ψ1_h (y, x))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [hOrth_vA, zero_mul]
        · have hZ := (hSupp_h r' h1 h2 h3).1
          apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r') ((x, y), qA) = 0 := congrFun (congrFun hZ (d, a')) (y, x)
          rw [hz, mul_zero]

/-- **Universal `uY`-Diagonal `r'` Cancellation (`pairA_col_uY_diag_r'_zero`):**
On a `PairA` pair `{r0, r'} → {k0, k1}` of `g`, if `mediatorBlock W r' m = 0`, then for EVERY
column `q : Bus`, EVERY `u d1 d2 : Qubit`, the `(uY u, uY u)` Alice-diagonal entry of
`W'_{k0, m} * ω * (W'_{k0, q})ᴴ` depends ONLY on `W_{r0, m}` and `W_{r0, q}` (the `r'` part
of `W'_{k0, q}` vanishes identically!). -/
lemma pairA_col_uY_diag_r'_zero
    {ctx : QuantumContext B} {W : JointMat} {g : SiteMat}
    {m q r0 r' k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hr' : r' ≠ r0) (hk01 : k0 ≠ k1)
    (hColG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = r')
    (hWr'm : mediatorBlock W r' m = 0)
    (u d1 d2 : Qubit) :
    ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY u c1) *
      (mediatorBlock (localLiftA g * W) k0 m * ctx.ω.matrix *
        (mediatorBlock (localLiftA g * W) k0 q)ᴴ) (c1, d1) (c2, d2) * uY u c2 =
    (if u = s then ‖z00‖ ^ 2 else 0) *
      ∑ p1 : Path, ∑ p2 : Path,
        (∑ a1 : Qubit, star (uY t0 a1) * W ((a1, d1), r0) (p1, m)) * ctx.ω.matrix p1 p2 *
        star (∑ a2 : Qubit, star (uY t0 a2) * W ((a2, d2), r0) (p2, q)) := by
  obtain ⟨hK0, _⟩ := localLiftA_mul_row_pair g W hk01 hr' hColG0 hColG0' hRowG0 hRowG1
  have huY_s : ∀ v : Qubit, ∑ c : Qubit, star (uY v c) * uY v c = 1 := fun v => by simpa using uY_orth v v
  have hs_ne : s ≠ 1 - s := by rcases qubit_cases s with rfl | rfl <;> decide
  have huY_ne1 : ∑ c : Qubit, star (uY s c) * uY (1 - s) c = 0 := by simpa [hs_ne] using uY_orth s (1 - s)
  have huY_ne2 : ∑ c : Qubit, star (uY (1 - s) c) * uY s c = 0 := by simpa [hs_ne.symm] using uY_orth (1 - s) s
  have hWm : ∀ c d x y, (localLiftA g * W) ((c, d), k0) ((x, y), m) =
      uY s c * z00 * ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r0) ((x, y), m) := by
    intro c d x y
    rw [hK0]
    have hZ : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r') ((x, y), m) = 0 :=
      Finset.sum_eq_zero fun a' _ => by
        have hz : W ((a', d), r') ((x, y), m) = 0 := congrFun (congrFun hWr'm (a', d)) (x, y)
        rw [hz, mul_zero]
    rw [hZ, mul_zero, add_zero]
  -- Expand matrix product and pull out `c1, c2` sums!
  have hExpand :
      ∑ c1 : Qubit, ∑ c2 : Qubit, star (uY u c1) *
        (mediatorBlock (localLiftA g * W) k0 m * ctx.ω.matrix *
          (mediatorBlock (localLiftA g * W) k0 q)ᴴ) (c1, d1) (c2, d2) * uY u c2 =
      ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
        (∑ c1 : Qubit, star (uY u c1) * (localLiftA g * W) ((c1, d1), k0) (p1, m)) *
        (∑ c2 : Qubit, star ((localLiftA g * W) ((c2, d2), k0) (p2, q)) * uY u c2) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type,
      Fin.sum_univ_two]; ring
  rw [hExpand]
  have hC1 : ∀ p1 : Path,
      ∑ c1 : Qubit, star (uY u c1) * (localLiftA g * W) ((c1, d1), k0) (p1, m) =
      (if u = s then z00 else 0) * ∑ a1 : Qubit, star (uY t0 a1) * W ((a1, d1), r0) (p1, m) := by
    intro ⟨x1, y1⟩
    simp_rw [hWm]
    have hFac : (∑ c1 : Qubit, star (uY u c1) * (uY s c1 * z00 * ∑ a1, star (uY t0 a1) * W ((a1, d1), r0) ((x1, y1), m))) =
        (∑ c1 : Qubit, star (uY u c1) * uY s c1) * z00 * ∑ a1, star (uY t0 a1) * W ((a1, d1), r0) ((x1, y1), m) := by
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun c1 _ => by ring
    rw [hFac]
    by_cases hus : u = s
    · subst hus; rw [huY_s, if_pos rfl, one_mul]
    · have hu1 : u = 1 - s := qubit_eq_one_sub_of_ne hus
      rw [if_neg hus, hu1, huY_ne2, zero_mul, zero_mul]
  have hC2 : ∀ p2 : Path, u = s →
      ∑ c2 : Qubit, star ((localLiftA g * W) ((c2, d2), k0) (p2, q)) * uY u c2 =
      star z00 * star (∑ a2 : Qubit, star (uY t0 a2) * W ((a2, d2), r0) (p2, q)) := by
    intro ⟨x2, y2⟩ hus
    rw [hus]
    simp_rw [hK0, star_add, star_mul']
    have hSplit :
        ∑ c2 : Qubit, (star (∑ a2, star (uY t0 a2) * W ((a2, d2), r0) ((x2, y2), q)) * (star z00 * star (uY s c2)) +
          star (∑ a2, star (uY t0 a2) * W ((a2, d2), r') ((x2, y2), q)) * (star z01 * star (uY (1 - s) c2))) * uY s c2 =
        (∑ c2 : Qubit, star (uY s c2) * uY s c2) * star z00 * star (∑ a2, star (uY t0 a2) * W ((a2, d2), r0) ((x2, y2), q)) +
        (∑ c2 : Qubit, star (uY (1 - s) c2) * uY s c2) * star z01 * star (∑ a2, star (uY t0 a2) * W ((a2, d2), r') ((x2, y2), q)) := by
      simp only [Fin.sum_univ_two]; ring
    calc ∑ c2 : Qubit, (star (uY s c2) * star z00 * star (∑ a', star (uY t0 a') * W ((a', d2), r0) ((x2, y2), q)) +
            star (uY (1 - s) c2) * star z01 * star (∑ a', star (uY t0 a') * W ((a', d2), r') ((x2, y2), q))) * uY s c2
        = ∑ c2 : Qubit, (star (∑ a2, star (uY t0 a2) * W ((a2, d2), r0) ((x2, y2), q)) * (star z00 * star (uY s c2)) +
            star (∑ a2, star (uY t0 a2) * W ((a2, d2), r') ((x2, y2), q)) * (star z01 * star (uY (1 - s) c2))) * uY s c2 :=
          Finset.sum_congr rfl fun c2 _ => by ring
      _ = _ := by rw [hSplit, huY_s, huY_ne2]; ring
  by_cases hus : u = s
  · rw [if_pos hus]
    simp_rw [hC1, if_pos hus, hC2 _ hus]
    have hz : z00 * star z00 = ((‖z00‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [← hz]; ring
  · rw [if_neg hus, Complex.ofReal_zero, zero_mul]
    apply Finset.sum_eq_zero; intro p1 _
    apply Finset.sum_eq_zero; intro p2 _
    rw [hC1 p1, if_neg hus, zero_mul, mul_zero, zero_mul]

/-- **6-State Zero-Partner Alignment (`col_align_of_pairA_zero_partner`):**
If `q` (`mB a`) shares a `RowRayAB4` row `r0` with `m` carrying `vAB ⊗ vBp` (`vB ⊥ vBp`, `vA = φ • uY t0`),
and `g` pairs `r1` (`W_{r1, q} = 0`) with `r'` (`W_{r', m} = 0`, `W_{r', q} ≠ 0`), then `vAB` is aligned
with `uY t0` or `uY (1 - t0)` across ALL 6 states of `q`! -/
lemma col_align_of_pairA_zero_partner
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m q r0 r1 r' k0 k1 : Bus} {s t0 : Qubit} {z00 z10 z01 z11 φ ηm ηq : ℂ}
    {vB vBp vAB : Qubit → ℂ} {ψ0 : Path → ℂ}
    (hmq : m ≠ q) (hr'1 : r' ≠ r1) (hk01 : k0 ≠ k1)
    (_hz00 : ‖z00‖ = 1) (_hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hφ : ‖φ‖ = 1) (hηm : ‖ηm‖ = 1) (hηq : ‖ηq‖ = 1)
    (hvB : ∑ d : Qubit, star (vB d) * vB d = 1)
    (hvBp : ∑ d : Qubit, star (vBp d) * vBp d = 1)
    (hvBorth : ∑ d : Qubit, star (vB d) * vBp d = 0)
    (hvAB : ∑ c : Qubit, star (vAB c) * vAB c = 1)
    (hψ0 : ∑ p : Path, star (ψ0 p) * ψ0 p = 1)
    (hRow0 : RowRayAB4 W r0)
    (hWm0 : ∀ x y c d, W ((c, d), r0) ((x, y), m) = ηm * (φ * uY t0 c) * vB d * star (ψ0 (x, y)))
    (hWq0 : ∀ x y c d, W ((c, d), r0) ((x, y), q) = ηq * vAB c * vBp d * star (ψ0 (x, y)))
    (hColG1 : ∀ a c m', g (c, m') (a, r1) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hColG' : ∀ a c m', g (c, m') (a, r') =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r1 ∨ i' = r')
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r')
    (hWr1q : mediatorBlock W r1 q = 0)
    (hWr'm : mediatorBlock W r' m = 0)
    (hWr'q : mediatorBlock W r' q ≠ 0) :
    ∃ (t : Qubit) (γ : ℂ), ‖γ‖ = 1 ∧ ∀ c : Qubit, vAB c = γ * uY t c := by
  have hNZ0 : mediatorBlock W r0 q ≠ 0 := by
    intro hZ; obtain ⟨c, hc⟩ := unit_vec_ne_zero hvAB; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
    have hψne : ∃ p : Path, ψ0 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have h0 : W ((c, d), r0) ((x, y), q) = 0 := congrFun (congrFun hZ (c, d)) (x, y)
    rw [hWq0] at h0
    have hηne : ηq ≠ 0 := fun h => by rw [h, norm_zero] at hηq; norm_num at hηq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hηne hc) hd) (fun h => hxy (star_eq_zero.mp h)) h0
  -- Helper: if `W_{r', q}` has rank-1 form `η' * vA_q * vB_q * star ψ'` with `vA_q ∥ vAB`, call `ab4_disjoint_pairA_align`!
  have hOfRank1 : ∀ (vAq vBq : Qubit → ℂ) (η' : ℂ) (ψ' : Path → ℂ),
      (∑ c, star (vAq c) * vAq c = 1) → (∑ d, star (vBq d) * vBq d = 1) →
      ‖η'‖ = 1 → (∑ p, star (ψ' p) * ψ' p = 1) →
      (∃ γ0 : ℂ, ‖γ0‖ = 1 ∧ ∀ c, vAB c = γ0 * vAq c) →
      (∀ a b c d, W ((c, d), r') ((a, b), q) = η' * vAq c * vBq d * star (ψ' (a, b))) →
      ∃ (t : Qubit) (γ : ℂ), ‖γ‖ = 1 ∧ ∀ c : Qubit, vAB c = γ * uY t c := by
    intro vAq vBq η' ψ' _hvAq hvBq hη' hψ' ⟨γ0, hγ0, hRel⟩ hW'
    have hAlign := ab4_disjoint_pairA_align data hW hg hr'1.symm hk01 hz01 hz11 hη' hvBq hψ' hW' hWr1q
      hColG' (by simpa [show 1 - (1 - s) = s by rcases qubit_cases s with rfl | rfl <;> decide] using hColG1)
      (fun a c i' hi => (hRowG0 a c i' hi).symm) (fun a c i' hi => (hRowG1 a c i' hi).symm)
    obtain ⟨t, γ1, hγ1, hEq1⟩ := uY_align_of_orth _hvAq hAlign
    refine ⟨t, γ0 * γ1, by simp [hγ0, hγ1], fun c => by rw [hRel c, hEq1 c]; ring⟩
  -- Helper: extract `vAB = γ0 • vAq` from `W_{r0, q}` matching both `vAB` and `vAq`:
  have hRayMatch : ∀ (vAq vBq : Qubit → ℂ) (η' : ℂ) (ψ' : Path → ℂ),
      (∑ c, star (vAq c) * vAq c = 1) → (∑ d, star (vBq d) * vBq d = 1) →
      ‖η'‖ = 1 → (∑ p, star (ψ' p) * ψ' p = 1) →
      (∀ x y c d, W ((c, d), r0) ((x, y), q) = η' * vAq c * vBq d * star (ψ' (x, y))) →
      ∃ γ0 : ℂ, ‖γ0‖ = 1 ∧ ∀ c, vAB c = γ0 * vAq c := by
    intro vAq vBq η' ψ' hvAq hvBq hη' hψ' hF
    obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
    have hψne : ∃ p : Path, ψ0 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0
    obtain ⟨⟨x, y⟩, hxy⟩ := hψne
    have hηne : ηq ≠ 0 := fun h => by rw [h, norm_zero] at hηq; norm_num at hηq
    have hS0ne : star (ψ0 (x, y)) ≠ 0 := fun h => hxy (star_eq_zero.mp h)
    let γ0 : ℂ := (η' * vBq d * star (ψ' (x, y))) / (ηq * vBp d * star (ψ0 (x, y)))
    have hRel : ∀ c, vAB c = γ0 * vAq c := by
      intro c
      have hEq := (hWq0 x y c d).symm.trans (hF x y c d)
      dsimp only [γ0]
      field_simp [hηne, hd, hS0ne]
      linear_combination hEq
    have hγ0 : ‖γ0‖ = 1 := by
      have h1 : ∑ c : Qubit, star (vAB c) * vAB c = (star γ0 * γ0) * ∑ c : Qubit, star (vAq c) * vAq c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hRel c, star_mul']; ring
      rw [hvAB, hvAq, mul_one] at h1
      have hSq : ‖γ0‖ ^ 2 = 1 := by
        have hRe := congrArg Complex.re h1
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
          Complex.one_re] at hRe
        exact hRe.symm
      nlinarith [norm_nonneg γ0]
    exact ⟨γ0, hγ0, hRel⟩
  rcases ab4_row_to_colAB4_or_hm hAuto hRow0 hNZ0 with hAB4 | hHMA | hHMB
  · -- `ColRayAB4 W q`
    rcases hAB4 with ⟨rQ, vAq, vBq, ηq', ψq', _, _, _, _, _, _, _, _, _, hSuppQ, hvAq, hvBq, hηq', hψq', hWq', _⟩
    have hr0_in : ∃ a b, r0 = rQ a b := by by_contra h; push_neg at h; exact hNZ0 (hSuppQ r0 h)
    obtain ⟨a0, b0, hr0_eq⟩ := hr0_in
    have hr'_in : ∃ a b, r' = rQ a b := by by_contra h; push_neg at h; exact hWr'q (hSuppQ r' h)
    obtain ⟨a', b', hr'_eq⟩ := hr'_in
    have hMatch := hRayMatch vAq vBq (ηq' a0 b0) (ψq' a0 b0) hvAq hvBq (hηq' a0 b0)
      (by simpa using hψq' a0 b0 a0 b0) (fun x y c d => by rw [hr0_eq]; exact hWq' a0 b0 x y c d)
    exact hOfRank1 vAq vBq (ηq' a' b') (ψq' a' b') hvAq hvBq (hηq' a' b')
      (by simpa using hψq' a' b' a' b') hMatch (fun a b c d => by rw [hr'_eq]; exact hWq' a' b' a b c d)
  · -- `ColHalfMergeA W q`
    rcases hHMA with ⟨qB, qA1, k0_h, l0_h, l1_h, wA_h, wAp_h, vB_h, vBp_h, vBA_h,
      L0_h, V0_h, η0_h, η1_h, ηB0_h, ηB1_h, ηA0_h, ηA1_h, ψ0_h, ψ1_h,
      hqB, _, _, _, _, _, hwA_h, _, _, hvB_h, hvBp_h, hvBorth_h, _,
      hL0_h, hV0L_h, _, hη0_h, hη1_h, hηB0_h, hηB1_h, _, _,
      hψ0_h, hψ1_h, _, _, _, _, _,
      hSupp_h, _, hWk0q_h, hWk0B_h, hWl0q_h, hWl1q_h, hWl0B_h, hWl1B_h, _, _, _, _⟩
    -- First show `r0 ∈ {l0_h, l1_h}` (since `r0` is `RowRayAB4` so `W_{r0, q}` has rank 1, while `k0_h` has rank 2):
    have hr0_ne_k0 : r0 ≠ k0_h := by
      intro hEq; subst hEq
      -- `vAB` has an orthogonal unit vector `vABp`!
      let vABp : Qubit → ℂ := ![-star (vAB 1), star (vAB 0)]
      have hvABp_u : ∑ c : Qubit, star (vABp c) * vABp c = 1 := by
        have : ∑ c : Qubit, star (vABp c) * vABp c = ∑ c : Qubit, star (vAB c) * vAB c := by
          simp [vABp, Fin.sum_univ_two]; ring
        rw [this, hvAB]
      have hvABp_orth : ∑ c : Qubit, star (vABp c) * vAB c = 0 := by
        simp [vABp, Fin.sum_univ_two]; ring
      obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB_h
      have hZeroRow : ∀ x y, ∑ a' : Qubit, star (vABp a') * L0_h a' (x, y) = 0 := by
        intro x y
        have h1 : vB_h d0 * ∑ a' : Qubit, star (vABp a') * L0_h a' (x, y) = 0 := by
          rw [Finset.mul_sum]
          calc ∑ a' : Qubit, vB_h d0 * (star (vABp a') * L0_h a' (x, y))
              = ∑ a' : Qubit, star (vABp a') * W ((a', d0), r0) ((x, y), q) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hWk0q_h]; ring
            _ = ∑ a' : Qubit, star (vABp a') * (ηq * vAB a' * vBp d0 * star (ψ0 (x, y))) :=
                  Finset.sum_congr rfl fun a' _ => by rw [hWq0]
            _ = (∑ a' : Qubit, star (vABp a') * vAB a') * (ηq * vBp d0 * star (ψ0 (x, y))) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
            _ = 0 := by rw [hvABp_orth, zero_mul]
        exact (mul_eq_zero.mp h1).resolve_left hd0
      have hNorm : ∑ p : Path, (∑ a' : Qubit, star (vABp a') * L0_h a' p) *
          star (∑ a' : Qubit, star (vABp a') * L0_h a' p) = 1 := by
        have h1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (vABp a1) * (L0_h * L0_hᴴ) a1 a2 * vABp a2 = 1 := by
          rw [hL0_h]; simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]; exact hvABp_u
        rw [← h1]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hZeroRow, zero_mul, Finset.sum_const_zero] at hNorm; norm_num at hNorm
    have hr0_in : r0 = l0_h ∨ r0 = l1_h := by
      by_contra h; push_neg at h; exact hNZ0 (hSupp_h r0 hr0_ne_k0 h.1 h.2).1
    have hMatch : ∃ γ0 : ℂ, ‖γ0‖ = 1 ∧ ∀ c, vAB c = γ0 * wA_h c := by
      rcases hr0_in with rfl | rfl
      · exact hRayMatch wA_h vB_h η0_h ψ0_h hwA_h hvB_h hη0_h hψ0_h hWl0q_h
      · exact hRayMatch wA_h vB_h η1_h ψ1_h hwA_h hvB_h hη1_h hψ1_h hWl1q_h
    by_cases hr'_k0 : r' = k0_h
    · -- **`r' = k0_h`:** `qB` is nonzero on `k0_h` (so `qB ≠ m`!) and nonzero on `r0` (`RowRayAB4`) with `vBp_h ∥ vB`!
      subst hr'_k0
      have hqB_ne_m : qB ≠ m := by
        intro hEq; subst hEq
        obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvBp_h
        let VL : CMatrix Qubit Path := V0_h * L0_h
        have hVL0 : VL * VLᴴ = 1 := by
          dsimp only [VL]
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L0_h, hL0_h, Matrix.one_mul,
            mul_eq_one_comm.mp hV0L_h]
        have hNe : ∃ c x y, VL c (x, y) ≠ 0 := by
          by_contra h; push_neg at h
          have h1 := congrFun (congrFun hVL0 0) 0
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Fintype.sum_prod_type] at h1
          have hz : ∑ a : Qubit, ∑ b : Qubit, VL 0 (a, b) * star (VL 0 (a, b)) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [h 0 a b, zero_mul]
          rw [hz] at h1; norm_num at h1
        obtain ⟨c0, x0, y0, hc0⟩ := hNe
        have hz : W ((c0, d0), r') ((x0, y0), qB) = 0 := congrFun (congrFun hWr'm (c0, d0)) (x0, y0)
        rw [hWk0B_h] at hz
        exact mul_ne_zero hd0 hc0 hz
      -- Check `vB_h ∥ vBp` from `hWq0` vs `hWl0q_h` / `hWl1q_h`:
      have hvBh_par_vBp : ∃ δ : ℂ, ‖δ‖ = 1 ∧ ∀ d, vB_h d = δ * vBp d := by
        obtain ⟨c, hc⟩ := unit_vec_ne_zero hvAB
        have hOrthB : ∑ d : Qubit, star (vB d) * vB_h d = 0 := by
          rcases hr0_in with rfl | rfl
          · have hη0ne : η0_h ≠ 0 := fun h => by rw [h, norm_zero] at hη0_h; norm_num at hη0_h
            obtain ⟨γ0, _hγ0, hRel⟩ := hMatch
            have hwAc : wA_h c ≠ 0 := fun hz => hc (by rw [hRel c, hz, mul_zero])
            have hψ0ne : ∃ p : Path, ψ0_h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0_h
            obtain ⟨⟨x', y'⟩, hxy'⟩ := hψ0ne
            have hScale : (η0_h * wA_h c * star (ψ0_h (x', y'))) * ∑ d : Qubit, star (vB d) * vB_h d = 0 := by
              rw [Finset.mul_sum]
              calc ∑ d, (η0_h * wA_h c * star (ψ0_h (x', y'))) * (star (vB d) * vB_h d)
                  = ∑ d, star (vB d) * W ((c, d), r0) ((x', y'), q) :=
                      Finset.sum_congr rfl fun d _ => by rw [hWl0q_h]; ring
                _ = ∑ d, star (vB d) * (ηq * vAB c * vBp d * star (ψ0 (x', y'))) :=
                      Finset.sum_congr rfl fun d _ => by rw [hWq0]
                _ = (ηq * vAB c * star (ψ0 (x', y'))) * ∑ d, star (vB d) * vBp d := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
                _ = 0 := by rw [hvBorth, mul_zero]
            exact (mul_eq_zero.mp hScale).resolve_left
              (mul_ne_zero (mul_ne_zero hη0ne hwAc) (fun h => hxy' (star_eq_zero.mp h)))
          · have hη1ne : η1_h ≠ 0 := fun h => by rw [h, norm_zero] at hη1_h; norm_num at hη1_h
            obtain ⟨γ0, _hγ0, hRel⟩ := hMatch
            have hwAc : wA_h c ≠ 0 := fun hz => hc (by rw [hRel c, hz, mul_zero])
            have hψ1ne : ∃ p : Path, ψ1_h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1_h
            obtain ⟨⟨x', y'⟩, hxy'⟩ := hψ1ne
            have hScale : (η1_h * wA_h c * star (ψ1_h (x', y'))) * ∑ d : Qubit, star (vB d) * vB_h d = 0 := by
              rw [Finset.mul_sum]
              calc ∑ d, (η1_h * wA_h c * star (ψ1_h (x', y'))) * (star (vB d) * vB_h d)
                  = ∑ d, star (vB d) * W ((c, d), r0) ((x', y'), q) :=
                      Finset.sum_congr rfl fun d _ => by rw [hWl1q_h]; ring
                _ = ∑ d, star (vB d) * (ηq * vAB c * vBp d * star (ψ0 (x', y'))) :=
                      Finset.sum_congr rfl fun d _ => by rw [hWq0]
                _ = (ηq * vAB c * star (ψ0 (x', y'))) * ∑ d, star (vB d) * vBp d := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
                _ = 0 := by rw [hvBorth, mul_zero]
            exact (mul_eq_zero.mp hScale).resolve_left
              (mul_ne_zero (mul_ne_zero hη1ne hwAc) (fun h => hxy' (star_eq_zero.mp h)))
        exact unit_orth_vec_eq_smul hvB hvBp hvB_h hvBorth hOrthB
      obtain ⟨δ, hδ, hvBh_eq⟩ := hvBh_par_vBp
      have hvBph_par_vB : ∃ δ' : ℂ, ‖δ'‖ = 1 ∧ ∀ d, vBp_h d = δ' * vB d := by
        have h1 : ∑ d : Qubit, star (vBp d) * vBp_h d = 0 := by
          have hδne : star δ ≠ 0 := fun hz => by
            have := norm_one_mul_star hδ; rw [hz, mul_zero] at this; norm_num at this
          have hMul : star δ * ∑ d, star (vBp d) * vBp_h d = 0 := by
            rw [Finset.mul_sum]
            calc ∑ d, star δ * (star (vBp d) * vBp_h d)
                = ∑ d, star (vB_h d) * vBp_h d :=
                    Finset.sum_congr rfl fun d _ => by rw [hvBh_eq d, star_mul']; ring
              _ = 0 := hvBorth_h
          exact (mul_eq_zero.mp hMul).resolve_left hδne
        have h2 : ∑ d : Qubit, star (vBp d) * vB d = 0 := by
          have h := congrArg star hvBorth
          simp only [star_sum, star_mul', star_star, star_zero] at h
          simpa [mul_comm] using h
        exact unit_orth_vec_eq_smul hvBp hvB hvBp_h h2 h1
      obtain ⟨δ', hδ', hvBph_eq⟩ := hvBph_par_vB
      have hOrth_uYt0_wA : ∑ c : Qubit, star (uY t0 c) * wA_h c = 0 := by
        have hAll : ∀ p1 p2 : Path,
            ∑ c : Qubit, ∑ d : Qubit, star (W ((c, d), r0) (p1, m)) * W ((c, d), r0) (p2, qB) = 0 := by
          intro ⟨x1, y1⟩ ⟨x2, y2⟩
          rcases hRow0 with ⟨col, UA, UB, ζ, ψ, hInj, hUAL, _, hUB, _, _, hSuppR, hWR⟩ |
              ⟨col, UB, UA, ζ, ψ, hInj, hUBL, _, hUA, _, _, hSuppR, hWR⟩
          · have hm_in : ∃ i j, m = col i j := by
              by_contra h; push_neg at h; have hZ := hSuppR m h
              obtain ⟨c, hc⟩ := unit_vec_ne_zero (show ∑ a, star (uY t0 a) * uY t0 a = 1 by simpa using uY_orth t0 t0)
              obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
              have hψne : ∃ p, ψ0 p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ0
              obtain ⟨⟨x, y⟩, hxy⟩ := hψne
              have h0 : W ((c, d), r0) ((x, y), m) = 0 := congrFun (congrFun hZ (c, d)) (x, y)
              rw [hWm0] at h0
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηm; norm_num at hηm)
                (mul_ne_zero (fun h' => by rw [h', norm_zero] at hφ; norm_num at hφ) hc)) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
            have hqB_in : ∃ i j, qB = col i j := by
              by_contra h; push_neg at h; have hZ := hSuppR qB h
              obtain ⟨c, hc⟩ := unit_vec_ne_zero hwA_h; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp_h
              rcases hr0_in with rfl | rfl
              · have hψne : ∃ p, ψ0_h p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ0_h
                obtain ⟨⟨x, y⟩, hxy⟩ := hψne
                have h0 : W ((c, d), r0) ((x, y), qB) = 0 := congrFun (congrFun hZ (c, d)) (x, y)
                rw [hWl0B_h] at h0
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηB0_h; norm_num at hηB0_h) hc) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
              · have hψne : ∃ p, ψ1_h p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ1_h
                obtain ⟨⟨x, y⟩, hxy⟩ := hψne
                have h0 : W ((c, d), r0) ((x, y), qB) = 0 := congrFun (congrFun hZ (c, d)) (x, y)
                rw [hWl1B_h] at h0
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηB1_h; norm_num at hηB1_h) hc) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
            obtain ⟨i1, j1, hmEq⟩ := hm_in; obtain ⟨i2, j2, hqEq⟩ := hqB_in
            rw [hmEq, hqEq]; simp_rw [hWR]
            have hPairNe : i1 ≠ i2 ∨ j1 ≠ j2 := by
              by_contra h; push_neg at h; exact hqB_ne_m (hqEq.trans (by rw [← h.1, ← h.2, ← hmEq]))
            have hA : ∑ c, star (UA c i1) * UA c i2 = if i1 = i2 then 1 else 0 := by
              have h := congrFun (congrFun hUAL i1) i2; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            calc ∑ c, ∑ d, star (ζ i1 j1 * UA c i1 * UB i1 d j1 * star (ψ (x1, y1))) *
                    (ζ i2 j2 * UA c i2 * UB i2 d j2 * star (ψ (x2, y2)))
                = (star (ζ i1 j1) * ζ i2 j2 * ψ (x1, y1) * star (ψ (x2, y2))) *
                    (∑ c, star (UA c i1) * UA c i2) * (∑ d, star (UB i1 d j1) * UB i2 d j2) := by
                    simp only [Fin.sum_univ_two, star_mul', star_star]; ring
              _ = 0 := by
                    rw [hA]
                    by_cases hi : i1 = i2
                    · subst hi
                      have hj : j1 ≠ j2 := hPairNe.resolve_left (not_not.mpr rfl)
                      have hB : ∑ d, star (UB i1 d j1) * UB i1 d j2 = 0 := by
                        have h := congrFun (congrFun (hUB i1).1 j1) j2
                        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hj] using h
                      rw [hB, mul_zero]
                    · rw [if_neg hi, mul_zero, zero_mul]
          · have hm_in : ∃ i j, m = col i j := by
              by_contra h; push_neg at h; have hZ := hSuppR m h
              obtain ⟨c, hc⟩ := unit_vec_ne_zero (show ∑ a, star (uY t0 a) * uY t0 a = 1 by simpa using uY_orth t0 t0)
              obtain ⟨d, hd⟩ := unit_vec_ne_zero hvB
              have hψne : ∃ p, ψ0 p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ0
              obtain ⟨⟨x, y⟩, hxy⟩ := hψne
              have h0 : W ((c, d), r0) ((x, y), m) = 0 := congrFun (congrFun hZ (d, c)) (y, x)
              rw [hWm0] at h0
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηm; norm_num at hηm)
                (mul_ne_zero (fun h' => by rw [h', norm_zero] at hφ; norm_num at hφ) hc)) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
            have hqB_in : ∃ i j, qB = col i j := by
              by_contra h; push_neg at h; have hZ := hSuppR qB h
              obtain ⟨c, hc⟩ := unit_vec_ne_zero hwA_h; obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp_h
              rcases hr0_in with rfl | rfl
              · have hψne : ∃ p, ψ0_h p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ0_h
                obtain ⟨⟨x, y⟩, hxy⟩ := hψne
                have h0 : W ((c, d), r0) ((x, y), qB) = 0 := congrFun (congrFun hZ (d, c)) (y, x)
                rw [hWl0B_h] at h0
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηB0_h; norm_num at hηB0_h) hc) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
              · have hψne : ∃ p, ψ1_h p ≠ 0 := by by_contra h'; push_neg at h'; simp [h'] at hψ1_h
                obtain ⟨⟨x, y⟩, hxy⟩ := hψne
                have h0 : W ((c, d), r0) ((x, y), qB) = 0 := congrFun (congrFun hZ (d, c)) (y, x)
                rw [hWl1B_h] at h0
                exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fun h' => by rw [h', norm_zero] at hηB1_h; norm_num at hηB1_h) hc) hd) (fun h' => hxy (star_eq_zero.mp h')) h0
            obtain ⟨i1, j1, hmEq⟩ := hm_in; obtain ⟨i2, j2, hqEq⟩ := hqB_in
            have hWR' : ∀ i j x y c d, W ((c, d), r0) ((x, y), col i j) =
                ζ i j * UB d i * UA i c j * star (ψ (y, x)) := fun i j x y c d => hWR i j y x d c
            rw [hmEq, hqEq]; simp_rw [hWR']
            have hPairNe : i1 ≠ i2 ∨ j1 ≠ j2 := by
              by_contra h; push_neg at h; exact hqB_ne_m (hqEq.trans (by rw [← h.1, ← h.2, ← hmEq]))
            have hB : ∑ d, star (UB d i1) * UB d i2 = if i1 = i2 then 1 else 0 := by
              have h := congrFun (congrFun hUBL i1) i2; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            calc ∑ c, ∑ d, star (ζ i1 j1 * UB d i1 * UA i1 c j1 * star (ψ (y1, x1))) *
                    (ζ i2 j2 * UB d i2 * UA i2 c j2 * star (ψ (y2, x2)))
                = (star (ζ i1 j1) * ζ i2 j2 * ψ (y1, x1) * star (ψ (y2, x2))) *
                    (∑ d, star (UB d i1) * UB d i2) * (∑ c, star (UA i1 c j1) * UA i2 c j2) := by
                    simp only [Fin.sum_univ_two, star_mul', star_star]; ring
              _ = 0 := by
                    rw [hB]
                    by_cases hi : i1 = i2
                    · subst hi
                      have hj : j1 ≠ j2 := hPairNe.resolve_left (not_not.mpr rfl)
                      have hA : ∑ c, star (UA i1 c j1) * UA i1 c j2 = 0 := by
                        have h := congrFun (congrFun (hUA i1).1 j1) j2
                        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hj] using h
                      rw [hA, mul_zero]
                    · rw [if_neg hi, mul_zero, zero_mul]
        have hψne : ∃ p, ψ0 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0
        obtain ⟨⟨x1, y1⟩, hxy1⟩ := hψne
        have hδ'ne : δ' ≠ 0 := fun hz => by rw [hz, norm_zero] at hδ'; norm_num at hδ'
        have hηmne : star ηm ≠ 0 := fun hz => by
          have := norm_one_mul_star hηm; rw [hz, mul_zero] at this; norm_num at this
        have hφne : star φ ≠ 0 := fun hz => by
          have := norm_one_mul_star hφ; rw [hz, mul_zero] at this; norm_num at this
        rcases hr0_in with rfl | rfl
        · have hψne2 : ∃ p, ψ0_h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0_h
          obtain ⟨⟨x2, y2⟩, hxy2⟩ := hψne2
          have h0 := hAll (x1, y1) (x2, y2)
          simp_rw [hWm0, hWl0B_h, hvBph_eq] at h0
          have hFac : (star ηm * star φ * ηB0_h * δ' * ψ0 (x1, y1) * star (ψ0_h (x2, y2))) *
              (∑ c, star (uY t0 c) * wA_h c) * (∑ d, star (vB d) * vB d) = 0 := by
            rw [← h0]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hvB, mul_one] at hFac
          have hηBne : ηB0_h ≠ 0 := fun hz => by rw [hz, norm_zero] at hηB0_h; norm_num at hηB0_h
          exact (mul_eq_zero.mp hFac).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hηmne hφne) hηBne) hδ'ne) hxy1)
              (fun h => hxy2 (star_eq_zero.mp h)))
        · have hψne2 : ∃ p, ψ1_h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1_h
          obtain ⟨⟨x2, y2⟩, hxy2⟩ := hψne2
          have h0 := hAll (x1, y1) (x2, y2)
          simp_rw [hWm0, hWl1B_h, hvBph_eq] at h0
          have hFac : (star ηm * star φ * ηB1_h * δ' * ψ0 (x1, y1) * star (ψ1_h (x2, y2))) *
              (∑ c, star (uY t0 c) * wA_h c) * (∑ d, star (vB d) * vB d) = 0 := by
            rw [← h0]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
          rw [hvB, mul_one] at hFac
          have hηBne : ηB1_h ≠ 0 := fun hz => by rw [hz, norm_zero] at hηB1_h; norm_num at hηB1_h
          exact (mul_eq_zero.mp hFac).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hηmne hφne) hηBne) hδ'ne) hxy1)
              (fun h => hxy2 (star_eq_zero.mp h)))
      obtain ⟨γ0, hγ0, hRel⟩ := hMatch
      have hOrth_vAB : ∑ c : Qubit, star (uY t0 c) * vAB c = 0 := by
        calc ∑ c, star (uY t0 c) * vAB c = γ0 * ∑ c, star (uY t0 c) * wA_h c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hRel c]; ring
          _ = 0 := by rw [hOrth_uYt0_wA, mul_zero]
      exact uY_align_of_orth hvAB (Or.inl hOrth_vAB)
    · -- `r' ∈ {l0_h, l1_h}`: directly apply `hOfRank1`!
      have hr'_in : r' = l0_h ∨ r' = l1_h := by
        by_contra h; push_neg at h; exact hWr'q (hSupp_h r' hr'_k0 h.1 h.2).1
      rcases hr'_in with rfl | rfl
      · exact hOfRank1 wA_h vB_h η0_h ψ0_h hwA_h hvB_h hη0_h hψ0_h hMatch hWl0q_h
      · exact hOfRank1 wA_h vB_h η1_h ψ1_h hwA_h hvB_h hη1_h hψ1_h hMatch hWl1q_h
  · -- `ColHalfMergeB W q`: EVERY row (`k0_h, l0_h, l1_h`) carries the SAME Alice ray `vA_h`!
    rcases hHMB with ⟨qA, qB1, k0_h, l0_h, l1_h, wB_h, wBp_h, vA_h, vAp_h, vAB_h,
      R0_h, V0_h, η0_h, η1_h, ηA0_h, ηA1_h, ηB0_h, ηB1_h, ψ0_h, ψ1_h,
      _, _, _, _, _, _, hwB_h, _, _, hvA_h, _, _, _, hR0_h, _, _,
      hη0_h, hη1_h, _, _, _, _, hψ0_h, hψ1_h, _, _, _, _, _,
      hSupp_h, _, hWk0q_h, _, hWl0q_h, hWl1q_h, _, _, _, _, _, _⟩
    -- Match `vAB = γ0 • vA_h` on `r0`:
    have hMatch : ∃ γ0 : ℂ, ‖γ0‖ = 1 ∧ ∀ c, vAB c = γ0 * vA_h c := by
      by_cases h1 : r0 = k0_h
      · subst h1
        have hRowK0 : ∀ x y c d, W ((c, d), r0) ((x, y), q) = vA_h c * R0_h d (y, x) := fun x y c d => hWk0q_h y x d c
        obtain ⟨d, hd⟩ := unit_vec_ne_zero hvBp
        have hψne : ∃ p, ψ0 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0
        obtain ⟨⟨x, y⟩, hxy⟩ := hψne
        have hηne : ηq ≠ 0 := fun h => by rw [h, norm_zero] at hηq; norm_num at hηq
        have hS0ne : star (ψ0 (x, y)) ≠ 0 := fun h => hxy (star_eq_zero.mp h)
        let γ0 : ℂ := R0_h d (y, x) / (ηq * vBp d * star (ψ0 (x, y)))
        have hRel : ∀ c, vAB c = γ0 * vA_h c := fun c => by
          have hEq := (hWq0 x y c d).symm.trans (hRowK0 x y c d)
          dsimp only [γ0]; field_simp [hηne, hd, hS0ne]; linear_combination hEq
        have hγ0 : ‖γ0‖ = 1 := by
          have h1' : ∑ c, star (vAB c) * vAB c = (star γ0 * γ0) * ∑ c, star (vA_h c) * vA_h c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [hRel c, star_mul']; ring
          rw [hvAB, hvA_h, mul_one] at h1'
          have hSq : ‖γ0‖ ^ 2 = 1 := by
            have hRe := congrArg Complex.re h1'
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
              Complex.one_re] at hRe; exact hRe.symm
          nlinarith [norm_nonneg γ0]
        exact ⟨γ0, hγ0, hRel⟩
      · by_cases h2 : r0 = l0_h
        · subst h2
          exact hRayMatch vA_h wB_h η0_h (fun p => ψ0_h p.swap) hvA_h hwB_h hη0_h
            (by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ0_h)
            (fun x y c d => by
              have h : W ((c, d), r0) ((x, y), q) = η0_h * wB_h d * vA_h c * star (ψ0_h (y, x)) := hWl0q_h y x d c
              dsimp only [Prod.swap]; rw [h]; ring)
        · by_cases h3 : r0 = l1_h
          · subst h3
            exact hRayMatch vA_h wB_h η1_h (fun p => ψ1_h p.swap) hvA_h hwB_h hη1_h
              (by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ1_h)
              (fun x y c d => by
                have h : W ((c, d), r0) ((x, y), q) = η1_h * wB_h d * vA_h c * star (ψ1_h (y, x)) := hWl1q_h y x d c
                dsimp only [Prod.swap]; rw [h]; ring)
          · exact (hNZ0 (by
              have hZ := (hSupp_h r0 h1 h2 h3).1
              ext ⟨c, d⟩ ⟨x, y⟩; exact congrFun (congrFun hZ (d, c)) (y, x))).elim
    by_cases hr'_k0 : r' = k0_h
    · -- `r' = k0_h`: adjoint population `(ctx.hAnn W'ᴴ ... (matUnit k0 k1)).2 q` gives
      -- `(star z01 * z11) * (star α * β) * Tr(Ω_{1-s, 1-s}) = 0`!
      subst hr'_k0
      set W' : JointMat := localLiftA g * W
      have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
      obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr'1 hColG1 hColG' hRowG0 hRowG1
      let α : ℂ := ∑ a : Qubit, star (uY t0 a) * vA_h a
      let β : ℂ := ∑ a : Qubit, star (uY (1 - t0) a) * vA_h a
      have hRowK0 : ∀ x y c d, W ((c, d), r') ((x, y), q) = vA_h c * R0_h d (y, x) := fun x y c d => hWk0q_h y x d c
      have hE0 : ∀ c d x y, W' ((c, d), k0) ((x, y), q) = uY (1 - s) c * z01 * α * R0_h d (y, x) := by
        intro c d x y; change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
        have hz : ∀ a', W ((a', d), r1) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr1q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hRowK0]
        simp only [α, Fin.sum_univ_two]; ring
      have hE1 : ∀ c d x y, W' ((c, d), k1) ((x, y), q) = uY (1 - s) c * z11 * β * R0_h d (y, x) := by
        intro c d x y; change (localLiftA g * W) ((c, d), k1) ((x, y), q) = _; rw [hK1]
        have hz : ∀ a', W ((a', d), r1) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr1q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hRowK0]
        simp only [β, Fin.sum_univ_two]; ring
      have hPop := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k1) (data.hB1 k0 k1 hk01)).2 q
      rw [trace_compressedEffect_mul_matUnit_eq] at hPop
      have hBlk : ∀ k, mediatorBlock W'ᴴ q k = (mediatorBlock W' k q)ᴴ := fun _ => by ext p1 p2; rfl
      rw [hBlk k0, hBlk k1, Matrix.conjTranspose_conjTranspose] at hPop
      have hR0_id : ∀ d1 d2 : Qubit, ∑ p : Path, star (R0_h d1 p.swap) * R0_h d2 p.swap =
          if d1 = d2 then 1 else 0 := by
        intro d1 d2
        have h := congrFun (congrFun hR0_h d2) d1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
        have hEq : ∑ p : Path, star (R0_h d1 p.swap) * R0_h d2 p.swap =
            ∑ a : Qubit, ∑ b : Qubit, R0_h d2 (a, b) * star (R0_h d1 (a, b)) := by
          simp only [Fintype.sum_prod_type, Prod.swap, Fin.sum_univ_two]; ring
        rw [hEq, h]; simp only [eq_comm]
      have hTrEq : Matrix.trace ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) =
          (star z01 * z11) * (star α * β) * Matrix.trace (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          mediatorBlock, omegaBlockB, Matrix.of_apply, Fintype.sum_prod_type]
        have hSwap :
            ∑ a : Qubit, ∑ b : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
              (∑ c1 : Qubit, ∑ d1 : Qubit, star (W' ((c1, d1), k0) ((a, b), q)) * ctx.ω.matrix (c1, d1) (c2, d2)) *
                W' ((c2, d2), k1) ((a, b), q) =
            (star z01 * z11) * (star α * β) *
              ∑ d1 : Qubit, ∑ d2 : Qubit,
                (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s) c2) *
                (∑ p : Path, star (R0_h d1 p.swap) * R0_h d2 p.swap) := by
          simp_rw [hE0, hE1]
          simp only [Fintype.sum_prod_type, Prod.swap, Fin.sum_univ_two, star_mul']; ring
        rw [hSwap]
        congr 1
        simp_rw [hR0_id]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hTrEq] at hPop
      have hTrNZ : Matrix.trace (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)) ≠ 0 := by
        intro h0; have hPos := typeII_M01_trace_re_pos data (1 - s) (1 - s); rw [h0, Complex.zero_re] at hPos; linarith
      have hZNZ : star z01 * z11 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz01)) (norm_one_ne_zero hz11)
      have hAB0 : star α * β = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hPop).resolve_right hTrNZ)).resolve_left hZNZ
      have hAlign : α = 0 ∨ β = 0 := by
        rcases mul_eq_zero.mp hAB0 with hA | hB
        · exact Or.inl (star_eq_zero.mp hA)
        · exact Or.inr hB
      obtain ⟨t, γ1, hγ1, hEq1⟩ := uY_align_of_orth hvA_h hAlign
      obtain ⟨γ0, hγ0, hRel⟩ := hMatch
      exact ⟨t, γ0 * γ1, by simp [hγ0, hγ1], fun c => by rw [hRel c, hEq1 c]; ring⟩
    · by_cases hr'_l0 : r' = l0_h
      · subst hr'_l0
        exact hOfRank1 vA_h wB_h η0_h (fun p => ψ0_h p.swap) hvA_h hwB_h hη0_h
          (by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ0_h)
          hMatch (fun a b c d => by
            have h : W ((c, d), r') ((a, b), q) = η0_h * wB_h d * vA_h c * star (ψ0_h (b, a)) := hWl0q_h b a d c
            dsimp only [Prod.swap]; rw [h]; ring)
      · by_cases hr'_l1 : r' = l1_h
        · subst hr'_l1
          exact hOfRank1 vA_h wB_h η1_h (fun p => ψ1_h p.swap) hvA_h hwB_h hη1_h
            (by simpa [Fintype.sum_prod_type, Fin.sum_univ_two, add_comm, add_left_comm, add_assoc] using hψ1_h)
            hMatch (fun a b c d => by
              have h : W ((c, d), r') ((a, b), q) = η1_h * wB_h d * vA_h c * star (ψ1_h (b, a)) := hWl1q_h b a d c
              dsimp only [Prod.swap]; rw [h]; ring)
        · exact (hWr'q (by
            have hZ := (hSupp_h r' hr'_k0 hr'_l0 hr'_l1).1
            ext ⟨c, d⟩ ⟨x, y⟩; exact congrFun (congrFun hZ (d, c)) (y, x))).elim

end B1TypeIIRankGe3RayAB4Disj

end SixBirdsQGGR.Verdict
