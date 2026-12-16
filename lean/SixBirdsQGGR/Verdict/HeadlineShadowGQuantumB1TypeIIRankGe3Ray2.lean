import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3Base

/-!
# Cell-1 (`dim ker(ω) ≤ 1`) `ColRayA2` & `ColRayB2` Step Preservation Under `localLiftA g`

Strictly additive child module importing `HeadlineShadowGQuantumB1TypeIIRankGe3Base`.
ZERO edits to any frozen Lean file or frozen overlay.

Proves:
- **Section 4 (`colRayA2_stepA`):** Every `ColRayA2 W m` column transitions under `localLiftA g` to
  `ColSole (localLiftA g * W) m ∨ ColRayA2 (localLiftA g * W) m`.
- **Section 5 (`colRayB2_stepA`):** Every `ColRayB2 W m` column transitions under `localLiftA g` to
  `ColRayB2 (localLiftA g * W) m ∨ ColRayAB4 (localLiftA g * W) m`.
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

section B1TypeIIRankGe3Ray2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Reusable Helpers for `ColRayA2` & `ColRayB2` Transitions -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every entry of `uY s a` is nonzero. -/
lemma uY_ne_zero (s a : Qubit) : uY s a ≠ 0 := by
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  rcases qubit_cases s with rfl | rfl <;> rcases qubit_cases a with rfl | rfl <;>
    simp [uY, one_div, hr2, Complex.I_ne_zero]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Orthonormality of `uY`: `∑ a, star (uY s1 a) * uY s2 a = δ_{s1, s2}`. -/
lemma uY_orth (s1 s2 : Qubit) :
    ∑ a : Qubit, star (uY s1 a) * uY s2 a = if s1 = s2 then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  fin_cases s1 <;> fin_cases s2 <;>
    (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Completeness of `uY`: `uY t a * star (uY t b) + uY (1-t) a * star (uY (1-t) b) = δ_{a, b}`. -/
lemma uY_complete (t a b : Qubit) :
    uY t a * star (uY t b) + uY (1 - t) a * star (uY (1 - t) b) = if a = b then 1 else 0 := by
  have huYMat_L : uYMatᴴ * uYMat = 1 := by
    ext s1 s2
    simpa [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using uY_orth s1 s2
  have huYMat_R := mul_eq_one_comm.mp huYMat_L
  have h := congrFun (congrFun huYMat_R a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, uYMat, Fin.sum_univ_two] at h
  rcases qubit_cases t with rfl | rfl
  · exact h
  · simp only [sub_self]; linear_combination h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Unit complex number satisfies `z * star z = 1` and `star z * z = 1`. -/
lemma norm_one_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma norm_one_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  fun h => by rw [h, norm_zero] at hz; norm_num at hz

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Combining two orthogonal `2×4` coisometries `R00, R10` with `uY 0, uY 1` yields a `4×4` unitary
`X` such that `Xᴴ * (|uY 0⟩⟨uY 1| ⊗ₖ M) * X = R00ᴴ * M * R10`! -/
lemma coisom_pair_unitary {R00 R10 : CMatrix Qubit Path}
    (h00 : R00 * R00ᴴ = 1) (h10 : R10 * R10ᴴ = 1) (hOrth : R00 * R10ᴴ = 0) :
    ∃ X : CMatrix Path Path, Xᴴ * X = 1 ∧ X * Xᴴ = 1 ∧
      ∀ M : CMatrix Qubit Qubit,
        Xᴴ * (Matrix.vecMulVec (uY 0) (star (uY 1)) ⊗ₖ M) * X = R00ᴴ * M * R10 := by
  let X : CMatrix Path Path := Matrix.of fun p q => uY 0 p.1 * R00 p.2 q + uY 1 p.1 * R10 p.2 q
  have hXR : X * Xᴴ = 1 := by
    ext ⟨c1, d1⟩ ⟨c2, d2⟩
    simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      star_add, star_mul']
    have h00' : ∑ q : Path, R00 d1 q * star (R00 d2 q) = if d1 = d2 then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun h00 d1) d2
    have h10' : ∑ q : Path, R10 d1 q * star (R10 d2 q) = if d1 = d2 then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun h10 d1) d2
    have h01' : ∑ q : Path, R00 d1 q * star (R10 d2 q) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOrth d1) d2
    have h10_0 : ∑ q : Path, R10 d1 q * star (R00 d2 q) = 0 := by
      have h := congrArg star (congrFun (congrFun hOrth d2) d1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, star_sum,
        star_mul', star_star, star_zero] at h
      simpa [mul_comm] using h
    have hExp :
        ∑ q : Path, (uY 0 c1 * R00 d1 q + uY 1 c1 * R10 d1 q) *
          (star (uY 0 c2) * star (R00 d2 q) + star (uY 1 c2) * star (R10 d2 q)) =
        (uY 0 c1 * star (uY 0 c2)) * (∑ q : Path, R00 d1 q * star (R00 d2 q)) +
        (uY 0 c1 * star (uY 1 c2)) * (∑ q : Path, R00 d1 q * star (R10 d2 q)) +
        (uY 1 c1 * star (uY 0 c2)) * (∑ q : Path, R10 d1 q * star (R00 d2 q)) +
        (uY 1 c1 * star (uY 1 c2)) * (∑ q : Path, R10 d1 q * star (R10 d2 q)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hExp, h00', h10', h01', h10_0]
    have hComp := uY_complete 0 c1 c2
    simp only [sub_zero] at hComp
    by_cases hd : d1 = d2 <;> by_cases hc : c1 = c2 <;> simp [hd, hc] at hComp ⊢ <;>
      linear_combination hComp
  have hXL : Xᴴ * X = 1 := mul_eq_one_comm.mp hXR
  refine ⟨X, hXL, hXR, fun M => ?_⟩
  ext p1 p2
  simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Matrix.of_apply, star_add, star_mul']
  have hLeft : ∀ d1 : Qubit,
      ∑ c1 : Qubit, (star (uY 0 c1) * star (R00 d1 p1) + star (uY 1 c1) * star (R10 d1 p1)) * uY 0 c1 =
      star (R00 d1 p1) := fun d1 => by
    have h0 := uY_orth 0 0; have h1 := uY_orth 1 0
    simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
    calc ∑ c1 : Qubit, (star (uY 0 c1) * star (R00 d1 p1) + star (uY 1 c1) * star (R10 d1 p1)) * uY 0 c1
        = star (R00 d1 p1) * (∑ c1 : Qubit, star (uY 0 c1) * uY 0 c1) +
          star (R10 d1 p1) * (∑ c1 : Qubit, star (uY 1 c1) * uY 0 c1) := by
            simp only [Fin.sum_univ_two]; ring
      _ = star (R00 d1 p1) := by rw [h0, h1]; ring
  have hRight : ∀ d2 : Qubit,
      ∑ c2 : Qubit, star (uY 1 c2) * (uY 0 c2 * R00 d2 p2 + uY 1 c2 * R10 d2 p2) = R10 d2 p2 := fun d2 => by
    have h0 := uY_orth 1 0; have h1 := uY_orth 1 1
    simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false] at h0 h1
    calc ∑ c2 : Qubit, star (uY 1 c2) * (uY 0 c2 * R00 d2 p2 + uY 1 c2 * R10 d2 p2)
        = (∑ c2 : Qubit, star (uY 1 c2) * uY 0 c2) * R00 d2 p2 +
          (∑ c2 : Qubit, star (uY 1 c2) * uY 1 c2) * R10 d2 p2 := by
            simp only [Fin.sum_univ_two]; ring
      _ = R10 d2 p2 := by rw [h0, h1]; ring
  rw [Fintype.sum_prod_type]
  have hIn : ∀ c2 d2 : Qubit,
      ∑ x : Path, (star (uY 0 x.1) * star (R00 x.2 p1) + star (uY 1 x.1) * star (R10 x.2 p1)) *
        (uY 0 x.1 * star (uY 1 c2) * M x.2 d2) =
      star (uY 1 c2) * ∑ d1 : Qubit, star (R00 d1 p1) * M d1 d2 := by
    intro c2 d2
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    calc ∑ c1 : Qubit, (star (uY 0 c1) * star (R00 d1 p1) + star (uY 1 c1) * star (R10 d1 p1)) *
            (uY 0 c1 * star (uY 1 c2) * M d1 d2)
        = (∑ c1 : Qubit, (star (uY 0 c1) * star (R00 d1 p1) + star (uY 1 c1) * star (R10 d1 p1)) * uY 0 c1) *
            (star (uY 1 c2) * M d1 d2) := by simp only [Fin.sum_univ_two]; ring
      _ = star (uY 1 c2) * (star (R00 d1 p1) * M d1 d2) := by rw [hLeft d1]; ring
  simp_rw [hIn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d2 _ => ?_
  calc ∑ c2 : Qubit, (star (uY 1 c2) * ∑ d1 : Qubit, star (R00 d1 p1) * M d1 d2) *
          (uY 0 c2 * R00 d2 p2 + uY 1 c2 * R10 d2 p2)
      = (∑ d1 : Qubit, star (R00 d1 p1) * M d1 d2) *
          (∑ c2 : Qubit, star (uY 1 c2) * (uY 0 c2 * R00 d2 p2 + uY 1 c2 * R10 d2 p2)) := by
            simp only [Fin.sum_univ_two]; ring
    _ = (∑ d1 : Qubit, star (R00 d1 p1) * M d1 d2) * R10 d2 p2 := by rw [hRight d2]

omit [Fintype B] [Nonempty B] in
/-- A `MonoA` column `r0 → l0` and a `PairA` column `{r1, r'1} → {k1, k'1}` (with `r0 ≠ r1`)
are disjoint on both inputs and outputs: `r'1 ≠ r0`, `l0 ≠ k1`, `l0 ≠ k'1`. -/
lemma mono_pair_disjoint_rows_cols {g : SiteMat} {r0 l0 r1 r'1 k1 k'1 : Bus}
    {A0 : CMatrix Qubit Qubit} {s1 t1 : Qubit} {z01 z11 : ℂ}
    (hr01 : r0 ≠ r1) (hk1 : k1 ≠ k'1) (hA0L : A0ᴴ * A0 = 1)
    (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) = if r = l0 then A0 c a else 0)
    (hColG1' : ∀ a c r, g (c, r) (a, r'1) =
      uY (1 - s1) c * (if r = k1 then z01 * star (uY t1 a) else if r = k'1 then z11 * star (uY (1 - t1) a) else 0))
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1)
    (hRowG1' : ∀ a c i', g (c, k'1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1) :
    r'1 ≠ r0 ∧ l0 ≠ k1 ∧ l0 ≠ k'1 := by
  have hr'1_ne0 : r'1 ≠ r0 := by
    intro hEq; subst hEq
    by_cases hkl : k1 = l0
    · have hk'l : k'1 ≠ l0 := fun h => hk1 (hkl.trans h.symm)
      have h0 : g (0, k'1) (0, r'1) = 0 := by rw [hColG0, if_neg hk'l]
      rw [hColG1', if_neg hk1.symm, if_pos rfl] at h0
      exact mul_ne_zero (uY_ne_zero _ _)
        (mul_ne_zero (norm_one_ne_zero hz11) (star_ne_zero.mpr (uY_ne_zero _ _))) h0
    · have h0 : g (0, k1) (0, r'1) = 0 := by rw [hColG0, if_neg hkl]
      rw [hColG1', if_pos rfl] at h0
      exact mul_ne_zero (uY_ne_zero _ _)
        (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (uY_ne_zero _ _))) h0
  have hA0_nz : ∃ c a : Qubit, A0 c a ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have h1 := congrFun (congrFun hA0L 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
  obtain ⟨c, a, hca⟩ := hA0_nz
  have hl0_k1 : l0 ≠ k1 := by
    intro hEq; subst hEq
    have hnz : g (c, l0) (a, r0) ≠ 0 := by simpa [hColG0] using hca
    rcases hRowG1 a c r0 hnz with h | h
    · exact hr01 h
    · exact hr'1_ne0 h.symm
  have hl0_k'1 : l0 ≠ k'1 := by
    intro hEq; subst hEq
    have hnz : g (c, l0) (a, r0) ≠ 0 := by simpa [hColG0] using hca
    rcases hRowG1' a c r0 hnz with h | h
    · exact hr01 h
    · exact hr'1_ne0 h.symm
  exact ⟨hr'1_ne0, hl0_k1, hl0_k'1⟩

omit [Fintype B] [Nonempty B] in
/-- Two `PairA` pairs `{r0, r'0} → {k0, k'0}` and `{r1, r'1} → {k1, k'1}` with `r0 ≠ r1` and `r'0 ≠ r1`
are completely disjoint on both inputs and outputs! -/
lemma pair_pair_disjoint_rows_cols {g : SiteMat} {r0 r'0 k0 k'0 r1 r'1 k1 k'1 : Bus}
    {s0 t0 s1 t1 : Qubit} {z00 z10 z01 z11 w00 w10 w01 w11 : ℂ}
    (hr01 : r0 ≠ r1) (hr'01 : r'0 ≠ r1) (hk1 : k1 ≠ k'1)
    (hz01 : ‖z01‖ = 1) (hw00 : ‖w00‖ = 1) (hw10 : ‖w10‖ = 1) (hw01 : ‖w01‖ = 1)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hColG1 : ∀ a c r, g (c, r) (a, r1) =
      uY s1 c * (if r = k1 then w00 * star (uY t1 a) else if r = k'1 then w10 * star (uY (1 - t1) a) else 0))
    (hColG1' : ∀ a c r, g (c, r) (a, r'1) =
      uY (1 - s1) c * (if r = k1 then w01 * star (uY t1 a) else if r = k'1 then w11 * star (uY (1 - t1) a) else 0)) :
    r'1 ≠ r0 ∧ r'0 ≠ r'1 ∧ k0 ≠ k1 ∧ k0 ≠ k'1 ∧ k'0 ≠ k1 ∧ k'0 ≠ k'1 := by
  have hk0_k1 : k0 ≠ k1 := by
    intro hEq; subst hEq
    have hnz : g (0, k0) (0, r1) ≠ 0 := by
      rw [hColG1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowG0 0 0 r1 hnz with h | h
    · exact hr01 h.symm
    · exact hr'01 h.symm
  have hk0_k'1 : k0 ≠ k'1 := by
    intro hEq; subst hEq
    have hnz : g (0, k0) (0, r1) ≠ 0 := by
      rw [hColG1, if_neg hk1.symm, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw10) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowG0 0 0 r1 hnz with h | h
    · exact hr01 h.symm
    · exact hr'01 h.symm
  have hk'0_k1 : k'0 ≠ k1 := by
    intro hEq; subst hEq
    have hnz : g (0, k'0) (0, r1) ≠ 0 := by
      rw [hColG1, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw00) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowG0' 0 0 r1 hnz with h | h
    · exact hr01 h.symm
    · exact hr'01 h.symm
  have hk'0_k'1 : k'0 ≠ k'1 := by
    intro hEq; subst hEq
    have hnz : g (0, k'0) (0, r1) ≠ 0 := by
      rw [hColG1, if_neg hk1.symm, if_pos rfl]
      exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw10) (star_ne_zero.mpr (uY_ne_zero _ _)))
    rcases hRowG0' 0 0 r1 hnz with h | h
    · exact hr01 h.symm
    · exact hr'01 h.symm
  have hr'1_ne0 : r'1 ≠ r0 := by
    intro hEq; subst hEq
    have h0 : g (0, k1) (0, r'1) = 0 := by rw [hColG0, if_neg hk0_k1.symm, if_neg hk'0_k1.symm, mul_zero]
    rw [hColG1', if_pos rfl] at h0
    exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hw01) (star_ne_zero.mpr (uY_ne_zero _ _))) h0
  have hr'0_ner'1 : r'0 ≠ r'1 := by
    intro hEq; subst hEq
    have h0 : g (0, k0) (0, r'0) = 0 := by rw [hColG1', if_neg hk0_k1, if_neg hk0_k'1, mul_zero]
    rw [hColG0', if_pos rfl] at h0
    exact mul_ne_zero (uY_ne_zero _ _) (mul_ne_zero (norm_one_ne_zero hz01) (star_ne_zero.mpr (uY_ne_zero _ _))) h0
  exact ⟨hr'1_ne0, hr'0_ner'1, hk0_k1, hk0_k'1, hk'0_k1, hk'0_k'1⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Completeness of two orthogonal `2×4` coisometries: `R00ᴴ * R00 + R10ᴴ * R10 = 1`. -/
lemma coisom_pair_complete {R00 R10 : CMatrix Qubit Path}
    (h00 : R00 * R00ᴴ = 1) (h10 : R10 * R10ᴴ = 1) (hOrth : R00 * R10ᴴ = 0) :
    R00ᴴ * R00 + R10ᴴ * R10 = 1 := by
  let U : CMatrix Path Path := Matrix.of fun p q => if p.1 = 0 then R00 p.2 q else R10 p.2 q
  have hUR : U * Uᴴ = 1 := by
    ext ⟨i1, d1⟩ ⟨i2, d2⟩
    rcases qubit_cases i1 with rfl | rfl <;> rcases qubit_cases i2 with rfl | rfl
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun h00 d1) d2
    · have h0 := congrFun (congrFun hOrth d1) d2
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        show (0 : Qubit) ≠ 1 by decide] using h0
    · have h0 := congrArg star (congrFun (congrFun hOrth d2) d1)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, star_sum,
        star_mul', star_star, star_zero] at h0
      simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        show (1 : Qubit) ≠ 0 by decide, mul_comm] using h0
    · simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun h10 d1) d2
  have hUL : Uᴴ * U = 1 := mul_eq_one_comm.mp hUR
  ext p1 p2
  have h := congrFun (congrFun hUL p1) p2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
  simpa [U] using h

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **2×2 Nilpotent Sign-Flip Rigidity (`uY_nilp_neg_conj_eq_Y`):**
If `c0, c1 : ℝ` are strictly positive, `U ∈ U(2)`, and
`c0 • |uY t⟩⟨uY (1-t)| + c1 • (Uᴴ * |uY t⟩⟨uY (1-t)| * U) = 0`, then `∃ γ : ℂ, U = γ • pauliOp 2`! -/
lemma uY_nilp_neg_conj_eq_Y {t : Qubit} {c0 c1 : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1)
    {U : CMatrix Qubit Qubit} (hUL : Uᴴ * U = 1)
    (hEq : (c0 : ℂ) • Matrix.vecMulVec (uY t) (star (uY (1 - t))) +
      (c1 : ℂ) • (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) = 0) :
    ∃ γ : ℂ, U = γ • pauliOp 2 := by
  have huY_orth : ∀ s1 s2 : Qubit, ∑ a : Qubit, star (uY s1 a) * uY s2 a = if s1 = s2 then 1 else 0 := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
    intro s1 s2; fin_cases s1 <;> fin_cases s2 <;>
      (simp [uY, Fin.sum_univ_two]; try (ring_nf; rw [inv_pow, hsq]; norm_num))
  have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
  have huYMat_L : uYMatᴴ * uYMat = 1 := by
    ext s1 s2
    simpa [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using huY_orth s1 s2
  have huYMat_R : uYMat * uYMatᴴ = 1 := mul_eq_one_comm.mp huYMat_L
  have hNilpConj :
      uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat = matUnit t (1 - t) := by
    ext s1 s2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      uYMat, matUnit, Pi.star_apply]
    have hFac :
        (∑ b2 : Qubit, (∑ b1 : Qubit, star (uY s1 b1) * (uY t b1 * star (uY (1 - t) b2))) * uY s2 b2) =
        (∑ b1 : Qubit, star (uY s1 b1) * uY t b1) * (∑ b2 : Qubit, star (uY (1 - t) b2) * uY s2 b2) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hFac, huY_orth s1 t, huY_orth (1 - t) s2]
    by_cases h1 : s1 = t <;> by_cases h2 : s2 = 1 - t
    · rw [if_pos h1, if_pos h2.symm, if_pos ⟨h1, h2⟩, one_mul]
    · rw [if_neg (Ne.symm h2), mul_zero, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  let Uy : CMatrix Qubit Qubit := uYMatᴴ * U * uYMat
  have hUyL : Uyᴴ * Uy = 1 := by
    calc Uyᴴ * Uy = uYMatᴴ * Uᴴ * (uYMat * uYMatᴴ) * U * uYMat := by
          simp only [Uy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = uYMatᴴ * (Uᴴ * U) * uYMat := by rw [huYMat_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, huYMat_L]
  have hConjEq : (c0 : ℂ) • matUnit t (1 - t) + (c1 : ℂ) • (Uyᴴ * matUnit t (1 - t) * Uy) = 0 := by
    have h1 := congrArg (fun Z => uYMatᴴ * Z * uYMat) hEq
    dsimp only at h1
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hNilpConj] at h1
    have hMid : uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat =
        Uyᴴ * matUnit t (1 - t) * Uy := by
      rw [← hNilpConj]
      calc uYMatᴴ * (Uᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U) * uYMat
          = uYMatᴴ * Uᴴ * (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) *
              (uYMat * uYMatᴴ) * U * uYMat := by
            rw [huYMat_R]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Uyᴴ * (uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat) * Uy := by
            simp only [Uy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rwa [hMid] at h1
  have hEntry : ∀ i j : Qubit, (Uyᴴ * matUnit t (1 - t) * Uy) i j = star (Uy t i) * Uy (1 - t) j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
    rw [Finset.sum_eq_single (1 - t)]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact (h0 (Finset.mem_univ t)).elim
    · intro k _ hk; rw [Finset.sum_eq_zero (fun k' _ => by simp [hk]), zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
  have hc0_nz : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hc1_nz : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1.ne'
  have hAt_t_1t := congrFun (congrFun hConjEq t) (1 - t)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit, and_self, ite_true, mul_one,
    hEntry, Matrix.zero_apply] at hAt_t_1t
  have hUtt_nz : Uy t t ≠ 0 := fun h0 => by rw [h0, star_zero, zero_mul, mul_zero, add_zero] at hAt_t_1t; exact hc0_nz hAt_t_1t
  have hU11_nz : Uy (1 - t) (1 - t) ≠ 0 := fun h0 => by rw [h0, mul_zero, mul_zero, add_zero] at hAt_t_1t; exact hc0_nz hAt_t_1t
  have hOff1 : Uy (1 - t) t = 0 := by
    have h := congrFun (congrFun hConjEq t) t
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit, ht_ne, and_false,
      ite_false, mul_zero, zero_add, hEntry, Matrix.zero_apply] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc1_nz)).resolve_left (star_ne_zero.mpr hUtt_nz)
  have hOff2 : Uy t (1 - t) = 0 := by
    have h := congrFun (congrFun hConjEq (1 - t)) (1 - t)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit, ht_ne.symm, false_and,
      ite_false, mul_zero, zero_add, hEntry, Matrix.zero_apply] at h
    exact star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc1_nz)).resolve_right hU11_nz)
  -- Diagonal unitary entries have norm 1, so `star (Uy t t) * Uy (1-t) (1-t) = -1`, hence `Uy (1-t) (1-t) = - Uy t t`!
  have hNorm_t : ‖Uy t t‖ = 1 := by
    have h := congrFun (congrFun hUyL t) t
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
    rw [Finset.sum_eq_single t] at h
    · have hRe := congrArg Complex.re h
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        Complex.normSq_eq_norm_sq] at hRe
      nlinarith [norm_nonneg (Uy t t)]
    · intro k _ hk
      have hkEq : k = 1 - t := by rcases qubit_cases t with rfl | rfl <;> rcases qubit_cases k with rfl | rfl <;> first | exact (hk rfl).elim | rfl
      rw [hkEq, hOff1, star_zero, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ t)).elim
  have hNorm_1t : ‖Uy (1 - t) (1 - t)‖ = 1 := by
    have h := congrFun (congrFun hUyL (1 - t)) (1 - t)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
    rw [Finset.sum_eq_single (1 - t)] at h
    · have hRe := congrArg Complex.re h
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
        Complex.normSq_eq_norm_sq] at hRe
      nlinarith [norm_nonneg (Uy (1 - t) (1 - t))]
    · intro k _ hk
      have hkEq : k = t := by rcases qubit_cases t with rfl | rfl <;> rcases qubit_cases k with rfl | rfl <;> first | exact (hk rfl).elim | rfl
      rw [hkEq, hOff2, star_zero, zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
  have hProdNeg : star (Uy t t) * Uy (1 - t) (1 - t) = -1 := by
    have hEqR : star (Uy t t) * Uy (1 - t) (1 - t) = -((c0 / c1 : ℝ) : ℂ) := by
      push_cast
      have h1 : (c1 : ℂ) * (star (Uy t t) * Uy (1 - t) (1 - t)) = -(c0 : ℂ) := by linear_combination hAt_t_1t
      calc star (Uy t t) * Uy (1 - t) (1 - t)
          = (c1 : ℂ)⁻¹ * ((c1 : ℂ) * (star (Uy t t) * Uy (1 - t) (1 - t))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc1_nz, one_mul]
        _ = (c1 : ℂ)⁻¹ * -(c0 : ℂ) := by rw [h1]
        _ = -((c0 : ℂ) / (c1 : ℂ)) := by ring
    have hNormP : ‖star (Uy t t) * Uy (1 - t) (1 - t)‖ = 1 := by simp [hNorm_t, hNorm_1t]
    rw [hEqR, norm_neg, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hc0.le hc1.le)] at hNormP
    rw [hEqR, hNormP]; simp
  have hOpp : Uy (1 - t) (1 - t) = -Uy t t := by
    have hU : Uy t t * star (Uy t t) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hNorm_t]; norm_num
    calc Uy (1 - t) (1 - t) = (Uy t t * star (Uy t t)) * Uy (1 - t) (1 - t) := by rw [hU, one_mul]
      _ = Uy t t * (star (Uy t t) * Uy (1 - t) (1 - t)) := by rw [mul_assoc]
      _ = -Uy t t := by rw [hProdNeg]; ring
  -- Now `Uy = Uy 0 0 • diag(1, -1)` and `uYMat * diag(1, -1) * uYMatᴴ = pauliOp 2`!
  have hDiag : Uy = (Uy 0 0) • Matrix.diagonal ![(1 : ℂ), -1] := by
    have h00_11 : Uy 1 1 = -Uy 0 0 := by
      rcases qubit_cases t with rfl | rfl
      · simpa using hOpp
      · simp only [sub_self] at hOpp; linear_combination hOpp
    have h01 : Uy 0 1 = 0 := by rcases qubit_cases t with rfl | rfl <;> [simpa using hOff2; simpa using hOff1]
    have h10 : Uy 1 0 = 0 := by rcases qubit_cases t with rfl | rfl <;> [simpa using hOff1; simpa using hOff2]
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [h00_11, h01, h10]
  have hYconj : uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ = pauliOp 2 := by
    have hr2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hu00 : uY 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
    have hu01 : uY 0 1 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
    have hu10 : uY 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [uY, one_div]
    have hu11 : uY 1 1 = -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by simp [uY, one_div]
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      (simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, uYMat,
        pauliOp, pauliY, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
        ite_false, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide, mul_zero,
        add_zero, zero_add, hu00, hu01, hu10, hu11, Complex.star_def, map_mul, map_neg, map_inv₀,
        Complex.conj_I, Complex.conj_ofReal, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one]; ring_nf; try rw [hr2]; ring)
  refine ⟨Uy 0 0, ?_⟩
  calc U = (uYMat * uYMatᴴ) * U * (uYMat * uYMatᴴ) := by rw [huYMat_R, Matrix.one_mul, Matrix.mul_one]
    _ = uYMat * Uy * uYMatᴴ := by simp only [Uy, Matrix.mul_assoc]
    _ = (Uy 0 0) • (uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ) := by
        conv_lhs => rw [hDiag]
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (Uy 0 0) • pauliOp 2 := by rw [hYconj]

omit [Nonempty B] in
/-- Exact block trace formula for `compressedEffect` population readout. -/
lemma trace_compressedEffect_mul_matUnit_eq (ω : CMatrix Path Path) (W : JointMat) (r m j : Bus) :
    Matrix.trace (compressedEffect ω W r * matUnit m j) =
      (mediatorBlock W r m * ω * (mediatorBlock W r j)ᴴ).trace := by
  have hL : Matrix.trace (compressedEffect ω W r * matUnit m j) = compressedEffect ω W r j m := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matUnit]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun k _ => by simp [ha]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hL]
  have hInner (p q : Path) :
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * W) (q, j) (p, m) =
      ∑ x : Path, star (W (x, r) (q, j)) * W (x, r) (p, m) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro x1 _ hx1; simp [hx1]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro y1 _ hy1; exact Finset.sum_eq_zero fun x1 _ => by simp [hy1.symm]
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    · intro y _ hy; apply Finset.sum_eq_zero; intro x _
      have h0 : ∑ z1 : Whole Bus, star (W z1 (q, j)) * ((if z1.1 = x then (1 : ℂ) else 0) *
          if r = z1.2 ∧ r = y then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun z1 _ => by simp [hy.symm]
      rw [h0, zero_mul]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  unfold compressedEffect
  simp_rw [hInner]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
  have hSwap :
      ∑ p : Path, ∑ q : Path, ω p q * ∑ x : Path, star (W (x, r) (q, j)) * W (x, r) (p, m) =
      ∑ x : Path, ∑ q : Path, (∑ p : Path, W (x, r) (p, m) * ω p q) * star (W (x, r) (q, j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ q : Path, ∑ p : Path, ∑ x : Path, ω p q * (star (W (x, r) (q, j)) * W (x, r) (p, m))
        = ∑ q : Path, ∑ x : Path, ∑ p : Path, ω p q * (star (W (x, r) (q, j)) * W (x, r) (p, m)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Path, ∑ q : Path, ∑ p : Path, ω p q * (star (W (x, r) (q, j)) * W (x, r) (p, m)) :=
          Finset.sum_comm
      _ = ∑ x : Path, ∑ q : Path, ∑ p : Path, W (x, r) (p, m) * ω p q * star (W (x, r) (q, j)) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  exact hSwap

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every `RowRayAB4` row has a single common input ket `ψ : Path → ℂ` across ALL columns `q : Bus`! -/
lemma rowRayAB4_rank1_input {W : JointMat} {row : Bus} (hR : RowRayAB4 W row) :
    ∃ (ψ : Path → ℂ) (f : Bus → Path → ℂ),
      ∀ q : Bus, ∀ c d a b : Qubit, W ((c, d), row) ((a, b), q) = f q (c, d) * star (ψ (a, b)) := by
  have hFromA : ∀ {M : JointMat}, RowRayAB4A M row →
      ∃ (ψ : Path → ℂ) (f : Bus → Path → ℂ),
        ∀ q c d a b, M ((c, d), row) ((a, b), q) = f q (c, d) * star (ψ (a, b)) := by
    intro M hA
    obtain ⟨col, UA, UB, ζ, ψ, hInj, _, _, _, _, _, hZero, hVal⟩ := hA
    refine ⟨ψ, fun q p => ∑ i : Qubit, ∑ j : Qubit,
      if q = col i j then ζ i j * UA p.1 i * UB i p.2 j else 0, fun q c d a b => ?_⟩
    by_cases hHit : ∃ i j : Qubit, q = col i j
    · obtain ⟨i0, j0, rfl⟩ := hHit
      rw [hVal i0 j0 a b c d]
      have hSum : (∑ i : Qubit, ∑ j : Qubit,
          if col i0 j0 = col i j then ζ i j * UA c i * UB i d j else 0) =
          ζ i0 j0 * UA c i0 * UB i0 d j0 := by
        rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single j0]
          · simp
          · intro j _ hj; rw [if_neg (fun h => hj (hInj _ _ _ _ h).2.symm)]
          · intro h0; exact (h0 (Finset.mem_univ j0)).elim
        · intro i _ hi
          apply Finset.sum_eq_zero; intro j _
          rw [if_neg (fun h => hi (hInj _ _ _ _ h).1.symm)]
        · intro h0; exact (h0 (Finset.mem_univ i0)).elim
      dsimp only; rw [hSum]
    · push_neg at hHit
      have h0 : M ((c, d), row) ((a, b), q) = 0 := congrFun (congrFun (hZero q hHit) (c, d)) (a, b)
      have hSum : (∑ i : Qubit, ∑ j : Qubit,
          if q = col i j then ζ i j * UA c i * UB i d j else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg (hHit i j)]
      dsimp only; rw [h0, hSum, zero_mul]
  rcases hR with hA | hB
  · exact hFromA hA
  · obtain ⟨ψ, f, hEq⟩ := hFromA hB
    refine ⟨fun p => ψ (p.2, p.1), fun q p => f q (p.2, p.1), fun q c d a b => ?_⟩
    simpa [swapWholeMatrix, swapWholeEquiv] using hEq q d c b a

/-- **Shared Nilpotent Sign-Flip Kill for `ColRayB2` + `PairA` (`rayB2_pairA_adj_matter_false`):**
When `L00 * (∑ q, W'_{j0, q}ᴴ * ω * W'_{j'0, q}) * L00ᴴ = 0` reduces on `{n, n1}` to
`L00 * W'_{j0, n}ᴴ * ω * W'_{j'0, n} * L00ᴴ + L00 * W'_{j0, n1}ᴴ * ω * W'_{j'0, n1} * L00ᴴ = 0`
with `uY s_out` on `A` and `UB 0 / UB 1` on `B`, this forces `∃ γ, U0 = γ • pauliOp 2`,
contradicting `hNoY : ∀ γ, U0 ≠ γ • pauliOp 2`! -/
lemma rayB2_pairA_adj_matter_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W' : JointMat} (hW'adj : W'ᴴ ∈ ctx.G)
    {j0 j'0 n n1 : Bus} (hj : j0 ≠ j'0) (hn : n ≠ n1)
    {s_out t_in : Qubit} {η0 η'0 sgn : ℂ}
    (hη0 : ‖η0‖ = 1) (hη'0 : ‖η'0‖ = 1) (hsgn : sgn * star sgn = 1)
    {UB U0 : CMatrix Qubit Qubit} {L00 : CMatrix Qubit Path}
    (hUBL : UBᴴ * UB = 1) (hU0L : U0ᴴ * U0 = 1) (hNoY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2)
    (hOther : ∀ q : Bus, q ≠ n → q ≠ n1 →
      L00 * (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 q * L00ᴴ = 0)
    (hLn0 : ∀ i c d, (L00 * (mediatorBlock W' j0 n)ᴴ) i (c, d) =
      star (uY s_out c) * star η0 * uY t_in i * star (UB d 0))
    (hRn0 : ∀ c d j, (mediatorBlock W' j'0 n * L00ᴴ) (c, d) j =
      uY s_out c * η'0 * star (uY (1 - t_in) j) * UB d 0)
    (hLn1 : ∀ i c d, (L00 * (mediatorBlock W' j0 n1)ᴴ) i (c, d) =
      star sgn * star (uY s_out c) * star η0 * (∑ a : Qubit, star (U0 a i) * uY t_in a) * star (UB d 1))
    (hRn1 : ∀ c d j, (mediatorBlock W' j'0 n1 * L00ᴴ) (c, d) j =
      sgn * uY s_out c * η'0 * (∑ a : Qubit, star (uY (1 - t_in) a) * U0 a j) * UB d 1) :
    False := by
  have hAnn := (ctx.hAnn W'ᴴ hW'adj (matUnit j0 j'0) (data.hB1 j0 j'0 hj)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hBlk : ∀ r q, mediatorBlock W'ᴴ q r = (mediatorBlock W' r q)ᴴ := fun _ _ => by ext p1 p2; rfl
  have hConj : ∑ q : Bus, L00 * (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 q * L00ᴴ = 0 := by
    have h1 := congrArg (fun M => L00 * M * L00ᴴ) hAnn
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sum, Matrix.sum_mul] at h1
    convert h1 using 2 with q
    simp only [hBlk, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hSub : ∑ q : Bus, L00 * (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 q * L00ᴴ =
      L00 * (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n * L00ᴴ +
      L00 * (mediatorBlock W' j0 n1)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n1 * L00ᴴ := by
    have h1 : ∑ q : Bus, L00 * (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 q * L00ᴴ =
        ∑ q ∈ ({n, n1} : Finset Bus),
          L00 * (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 q * L00ᴴ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact hOther q hq.1 hq.2
    rw [h1, Finset.sum_pair hn]
  rw [hSub] at hConj
  -- Positive scalars `c0 = (1/2) ⟨UB0 | reducedB ω | UB0⟩`, `c1 = (1/2) ⟨UB1 | reducedB ω | UB1⟩`
  let v0 : Qubit → ℂ := fun d => UB d 0
  let v1 : Qubit → ℂ := fun d => UB d 1
  have hv0_nz : v0 ≠ 0 := fun h0 => by
    have h := congrFun (congrFun hUBL 0) 0
    have hE : ∀ d, UB d 0 = 0 := fun d => congrFun h0 d
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hE] at h
  have hv1_nz : v1 ≠ 0 := fun h0 => by
    have h := congrFun (congrFun hUBL 1) 1
    have hE : ∀ d, UB d 1 = 0 := fun d => congrFun h0 d
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hE] at h
  have hRedHerm : (reducedB ctx.ω.matrix).IsHermitian := (reducedB_posDef data).isHermitian
  have hQuadReal : ∀ v : Qubit → ℂ, (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im = 0 := by
    intro v
    have hH : star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) = star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
      have hE := congrFun (congrFun hRedHerm.eq d1) d2
      simp only [Matrix.conjTranspose_apply] at hE
      rw [hE]; ring
    exact Complex.conj_eq_iff_im.mp hH
  let c0 : ℝ := (2 : ℝ)⁻¹ * (star v0 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v0).re
  let c1 : ℝ := (2 : ℝ)⁻¹ * (star v1 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v1).re
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]; have hP := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := v0) hv0_nz
    have hRe : 0 < (star v0 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v0).re := by
      rw [Complex.lt_def] at hP; exact hP.1
    linarith
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]; have hP := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := v1) hv1_nz
    have hRe : 0 < (star v1 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v1).re := by
      rw [Complex.lt_def] at hP; exact hP.1
    linarith
  have hc0_eq : (c0 : ℂ) = (2 : ℂ)⁻¹ * (star v0 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v0) := by
    apply Complex.ext
    · simp [c0, Complex.mul_re]
    · rw [Complex.ofReal_im, Complex.mul_im, hQuadReal v0]; norm_num
  have hc1_eq : (c1 : ℂ) = (2 : ℂ)⁻¹ * (star v1 ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v1) := by
    apply Complex.ext
    · simp [c1, Complex.mul_re]
    · rw [Complex.ofReal_im, Complex.mul_im, hQuadReal v1]; norm_num
  have hBquad : ∀ (v : Qubit → ℂ),
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY s_out c1) * star (v d1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s_out c2 * v d2 =
      (2 : ℂ)⁻¹ * (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) := by
    intro v
    have h1 :
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY s_out c1) * star (v d1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s_out c2 * v d2 =
        ∑ d1 : Qubit, ∑ d2 : Qubit, star (v d1) *
          (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s_out c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s_out c2) * v d2 := by
      simp only [Fin.sum_univ_two]; ring
    rw [h1]
    simp_rw [data.hDiagA s_out]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
  have hTerm0 : L00 * (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n * L00ᴴ =
      (star η0 * η'0) • ((c0 : ℂ) • Matrix.vecMulVec (uY t_in) (star (uY (1 - t_in)))) := by
    ext i j
    have hAss : (L00 * (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n * L00ᴴ) i j =
        ∑ p1 : Path, ∑ p2 : Path, (L00 * (mediatorBlock W' j0 n)ᴴ) i p1 * ctx.ω.matrix p1 p2 *
          (mediatorBlock W' j'0 n * L00ᴴ) p2 j := by
      have hG : L00 * (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n * L00ᴴ =
          ((L00 * (mediatorBlock W' j0 n)ᴴ) * ctx.ω.matrix) * (mediatorBlock W' j'0 n * L00ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hG]; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hAss, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hLn0, hRn0]
    have hFac :
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          (star (uY s_out c1) * star η0 * uY t_in i * star (UB d1 0)) * ctx.ω.matrix (c1, d1) (c2, d2) *
            (uY s_out c2 * η'0 * star (uY (1 - t_in) j) * UB d2 0) =
        (star η0 * η'0) * (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY s_out c1) * star (v0 d1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s_out c2 * v0 d2) *
          (uY t_in i * star (uY (1 - t_in) j)) := by
      simp only [v0, Fin.sum_univ_two]; ring
    rw [hFac, hBquad v0, ← hc0_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]; ring
  have hTerm1 : L00 * (mediatorBlock W' j0 n1)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n1 * L00ᴴ =
      (star η0 * η'0) • ((c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t_in) (star (uY (1 - t_in))) * U0)) := by
    ext i j
    have hAss : (L00 * (mediatorBlock W' j0 n1)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n1 * L00ᴴ) i j =
        ∑ p1 : Path, ∑ p2 : Path, (L00 * (mediatorBlock W' j0 n1)ᴴ) i p1 * ctx.ω.matrix p1 p2 *
          (mediatorBlock W' j'0 n1 * L00ᴴ) p2 j := by
      have hG : L00 * (mediatorBlock W' j0 n1)ᴴ * ctx.ω.matrix * mediatorBlock W' j'0 n1 * L00ᴴ =
          ((L00 * (mediatorBlock W' j0 n1)ᴴ) * ctx.ω.matrix) * (mediatorBlock W' j'0 n1 * L00ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hG]; simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hAss, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hLn1, hRn1]
    have hU : (U0ᴴ * Matrix.vecMulVec (uY t_in) (star (uY (1 - t_in))) * U0) i j =
        (∑ a : Qubit, star (U0 a i) * uY t_in a) * (∑ a : Qubit, star (uY (1 - t_in) a) * U0 a j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Fin.sum_univ_two]; ring
    have hFac :
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          (star sgn * star (uY s_out c1) * star η0 * (∑ a : Qubit, star (U0 a i) * uY t_in a) * star (UB d1 1)) *
            ctx.ω.matrix (c1, d1) (c2, d2) *
            (sgn * uY s_out c2 * η'0 * (∑ a : Qubit, star (uY (1 - t_in) a) * U0 a j) * UB d2 1) =
        (sgn * star sgn) * (star η0 * η'0) *
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
            star (uY s_out c1) * star (v1 d1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s_out c2 * v1 d2) *
          ((∑ a : Qubit, star (U0 a i) * uY t_in a) * (∑ a : Qubit, star (uY (1 - t_in) a) * U0 a j)) := by
      simp only [v1, Fin.sum_univ_two]; ring
    rw [hFac, hsgn, one_mul, hBquad v1, ← hc1_eq, ← hU]
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [hTerm0, hTerm1, ← smul_add] at hConj
  have hScal_nz : star η0 * η'0 ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hη0)) (norm_one_ne_zero hη'0)
  have hEq0 : (c0 : ℂ) • Matrix.vecMulVec (uY t_in) (star (uY (1 - t_in))) +
      (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t_in) (star (uY (1 - t_in))) * U0) = 0 :=
    (smul_eq_zero.mp hConj).resolve_left hScal_nz
  obtain ⟨γ, hγ⟩ := uY_nilp_neg_conj_eq_Y hc0_pos hc1_pos hU0L hEq0
  exact hNoY γ hγ

/-! ### Section 4: Complete `ColRayA2` Step Under `localLiftA g` (`colRayA2_stepA`) -/

/-- Disjoint-`PairA` alignment on a `ColRayA2` row `r0` via adjoint population readout:
forces `⟨uY t0 | UA0⟩ = 0 ∨ ⟨uY (1 - t0) | UA0⟩ = 0`! -/
lemma colRayA2_disjoint_pairA_align
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB)
    {W : JointMat} (hW : W ∈ ctx.G) {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m r0 r'0 k0 k'0 : Bus} {s0 t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    {UA : CMatrix Qubit Qubit} {R00 : CMatrix Qubit Path}
    (hr'0 : r'0 ≠ r0) (hk0 : k0 ≠ k'0) (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1)
    (hR00 : R00 * R00ᴴ = 1)
    (hW0 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UA c 0 * R00 d (a, b))
    (hWr' : mediatorBlock W r'0 m = 0)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG1 : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG1 : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0) :
    (∑ a : Qubit, star (uY t0 a) * UA a 0) = 0 ∨
    (∑ a : Qubit, star (uY (1 - t0) a) * UA a 0) = 0 := by
  set W' : JointMat := localLiftA g * W
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ (ctx.hG_mul _ hg _ hW)
  have hPop := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k'0) (data.hB1 k0 k'0 hk0)).2 m
  rw [trace_compressedEffect_mul_matUnit_eq] at hPop
  have hBlkH : ∀ r : Bus, mediatorBlock W'ᴴ m r = (mediatorBlock W' r m)ᴴ := fun r => by ext p q; rfl
  rw [hBlkH k0, hBlkH k'0, Matrix.conjTranspose_conjTranspose] at hPop
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk0 hr'0 hColG0 hColG1 hRowG0 hRowG1
  let α : ℂ := ∑ a : Qubit, star (uY t0 a) * UA a 0
  let β : ℂ := ∑ a : Qubit, star (uY (1 - t0) a) * UA a 0
  have hW'0 : ∀ c d x y, W' ((c, d), k0) ((x, y), m) = uY s0 c * z00 * α * R00 d (x, y) := by
    intro c d x y; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r'0) ((x, y), m) = 0 := fun a' => congrFun (congrFun hWr' (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    have hS : ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r0) ((x, y), m) = α * R00 d (x, y) := by
      simp_rw [hW0]; simp only [α, Fin.sum_univ_two]; ring
    rw [hS]; ring
  have hW'1 : ∀ c d x y, W' ((c, d), k'0) ((x, y), m) = uY s0 c * z10 * β * R00 d (x, y) := by
    intro c d x y; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r'0) ((x, y), m) = 0 := fun a' => congrFun (congrFun hWr' (a', d)) (x, y)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    have hS : ∑ a' : Qubit, star (uY (1 - t0) a') * W ((a', d), r0) ((x, y), m) = β * R00 d (x, y) := by
      simp_rw [hW0]; simp only [β, Fin.sum_univ_two]; ring
    rw [hS]; ring
  have hTrEq : ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m).trace =
      (star z00 * z10) * (star α * β) * (2 : ℂ)⁻¹ := by
    have hRedTr : reducedB ctx.ω.matrix 0 0 + reducedB ctx.ω.matrix 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, reducedB, Fintype.sum_prod_type, Fin.sum_univ_two,
        add_assoc, add_comm, add_left_comm] using ctx.ω.trace_one
    have hRR : ∀ d1 d2 : Qubit, ∑ p : Path, star (R00 d1 p) * R00 d2 p = if d1 = d2 then 1 else 0 := by
      intro d1 d2
      have h := congrFun (congrFun hR00 d2) d1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      mediatorBlock, Fintype.sum_prod_type]
    simp_rw [hW'0, hW'1, star_mul']
    have hPull :
        ∑ a : Qubit, ∑ b : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          (∑ c1 : Qubit, ∑ d1 : Qubit,
            star (uY s0 c1) * star z00 * star α * star (R00 d1 (a, b)) * ctx.ω.matrix (c1, d1) (c2, d2)) *
          (uY s0 c2 * z10 * β * R00 d2 (a, b)) =
        (star z00 * z10) * (star α * β) *
          ∑ d1 : Qubit, ∑ d2 : Qubit,
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s0 c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s0 c2) *
            (∑ p : Path, star (R00 d1 p) * R00 d2 p) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hPull]
    simp_rw [data.hDiagA s0, hRR]
    simp only [Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
      show (1 : Qubit) ≠ 0 by decide, mul_one, mul_zero, add_zero, zero_add]
    linear_combination (star z00 * z10) * (star α * β) * (2 : ℂ)⁻¹ * hRedTr
  rw [hTrEq] at hPop
  have hz00_nz : z00 ≠ 0 := fun h => by rw [h, norm_zero] at hz00; norm_num at hz00
  have hz10_nz : z10 ≠ 0 := fun h => by rw [h, norm_zero] at hz10; norm_num at hz10
  have hAB : star α * β = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hPop).resolve_right (by norm_num))).resolve_left
      (mul_ne_zero (star_ne_zero.mpr hz00_nz) hz10_nz)
  rcases mul_eq_zero.mp hAB with hA | hB
  · exact Or.inl (star_eq_zero.mp hA)
  · exact Or.inr hB

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: if two `2×2` unitaries `U, W` have `|U0⟩⟨U1| = |W0⟩⟨W1|`, then `∃ μ, ‖μ‖ = 1 ∧ W = μ • U`! -/
private lemma unitary_col01_outer_eq_smul {U W : CMatrix Qubit Qubit}
    (hUL : Uᴴ * U = 1) (hWL : Wᴴ * W = 1)
    (hEq : ∀ c1 c2 : Qubit, U c1 0 * star (U c2 1) = W c1 0 * star (W c2 1)) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ W = μ • U := by
  let μ : ℂ := ∑ c : Qubit, star (U c 0) * W c 0
  have hCol0 : ∀ c : Qubit, W c 0 = μ * U c 0 := by
    -- Multiply `hEq c c2` by `W c2 1` and sum over `c2` (since `∑ |W c2 1|² = 1`)!
    have hW1 : ∑ c2 : Qubit, star (W c2 1) * W c2 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hWL 1) 1
    let ν : ℂ := ∑ c2 : Qubit, star (U c2 1) * W c2 1
    have hW0_eq : ∀ c : Qubit, W c 0 = ν * U c 0 := fun c => by
      have h1 : ∑ c2 : Qubit, (W c 0 * star (W c2 1)) * W c2 1 =
          ∑ c2 : Qubit, (U c 0 * star (U c2 1)) * W c2 1 :=
        Finset.sum_congr rfl fun c2 _ => by rw [hEq c c2]
      have hL : ∑ c2 : Qubit, (W c 0 * star (W c2 1)) * W c2 1 = W c 0 := by
        calc ∑ c2 : Qubit, (W c 0 * star (W c2 1)) * W c2 1
            = W c 0 * ∑ c2 : Qubit, star (W c2 1) * W c2 1 := by simp only [Fin.sum_univ_two]; ring
          _ = W c 0 := by rw [hW1, mul_one]
      have hR : ∑ c2 : Qubit, (U c 0 * star (U c2 1)) * W c2 1 = ν * U c 0 := by
        simp only [ν, Fin.sum_univ_two]; ring
      rw [hL, hR] at h1; exact h1
    have hμ_eq_ν : μ = ν := by
      have hU0 : ∑ c : Qubit, star (U c 0) * U c 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUL 0) 0
      calc μ = ∑ c : Qubit, star (U c 0) * (ν * U c 0) :=
            Finset.sum_congr rfl fun c _ => by rw [hW0_eq c]
        _ = ν * ∑ c : Qubit, star (U c 0) * U c 0 := by simp only [Fin.sum_univ_two]; ring
        _ = ν := by rw [hU0, mul_one]
    intro c; rw [hμ_eq_ν]; exact hW0_eq c
  have hμ_norm : ‖μ‖ = 1 := by
    have hW0 : ∑ c : Qubit, star (W c 0) * W c 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hWL 0) 0
    have hU0 : ∑ c : Qubit, star (U c 0) * U c 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUL 0) 0
    have h1 : star μ * μ = 1 := by
      calc star μ * μ = (star μ * μ) * ∑ c : Qubit, star (U c 0) * U c 0 := by rw [hU0, mul_one]
        _ = ∑ c : Qubit, star (W c 0) * W c 0 := by
            simp_rw [hCol0, star_mul']; simp only [Fin.sum_univ_two]; ring
        _ = 1 := hW0
    have hRe := congrArg Complex.re h1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg μ]
  have hCol1 : ∀ c : Qubit, W c 1 = μ * U c 1 := by
    have hU0 : ∑ c1 : Qubit, star (U c1 0) * U c1 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUL 0) 0
    have hμmul : star μ * μ = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm]; norm_num
    intro c2
    have h1 : ∑ c1 : Qubit, star (U c1 0) * (U c1 0 * star (U c2 1)) =
        ∑ c1 : Qubit, star (U c1 0) * (W c1 0 * star (W c2 1)) :=
      Finset.sum_congr rfl fun c1 _ => by rw [hEq c1 c2]
    have hL : ∑ c1 : Qubit, star (U c1 0) * (U c1 0 * star (U c2 1)) = star (U c2 1) := by
      calc ∑ c1 : Qubit, star (U c1 0) * (U c1 0 * star (U c2 1))
          = (∑ c1 : Qubit, star (U c1 0) * U c1 0) * star (U c2 1) := by simp only [Fin.sum_univ_two]; ring
        _ = star (U c2 1) := by rw [hU0, one_mul]
    have hR : ∑ c1 : Qubit, star (U c1 0) * (W c1 0 * star (W c2 1)) = μ * star (W c2 1) := by
      simp_rw [hCol0]
      calc ∑ c1 : Qubit, star (U c1 0) * (μ * U c1 0 * star (W c2 1))
          = μ * (∑ c1 : Qubit, star (U c1 0) * U c1 0) * star (W c2 1) := by simp only [Fin.sum_univ_two]; ring
        _ = μ * star (W c2 1) := by rw [hU0, mul_one]
    rw [hL, hR] at h1
    have hStar : star (W c2 1) = star μ * star (U c2 1) := by
      calc star (W c2 1) = (star μ * μ) * star (W c2 1) := by rw [hμmul, one_mul]
        _ = star μ * (μ * star (W c2 1)) := by rw [mul_assoc]
        _ = star μ * star (U c2 1) := by rw [← h1]
    have := congrArg star hStar
    simpa [star_mul'] using this
  refine ⟨μ, hμ_norm, ?_⟩
  ext c j; rcases qubit_cases j with rfl | rfl
  · exact hCol0 c
  · exact hCol1 c

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: if `UA` is `2×2` unitary and `∑ a, star (uY (1 - t) a) * UA a 0 = 0`, then
`UA a 0 = lam0 * uY t a` and `UA a 1 = lam1 * uY (1 - t) a` with `‖lam0‖ = ‖lam1‖ = 1`! -/
private lemma unitary_uY_aligned_cols {UA : CMatrix Qubit Qubit} {t : Qubit}
    (hUAL : UAᴴ * UA = 1) (hOrth : ∑ a : Qubit, star (uY (1 - t) a) * UA a 0 = 0) :
    ∃ lam0 lam1 : ℂ, ‖lam0‖ = 1 ∧ ‖lam1‖ = 1 ∧
      (∀ a : Qubit, UA a 0 = lam0 * uY t a) ∧
      (∀ a : Qubit, UA a 1 = lam1 * uY (1 - t) a) := by
  have huY_orth : ∀ s1 s2 : Qubit, ∑ a : Qubit, star (uY s1 a) * uY s2 a = if s1 = s2 then 1 else 0 := uY_orth
  have hComp : ∀ a b : Qubit, uY t a * star (uY t b) + uY (1 - t) a * star (uY (1 - t) b) =
      if a = b then 1 else 0 := uY_complete t
  let lam0 : ℂ := ∑ b : Qubit, star (uY t b) * UA b 0
  let lam1 : ℂ := ∑ b : Qubit, star (uY (1 - t) b) * UA b 1
  have hCol0 : ∀ a : Qubit, UA a 0 = lam0 * uY t a := by
    intro a
    calc UA a 0 = ∑ b : Qubit, (if a = b then 1 else 0) * UA b 0 := by simp
      _ = ∑ b : Qubit, (uY t a * star (uY t b) + uY (1 - t) a * star (uY (1 - t) b)) * UA b 0 := by
          simp_rw [hComp]
      _ = uY t a * lam0 + uY (1 - t) a * (∑ b : Qubit, star (uY (1 - t) b) * UA b 0) := by
          simp only [lam0, Fin.sum_univ_two]; ring
      _ = lam0 * uY t a := by rw [hOrth]; ring
  have hlam0_norm : ‖lam0‖ = 1 := by
    have hU0 : ∑ a : Qubit, star (UA a 0) * UA a 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 0) 0
    have h1 : star lam0 * lam0 = 1 := by
      calc star lam0 * lam0 = (star lam0 * lam0) * ∑ a : Qubit, star (uY t a) * uY t a := by
            rw [huY_orth t t, if_pos rfl, mul_one]
        _ = ∑ a : Qubit, star (UA a 0) * UA a 0 := by
            simp_rw [hCol0, star_mul']; simp only [Fin.sum_univ_two]; ring
        _ = 1 := hU0
    have hRe := congrArg Complex.re h1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg lam0]
  have hOrth1 : ∑ b : Qubit, star (uY t b) * UA b 1 = 0 := by
    have hU01 : ∑ b : Qubit, star (UA b 0) * UA b 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 0) 1
    simp_rw [hCol0, star_mul'] at hU01
    have hFac : star lam0 * (∑ b : Qubit, star (uY t b) * UA b 1) = 0 := by
      rw [← hU01]; simp only [Fin.sum_univ_two]; ring
    have hlam0_nz : lam0 ≠ 0 := fun h => by rw [h, norm_zero] at hlam0_norm; norm_num at hlam0_norm
    exact (mul_eq_zero.mp hFac).resolve_left (star_ne_zero.mpr hlam0_nz)
  have hCol1 : ∀ a : Qubit, UA a 1 = lam1 * uY (1 - t) a := by
    intro a
    calc UA a 1 = ∑ b : Qubit, (if a = b then 1 else 0) * UA b 1 := by simp
      _ = ∑ b : Qubit, (uY t a * star (uY t b) + uY (1 - t) a * star (uY (1 - t) b)) * UA b 1 := by
          simp_rw [hComp]
      _ = uY t a * (∑ b : Qubit, star (uY t b) * UA b 1) + uY (1 - t) a * lam1 := by
          simp only [lam1, Fin.sum_univ_two]; ring
      _ = lam1 * uY (1 - t) a := by rw [hOrth1]; ring
  have hlam1_norm : ‖lam1‖ = 1 := by
    have hU1 : ∑ a : Qubit, star (UA a 1) * UA a 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 1) 1
    have h1 : star lam1 * lam1 = 1 := by
      calc star lam1 * lam1 = (star lam1 * lam1) * ∑ a : Qubit, star (uY (1 - t) a) * uY (1 - t) a := by
            rw [huY_orth (1 - t) (1 - t), if_pos rfl, mul_one]
        _ = ∑ a : Qubit, star (UA a 1) * UA a 1 := by
            simp_rw [hCol1, star_mul']; simp only [Fin.sum_univ_two]; ring
        _ = 1 := hU1
    have hRe := congrArg Complex.re h1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg lam1]
  exact ⟨lam0, lam1, hlam0_norm, hlam1_norm, hCol0, hCol1⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Helper: `ColRayA2` is symmetric between `m` and `m1` (swaps partner columns). -/
lemma colRayA2_symm_partner {W : JointMat} {m m1 r0 r1 : Bus}
    {UA V0 V1 : CMatrix Qubit Qubit} {R00 R10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (hr01 : r0 ≠ r1)
    (hUAL : UAᴴ * UA = 1) (_hUAR : UA * UAᴴ = 1)
    (hV0L : V0ᴴ * V0 = 1) (hV0R : V0 * V0ᴴ = 1)
    (hV1L : V1ᴴ * V1 = 1) (hV1R : V1 * V1ᴴ = 1)
    (hR00 : R00 * R00ᴴ = 1) (hR10 : R10 * R10ᴴ = 1) (hRorth : R00 * R10ᴴ = 0)
    (hSuppCol : ∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UA c 0 * R00 d (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UA c 1 * (V0 * R00) d (a, b))
    (hW10 : ∀ a b c d, W ((c, d), r1) ((a, b), m) = UA c 0 * R10 d (a, b))
    (hW11 : ∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UA c 1 * (V1 * R10) d (a, b))) :
    ColRayA2 W m1 := by
  let UAs : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then UA c 1 else UA c 0
  have hUAsL : UAsᴴ * UAs = 1 := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simpa [UAs, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 1) 1
    · simpa [UAs, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 1) 0
    · simpa [UAs, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 0) 1
    · simpa [UAs, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAL 0) 0
  have hUAsR : UAs * UAsᴴ = 1 := mul_eq_one_comm.mp hUAsL
  refine ⟨m, r0, r1, UAs, V0ᴴ, V1ᴴ, V0 * R00, -(V1 * R10), hm1.symm, hr01, hUAsL, hUAsR,
    by simpa using hV0R, by simpa using hV0L, by simpa using hV1R, by simpa using hV1L, ?_, ?_, ?_,
    fun r h0 h1 => ⟨(hSuppCol r h0 h1).2, (hSuppCol r h0 h1).1⟩,
    fun c hc1 hc0 => hSuppRow c hc0 hc1, ?_, ?_, ?_, ?_⟩
  · calc (V0 * R00) * (V0 * R00)ᴴ = V0 * (R00 * R00ᴴ) * V0ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hR00, Matrix.mul_one, hV0R]
  · calc (-(V1 * R10)) * (-(V1 * R10))ᴴ = V1 * (R10 * R10ᴴ) * V1ᴴ := by
          simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.neg_mul,
            Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hR10, Matrix.mul_one, hV1R]
  · calc (V0 * R00) * (-(V1 * R10))ᴴ = -(V0 * (R00 * R10ᴴ) * V1ᴴ) := by
          simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = 0 := by rw [hRorth, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  · intro a b c d; simpa [UAs] using hW01 a b c d
  · intro a b c d
    have h1 : V0ᴴ * (V0 * R00) = R00 := by rw [← Matrix.mul_assoc, hV0L, Matrix.one_mul]
    simpa [UAs, h1] using hW00 a b c d
  · intro a b c d; simp [UAs, hW11 a b c d]
  · intro a b c d
    have h1 : V1ᴴ * -(V1 * R10) = -R10 := by rw [Matrix.mul_neg, ← Matrix.mul_assoc, hV1L, Matrix.one_mul]
    simp [UAs, h1, hW10 a b c d]

/-- Helper: Subcase 4b of `colRayA2_stepA` (disjoint `PairA` on `r0` and `r1`) yields `ColRayA2 (localLiftA g * W) m`! -/
private lemma colRayA2_stepA_disjoint_pairA
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m m1 r0 r1 : Bus} {UA V0 : CMatrix Qubit Qubit} {R00 R10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (hr01 : r0 ≠ r1)
    (hUAL : UAᴴ * UA = 1)
    (hR00 : R00 * R00ᴴ = 1) (hR10 : R10 * R10ᴴ = 1) (hRorth : R00 * R10ᴴ = 0)
    (hR_eq : R00 * ctx.ω.matrix * R00ᴴ = R10 * ctx.ω.matrix * R10ᴴ)
    (hR0_det : (R00 * ctx.ω.matrix * R00ᴴ).det ≠ 0)
    (hSuppCol : ∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UA c 0 * R00 d (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UA c 1 * (V0 * R00) d (a, b))
    (hW10 : ∀ a b c d, W ((c, d), r1) ((a, b), m) = UA c 0 * R10 d (a, b))
    (hW11 : ∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UA c 1 * (V0 * R10) d (a, b)))
    {r'0 k0 k'0 r'1 k1 k'1 : Bus} {s0 t0 s1 t1 : Qubit}
    {z00 z10 z01 z11 w00 w10 w01 w11 : ℂ}
    (hr'0 : r'0 ≠ r0) (hr'0_ne1 : r'0 ≠ r1) (hk0 : k0 ≠ k'0)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hr'1 : r'1 ≠ r1) (hk1 : k1 ≠ k'1)
    (hw00 : ‖w00‖ = 1) (hw10 : ‖w10‖ = 1) (hw01 : ‖w01‖ = 1) (hw11 : ‖w11‖ = 1)
    (hColG1 : ∀ a c r, g (c, r) (a, r1) =
      uY s1 c * (if r = k1 then w00 * star (uY t1 a) else if r = k'1 then w10 * star (uY (1 - t1) a) else 0))
    (hColG1' : ∀ a c r, g (c, r) (a, r'1) =
      uY (1 - s1) c * (if r = k1 then w01 * star (uY t1 a) else if r = k'1 then w11 * star (uY (1 - t1) a) else 0))
    (hRowG1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1)
    (hRowG1' : ∀ a c i', g (c, k'1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1) :
    ColRayA2 (localLiftA g * W) m := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  obtain ⟨hr'1_ne0, hr'0_ner'1, hk0_k1, hk0_k'1, hk'0_k1, hk'0_k'1⟩ :=
    pair_pair_disjoint_rows_cols hr01 hr'0_ne1 hk1 hz01 hw00 hw10 hw01
      hColG0 hColG0' hRowG0 hRowG0' hColG1 hColG1'
  -- Step 1: Align `UA` via `colRayA2_disjoint_pairA_align` on `r0`, and normalize `(j0, j'0, u0)` & `(j1, j'1, u0)`!
  have hAlign0 := colRayA2_disjoint_pairA_align data hW hg hr'0 hk0 hz00 hz10 hR00 hW00
    (hSuppCol r'0 hr'0 hr'0_ne1).1 hColG0 hColG0' hRowG0 hRowG0'
  have hNorm0 : ∃ (j0 j'0 : Bus) (u0 : Qubit) (ζ0 ζ'0 η0 η'0 : ℂ),
      j0 ≠ j'0 ∧ (j0 = k0 ∧ j'0 = k'0 ∨ j0 = k'0 ∧ j'0 = k0) ∧
      ‖ζ0‖ = 1 ∧ ‖ζ'0‖ = 1 ∧ ‖η0‖ = 1 ∧ ‖η'0‖ = 1 ∧
      (∑ a : Qubit, star (uY (1 - u0) a) * UA a 0 = 0) ∧
      (∀ a c r, g (c, r) (a, r0) =
        uY s0 c * (if r = j0 then ζ0 * star (uY u0 a) else if r = j'0 then ζ'0 * star (uY (1 - u0) a) else 0)) ∧
      (∀ a c r, g (c, r) (a, r'0) =
        uY (1 - s0) c * (if r = j0 then η0 * star (uY u0 a) else if r = j'0 then η'0 * star (uY (1 - u0) a) else 0)) ∧
      (∀ a c i', g (c, j0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0) ∧
      (∀ a c i', g (c, j'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0) := by
    rcases hAlign0 with hA | hB
    · refine ⟨k'0, k0, 1 - t0, z10, z00, z11, z01, hk0.symm, Or.inr ⟨rfl, rfl⟩, hz10, hz00, hz11, hz01,
        ?_, ?_, ?_, hRowG0', hRowG0⟩
      · have h11 : 1 - (1 - t0) = t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
        rwa [h11]
      · intro a c r; rw [hColG0]; congr 1
        have h11 : 1 - (1 - t0) = t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
        rw [h11]; by_cases h1 : r = k0
        · subst h1; rw [if_pos rfl, if_neg hk0, if_pos rfl]
        · by_cases h2 : r = k'0
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
      · intro a c r; rw [hColG0']; congr 1
        have h11 : 1 - (1 - t0) = t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
        rw [h11]; by_cases h1 : r = k0
        · subst h1; rw [if_pos rfl, if_neg hk0, if_pos rfl]
        · by_cases h2 : r = k'0
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
    · exact ⟨k0, k'0, t0, z00, z10, z01, z11, hk0, Or.inl ⟨rfl, rfl⟩, hz00, hz10, hz01, hz11,
        hB, hColG0, hColG0', hRowG0, hRowG0'⟩
  obtain ⟨j0, j'0, u0, ζ0, ζ'0, η0, η'0, hj0_ne, hj0_mem, hζ0, hζ'0, hη0, hη'0, hOrthU,
    hG0, hG0', hRG0, hRG0'⟩ := hNorm0
  obtain ⟨lam0, lam1, hlam0, hlam1, hUA0, hUA1⟩ := unitary_uY_aligned_cols hUAL hOrthU
  have hNorm1 : ∃ (j1 j'1 : Bus) (ξ0 ξ'0 θ0 θ'0 : ℂ),
      j1 ≠ j'1 ∧ (j1 = k1 ∧ j'1 = k'1 ∨ j1 = k'1 ∧ j'1 = k1) ∧
      ‖ξ0‖ = 1 ∧ ‖ξ'0‖ = 1 ∧ ‖θ0‖ = 1 ∧ ‖θ'0‖ = 1 ∧
      (∀ a c r, g (c, r) (a, r1) =
        uY s1 c * (if r = j1 then ξ0 * star (uY u0 a) else if r = j'1 then ξ'0 * star (uY (1 - u0) a) else 0)) ∧
      (∀ a c r, g (c, r) (a, r'1) =
        uY (1 - s1) c * (if r = j1 then θ0 * star (uY u0 a) else if r = j'1 then θ'0 * star (uY (1 - u0) a) else 0)) ∧
      (∀ a c i', g (c, j1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1) ∧
      (∀ a c i', g (c, j'1) (a, i') ≠ 0 → i' = r1 ∨ i' = r'1) := by
    by_cases hu : u0 = t1
    · subst hu
      exact ⟨k1, k'1, w00, w10, w01, w11, hk1, Or.inl ⟨rfl, rfl⟩, hw00, hw10, hw01, hw11,
        hColG1, hColG1', hRowG1, hRowG1'⟩
    · have hu' : u0 = 1 - t1 := by
        rcases qubit_cases u0 with rfl | rfl <;> rcases qubit_cases t1 with rfl | rfl <;>
          first | exact (hu rfl).elim | decide
      have h1u : 1 - u0 = t1 := by rw [hu']; rcases qubit_cases t1 with rfl | rfl <;> decide
      refine ⟨k'1, k1, w10, w00, w11, w01, hk1.symm, Or.inr ⟨rfl, rfl⟩, hw10, hw00, hw11, hw01,
        ?_, ?_, hRowG1', hRowG1⟩
      · intro a c r; rw [hColG1]; congr 1; rw [← hu', ← h1u]
        by_cases h1 : r = k1
        · subst h1; rw [if_pos rfl, if_neg hk1, if_pos rfl]
        · by_cases h2 : r = k'1
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
      · intro a c r; rw [hColG1']; congr 1; rw [← hu', ← h1u]
        by_cases h1 : r = k1
        · subst h1; rw [if_pos rfl, if_neg hk1, if_pos rfl]
        · by_cases h2 : r = k'1
          · subst h2; rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
  obtain ⟨j1, j'1, ξ0, ξ'0, θ0, θ'0, hj1_ne, hj1_mem, hξ0, _hξ'0, hθ0, _hθ'0,
    hG1, hG1', hRG1, hRG1'⟩ := hNorm1
  have hj01_ne : j0 ≠ j1 := by
    rcases hj0_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj1_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      assumption
  have hj0_j'1 : j0 ≠ j'1 := by
    rcases hj0_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj1_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      assumption
  have hj'0_j1 : j'0 ≠ j1 := by
    rcases hj0_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj1_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      assumption
  -- Exact row formulas for `W'` on `j0, j'0, j1, j'1`!
  obtain ⟨hW'j0, hW'j'0⟩ := localLiftA_mul_row_pair g W hj0_ne hr'0 hG0 hG0' hRG0 hRG0'
  obtain ⟨hW'j1, hW'j'1⟩ := localLiftA_mul_row_pair g W hj1_ne hr'1 hG1 hG1' hRG1 hRG1'
  have huY00 : ∑ a : Qubit, star (uY u0 a) * uY u0 a = 1 := by rw [uY_orth, if_pos rfl]
  have huY01 : ∑ a : Qubit, star (uY u0 a) * uY (1 - u0) a = 0 := by
    rw [uY_orth, if_neg (by rcases qubit_cases u0 with rfl | rfl <;> decide)]
  have huY10 : ∑ a : Qubit, star (uY (1 - u0) a) * uY u0 a = 0 := by
    rw [uY_orth, if_neg (by rcases qubit_cases u0 with rfl | rfl <;> decide)]
  have hW'j0_m : ∀ a b c d, W' ((c, d), j0) ((a, b), m) = uY s0 c * (ζ0 * lam0) * R00 d (a, b) := by
    intro a b c d; dsimp only [W']; rw [hW'j0]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW00, hUA0]
    have hS : ∑ a' : Qubit, star (uY u0 a') * (lam0 * uY u0 a' * R00 d (a, b)) = lam0 * R00 d (a, b) := by
      calc ∑ a' : Qubit, star (uY u0 a') * (lam0 * uY u0 a' * R00 d (a, b))
          = (∑ a' : Qubit, star (uY u0 a') * uY u0 a') * (lam0 * R00 d (a, b)) := by simp only [Fin.sum_univ_two]; ring
        _ = lam0 * R00 d (a, b) := by rw [huY00, one_mul]
    rw [hS]; ring
  have hW'j'0_m : mediatorBlock W' j'0 m = 0 := by
    ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), j'0) ((a, b), m) = 0; rw [hW'j'0]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW00, hUA0]
    calc uY s0 c * ζ'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * (lam0 * uY u0 a' * R00 d (a, b))
        = uY s0 c * ζ'0 * lam0 * R00 d (a, b) * ∑ a' : Qubit, star (uY (1 - u0) a') * uY u0 a' := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY10, mul_zero]
  have hW'j0_m1 : mediatorBlock W' j0 m1 = 0 := by
    ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), j0) ((a, b), m1) = 0; rw [hW'j0]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m1) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW01, hUA1]
    calc uY s0 c * ζ0 * ∑ a' : Qubit, star (uY u0 a') * (lam1 * uY (1 - u0) a' * (V0 * R00) d (a, b))
        = uY s0 c * ζ0 * lam1 * (V0 * R00) d (a, b) * ∑ a' : Qubit, star (uY u0 a') * uY (1 - u0) a' := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY01, mul_zero]
  have hW'j1_m : ∀ a b c d, W' ((c, d), j1) ((a, b), m) = uY s1 c * (ξ0 * lam0) * R10 d (a, b) := by
    intro a b c d; dsimp only [W']; rw [hW'j1]
    have hz : ∀ a', W ((a', d), r'1) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW10, hUA0]
    have hS : ∑ a' : Qubit, star (uY u0 a') * (lam0 * uY u0 a' * R10 d (a, b)) = lam0 * R10 d (a, b) := by
      calc ∑ a' : Qubit, star (uY u0 a') * (lam0 * uY u0 a' * R10 d (a, b))
          = (∑ a' : Qubit, star (uY u0 a') * uY u0 a') * (lam0 * R10 d (a, b)) := by simp only [Fin.sum_univ_two]; ring
        _ = lam0 * R10 d (a, b) := by rw [huY00, one_mul]
    rw [hS]; ring
  have hW'j'1_m : mediatorBlock W' j'1 m = 0 := by
    ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), j'1) ((a, b), m) = 0; rw [hW'j'1]
    have hz : ∀ a', W ((a', d), r'1) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW10, hUA0]
    calc uY s1 c * ξ'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * (lam0 * uY u0 a' * R10 d (a, b))
        = uY s1 c * ξ'0 * lam0 * R10 d (a, b) * ∑ a' : Qubit, star (uY (1 - u0) a') * uY u0 a' := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY10, mul_zero]
  have hW'j1_m1 : mediatorBlock W' j1 m1 = 0 := by
    ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), j1) ((a, b), m1) = 0; rw [hW'j1]
    have hz : ∀ a', W ((a', d), r'1) ((a, b), m1) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'1 hr'1_ne0 hr'1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW11, hUA1]
    calc uY s1 c * ξ0 * ∑ a' : Qubit, star (uY u0 a') * -(lam1 * uY (1 - u0) a' * (V0 * R10) d (a, b))
        = -(uY s1 c * ξ0 * lam1 * (V0 * R10) d (a, b)) * ∑ a' : Qubit, star (uY u0 a') * uY (1 - u0) a' := by
            simp only [Fin.sum_univ_two]; ring
      _ = 0 := by rw [huY01, mul_zero]
  have hW'j0_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), j0) ((a, b), q) =
        uY (1 - s0) c * η0 * ∑ a' : Qubit, star (uY u0 a') * W ((a', d), r'0) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hW'j0]
    have hz : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  have hW'j'0_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), j'0) ((a, b), q) =
        uY (1 - s0) c * η'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * W ((a', d), r'0) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hW'j'0]
    have hz : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  have hW'j1_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), j1) ((a, b), q) =
        uY (1 - s1) c * θ0 * ∑ a' : Qubit, star (uY u0 a') * W ((a', d), r'1) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hW'j1]
    have hz : ∀ a', W ((a', d), r1) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  have hW'j'1_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), j'1) ((a, b), q) =
        uY (1 - s1) c * θ'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * W ((a', d), r'1) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hW'j'1]
    have hz : ∀ a', W ((a', d), r1) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  -- Support of column `m` in `W'` is `⊆ {j0, j1}`!
  have hSuppM' : ∀ r : Bus, r ≠ j0 → r ≠ j1 → mediatorBlock W' r m = 0 := by
    intro r hr0 hr1
    by_cases h'0 : r = j'0
    · subst h'0; exact hW'j'0_m
    · by_cases h'1 : r = j'1
      · subst h'1; exact hW'j'1_m
      · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
        by_cases hk0' : k = r0
        · subst hk0'; rw [hG0, if_neg hr0, if_neg h'0, mul_zero, zero_mul]
        · by_cases hk1' : k = r1
          · subst hk1'; rw [hG1, if_neg hr1, if_neg h'1, mul_zero, zero_mul]
          · have hz := congrFun (congrFun (hSuppCol k hk0' hk1').1 (a', d)) (a, b)
            change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
  -- Step 2: Adjoint matter `(j0, j1)` gives `(star ζ0 * ξ0) • (R00ᴴ * M(s0,s1) * R10) + ∑_{q≠m,m1} ... = 0`!
  have hAdj01 := (ctx.hAnn W'ᴴ hW'adj (matUnit j0 j1) (data.hB1 j0 j1 hj01_ne)).1
  rw [partialTraceRight_mul_matUnit] at hAdj01
  have hBlk : ∀ r q, mediatorBlock W'ᴴ q r = (mediatorBlock W' r q)ᴴ := fun _ _ => by ext p1 p2; rfl
  have hAdjSum : ∑ q : Bus, (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q = 0 := by
    convert hAdj01 using 2 with q
    simp only [hBlk, Matrix.conjTranspose_conjTranspose]
  have hTermM : (mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m =
      (star ζ0 * ξ0) • (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) := by
    ext p1 p2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      mediatorBlock, omegaBlockB, Matrix.of_apply]
    have hL : ∀ p : Path,
        (∑ x : Path, star (W' (x, j0) (p1, m)) * ctx.ω.matrix x p) * W' (p, j1) (p2, m) =
        (star lam0 * lam0) * (star ζ0 * ξ0) *
          (∑ c1 : Qubit, ∑ d1 : Qubit, star (R00 d1 p1) * star (uY s0 c1) * ctx.ω.matrix (c1, d1) p) *
          (uY s1 p.1 * R10 p.2 p2) := by
      intro ⟨c2, d2⟩
      rw [hW'j1_m p2.1 p2.2 c2 d2]
      have hIn : ∑ x : Path, star (W' (x, j0) (p1, m)) * ctx.ω.matrix x (c2, d2) =
          (star lam0 * star ζ0) * ∑ c1 : Qubit, ∑ d1 : Qubit, star (R00 d1 p1) * star (uY s0 c1) * ctx.ω.matrix (c1, d1) (c2, d2) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [hW'j0_m p1.1 p1.2 c1 d1, star_mul', star_mul', star_mul']; ring
      rw [hIn]; ring
    rw [Fintype.sum_prod_type]
    have hSum : ∑ c2 : Qubit, ∑ d2 : Qubit,
        (∑ x : Path, star (W' (x, j0) (p1, m)) * ctx.ω.matrix x (c2, d2)) * W' ((c2, d2), j1) (p2, m) =
        (star lam0 * lam0) * (star ζ0 * ξ0) *
          ∑ d2 : Qubit, (∑ d1 : Qubit, star (R00 d1 p1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s0 c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s1 c2)) * R10 d2 p2 := by
      have hEq1 : ∀ c2 d2,
          (∑ x : Path, star (W' (x, j0) (p1, m)) * ctx.ω.matrix x (c2, d2)) * W' ((c2, d2), j1) (p2, m) =
          (star lam0 * lam0) * (star ζ0 * ξ0) *
            (∑ c1 : Qubit, ∑ d1 : Qubit, star (R00 d1 p1) * star (uY s0 c1) * ctx.ω.matrix (c1, d1) (c2, d2)) *
            (uY s1 c2 * R10 d2 p2) := fun c2 d2 => hL (c2, d2)
      simp_rw [hEq1]; simp only [Fin.sum_univ_two]; ring
    rw [hSum, show star lam0 * lam0 = 1 by rw [mul_comm]; exact norm_one_mul_star hlam0, one_mul]
  have hN_nz : (star ζ0 * ξ0) • (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) ≠ 0 := by
    intro h0
    have hM0 : R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10 = 0 :=
      (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hζ0)) (norm_one_ne_zero hξ0))
    have hM : omegaBlockB ctx.ω.matrix s0 s1 = 0 := by
      calc omegaBlockB ctx.ω.matrix s0 s1
          = (R00 * R00ᴴ) * omegaBlockB ctx.ω.matrix s0 s1 * (R10 * R10ᴴ) := by rw [hR00, hR10, Matrix.one_mul, Matrix.mul_one]
        _ = R00 * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) * R10ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
    exact typeII_M01_det_ne_zero data s0 s1 (by rw [hM, Matrix.det_zero ⟨0⟩])
  -- There MUST exist `n ∉ {m, m1}` with BOTH `W'|_{j0, n} ≠ 0` and `W'|_{j1, n} ≠ 0`!
  have hExN : ∃ n : Bus, n ≠ m ∧ n ≠ m1 ∧ mediatorBlock W' j0 n ≠ 0 ∧ mediatorBlock W' j1 n ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have hSumM : ∑ q : Bus, (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q =
        (mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m := by
      rw [Finset.sum_eq_single m]
      · intro q _ hqm
        by_cases hqm1 : q = m1
        · subst hqm1; rw [hW'j0_m1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        · by_cases h0 : mediatorBlock W' j0 q = 0
          · rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
          · rw [hAll q hqm hqm1 h0, Matrix.mul_zero]
      · intro hm0; exact (hm0 (Finset.mem_univ m)).elim
    rw [hSumM, hTermM] at hAdjSum
    exact hN_nz hAdjSum
  obtain ⟨n, hnm, hnm1, hW'j0_n_nz, hW'j1_n_nz⟩ := hExN
  -- Hence in `W`, column `n` is nonzero on BOTH `r'0` and `r'1`!
  have hWr'0_n_nz : mediatorBlock W r'0 n ≠ 0 := fun hZ => hW'j0_n_nz <| by
    ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j0) ((a, b), n) = 0; rw [hW'j0_other n hnm hnm1]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), n) = 0 := fun a' => congrFun (congrFun hZ (a', d)) (a, b)
    simp [hz]
  have hWr'1_n_nz : mediatorBlock W r'1 n ≠ 0 := fun hZ => hW'j1_n_nz <| by
    ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j1) ((a, b), n) = 0; rw [hW'j1_other n hnm hnm1]
    have hz : ∀ a', W ((a', d), r'1) ((a, b), n) = 0 := fun a' => congrFun (congrFun hZ (a', d)) (a, b)
    simp [hz]
  -- Helper kills for `RowRayAB4 W r'0` and `RowRayAB4 W r'1` via `rowRayAB4_rank1_input` + `nilp_rank2_ne_rank1`!
  have hKillRowAB4_r0 : RowRayAB4 W r'0 → False := by
    intro hRowR0
    obtain ⟨ψ0, f0, hf0⟩ := rowRayAB4_rank1_input hRowR0
    let vVec : Path → ℂ := fun p2 =>
      ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY (1 - s0) c1 * η0 * ∑ a' : Qubit, star (uY u0 a') * f0 q (a', d1)) *
            ctx.ω.matrix (c1, d1) (c2, d2) * W' ((c2, d2), j1) (p2, q)
    have hRank1 : (star ζ0 * ξ0) • (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) =
        Matrix.vecMulVec ψ0 (fun p2 => -vVec p2) := by
      ext p1 p2
      have hAt := congrFun (congrFun hAdjSum p1) p2
      have hSplit :
          (∑ q : Bus, ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2) =
          ((mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m) p1 p2 +
          ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
            ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Bus => q ≠ m ∧ q ≠ m1)]
        have hRest : ∑ q ∈ Finset.univ.filter (fun q : Bus => ¬(q ≠ m ∧ q ≠ m1)),
            ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 =
            ((mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m) p1 p2 := by
          rw [Finset.sum_eq_single m]
          · intro q hq hqm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hq
            have hqm1 : q = m1 := hq.resolve_left hqm
            subst hqm1; rw [hW'j0_m1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply]
          · intro hm0; simp at hm0
        rw [hRest, add_comm]
      have hOtherEq : ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
          ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 = ψ0 p1 * vVec p2 := by
        dsimp only [vVec]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have hJ0 : ∀ c1 d1 : Qubit, W' ((c1, d1), j0) (p1, q) =
            uY (1 - s0) c1 * η0 * ∑ a' : Qubit, star (uY u0 a') * (f0 q (a', d1) * star (ψ0 p1)) := fun c1 d1 => by
          rcases p1 with ⟨a1, b1⟩; rw [hW'j0_other q hq.1 hq.2 a1 b1 c1 d1]; simp_rw [hf0]
        simp_rw [hJ0]
        have hRow0 : ∀ c1 d1 : Qubit,
            star (uY (1 - s0) c1 * η0 * ∑ a' : Qubit, star (uY u0 a') * (f0 q (a', d1) * star (ψ0 p1))) =
            ψ0 p1 * star (uY (1 - s0) c1 * η0 * ∑ a' : Qubit, star (uY u0 a') * f0 q (a', d1)) := by
          intro c1 d1
          have hS : ∑ a' : Qubit, star (uY u0 a') * (f0 q (a', d1) * star (ψ0 p1)) =
              star (ψ0 p1) * ∑ a' : Qubit, star (uY u0 a') * f0 q (a', d1) := by
            simp only [Fin.sum_univ_two]; ring
          rw [hS, ← mul_assoc, mul_comm (uY (1 - s0) c1 * η0), mul_assoc, star_mul', star_star]
        simp_rw [hRow0]; simp only [Fin.sum_univ_two]; ring
      rw [Matrix.zero_apply, Matrix.sum_apply, hSplit, hTermM, hOtherEq] at hAt
      simpa [Matrix.vecMulVec_apply] using eq_neg_of_add_eq_zero_left hAt
    obtain ⟨X, hXL, hXR, hXeq⟩ := coisom_pair_unitary hR00 hR10 hRorth
    have hSc_nz : star ζ0 * ξ0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hζ0)) (norm_one_ne_zero hξ0)
    have hEqX : Xᴴ * (Matrix.vecMulVec (uY 0) (star (uY 1)) ⊗ₖ omegaBlockB ctx.ω.matrix s0 s1) * X =
        Matrix.vecMulVec ψ0 (fun p2 => (star ζ0 * ξ0)⁻¹ * (-vVec p2)) := by
      rw [hXeq]; ext p1 p2
      have hAt := congrFun (congrFun hRank1 p1) p2
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] at hAt ⊢
      calc (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) p1 p2
          = (star ζ0 * ξ0)⁻¹ * ((star ζ0 * ξ0) * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) p1 p2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hSc_nz, one_mul]
        _ = (star ζ0 * ξ0)⁻¹ * (ψ0 p1 * -vVec p2) := by rw [hAt]
        _ = ψ0 p1 * ((star ζ0 * ξ0)⁻¹ * -vVec p2) := by ring
    exact nilp_rank2_ne_rank1 (typeII_M01_det_ne_zero data s0 s1) hXL hXR ψ0 _ hEqX
  have hKillRowAB4_r1 : RowRayAB4 W r'1 → False := by
    intro hRowR1
    obtain ⟨ψ1, f1, hf1⟩ := rowRayAB4_rank1_input hRowR1
    let uVec : Path → ℂ := fun p1 =>
      ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (W' ((c1, d1), j0) (p1, q)) * ctx.ω.matrix (c1, d1) (c2, d2) *
            (uY (1 - s1) c2 * θ0 * ∑ a' : Qubit, star (uY u0 a') * f1 q (a', d2))
    have hRank1 : (star ζ0 * ξ0) • (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) =
        Matrix.vecMulVec (fun p1 => -uVec p1) (star ψ1) := by
      ext p1 p2
      have hAt := congrFun (congrFun hAdjSum p1) p2
      have hSplit :
          (∑ q : Bus, ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2) =
          ((mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m) p1 p2 +
          ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
            ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Bus => q ≠ m ∧ q ≠ m1)]
        have hRest : ∑ q ∈ Finset.univ.filter (fun q : Bus => ¬(q ≠ m ∧ q ≠ m1)),
            ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 =
            ((mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m) p1 p2 := by
          rw [Finset.sum_eq_single m]
          · intro q hq hqm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hq
            have hqm1 : q = m1 := hq.resolve_left hqm
            subst hqm1; rw [hW'j0_m1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_apply]
          · intro hm0; simp at hm0
        rw [hRest, add_comm]
      have hOtherEq : ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
          ((mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q) p1 p2 = uVec p1 * star (ψ1 p2) := by
        dsimp only [uVec]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have hJ1 : ∀ c2 d2 : Qubit, W' ((c2, d2), j1) (p2, q) =
            (uY (1 - s1) c2 * θ0 * ∑ a' : Qubit, star (uY u0 a') * f1 q (a', d2)) * star (ψ1 p2) := fun c2 d2 => by
          rcases p2 with ⟨a2, b2⟩; rw [hW'j1_other q hq.1 hq.2 a2 b2 c2 d2]; simp_rw [hf1]
          simp only [Fin.sum_univ_two]; ring
        simp_rw [hJ1]; simp only [Fin.sum_univ_two]; ring
      rw [Matrix.zero_apply, Matrix.sum_apply, hSplit, hTermM, hOtherEq] at hAt
      simpa [Matrix.vecMulVec_apply, Pi.star_apply] using eq_neg_of_add_eq_zero_left hAt
    obtain ⟨X, hXL, hXR, hXeq⟩ := coisom_pair_unitary hR00 hR10 hRorth
    have hSc_nz : star ζ0 * ξ0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hζ0)) (norm_one_ne_zero hξ0)
    have hEqX : Xᴴ * (Matrix.vecMulVec (uY 0) (star (uY 1)) ⊗ₖ omegaBlockB ctx.ω.matrix s0 s1) * X =
        Matrix.vecMulVec (fun p1 => (star ζ0 * ξ0)⁻¹ * (-uVec p1)) (star ψ1) := by
      rw [hXeq]; ext p1 p2
      have hAt := congrFun (congrFun hRank1 p1) p2
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply] at hAt ⊢
      calc (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) p1 p2
          = (star ζ0 * ξ0)⁻¹ * ((star ζ0 * ξ0) * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) p1 p2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hSc_nz, one_mul]
        _ = (star ζ0 * ξ0)⁻¹ * (-uVec p1 * star (ψ1 p2)) := by rw [hAt]
        _ = (star ζ0 * ξ0)⁻¹ * -uVec p1 * star (ψ1 p2) := by ring
    exact nilp_rank2_ne_rank1 (typeII_M01_det_ne_zero data s0 s1) hXL hXR _ _ hEqX
  -- Step 3: Classify `hAuto n : AutoColRankGe3 W n` — kill all non-`RayA2` states, keep `RayA2`!
  rcases hAuto n with hSoleN | hRayA2N | hRayB2N | hRayAB4N | hHMAN | hHMBN
  · -- Kill `ColSole W n`: support has size 1, contradicting `r'0 ≠ r'1` both nonzero!
    exfalso
    obtain ⟨rn, hSuppN, _⟩ := hSoleN
    by_cases h0 : r'0 = rn
    · exact hWr'1_n_nz (hSuppN r'1 (fun h1 => hr'0_ner'1 (h0.trans h1.symm)))
    · exact hWr'0_n_nz (hSuppN r'0 h0)
  · -- `ColRayA2 W n`: yields `ColRayA2 W' m` with partner `n` and rows `j0, j1`!
    obtain ⟨n1, ra, rb, UAn, Vn, Vn1, Ra, Rb, hn1, hrab, hUAnL, hUAnR,
      hVnL, hVnR, hVn1L, hVn1R, hRa, hRb, hRaborth, hSuppColN, hSuppRowN,
      hWa0, hWa1, hWb0, hWb1⟩ := hRayA2N
    obtain ⟨_, _, hVneq, _⟩ := colRayA2_props data hKer hW hn1 hrab hUAnL hUAnR
      hVnL hVnR hVn1L hVn1R hRa hRb hRaborth hSuppColN hSuppRowN hWa0 hWa1 hWb0 hWb1
    subst Vn1
    -- Since `r'0 ≠ r'1` are both nonzero in col `n`, `{ra, rb} = {r'0, r'1}`!
    have hr'0_in : r'0 = ra ∨ r'0 = rb := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n_nz (hSuppColN r'0 hNot.1 hNot.2).1
    have hr'1_in : r'1 = ra ∨ r'1 = rb := by
      by_contra hNot; push_neg at hNot; exact hWr'1_n_nz (hSuppColN r'1 hNot.1 hNot.2).1
    -- Package `(R'00, R'10, sgn0)` so `r'0` always has `R'00` and `r'1` always has `R'10`!
    have hPack : ∃ (R'00 R'10 : CMatrix Qubit Path),
        R'00 * R'00ᴴ = 1 ∧ R'10 * R'10ᴴ = 1 ∧ R'00 * R'10ᴴ = 0 ∧
        (∀ r : Bus, r ≠ r'0 → r ≠ r'1 → mediatorBlock W r n = 0 ∧ mediatorBlock W r n1 = 0) ∧
        (∀ q : Bus, q ≠ n → q ≠ n1 → mediatorBlock W r'0 q = 0 ∧ mediatorBlock W r'1 q = 0) ∧
        (∀ a b c d, W ((c, d), r'0) ((a, b), n) = UAn c 0 * R'00 d (a, b)) ∧
        (∀ a b c d, W ((c, d), r'1) ((a, b), n) = UAn c 0 * R'10 d (a, b)) ∧
        (∃ s0 : ℂ, (∀ a b c d, W ((c, d), r'0) ((a, b), n1) = s0 * (UAn c 1 * (Vn * R'00) d (a, b))) ∧
                   (∀ a b c d, W ((c, d), r'1) ((a, b), n1) = (-s0) * (UAn c 1 * (Vn * R'10) d (a, b)))) := by
      rcases hr'0_in with rfl | rfl
      · rcases hr'1_in with hEq | rfl
        · exact (hr'0_ner'1 hEq.symm).elim
        · exact ⟨Ra, Rb, hRa, hRb, hRaborth, hSuppColN, hSuppRowN, hWa0, hWb0,
            ⟨1, fun a b c d => by simp [hWa1], fun a b c d => by simp [hWb1]⟩⟩
      · rcases hr'1_in with rfl | hEq
        · have hRba : Rb * Raᴴ = 0 := by
            have h := congrArg Matrix.conjTranspose hRaborth
            simpa [Matrix.conjTranspose_mul] using h
          exact ⟨Rb, Ra, hRb, hRa, hRba,
            fun r h1 h2 => hSuppColN r h2 h1,
            fun q h1 h2 => ⟨(hSuppRowN q h1 h2).2, (hSuppRowN q h1 h2).1⟩,
            hWb0, hWa0,
            ⟨-1, fun a b c d => by simp [hWb1], fun a b c d => by simp [hWa1]⟩⟩
        · exact (hr'0_ner'1 hEq.symm).elim
    obtain ⟨R'00, R'10, hR'00, hR'10, hR'orth, hSuppColN', hSuppRowN', hW'0n, hW'1n, sgnN, hW'0n1, hW'1n1⟩ := hPack
    -- Notice `n1 ∉ {m, m1}` is NOT even needed before `hSuppRow'`; inside `hSuppRow'` we already have `q ≠ m` and `q ≠ m1`!
    -- Align `UAn` via `colRayA2_disjoint_pairA_align` on `r'0`!
    have hAlignN : (∑ a : Qubit, star (uY u0 a) * UAn a 0) = 0 ∨
        (∑ a : Qubit, star (uY (1 - u0) a) * UAn a 0) = 0 := by
      have h11 : 1 - (1 - s0) = s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
      exact colRayA2_disjoint_pairA_align data hW hg hr'0.symm hj0_ne hη0 hη'0 hR'00 hW'0n
        (hSuppRow n hnm hnm1).1 hG0' (fun a c r => by rw [h11]; exact hG0 a c r)
        (fun a c i' h => (hRG0 a c i' h).symm) (fun a c i' h => (hRG0' a c i' h).symm)
    have hOrthUAn : ∑ a : Qubit, star (uY (1 - u0) a) * UAn a 0 = 0 := by
      refine hAlignN.resolve_left fun hZero => hW'j0_n_nz ?_
      ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j0) ((a, b), n) = 0
      rw [hW'j0_other n hnm hnm1]
      simp_rw [hW'0n]
      calc uY (1 - s0) c * η0 * ∑ a' : Qubit, star (uY u0 a') * (UAn a' 0 * R'00 d (a, b))
          = uY (1 - s0) c * η0 * R'00 d (a, b) * ∑ a' : Qubit, star (uY u0 a') * UAn a' 0 := by
              simp only [Fin.sum_univ_two]; ring
        _ = 0 := by rw [hZero, mul_zero]
    obtain ⟨μ0, μ1, hμ0, _hμ1, hUAn0, hUAn1⟩ := unitary_uY_aligned_cols hUAnL hOrthUAn
    -- Exact formulas for `W'` on rows `{j0, j1}` and cols `{m, n}`, plus zero outside!
    have hW'j0_n : ∀ a b c d, W' ((c, d), j0) ((a, b), n) = uY (1 - s0) c * (η0 * μ0) * R'00 d (a, b) := by
      intro a b c d; rw [hW'j0_other n hnm hnm1]; simp_rw [hW'0n, hUAn0]
      have hS : ∑ a' : Qubit, star (uY u0 a') * (μ0 * uY u0 a' * R'00 d (a, b)) = μ0 * R'00 d (a, b) := by
        calc ∑ a' : Qubit, star (uY u0 a') * (μ0 * uY u0 a' * R'00 d (a, b))
            = (∑ a' : Qubit, star (uY u0 a') * uY u0 a') * (μ0 * R'00 d (a, b)) := by simp only [Fin.sum_univ_two]; ring
          _ = μ0 * R'00 d (a, b) := by rw [huY00, one_mul]
      rw [hS]; ring
    have hW'j1_n : ∀ a b c d, W' ((c, d), j1) ((a, b), n) = uY (1 - s1) c * (θ0 * μ0) * R'10 d (a, b) := by
      intro a b c d; rw [hW'j1_other n hnm hnm1]; simp_rw [hW'1n, hUAn0]
      have hS : ∑ a' : Qubit, star (uY u0 a') * (μ0 * uY u0 a' * R'10 d (a, b)) = μ0 * R'10 d (a, b) := by
        calc ∑ a' : Qubit, star (uY u0 a') * (μ0 * uY u0 a' * R'10 d (a, b))
            = (∑ a' : Qubit, star (uY u0 a') * uY u0 a') * (μ0 * R'10 d (a, b)) := by simp only [Fin.sum_univ_two]; ring
          _ = μ0 * R'10 d (a, b) := by rw [huY00, one_mul]
      rw [hS]; ring
    have hSuppRow' : ∀ q : Bus, q ≠ m → q ≠ n → mediatorBlock W' j0 q = 0 ∧ mediatorBlock W' j1 q = 0 := by
      intro q hqm hqn
      by_cases hqm1 : q = m1
      · subst hqm1; exact ⟨hW'j0_m1, hW'j1_m1⟩
      · by_cases hqn1 : q = n1
        · subst q
          constructor
          · ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j0) ((a, b), n1) = 0
            rw [hW'j0_other n1 hqm hqm1]; simp_rw [hW'0n1, hUAn1]
            calc uY (1 - s0) c * η0 * ∑ a' : Qubit, star (uY u0 a') * (sgnN * (μ1 * uY (1 - u0) a' * (Vn * R'00) d (a, b)))
                = uY (1 - s0) c * η0 * sgnN * μ1 * (Vn * R'00) d (a, b) *
                    ∑ a' : Qubit, star (uY u0 a') * uY (1 - u0) a' := by simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huY01, mul_zero]
          · ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j1) ((a, b), n1) = 0
            rw [hW'j1_other n1 hqm hqm1]; simp_rw [hW'1n1, hUAn1]
            calc uY (1 - s1) c * θ0 * ∑ a' : Qubit, star (uY u0 a') * (-sgnN * (μ1 * uY (1 - u0) a' * (Vn * R'10) d (a, b)))
                = -(uY (1 - s1) c * θ0 * sgnN * μ1 * (Vn * R'10) d (a, b)) *
                    ∑ a' : Qubit, star (uY u0 a') * uY (1 - u0) a' := by simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huY01, mul_zero]
        · constructor
          · ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j0) ((a, b), q) = 0; rw [hW'j0_other q hqm hqm1]
            have hz : ∀ a', W ((a', d), r'0) ((a, b), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRowN' q hqn hqn1).1 (a', d)) (a, b)
            simp [hz]
          · ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j1) ((a, b), q) = 0; rw [hW'j1_other q hqm hqm1]
            have hz : ∀ a', W ((a', d), r'1) ((a, b), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppRowN' q hqn hqn1).2 (a', d)) (a, b)
            simp [hz]
    have hSuppN' : ∀ r : Bus, r ≠ j0 → r ≠ j1 → mediatorBlock W' r n = 0 := by
      intro r hr0 hr1
      by_cases h'0 : r = j'0
      · subst r; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j'0) ((a, b), n) = 0
        rw [hW'j'0_other n hnm hnm1]; simp_rw [hW'0n, hUAn0]
        calc uY (1 - s0) c * η'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * (μ0 * uY u0 a' * R'00 d (a, b))
            = uY (1 - s0) c * η'0 * μ0 * R'00 d (a, b) * ∑ a' : Qubit, star (uY (1 - u0) a') * uY u0 a' := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huY10, mul_zero]
      · by_cases h'1 : r = j'1
        · subst r; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j'1) ((a, b), n) = 0
          rw [hW'j'1_other n hnm hnm1]; simp_rw [hW'1n, hUAn0]
          calc uY (1 - s1) c * θ'0 * ∑ a' : Qubit, star (uY (1 - u0) a') * (μ0 * uY u0 a' * R'10 d (a, b))
              = uY (1 - s1) c * θ'0 * μ0 * R'10 d (a, b) * ∑ a' : Qubit, star (uY (1 - u0) a') * uY u0 a' := by
                  simp only [Fin.sum_univ_two]; ring
            _ = 0 := by rw [huY10, mul_zero]
        · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), n) = 0
          rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
          by_cases hk0' : k = r'0
          · subst hk0'; rw [hG0', if_neg hr0, if_neg h'0, mul_zero, zero_mul]
          · by_cases hk1' : k = r'1
            · subst hk1'; rw [hG1', if_neg hr1, if_neg h'1, mul_zero, zero_mul]
            · have hz := congrFun (congrFun (hSuppColN' k hk0' hk1').1 (a', d)) (a, b)
              change W ((a', d), k) ((a, b), n) = 0 at hz; rw [hz, mul_zero]
    -- Equation 1: Adjoint matter `(j0, j1)` reduces to `{m, n}` and proves `R'00 = W0 * R00`, `R'10 = W1 * R10`!
    have hTermN : (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 n =
        (star η0 * θ0) • (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) := by
      ext p1 p2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        mediatorBlock, omegaBlockB, Matrix.of_apply]
      have hL : ∀ c2 d2 : Qubit,
          (∑ x : Path, star (W' (x, j0) (p1, n)) * ctx.ω.matrix x (c2, d2)) * W' ((c2, d2), j1) (p2, n) =
          (star μ0 * μ0) * (star η0 * θ0) *
            (∑ c1 : Qubit, ∑ d1 : Qubit, star (R'00 d1 p1) * star (uY (1 - s0) c1) * ctx.ω.matrix (c1, d1) (c2, d2)) *
            (uY (1 - s1) c2 * R'10 d2 p2) := by
        intro c2 d2
        rw [hW'j1_n p2.1 p2.2 c2 d2]
        have hIn : ∑ x : Path, star (W' (x, j0) (p1, n)) * ctx.ω.matrix x (c2, d2) =
            (star μ0 * star η0) * ∑ c1 : Qubit, ∑ d1 : Qubit,
              star (R'00 d1 p1) * star (uY (1 - s0) c1) * ctx.ω.matrix (c1, d1) (c2, d2) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [hW'j0_n p1.1 p1.2 c1 d1, star_mul', star_mul', star_mul']; ring
        rw [hIn]; ring
      rw [Fintype.sum_prod_type]
      simp_rw [hL]
      have hPull :
          ∑ c2 : Qubit, ∑ d2 : Qubit,
            (star μ0 * μ0) * (star η0 * θ0) *
              (∑ c1 : Qubit, ∑ d1 : Qubit, star (R'00 d1 p1) * star (uY (1 - s0) c1) * ctx.ω.matrix (c1, d1) (c2, d2)) *
              (uY (1 - s1) c2 * R'10 d2 p2) =
          (star μ0 * μ0) * (star η0 * θ0) *
            ∑ d2 : Qubit, (∑ d1 : Qubit, star (R'00 d1 p1) *
              (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s0) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s1) c2)) *
              R'10 d2 p2 := by
        simp only [Fin.sum_univ_two]; ring
      rw [hPull, show star μ0 * μ0 = 1 by rw [mul_comm]; exact norm_one_mul_star hμ0, one_mul]
    have hAdjMN : (star ζ0 * ξ0) • (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) +
        (star η0 * θ0) • (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) = 0 := by
      have hSub : ∑ q : Bus, (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q =
          (mediatorBlock W' j0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 m +
          (mediatorBlock W' j0 n)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 n := by
        have h1 : ∑ q : Bus, (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q =
            ∑ q ∈ ({m, n} : Finset Bus), (mediatorBlock W' j0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' j1 q := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          rw [(hSuppRow' q hq.1 hq.2).1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_pair hnm.symm]
      rwa [hSub, hTermM, hTermN] at hAdjSum
    have hScN_nz : star η0 * θ0 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hη0)) (norm_one_ne_zero hθ0)
    have hR10_R'00 : R10 * R'00ᴴ = 0 := by
      have h1 := congrArg (fun M => R10 * M * R'10ᴴ) hAdjMN
      have hR10_0 : R10 * R00ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hRorth; simpa [Matrix.conjTranspose_mul] using h
      have hL0 : R10 * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) * R'10ᴴ = 0 := by
        calc R10 * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) * R'10ᴴ
            = (R10 * R00ᴴ) * omegaBlockB ctx.ω.matrix s0 s1 * R10 * R'10ᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hR10_0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
      have hR1' : R10 * (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) * R'10ᴴ =
          (R10 * R'00ᴴ) * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) := by
        calc R10 * (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) * R'10ᴴ
            = (R10 * R'00ᴴ) * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * (R'10 * R'10ᴴ) := by simp only [Matrix.mul_assoc]
          _ = (R10 * R'00ᴴ) * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) := by rw [hR'10, Matrix.mul_one]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hL0, smul_zero, zero_add, hR1'] at h1
      have hZ := (smul_eq_zero.mp h1).resolve_left hScN_nz
      have hInv := Matrix.mul_nonsing_inv (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))
        (isUnit_iff_ne_zero.mpr (typeII_M01_det_ne_zero data (1 - s0) (1 - s1)))
      calc R10 * R'00ᴴ = (R10 * R'00ᴴ) * (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) *
            (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))⁻¹) := by rw [hInv, Matrix.mul_one]
        _ = ((R10 * R'00ᴴ) * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1)) *
            (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))⁻¹ := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [hZ, Matrix.zero_mul]
    have hR'10_R00 : R'10 * R00ᴴ = 0 := by
      have h1 := congrArg (fun M => R'00 * M * R00ᴴ) hAdjMN
      have hL0 : R'00 * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) * R00ᴴ = 0 := by
        have hR10_0 : R10 * R00ᴴ = 0 := by
          have h := congrArg Matrix.conjTranspose hRorth; simpa [Matrix.conjTranspose_mul] using h
        calc R'00 * (R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * R10) * R00ᴴ
            = R'00 * R00ᴴ * omegaBlockB ctx.ω.matrix s0 s1 * (R10 * R00ᴴ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hR10_0, Matrix.mul_zero]
      have hR1' : R'00 * (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) * R00ᴴ =
          omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * (R'10 * R00ᴴ) := by
        calc R'00 * (R'00ᴴ * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * R'10) * R00ᴴ
            = (R'00 * R'00ᴴ) * omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * (R'10 * R00ᴴ) := by simp only [Matrix.mul_assoc]
          _ = omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * (R'10 * R00ᴴ) := by rw [hR'00, Matrix.one_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hL0, smul_zero, zero_add, hR1'] at h1
      have hZ := (smul_eq_zero.mp h1).resolve_left hScN_nz
      have hInv := Matrix.nonsing_inv_mul (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))
        (isUnit_iff_ne_zero.mpr (typeII_M01_det_ne_zero data (1 - s0) (1 - s1)))
      calc R'10 * R00ᴴ = ((omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))⁻¹ *
            omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1)) * (R'10 * R00ᴴ) := by rw [hInv, Matrix.one_mul]
        _ = (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1))⁻¹ *
            (omegaBlockB ctx.ω.matrix (1 - s0) (1 - s1) * (R'10 * R00ᴴ)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, Matrix.mul_zero]
    have hCompR := coisom_pair_complete hR00 hR10 hRorth
    let W0 : CMatrix Qubit Qubit := R'00 * R00ᴴ
    let W1 : CMatrix Qubit Qubit := R'10 * R10ᴴ
    have hR'00_eq : R'00 = W0 * R00 := by
      have hR'00_R10 : R'00 * R10ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hR10_R'00; simpa [Matrix.conjTranspose_mul] using h
      calc R'00 = R'00 * (R00ᴴ * R00 + R10ᴴ * R10) := by rw [hCompR, Matrix.mul_one]
        _ = (R'00 * R00ᴴ) * R00 + (R'00 * R10ᴴ) * R10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = W0 * R00 := by rw [hR'00_R10, Matrix.zero_mul, add_zero]
    have hR'10_eq : R'10 = W1 * R10 := by
      calc R'10 = R'10 * (R00ᴴ * R00 + R10ᴴ * R10) := by rw [hCompR, Matrix.mul_one]
        _ = (R'10 * R00ᴴ) * R00 + (R'10 * R10ᴴ) * R10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = W1 * R10 := by rw [hR'10_R00, Matrix.zero_mul, zero_add]
    have hW0R : W0 * W0ᴴ = 1 := by
      have hR'00_R10 : R'00 * R10ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hR10_R'00; simpa [Matrix.conjTranspose_mul] using h
      calc W0 * W0ᴴ = R'00 * (R00ᴴ * R00) * R'00ᴴ := by
            simp only [W0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = R'00 * (R00ᴴ * R00 + R10ᴴ * R10) * R'00ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            have h0 : R'00 * (R10ᴴ * R10) * R'00ᴴ = 0 := by
              calc R'00 * (R10ᴴ * R10) * R'00ᴴ = (R'00 * R10ᴴ) * (R10 * R'00ᴴ) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hR'00_R10, Matrix.zero_mul]
            rw [h0, add_zero]
        _ = 1 := by rw [hCompR, Matrix.mul_one, hR'00]
    have hW0L : W0ᴴ * W0 = 1 := mul_eq_one_comm.mp hW0R
    have hW1R : W1 * W1ᴴ = 1 := by
      calc W1 * W1ᴴ = R'10 * (R10ᴴ * R10) * R'10ᴴ := by
            simp only [W1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = R'10 * (R00ᴴ * R00 + R10ᴴ * R10) * R'10ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            have h0 : R'10 * (R00ᴴ * R00) * R'10ᴴ = 0 := by
              calc R'10 * (R00ᴴ * R00) * R'10ᴴ = (R'10 * R00ᴴ) * (R00 * R'10ᴴ) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hR'10_R00, Matrix.zero_mul]
            rw [h0, zero_add]
        _ = 1 := by rw [hCompR, Matrix.mul_one, hR'10]
    -- Equation 2: Forward matter `ctx.hAnn W' (matUnit m n) = 0` gives `s0 = s1` AND `star c1 • W1 = -(star c0 • W0)`!
    have hFwd := (ctx.hAnn W' hW'mem (matUnit m n) (data.hB1 m n hnm.symm)).1
    rw [partialTraceRight_mul_matUnit] at hFwd
    have hSubF : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n)ᴴ =
        mediatorBlock W' j0 m * ctx.ω.matrix * (mediatorBlock W' j0 n)ᴴ +
        mediatorBlock W' j1 m * ctx.ω.matrix * (mediatorBlock W' j1 n)ᴴ := by
      have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n)ᴴ =
          ∑ r ∈ ({j0, j1} : Finset Bus), mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r n)ᴴ := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hSuppM' r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
      rw [h1, Finset.sum_pair hj01_ne]
    rw [hSubF] at hFwd
    let c0 : ℂ := (ζ0 * lam0) * star (η0 * μ0)
    let c1 : ℂ := (ξ0 * lam0) * star (θ0 * μ0)
    have hFwdBlock : ∀ (j : Bus) (s : Qubit) (a_sc b_sc : ℂ) (R : CMatrix Qubit Path) (Wm : CMatrix Qubit Qubit),
        (∀ a b c d, W' ((c, d), j) ((a, b), m) = uY s c * a_sc * R d (a, b)) →
        (∀ a b c d, W' ((c, d), j) ((a, b), n) = uY (1 - s) c * b_sc * (Wm * R) d (a, b)) →
        ∀ c1' d1 c2' d2,
          (mediatorBlock W' j m * ctx.ω.matrix * (mediatorBlock W' j n)ᴴ) (c1', d1) (c2', d2) =
          (a_sc * star b_sc) * (uY s c1' * star (uY (1 - s) c2')) * ((R * ctx.ω.matrix * Rᴴ) * Wmᴴ) d1 d2 := by
      intro j s a_sc b_sc R Wm hEm hEn c1' d1 c2' d2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hL : ∀ p2 : Path,
          (∑ p1 : Path, W' ((c1', d1), j) (p1, m) * ctx.ω.matrix p1 p2) * star (W' ((c2', d2), j) (p2, n)) =
          (a_sc * star b_sc) * (uY s c1' * star (uY (1 - s) c2')) *
            ((∑ p1 : Path, R d1 p1 * ctx.ω.matrix p1 p2) * star ((Wm * R) d2 p2)) := by
        intro ⟨x2, y2⟩
        rw [hEn, star_mul', star_mul']
        have hIn : ∑ p1 : Path, W' ((c1', d1), j) (p1, m) * ctx.ω.matrix p1 (x2, y2) =
            (uY s c1' * a_sc) * ∑ p1 : Path, R d1 p1 * ctx.ω.matrix p1 (x2, y2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => by rw [hEm]; ring
        rw [hIn]; ring
      simp_rw [hL, ← Finset.mul_sum]
      congr 1
      have hV : ∀ p2 : Path, star ((Wm * R) d2 p2) = ∑ d' : Qubit, star (R d' p2) * star (Wm d2 d') := by
        intro p2; simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
      simp_rw [hV, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p2 _ => by ring
    have hFwdAt : ∀ c1' d1 c2' d2,
        c0 * (uY s0 c1' * star (uY (1 - s0) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ) d1 d2 +
        c1 * (uY s1 c1' * star (uY (1 - s1) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W1ᴴ) d1 d2 = 0 := by
      intro c1' d1 c2' d2
      have hAt := congrFun (congrFun hFwd (c1', d1)) (c2', d2)
      rw [Matrix.add_apply, Matrix.zero_apply,
        hFwdBlock j0 s0 (ζ0 * lam0) (η0 * μ0) R00 W0 hW'j0_m (fun a b c d => by rw [hW'j0_n, hR'00_eq]),
        hFwdBlock j1 s1 (ξ0 * lam0) (θ0 * μ0) R10 W1 hW'j1_m (fun a b c d => by rw [hW'j1_n, hR'10_eq]),
        ← hR_eq] at hAt
      exact hAt
    -- Contract Alice indices with `star (uY s0 c1') * uY (1 - s0) c2'` to prove `s0 = s1` AND `c0 • W0ᴴ + c1 • W1ᴴ = 0`!
    have hs01 : s0 = s1 := by
      by_contra hNe
      have hs1_eq : s1 = 1 - s0 := by
        rcases qubit_cases s0 with rfl | rfl <;> rcases qubit_cases s1 with rfl | rfl <;>
          first | exact (hNe rfl).elim | decide
      have hMat0 : (R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ = 0 := by
        ext d1 d2
        have hSum0 : ∑ c1' : Qubit, ∑ c2' : Qubit, star (uY s0 c1') * uY (1 - s0) c2' *
            (c0 * (uY s0 c1' * star (uY (1 - s0) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ) d1 d2 +
             c1 * (uY s1 c1' * star (uY (1 - s1) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W1ᴴ) d1 d2) = 0 :=
          Finset.sum_eq_zero fun c1' _ => Finset.sum_eq_zero fun c2' _ => by rw [hFwdAt, mul_zero]
        have hEval : ∑ c1' : Qubit, ∑ c2' : Qubit, star (uY s0 c1') * uY (1 - s0) c2' *
            (c0 * (uY s0 c1' * star (uY (1 - s0) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ) d1 d2 +
             c1 * (uY s1 c1' * star (uY (1 - s1) c2')) * ((R00 * ctx.ω.matrix * R00ᴴ) * W1ᴴ) d1 d2) =
            c0 * (∑ c1' : Qubit, star (uY s0 c1') * uY s0 c1') *
              (∑ c2' : Qubit, star (uY (1 - s0) c2') * uY (1 - s0) c2') *
              ((R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ) d1 d2 +
            c1 * (∑ c1' : Qubit, star (uY s0 c1') * uY s1 c1') *
              (∑ c2' : Qubit, star (uY (1 - s1) c2') * uY (1 - s0) c2') *
              ((R00 * ctx.ω.matrix * R00ᴴ) * W1ᴴ) d1 d2 := by
          simp only [Fin.sum_univ_two]; ring
        rw [hEval, uY_orth s0 s0, uY_orth (1 - s0) (1 - s0), hs1_eq, uY_orth s0 (1 - s0)] at hSum0
        simp only [ite_true, show s0 ≠ 1 - s0 by rcases qubit_cases s0 with rfl | rfl <;> decide,
          ite_false, mul_one, mul_zero, zero_mul, add_zero] at hSum0
        have hc0_nz : c0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hζ0) (norm_one_ne_zero hlam0))
          (star_ne_zero.mpr (mul_ne_zero (norm_one_ne_zero hη0) (norm_one_ne_zero hμ0)))
        exact (mul_eq_zero.mp hSum0).resolve_left hc0_nz
      have hR0Z : R00 * ctx.ω.matrix * R00ᴴ = 0 := by
        calc R00 * ctx.ω.matrix * R00ᴴ = (R00 * ctx.ω.matrix * R00ᴴ) * (W0ᴴ * W0) := by rw [hW0L, Matrix.mul_one]
          _ = ((R00 * ctx.ω.matrix * R00ᴴ) * W0ᴴ) * W0 := by rw [← Matrix.mul_assoc]
          _ = 0 := by rw [hMat0, Matrix.zero_mul]
      exact hR0_det (by rw [hR0Z, Matrix.det_zero ⟨0⟩])
    subst hs01
    have hW_lin : (R00 * ctx.ω.matrix * R00ᴴ) * (c0 • W0ᴴ + c1 • W1ᴴ) = 0 := by
      ext d1 d2
      have hAt := hFwdAt 0 d1 0 d2
      have hFac : (uY s0 0 * star (uY (1 - s0) 0)) *
          ((R00 * ctx.ω.matrix * R00ᴴ) * (c0 • W0ᴴ + c1 • W1ᴴ)) d1 d2 = 0 := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_apply,
          Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
        linear_combination hAt
      exact (mul_eq_zero.mp hFac).resolve_left
        (mul_ne_zero (uY_ne_zero _ _) (star_ne_zero.mpr (uY_ne_zero _ _)))
    have hW_rel : c0 • W0ᴴ + c1 • W1ᴴ = 0 := by
      have hInv := Matrix.nonsing_inv_mul (R00 * ctx.ω.matrix * R00ᴴ) (isUnit_iff_ne_zero.mpr hR0_det)
      calc c0 • W0ᴴ + c1 • W1ᴴ
          = ((R00 * ctx.ω.matrix * R00ᴴ)⁻¹ * (R00 * ctx.ω.matrix * R00ᴴ)) * (c0 • W0ᴴ + c1 • W1ᴴ) := by
            rw [hInv, Matrix.one_mul]
        _ = (R00 * ctx.ω.matrix * R00ᴴ)⁻¹ * ((R00 * ctx.ω.matrix * R00ᴴ) * (c0 • W0ᴴ + c1 • W1ᴴ)) := by
            rw [Matrix.mul_assoc]
        _ = 0 := by rw [hW_lin, Matrix.mul_zero]
    have hW_conj : star c0 • W0 + star c1 • W1 = 0 := by
      have h := congrArg Matrix.conjTranspose hW_rel
      simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_smul] using h
    -- Assemble `ColRayA2 W' m`!
    let UA' : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY s0 c else uY (1 - s0) c
    have hUA'L : UA'ᴴ * UA' = 1 := by
      ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
      · simpa [UA', Matrix.mul_apply, Matrix.conjTranspose_apply] using uY_orth s0 s0
      · have h := uY_orth s0 (1 - s0)
        simpa [UA', Matrix.mul_apply, Matrix.conjTranspose_apply,
          show s0 ≠ 1 - s0 by rcases qubit_cases s0 with rfl | rfl <;> decide] using h
      · have h := uY_orth (1 - s0) s0
        simpa [UA', Matrix.mul_apply, Matrix.conjTranspose_apply,
          show 1 - s0 ≠ s0 by rcases qubit_cases s0 with rfl | rfl <;> decide] using h
      · simpa [UA', Matrix.mul_apply, Matrix.conjTranspose_apply] using uY_orth (1 - s0) (1 - s0)
    have hUA'R : UA' * UA'ᴴ = 1 := mul_eq_one_comm.mp hUA'L
    let V0' : CMatrix Qubit Qubit := ((η0 * μ0) * star (ζ0 * lam0)) • W0
    let R00' : CMatrix Qubit Path := (ζ0 * lam0) • R00
    let R10' : CMatrix Qubit Path := (ξ0 * lam0) • R10
    have hN_ζlam : (ζ0 * lam0) * star (ζ0 * lam0) = 1 := norm_one_mul_star (by rw [norm_mul, hζ0, hlam0, one_mul])
    have hN_ξlam : (ξ0 * lam0) * star (ξ0 * lam0) = 1 := norm_one_mul_star (by rw [norm_mul, hξ0, hlam0, one_mul])
    have hN_ημ : (η0 * μ0) * star (η0 * μ0) = 1 := norm_one_mul_star (by rw [norm_mul, hη0, hμ0, one_mul])
    have hV0'R : V0' * V0'ᴴ = 1 := by
      simp only [V0', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW0R]
      have hNorm : ‖(η0 * μ0) * star (ζ0 * lam0)‖ = 1 := by
        rw [norm_mul, norm_mul, norm_star, norm_mul, hη0, hμ0, hζ0, hlam0]; norm_num
      rw [mul_comm, norm_one_mul_star hNorm, one_smul]
    have hV0'L : V0'ᴴ * V0' = 1 := mul_eq_one_comm.mp hV0'R
    have hV0'R10 : -(V0' * R10') = (θ0 * μ0) • R'10 := by
      rw [hR'10_eq]
      have hW1_eq : (θ0 * μ0) • W1 = -(ξ0 * lam0) • V0' := by
        have hSc0 : star c0 = (η0 * μ0) * star (ζ0 * lam0) := by simp [c0, star_mul', mul_comm]
        have hSc1 : star c1 = (θ0 * μ0) * star (ξ0 * lam0) := by simp [c1, star_mul', mul_comm]
        rw [hSc0, hSc1] at hW_conj
        have h1 : ((θ0 * μ0) * star (ξ0 * lam0)) • W1 = -V0' := by
          dsimp only [V0']; exact eq_neg_of_add_eq_zero_right hW_conj
        have h2 := congrArg (fun M => (ξ0 * lam0) • M) h1
        dsimp only at h2
        rw [smul_smul, smul_neg] at h2
        have hCoeff : (ξ0 * lam0) * ((θ0 * μ0) * star (ξ0 * lam0)) = θ0 * μ0 := by
          calc (ξ0 * lam0) * ((θ0 * μ0) * star (ξ0 * lam0))
              = (θ0 * μ0) * ((ξ0 * lam0) * star (ξ0 * lam0)) := by ring
            _ = θ0 * μ0 := by rw [hN_ξlam, mul_one]
        rwa [hCoeff, ← neg_smul] at h2
      calc -(V0' * R10') = -((ξ0 * lam0) • (V0' * R10)) := by simp only [R10', Matrix.mul_smul]
        _ = (-(ξ0 * lam0) • V0') * R10 := by rw [← neg_smul, ← Matrix.smul_mul]
        _ = ((θ0 * μ0) • W1) * R10 := by rw [← hW1_eq]
        _ = (θ0 * μ0) • (W1 * R10) := by rw [Matrix.smul_mul]
    refine ⟨n, j0, j1, UA', V0', V0', R00', R10', hnm, hj01_ne, hUA'L, hUA'R,
      hV0'L, hV0'R, hV0'L, hV0'R, ?_, ?_, ?_,
      fun r h0 h1 => ⟨hSuppM' r h0 h1, hSuppN' r h0 h1⟩, hSuppRow', ?_, ?_, ?_, ?_⟩
    · simp only [R00', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR00]
      rw [mul_comm, hN_ζlam, one_smul]
    · simp only [R10', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR10]
      rw [mul_comm, hN_ξlam, one_smul]
    · simp only [R00', R10', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hRorth, smul_zero]
    · intro a b c d; rw [hW'j0_m]; simp [UA', R00']; ring
    · intro a b c d; rw [hW'j0_n, hR'00_eq]
      have hVR : V0' * R00' = (η0 * μ0) • (W0 * R00) := by
        simp only [V0', R00', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        calc (ζ0 * lam0) * ((η0 * μ0) * star (ζ0 * lam0)) = (η0 * μ0) * ((ζ0 * lam0) * star (ζ0 * lam0)) := by ring
          _ = η0 * μ0 := by rw [hN_ζlam, mul_one]
      rw [hVR]; simp [UA']; ring
    · intro a b c d; rw [hW'j1_m]; simp [UA', R10']; ring
    · intro a b c d; rw [hW'j1_n]
      have hAt := congrFun (congrFun hV0'R10 d) (a, b)
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hAt
      simp only [UA', Matrix.of_apply, show (1 : Qubit) ≠ 0 by decide, ite_false]
      rw [← mul_neg, hAt]; ring
  · -- Kill `ColRayB2 W n` via `rayB2_pairA_adj_matter_false` on `(j0, j'0)`!
    exfalso
    obtain ⟨n1, ra, rb, UB, U0, U1, La, Lb, hn1, hrab, hUBL, hUBR,
      hU0L, hU0R, hU1L, hU1R, hLa, hLb, hLaborth, hSuppColN, hSuppRowN,
      hWa0, hWa1, hWb0, hWb1⟩ := hRayB2N
    have hW_swap : swapWholeMatrix W ∈ ctx.swap.G := by
      change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
      rwa [swapWholeMatrix_involutive]
    obtain ⟨_, _, hUeq, hNoY⟩ := colRayA2_props data.swap ((typeIICell_RankGe3_swap ctx).mpr hKer)
      hW_swap hn1 hrab hUBL hUBR hU0L hU0R hU1L hU1R hLa hLb hLaborth hSuppColN hSuppRowN
      hWa0 hWa1 hWb0 hWb1
    subst U1
    have hr'0_in : r'0 = ra ∨ r'0 = rb := by
      by_contra hNot; push_neg at hNot
      have hSw0 : mediatorBlock (swapWholeMatrix W) r'0 n = 0 := (hSuppColN r'0 hNot.1 hNot.2).1
      exact hWr'0_n_nz (by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero hSw0)
    have hPackB : ∃ (L00 : CMatrix Qubit Path) (sgn : ℂ),
        L00 * L00ᴴ = 1 ∧ sgn * star sgn = 1 ∧
        (∀ q : Bus, q ≠ n → q ≠ n1 → mediatorBlock W r'0 q = 0) ∧
        (∀ a b c d, W ((c, d), r'0) ((a, b), n) = UB d 0 * L00 c (a, b)) ∧
        (∀ a b c d, W ((c, d), r'0) ((a, b), n1) = sgn * (UB d 1 * (U0 * L00) c (a, b))) := by
      have hMk : ∀ (L : CMatrix Qubit Path), L * Lᴴ = 1 →
          let Leff : CMatrix Qubit Path := Matrix.of fun c p => L c (p.2, p.1)
          Leff * Leffᴴ = 1 ∧ ∀ c a b, (U0 * Leff) c (a, b) = (U0 * L) c (b, a) := by
        intro L hL
        constructor
        · ext i j
          have h := congrFun (congrFun hL i) j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply] at h ⊢
          rw [Fintype.sum_prod_type] at h ⊢
          rw [Finset.sum_comm]; exact h
        · intro c a b; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rcases hr'0_in with rfl | rfl
      · obtain ⟨hL1, hLU⟩ := hMk La hLa
        refine ⟨Matrix.of fun c p => La c (p.2, p.1), 1, hL1, by simp,
          fun q hqn hqn1 => by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppRowN q hqn hqn1).1,
          fun a b c d => by simpa [swapWholeMatrix, swapWholeEquiv] using hWa0 b a d c,
          fun a b c d => by rw [one_mul, hLU]; simpa [swapWholeMatrix, swapWholeEquiv] using hWa1 b a d c⟩
      · obtain ⟨hL1, hLU⟩ := hMk Lb hLb
        refine ⟨Matrix.of fun c p => Lb c (p.2, p.1), -1, hL1, by simp,
          fun q hqn hqn1 => by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppRowN q hqn hqn1).2,
          fun a b c d => by simpa [swapWholeMatrix, swapWholeEquiv] using hWb0 b a d c,
          fun a b c d => by rw [hLU]; simpa [swapWholeMatrix, swapWholeEquiv] using hWb1 b a d c⟩
    obtain ⟨L00, sgn, hL00, hsgn, hSuppR'0, hWr'0_n, hWr'0_n1⟩ := hPackB
    have hWr'0_n1_nz : mediatorBlock W r'0 n1 ≠ 0 := by
      intro hZ
      have hsgn_nz : sgn ≠ 0 := fun h => by rw [h, zero_mul] at hsgn; exact zero_ne_one hsgn
      have hUB1 : ∃ d, UB d 1 ≠ 0 := by
        by_contra hA; push_neg at hA
        have h1 := congrFun (congrFun hUBL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h1
      have hUL : ∃ c p, (U0 * L00) c p ≠ 0 := by
        by_contra hA; push_neg at hA
        have h1 : (U0 * L00) * (U0 * L00)ᴴ = 1 := by
          calc (U0 * L00) * (U0 * L00)ᴴ = U0 * (L00 * L00ᴴ) * U0ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hL00, Matrix.mul_one, hU0R]
        have hZ2 : U0 * L00 = 0 := by ext c p; exact hA c p
        rw [hZ2, Matrix.zero_mul] at h1
        have := congrFun (congrFun h1 0) 0; simp at this
      obtain ⟨d, hd⟩ := hUB1; obtain ⟨c, ⟨a, b⟩, hc⟩ := hUL
      have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), r'0) ((a, b), n1) = 0 at hAt
      rw [hWr'0_n1] at hAt; exact mul_ne_zero hsgn_nz (mul_ne_zero hd hc) hAt
    have hn1_m : n1 ≠ m := fun hEq => hWr'0_n1_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).1)
    have hn1_m1 : n1 ≠ m1 := fun hEq => hWr'0_n1_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).2)
    have hLL : ∀ i j : Qubit, ∑ p : Path, L00 i p * star (L00 j p) = if i = j then 1 else 0 := fun i j => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hL00 i) j
    have hLL' : ∀ i j : Qubit, ∑ p : Path, L00 i p * star ((U0 * L00) j p) = star (U0 j i) := fun i j => by
      have h : (L00 * (U0 * L00)ᴴ) i j = star (U0 j i) := by
        calc (L00 * (U0 * L00)ᴴ) i j = ((L00 * L00ᴴ) * U0ᴴ) i j := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U0ᴴ i j := by rw [hL00, Matrix.one_mul]
          _ = star (U0 j i) := rfl
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
    have hULL : ∀ i j : Qubit, ∑ p : Path, (U0 * L00) i p * star (L00 j p) = U0 i j := fun i j => by
      have h : ((U0 * L00) * L00ᴴ) i j = U0 i j := by rw [Matrix.mul_assoc, hL00, Matrix.mul_one]
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
    refine rayB2_pairA_adj_matter_false data hW'adj hj0_ne hn1.symm (s_out := 1 - s0) (t_in := u0)
      hη0 hη'0 hsgn (L00 := L00) hUBL hU0L hNoY ?_ ?_ ?_ ?_ ?_
    · intro q hqn hqn1
      by_cases hqm : q = m
      · subst hqm; rw [hW'j'0_m, Matrix.mul_zero, Matrix.zero_mul]
      · by_cases hqm1 : q = m1
        · subst hqm1; rw [hW'j0_m1, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        · have hZ : mediatorBlock W' j0 q = 0 := by
            ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), j0) ((a, b), q) = 0; rw [hW'j0_other q hqm hqm1]
            have hz : ∀ a', W ((a', d), r'0) ((a, b), q) = 0 := fun a' =>
              congrFun (congrFun (hSuppR'0 q hqn hqn1) (a', d)) (a, b)
            simp [hz]
          rw [hZ, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · intro i c d
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, L00 i p * star (W' ((c, d), j0) (p, n)) =
          star (uY (1 - s0) c) * star η0 * star (UB d 0) *
            ∑ a' : Qubit, uY u0 a' * (L00 i p * star (L00 a' p)) := by
        intro ⟨a, b⟩; rw [hW'j0_other n hnm hnm1]; simp_rw [hWr'0_n]
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hLL]
      simp only [Fin.sum_univ_two]
      rcases qubit_cases i with rfl | rfl <;> simp [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] <;> ring
    · intro c d j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, W' ((c, d), j'0) (p, n) * star (L00 j p) =
          uY (1 - s0) c * η'0 * UB d 0 *
            ∑ a' : Qubit, star (uY (1 - u0) a') * (L00 a' p * star (L00 j p)) := by
        intro ⟨a, b⟩; rw [hW'j'0_other n hnm hnm1]; simp_rw [hWr'0_n]
        simp only [Fin.sum_univ_two]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hLL]
      simp only [Fin.sum_univ_two]
      rcases qubit_cases j with rfl | rfl <;> simp [show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide] <;> ring
    · intro i c d
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, L00 i p * star (W' ((c, d), j0) (p, n1)) =
          star sgn * star (uY (1 - s0) c) * star η0 * star (UB d 1) *
            ∑ a' : Qubit, uY u0 a' * (L00 i p * star ((U0 * L00) a' p)) := by
        intro ⟨a, b⟩; rw [hW'j0_other n1 hn1_m hn1_m1]; simp_rw [hWr'0_n1]
        simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hLL']
      simp only [Fin.sum_univ_two]; ring
    · intro c d j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hE : ∀ p : Path, W' ((c, d), j'0) (p, n1) * star (L00 j p) =
          sgn * uY (1 - s0) c * η'0 * UB d 1 *
            ∑ a' : Qubit, star (uY (1 - u0) a') * ((U0 * L00) a' p * star (L00 j p)) := by
        intro ⟨a, b⟩; rw [hW'j'0_other n1 hn1_m hn1_m1]; simp_rw [hWr'0_n1]
        simp only [Fin.sum_univ_two]; ring
      simp_rw [hE, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hULL]
      simp only [Fin.sum_univ_two]; ring
  · -- Kill `ColRayAB4 W n` via `hKillRowAB4_r0`!
    exfalso
    obtain ⟨rGrid, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppColG, _, _, _, _, _, hRowG, _⟩ := hRayAB4N
    have hr'0_in : ∃ a0 b0, r'0 = rGrid a0 b0 := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n_nz (hSuppColG r'0 hNot)
    obtain ⟨a0, b0, rfl⟩ := hr'0_in
    exact hKillRowAB4_r0 (hRowG a0 b0)
  · -- Kill `ColHalfMergeA W n`: at least one of distinct `r'0, r'1` in `{k0, l0, l1}` is `RowRayAB4`!
    exfalso
    obtain ⟨_, _, k0_h, l0_h, l1_h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hRowl0, hRowl1, hSuppH, _⟩ := hHMAN
    have hIn0 : r'0 = k0_h ∨ r'0 = l0_h ∨ r'0 = l1_h := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n_nz (hSuppH r'0 hNot.1 hNot.2.1 hNot.2.2).1
    have hIn1 : r'1 = k0_h ∨ r'1 = l0_h ∨ r'1 = l1_h := by
      by_contra hNot; push_neg at hNot; exact hWr'1_n_nz (hSuppH r'1 hNot.1 hNot.2.1 hNot.2.2).1
    rcases hIn0 with rfl | rfl | rfl
    · rcases hIn1 with hEq | rfl | rfl
      · exact hr'0_ner'1 hEq.symm
      · exact hKillRowAB4_r1 hRowl0
      · exact hKillRowAB4_r1 hRowl1
    · exact hKillRowAB4_r0 hRowl0
    · exact hKillRowAB4_r0 hRowl1
  · -- Kill `ColHalfMergeB W n`: at least one of distinct `r'0, r'1` in `{k0, l0, l1}` is `RowRayAB4`!
    exfalso
    obtain ⟨_, _, k0_h, l0_h, l1_h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hRowl0, hRowl1, hSuppH, _⟩ := hHMBN
    have hIn0 : r'0 = k0_h ∨ r'0 = l0_h ∨ r'0 = l1_h := by
      by_contra hNot; push_neg at hNot
      have hz := mediatorBlock_swapWholeMatrix_zero (hSuppH r'0 hNot.1 hNot.2.1 hNot.2.2).1
      rw [swapWholeMatrix_involutive] at hz; exact hWr'0_n_nz hz
    have hIn1 : r'1 = k0_h ∨ r'1 = l0_h ∨ r'1 = l1_h := by
      by_contra hNot; push_neg at hNot
      have hz := mediatorBlock_swapWholeMatrix_zero (hSuppH r'1 hNot.1 hNot.2.1 hNot.2.2).1
      rw [swapWholeMatrix_involutive] at hz; exact hWr'1_n_nz hz
    rcases hIn0 with rfl | rfl | rfl
    · rcases hIn1 with hEq | rfl | rfl
      · exact hr'0_ner'1 hEq.symm
      · exact hKillRowAB4_r1 (rowRayAB4_swap.mp hRowl0)
      · exact hKillRowAB4_r1 (rowRayAB4_swap.mp hRowl1)
    · exact hKillRowAB4_r0 (rowRayAB4_swap.mp hRowl0)
    · exact hKillRowAB4_r0 (rowRayAB4_swap.mp hRowl1)

/-- **Complete `ColRayA2` Step Under `localLiftA g` (`colRayA2_stepA`):**
Under `TypeIICell_RankGe3 ctx` and `AutoStateRankGe3 W`, EVERY `ColRayA2 W m` column transitions
under `localLiftA g` to `ColSole (localLiftA g * W) m ∨ ColRayA2 (localLiftA g * W) m`! -/
theorem colRayA2_stepA
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m : Bus} (hA2 : ColRayA2 W m) :
    ColSole (localLiftA g * W) m ∨ ColRayA2 (localLiftA g * W) m := by
  obtain ⟨m1, r0, r1, UA, V0, V1, R00, R10, hm1, hr01, hUAL, hUAR,
    hV0L, hV0R, hV1L, hV1R, hR00, hR10, hRorth, hSuppCol, hSuppRow,
    hW00, hW01, hW10, hW11⟩ := hA2
  obtain ⟨hR_eq, hR0_det, hV_eq, _⟩ := colRayA2_props data hKer hW hm1 hr01 hUAL hUAR
    hV0L hV0R hV1L hV1R hR00 hR10 hRorth hSuppCol hSuppRow hW00 hW01 hW10 hW11
  subst V1
  set R0 : CMatrix Qubit Qubit := R00 * ctx.ω.matrix * R00ᴴ
  set R1 : CMatrix Qubit Qubit := R10 * ctx.ω.matrix * R10ᴴ
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  have hgUnit := localLiftA_unitary g (ctx.hG_unit _ hg).1
  have hgUnitR : g * gᴴ = 1 := hgUnit.1
  have hRV_nz : ∃ d1 d2 : Qubit, (R0 * V0ᴴ) d1 d2 ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have hZ : R0 * V0ᴴ = 0 := by ext d1 d2; exact hAll d1 d2
    have hR0Z : R0 = 0 := by
      calc R0 = (R0 * V0ᴴ) * V0 := by rw [Matrix.mul_assoc, hV0L, Matrix.mul_one]
        _ = 0 := by rw [hZ, Matrix.zero_mul]
    rw [hR0Z, Matrix.det_zero ⟨0⟩] at hR0_det; exact hR0_det rfl
  -- Reusable formula for `W'|_{r, m} * ω * (W'|_{r, m1})ᴴ` when row `r` comes from a `MonoA` row `r_i`
  have hMonoBlock : ∀ (r_i l_i : Bus) (A_i : CMatrix Qubit Qubit) (R_i : CMatrix Qubit Path) (sgn : ℂ),
      (A_i * A_iᴴ = 1) →
      (∀ a c r, g (c, r) (a, r_i) = if r = l_i then A_i c a else 0) →
      (∀ a b c d, W ((c, d), r_i) ((a, b), m) = UA c 0 * R_i d (a, b)) →
      (∀ a b c d, W ((c, d), r_i) ((a, b), m1) = sgn * (UA c 1 * (V0 * R_i) d (a, b))) →
      ∀ c1 d1 c2 d2,
        (mediatorBlock W' l_i m * ctx.ω.matrix * (mediatorBlock W' l_i m1)ᴴ) (c1, d1) (c2, d2) =
        star sgn * ((A_i * UA) c1 0 * star ((A_i * UA) c2 1)) * ((R_i * ctx.ω.matrix * R_iᴴ) * V0ᴴ) d1 d2 := by
    intro r_i l_i A_i R_i sgn hAiR hColG hWm hWm1 c1 d1 c2 d2
    have hE_m : ∀ c d x y, W' ((c, d), l_i) ((x, y), m) = (A_i * UA) c 0 * R_i d (x, y) := fun c d x y => by
      dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hAiR hColG]
      simp_rw [hWm]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hE_m1 : ∀ c d x y, W' ((c, d), l_i) ((x, y), m1) = sgn * ((A_i * UA) c 1 * (V0 * R_i) d (x, y)) := fun c d x y => by
      dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hAiR hColG]
      simp_rw [hWm1]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
    have hL : ∀ p2 : Path,
        (∑ p1 : Path, W' ((c1, d1), l_i) (p1, m) * ctx.ω.matrix p1 p2) *
          star (W' ((c2, d2), l_i) (p2, m1)) =
        star sgn * ((A_i * UA) c1 0 * star ((A_i * UA) c2 1)) *
          ((∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 p2) * star ((V0 * R_i) d2 p2)) := by
      intro ⟨a2, b2⟩
      rw [hE_m1, star_mul', star_mul']
      have hIn : ∑ p1 : Path, W' ((c1, d1), l_i) (p1, m) * ctx.ω.matrix p1 (a2, b2) =
          (A_i * UA) c1 0 * ∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 (a2, b2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨a1, b1⟩ _ => by rw [hE_m]; ring
      rw [hIn]; ring
    simp_rw [hL, ← Finset.mul_sum]
    congr 1
    have hV : ∀ p2 : Path, star ((V0 * R_i) d2 p2) = ∑ d' : Qubit, star (R_i d' p2) * star (V0 d2 d') := by
      intro p2; simp only [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul']; ring
    simp_rw [hV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p2 _ => by ring
  -- Reusable Lemma L2: disjoint `PairA` on one row `r_i` contributes `0` to `W'_{k0, m} ω W'_{k0, m1}ᴴ + W'_{k1, m} ω W'_{k1, m1}ᴴ`!
  have hPairKill : ∀ (r_i r_ext k_0 k_1 : Bus) (s_i t_i : Qubit) (z00 z10 z01 z11 : ℂ)
      (R_i : CMatrix Qubit Path) (sgn : ℂ),
      r_ext ≠ r_i → k_0 ≠ k_1 → ‖z00‖ = 1 → ‖z10‖ = 1 →
      mediatorBlock W r_ext m = 0 → mediatorBlock W r_ext m1 = 0 →
      (∀ a c r, g (c, r) (a, r_i) =
        uY s_i c * (if r = k_0 then z00 * star (uY t_i a) else if r = k_1 then z10 * star (uY (1 - t_i) a) else 0)) →
      (∀ a c r, g (c, r) (a, r_ext) =
        uY (1 - s_i) c * (if r = k_0 then z01 * star (uY t_i a) else if r = k_1 then z11 * star (uY (1 - t_i) a) else 0)) →
      (∀ a c i', g (c, k_0) (a, i') ≠ 0 → i' = r_i ∨ i' = r_ext) →
      (∀ a c i', g (c, k_1) (a, i') ≠ 0 → i' = r_i ∨ i' = r_ext) →
      (∀ a b c d, W ((c, d), r_i) ((a, b), m) = UA c 0 * R_i d (a, b)) →
      (∀ a b c d, W ((c, d), r_i) ((a, b), m1) = sgn * (UA c 1 * (V0 * R_i) d (a, b))) →
      mediatorBlock W' k_0 m * ctx.ω.matrix * (mediatorBlock W' k_0 m1)ᴴ +
      mediatorBlock W' k_1 m * ctx.ω.matrix * (mediatorBlock W' k_1 m1)ᴴ = 0 := by
    intro r_i r_ext k_0 k_1 s_i t_i z00 z10 z01 z11 R_i sgn hre hk hz00 hz10 hZm hZm1
      hG0 hG1 hR0 hR1 hWm hWm1
    obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk hre hG0 hG1 hR0 hR1
    have hUnitMul : ∀ z : ℂ, ‖z‖ = 1 → z * star z = 1 := fun z hz => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
    let α0 : ℂ := ∑ a : Qubit, star (uY t_i a) * UA a 0
    let β0 : ℂ := ∑ a : Qubit, star (uY (1 - t_i) a) * UA a 0
    let α1 : ℂ := ∑ a : Qubit, star (uY t_i a) * UA a 1
    let β1 : ℂ := ∑ a : Qubit, star (uY (1 - t_i) a) * UA a 1
    have hOrthSum : α0 * star α1 + β0 * star β1 = 0 := by
      have hComp : ∀ a b : Qubit, uY t_i a * star (uY t_i b) + uY (1 - t_i) a * star (uY (1 - t_i) b) =
          if a = b then 1 else 0 := uY_complete t_i
      have hU01 : ∑ a : Qubit, UA a 0 * star (UA a 1) = 0 := by
        have h := congrFun (congrFun hUAL 1) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h
      calc α0 * star α1 + β0 * star β1
          = ∑ a : Qubit, ∑ b : Qubit, UA a 0 * (uY t_i b * star (uY t_i a) + uY (1 - t_i) b * star (uY (1 - t_i) a)) * star (UA b 1) := by
            simp only [α0, β0, α1, β1, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        _ = ∑ a : Qubit, ∑ b : Qubit, UA a 0 * (if b = a then 1 else 0) * star (UA b 1) := by simp_rw [hComp]
        _ = ∑ a : Qubit, UA a 0 * star (UA a 1) := by
            refine Finset.sum_congr rfl fun a _ => by simp
        _ = 0 := hU01
    have hEval : ∀ (k : Bus) (z : ℂ) (a_c b_c : ℂ),
        (∀ c d x y, W' ((c, d), k) ((x, y), m) = uY s_i c * z * a_c * R_i d (x, y)) →
        (∀ c d x y, W' ((c, d), k) ((x, y), m1) = sgn * (uY s_i c * z * b_c * (V0 * R_i) d (x, y))) →
        ‖z‖ = 1 →
        ∀ c1 d1 c2 d2,
          (mediatorBlock W' k m * ctx.ω.matrix * (mediatorBlock W' k m1)ᴴ) (c1, d1) (c2, d2) =
          (a_c * star b_c) * (star sgn * (uY s_i c1 * star (uY s_i c2)) *
            ∑ p2 : Path, (∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 p2) * star ((V0 * R_i) d2 p2)) := by
      intro k z a_c b_c hEm hEm1 hz c1 d1 c2 d2
      conv_lhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
      have hIn : ∀ p2 : Path,
          (∑ p1 : Path, W' ((c1, d1), k) (p1, m) * ctx.ω.matrix p1 p2) * star (W' ((c2, d2), k) (p2, m1)) =
          (z * star z) * (a_c * star b_c) * (star sgn * (uY s_i c1 * star (uY s_i c2))) *
            ((∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 p2) * star ((V0 * R_i) d2 p2)) := by
        intro ⟨x2, y2⟩
        rw [hEm1, star_mul', star_mul', star_mul', star_mul']
        have hL : ∑ p1 : Path, W' ((c1, d1), k) (p1, m) * ctx.ω.matrix p1 (x2, y2) =
            (uY s_i c1 * z * a_c) * ∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 (x2, y2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨x1, y1⟩ _ => by rw [hEm]; ring
        rw [hL]; ring
      simp_rw [hIn, hUnitMul z hz, one_mul, ← Finset.mul_sum]
      ring
    have hE0m : ∀ c d x y, W' ((c, d), k_0) ((x, y), m) = uY s_i c * z00 * α0 * R_i d (x, y) := fun c d x y => by
      dsimp only [W']; rw [hK0]
      have hz : ∀ a', W ((a', d), r_ext) ((x, y), m) = 0 := fun a' => congrFun (congrFun hZm (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hWm]; simp only [α0, Fin.sum_univ_two]; ring
    have hE0m1 : ∀ c d x y, W' ((c, d), k_0) ((x, y), m1) = sgn * (uY s_i c * z00 * α1 * (V0 * R_i) d (x, y)) := fun c d x y => by
      dsimp only [W']; rw [hK0]
      have hz : ∀ a', W ((a', d), r_ext) ((x, y), m1) = 0 := fun a' => congrFun (congrFun hZm1 (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hWm1]; simp only [α1, Fin.sum_univ_two]; ring
    have hE1m : ∀ c d x y, W' ((c, d), k_1) ((x, y), m) = uY s_i c * z10 * β0 * R_i d (x, y) := fun c d x y => by
      dsimp only [W']; rw [hK1]
      have hz : ∀ a', W ((a', d), r_ext) ((x, y), m) = 0 := fun a' => congrFun (congrFun hZm (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hWm]; simp only [β0, Fin.sum_univ_two]; ring
    have hE1m1 : ∀ c d x y, W' ((c, d), k_1) ((x, y), m1) = sgn * (uY s_i c * z10 * β1 * (V0 * R_i) d (x, y)) := fun c d x y => by
      dsimp only [W']; rw [hK1]
      have hz : ∀ a', W ((a', d), r_ext) ((x, y), m1) = 0 := fun a' => congrFun (congrFun hZm1 (a', d)) (x, y)
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
      simp_rw [hWm1]; simp only [β1, Fin.sum_univ_two]; ring
    ext ⟨c1, d1⟩ ⟨c2, d2⟩
    rw [Matrix.add_apply, Matrix.zero_apply, hEval k_0 z00 α0 α1 hE0m hE0m1 hz00,
      hEval k_1 z10 β0 β1 hE1m hE1m1 hz10]
    linear_combination (star sgn * (uY s_i c1 * star (uY s_i c2)) *
      ∑ p2 : Path, (∑ p1 : Path, R_i d1 p1 * ctx.ω.matrix p1 p2) * star ((V0 * R_i) d2 p2)) * hOrthSum
  -- Now classify `g` on `r0` and `r1`!
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  rcases hgDich r0 with hM0 | hP0
  · obtain ⟨l0, A0, hA0L, hA0R, hColG0⟩ := hM0
    rcases hgDich r1 with hM1 | hP1
    · -- Case 1: Both `MonoA` → `ColRayA2`!
      obtain ⟨l1, A1, hA1L, hA1R, hColG1⟩ := hM1
      have hl01 : l0 ≠ l1 := by
        intro hEq; subst hEq
        have hAll0 : ∀ c a, A1 c a = 0 := fun c a => by
          have hz := isMonomialCol_row_zero hgUnitR hA0R hColG0 a c r1 hr01.symm
          simpa [hColG1] using hz
        have h1 := congrFun (congrFun hA1L 0) 0
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll0] at h1
      have hSupp' : ∀ r : Bus, r ≠ l0 → r ≠ l1 → mediatorBlock W' r m = 0 ∧ mediatorBlock W' r m1 = 0 := by
        intro r h0 h1
        constructor
        · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
          rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
          by_cases hk0 : k = r0
          · subst hk0; rw [hColG0, if_neg h0, zero_mul]
          · by_cases hk1 : k = r1
            · subst hk1; rw [hColG1, if_neg h1, zero_mul]
            · have hz := congrFun (congrFun (hSuppCol k hk0 hk1).1 (a', d)) (a, b)
              change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
        · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m1) = 0
          rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
          by_cases hk0 : k = r0
          · subst hk0; rw [hColG0, if_neg h0, zero_mul]
          · by_cases hk1 : k = r1
            · subst hk1; rw [hColG1, if_neg h1, zero_mul]
            · have hz := congrFun (congrFun (hSuppCol k hk0 hk1).2 (a', d)) (a, b)
              change W ((a', d), k) ((a, b), m1) = 0 at hz; rw [hz, mul_zero]
      have hAnnM := (ctx.hAnn W' hW'mem (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
      rw [partialTraceRight_mul_matUnit] at hAnnM
      have hSub : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
          mediatorBlock W' l0 m * ctx.ω.matrix * (mediatorBlock W' l0 m1)ᴴ +
          mediatorBlock W' l1 m * ctx.ω.matrix * (mediatorBlock W' l1 m1)ᴴ := by
        have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
            ∑ r ∈ ({l0, l1} : Finset Bus), mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [(hSupp' r hr.1 hr.2).1, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_pair hl01]
      rw [hSub] at hAnnM
      obtain ⟨d1, d2, hd12⟩ := hRV_nz
      have hOuter : ∀ c1 c2 : Qubit, (A0 * UA) c1 0 * star ((A0 * UA) c2 1) =
          (A1 * UA) c1 0 * star ((A1 * UA) c2 1) := by
        intro c1 c2
        have hAt := congrFun (congrFun hAnnM (c1, d1)) (c2, d2)
        rw [Matrix.add_apply, Matrix.zero_apply,
          hMonoBlock r0 l0 A0 R00 1 hA0R hColG0 hW00 (fun a b c d => by simp [hW01]),
          hMonoBlock r1 l1 A1 R10 (-1) hA1R hColG1 hW10 (fun a b c d => by simp [hW11])] at hAt
        change star (1 : ℂ) * _ * (R0 * V0ᴴ) d1 d2 + star (-1 : ℂ) * _ * (R1 * V0ᴴ) d1 d2 = 0 at hAt
        rw [← hR_eq] at hAt
        have hFac : ((A0 * UA) c1 0 * star ((A0 * UA) c2 1) - (A1 * UA) c1 0 * star ((A1 * UA) c2 1)) *
            (R0 * V0ᴴ) d1 d2 = 0 := by simp only [star_one, star_neg] at hAt; linear_combination hAt
        exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right hd12)
      have hA0UAL : (A0 * UA)ᴴ * (A0 * UA) = 1 := by
        calc (A0 * UA)ᴴ * (A0 * UA) = UAᴴ * (A0ᴴ * A0) * UA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA0L, Matrix.mul_one, hUAL]
      have hA0UAR : (A0 * UA) * (A0 * UA)ᴴ = 1 := mul_eq_one_comm.mp hA0UAL
      have hA1UAL : (A1 * UA)ᴴ * (A1 * UA) = 1 := by
        calc (A1 * UA)ᴴ * (A1 * UA) = UAᴴ * (A1ᴴ * A1) * UA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA1L, Matrix.mul_one, hUAL]
      obtain ⟨μ, hμ_norm, hA1_eq⟩ := unitary_col01_outer_eq_smul hA0UAL hA1UAL hOuter
      have hμ_mul : μ * star μ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm]; norm_num
      right
      refine ⟨m1, l0, l1, A0 * UA, V0, V0, R00, μ • R10, hm1, hl01, hA0UAL, hA0UAR,
        hV0L, hV0R, hV0L, hV0R, hR00, ?_, ?_, hSupp', ?_, ?_, ?_, ?_, ?_⟩
      · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hμ_mul, one_smul, hR10]
      · rw [Matrix.conjTranspose_smul, Matrix.mul_smul, hRorth, smul_zero]
      · intro q hqm hqm1
        constructor
        · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), l0) ((a, b), q) = 0
          rw [localLiftA_mul_row_mono hgUnitR W hA0R hColG0]; apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
          change W ((a', d), r0) ((a, b), q) = 0 at hz; rw [hz, mul_zero]
        · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), l1) ((a, b), q) = 0
          rw [localLiftA_mul_row_mono hgUnitR W hA1R hColG1]; apply Finset.sum_eq_zero; intro a' _
          have hz := congrFun (congrFun (hSuppRow q hqm hqm1).2 (a', d)) (a, b)
          change W ((a', d), r1) ((a, b), q) = 0 at hz; rw [hz, mul_zero]
      · intro a b c d; dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hA0R hColG0]
        simp_rw [hW00]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · intro a b c d; dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hA0R hColG0]
        simp_rw [hW01]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · intro a b c d; dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hA1R hColG1]
        simp_rw [hW10]
        have hEq1 : (A1 * UA) c 0 = μ * (A0 * UA) c 0 := congrFun (congrFun hA1_eq c) 0
        rw [show (A0 * UA) c 0 * (μ • R10) d (a, b) = (μ * (A0 * UA) c 0) * R10 d (a, b) by simp; ring, ← hEq1]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      · intro a b c d; dsimp only [W']; rw [localLiftA_mul_row_mono hgUnitR W hA1R hColG1]
        simp_rw [hW11]
        have hEq1 : (A1 * UA) c 1 = μ * (A0 * UA) c 1 := congrFun (congrFun hA1_eq c) 1
        rw [show -((A0 * UA) c 1 * (V0 * (μ • R10)) d (a, b)) = -((μ * (A0 * UA) c 1) * (V0 * R10) d (a, b)) by
          rw [Matrix.mul_smul]; simp; ring, ← hEq1]
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · -- Case 2: `r0` MonoA + `r1` PairA → `False` via Lemma L2!
      exfalso
      obtain ⟨r'1, k1, k'1, s1, t1, z00, z10, z01, z11, hr'1, hk1,
        hz00, hz10, hz01, hz11, _, hColG1, hColG1', hRowG1, hRowG1'⟩ := hP1
      obtain ⟨hr'1_ne0, hl0_k1, hl0_k'1⟩ :=
        mono_pair_disjoint_rows_cols hr01 hk1 hA0L hz01 hz11 hColG0 hColG1' hRowG1 hRowG1'
      have hSupp' : ∀ r : Bus, r ≠ l0 → r ≠ k1 → r ≠ k'1 → mediatorBlock W' r m = 0 := by
        intro r h0 h1 h2
        ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
        by_cases hk0 : k = r0
        · subst hk0; rw [hColG0, if_neg h0, zero_mul]
        · by_cases hk1' : k = r1
          · subst hk1'; rw [hColG1, if_neg h1, if_neg h2, mul_zero, zero_mul]
          · have hz := congrFun (congrFun (hSuppCol k hk0 hk1').1 (a', d)) (a, b)
            change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
      have hAnnM := (ctx.hAnn W' hW'mem (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
      rw [partialTraceRight_mul_matUnit] at hAnnM
      have hKill := hPairKill r1 r'1 k1 k'1 s1 t1 z00 z10 z01 z11 R10 (-1) hr'1 hk1 hz00 hz10
        (hSuppCol r'1 hr'1_ne0 hr'1).1 (hSuppCol r'1 hr'1_ne0 hr'1).2 hColG1 hColG1' hRowG1 hRowG1'
        hW10 (fun a b c d => by simp [hW11])
      have hSub : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
          mediatorBlock W' l0 m * ctx.ω.matrix * (mediatorBlock W' l0 m1)ᴴ +
          (mediatorBlock W' k1 m * ctx.ω.matrix * (mediatorBlock W' k1 m1)ᴴ +
           mediatorBlock W' k'1 m * ctx.ω.matrix * (mediatorBlock W' k'1 m1)ᴴ) := by
        have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
            ∑ r ∈ ({l0, k1, k'1} : Finset Bus), mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [hSupp' r hr.1 hr.2.1 hr.2.2, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_insert (by simp [hl0_k1, hl0_k'1]), Finset.sum_pair hk1]
      rw [hSub, hKill, add_zero] at hAnnM
      have hA0UAL : (A0 * UA)ᴴ * (A0 * UA) = 1 := by
        calc (A0 * UA)ᴴ * (A0 * UA) = UAᴴ * (A0ᴴ * A0) * UA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA0L, Matrix.mul_one, hUAL]
      have hC0 : ∃ c1 : Qubit, (A0 * UA) c1 0 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hA0UAL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
      have hC1 : ∃ c2 : Qubit, (A0 * UA) c2 1 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hA0UAL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
      obtain ⟨c1, hc1⟩ := hC0; obtain ⟨c2, hc2⟩ := hC1; obtain ⟨d1, d2, hd12⟩ := hRV_nz
      have hAt := congrFun (congrFun hAnnM (c1, d1)) (c2, d2)
      rw [Matrix.zero_apply, hMonoBlock r0 l0 A0 R00 1 hA0R hColG0 hW00 (fun a b c d => by simp [hW01])] at hAt
      simp only [star_one, one_mul] at hAt
      exact mul_ne_zero (mul_ne_zero hc1 (star_ne_zero.mpr hc2)) hd12 hAt
  · obtain ⟨r'0, k0, k'0, s0, t0, z00, z10, z01, z11, hr'0, hk0,
      hz00, hz10, hz01, hz11, _hzOrth, hColG0, hColG0', hRowG0, hRowG0'⟩ := hP0
    rcases hgDich r1 with hM1 | hP1
    · -- Case 3: `r0` PairA + `r1` MonoA → `False` via Lemma L2!
      exfalso
      obtain ⟨l1, A1, hA1L, hA1R, hColG1⟩ := hM1
      obtain ⟨hr'0_ne1, hl1_k0, hl1_k'0⟩ :=
        mono_pair_disjoint_rows_cols hr01.symm hk0 hA1L hz01 hz11 hColG1 hColG0' hRowG0 hRowG0'
      have hSupp' : ∀ r : Bus, r ≠ l1 → r ≠ k0 → r ≠ k'0 → mediatorBlock W' r m = 0 := by
        intro r h1 h0 h0'
        ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
        rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
        by_cases hk0' : k = r0
        · subst hk0'; rw [hColG0, if_neg h0, if_neg h0', mul_zero, zero_mul]
        · by_cases hk1' : k = r1
          · subst hk1'; rw [hColG1, if_neg h1, zero_mul]
          · have hz := congrFun (congrFun (hSuppCol k hk0' hk1').1 (a', d)) (a, b)
            change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
      have hAnnM := (ctx.hAnn W' hW'mem (matUnit m m1) (data.hB1 m m1 hm1.symm)).1
      rw [partialTraceRight_mul_matUnit] at hAnnM
      have hKill := hPairKill r0 r'0 k0 k'0 s0 t0 z00 z10 z01 z11 R00 1 hr'0 hk0 hz00 hz10
        (hSuppCol r'0 hr'0 hr'0_ne1).1 (hSuppCol r'0 hr'0 hr'0_ne1).2 hColG0 hColG0' hRowG0 hRowG0'
        hW00 (fun a b c d => by simp [hW01])
      have hSub : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
          mediatorBlock W' l1 m * ctx.ω.matrix * (mediatorBlock W' l1 m1)ᴴ +
          (mediatorBlock W' k0 m * ctx.ω.matrix * (mediatorBlock W' k0 m1)ᴴ +
           mediatorBlock W' k'0 m * ctx.ω.matrix * (mediatorBlock W' k'0 m1)ᴴ) := by
        have h1 : ∑ r : Bus, mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ =
            ∑ r ∈ ({l1, k0, k'0} : Finset Bus), mediatorBlock W' r m * ctx.ω.matrix * (mediatorBlock W' r m1)ᴴ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [hSupp' r hr.1 hr.2.1 hr.2.2, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, Finset.sum_insert (by simp [hl1_k0, hl1_k'0]), Finset.sum_pair hk0]
      rw [hSub, hKill, add_zero] at hAnnM
      have hA1UAL : (A1 * UA)ᴴ * (A1 * UA) = 1 := by
        calc (A1 * UA)ᴴ * (A1 * UA) = UAᴴ * (A1ᴴ * A1) * UA := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hA1L, Matrix.mul_one, hUAL]
      have hC0 : ∃ c1 : Qubit, (A1 * UA) c1 0 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hA1UAL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
      have hC1 : ∃ c2 : Qubit, (A1 * UA) c2 1 ≠ 0 := by
        by_contra hAll; push_neg at hAll
        have h1 := congrFun (congrFun hA1UAL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hAll] at h1
      obtain ⟨c1, hc1⟩ := hC0; obtain ⟨c2, hc2⟩ := hC1; obtain ⟨d1, d2, hd12⟩ := hRV_nz
      have hAt := congrFun (congrFun hAnnM (c1, d1)) (c2, d2)
      rw [Matrix.zero_apply, hMonoBlock r1 l1 A1 R10 (-1) hA1R hColG1 hW10 (fun a b c d => by simp [hW11])] at hAt
      change star (-1 : ℂ) * _ * (R1 * V0ᴴ) d1 d2 = 0 at hAt
      rw [← hR_eq] at hAt
      simp only [star_neg, star_one, neg_mul, one_mul, neg_eq_zero] at hAt
      exact mul_ne_zero (mul_ne_zero hc1 (star_ne_zero.mpr hc2)) hd12 hAt
    · -- Case 4: Both `PairA`! Split into Shared (`r'0 = r1`) vs Disjoint (`r'0 ≠ r1`)!
      by_cases hShared : r'0 = r1
      · -- Subcase 4a: Shared `PairA` (`{r0, r1} → {k0, k'0}`) → `ColSole`!
        subst hShared
        obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk0 hr'0 hColG0 hColG0' hRowG0 hRowG0'
        let α0 : ℂ := ∑ a : Qubit, star (uY t0 a) * UA a 0
        let β0 : ℂ := ∑ a : Qubit, star (uY (1 - t0) a) * UA a 0
        let α1 : ℂ := ∑ a : Qubit, star (uY t0 a) * UA a 1
        let β1 : ℂ := ∑ a : Qubit, star (uY (1 - t0) a) * UA a 1
        have hW'k0_m : ∀ a b c d, W' ((c, d), k0) ((a, b), m) =
            uY s0 c * z00 * α0 * R00 d (a, b) + uY (1 - s0) c * z01 * α0 * R10 d (a, b) := by
          intro a b c d; dsimp only [W']; rw [hK0]; simp_rw [hW00, hW10]; simp only [α0, Fin.sum_univ_two]; ring
        have hW'k1_m : ∀ a b c d, W' ((c, d), k'0) ((a, b), m) =
            uY s0 c * z10 * β0 * R00 d (a, b) + uY (1 - s0) c * z11 * β0 * R10 d (a, b) := by
          intro a b c d; dsimp only [W']; rw [hK1]; simp_rw [hW00, hW10]; simp only [β0, Fin.sum_univ_two]; ring
        have hW'k0_m1 : ∀ a b c d, W' ((c, d), k0) ((a, b), m1) =
            uY s0 c * z00 * α1 * (V0 * R00) d (a, b) - uY (1 - s0) c * z01 * α1 * (V0 * R10) d (a, b) := by
          intro a b c d; dsimp only [W']; rw [hK0]; simp_rw [hW01, hW11]; simp only [α1, Fin.sum_univ_two]; ring
        have hW'k1_m1 : ∀ a b c d, W' ((c, d), k'0) ((a, b), m1) =
            uY s0 c * z10 * β1 * (V0 * R00) d (a, b) - uY (1 - s0) c * z11 * β1 * (V0 * R10) d (a, b) := by
          intro a b c d; dsimp only [W']; rw [hK1]; simp_rw [hW01, hW11]; simp only [β1, Fin.sum_univ_two]; ring
        have hSuppRowK : ∀ q : Bus, q ≠ m → q ≠ m1 → mediatorBlock W' k0 q = 0 ∧ mediatorBlock W' k'0 q = 0 := by
          intro q hqm hqm1
          have hz0 : ∀ a' d a b, W ((a', d), r0) ((a, b), q) = 0 := fun a' d a b =>
            congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
          have hz1 : ∀ a' d a b, W ((a', d), r'0) ((a, b), q) = 0 := fun a' d a b =>
            congrFun (congrFun (hSuppRow q hqm hqm1).2 (a', d)) (a, b)
          constructor
          · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), k0) ((a, b), q) = 0; rw [hK0]; simp [hz0, hz1]
          · ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), k'0) ((a, b), q) = 0; rw [hK1]; simp [hz0, hz1]
        have hSuppColK : ∀ r : Bus, r ≠ k0 → r ≠ k'0 → mediatorBlock W' r m = 0 := by
          intro r hr0 hr1
          ext ⟨c, d⟩ ⟨a, b⟩; change (localLiftA g * W) ((c, d), r) ((a, b), m) = 0
          rw [localLiftA_mul_apply]; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro a' _
          by_cases hk0' : k = r0
          · subst hk0'; rw [hColG0, if_neg hr0, if_neg hr1, mul_zero, zero_mul]
          · by_cases hk1' : k = r'0
            · subst hk1'; rw [hColG0', if_neg hr0, if_neg hr1, mul_zero, zero_mul]
            · have hz := congrFun (congrFun (hSuppCol k hk0' hk1').1 (a', d)) (a, b)
              change W ((a', d), k) ((a, b), m) = 0 at hz; rw [hz, mul_zero]
        -- Adjoint matter `(k0, k'0)` conjugated by `R00 · R10ᴴ` forces `star α0 * β0 = 0`!
        have hAdjK := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k'0) (data.hB1 k0 k'0 hk0)).1
        rw [partialTraceRight_mul_matUnit] at hAdjK
        have hBlk : ∀ r q, mediatorBlock W'ᴴ q r = (mediatorBlock W' r q)ᴴ := fun _ _ => by ext p1 p2; rfl
        have hConjK : R00 * (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m * R10ᴴ +
            R00 * (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 * R10ᴴ = 0 := by
          have h1 := congrArg (fun M => R00 * M * R10ᴴ) hAdjK
          simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sum, Matrix.sum_mul] at h1
          have hSub : ∑ q : Bus, R00 * mediatorBlock W'ᴴ q k0 * ctx.ω.matrix * (mediatorBlock W'ᴴ q k'0)ᴴ * R10ᴴ =
              R00 * (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m * R10ᴴ +
              R00 * (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 * R10ᴴ := by
            have hS : ∑ q : Bus, R00 * mediatorBlock W'ᴴ q k0 * ctx.ω.matrix * (mediatorBlock W'ᴴ q k'0)ᴴ * R10ᴴ =
                ∑ q ∈ ({m, m1} : Finset Bus),
                  R00 * mediatorBlock W'ᴴ q k0 * ctx.ω.matrix * (mediatorBlock W'ᴴ q k'0)ᴴ * R10ᴴ := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              rw [hBlk, (hSuppRowK q hq.1 hq.2).1, Matrix.conjTranspose_zero, Matrix.mul_zero,
                Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
            rw [hS, Finset.sum_pair hm1.symm]
            simp only [hBlk, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← hSub]; convert h1 using 2 with q; simp only [Matrix.mul_assoc]
        have hR00_e : ∀ i j, ∑ p : Path, R00 i p * star (R00 j p) = if i = j then 1 else 0 := fun i j => by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hR00 i) j
        have hR10_e : ∀ i j, ∑ p : Path, R10 i p * star (R10 j p) = if i = j then 1 else 0 := fun i j => by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hR10 i) j
        have hR01_e : ∀ i j, ∑ p : Path, R00 i p * star (R10 j p) = 0 := fun i j => by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hRorth i) j
        have hR10_0_e : ∀ i j, ∑ p : Path, R10 i p * star (R00 j p) = 0 := fun i j => by
          have h := congrArg star (congrFun (congrFun hRorth j) i)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, star_sum,
            star_mul', star_star, star_zero] at h
          simpa [mul_comm] using h
        have hL_m : ∀ d1 c1 d1', (R00 * (mediatorBlock W' k0 m)ᴴ) d1 (c1, d1') =
            if d1 = d1' then star (uY s0 c1) * star z00 * star α0 else 0 := by
          intro d1 c1 d1'
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          have hE : ∀ p : Path, R00 d1 p * star (W' ((c1, d1'), k0) (p, m)) =
              (star (uY s0 c1) * star z00 * star α0) * (R00 d1 p * star (R00 d1' p)) +
              (star (uY (1 - s0) c1) * star z01 * star α0) * (R00 d1 p * star (R10 d1' p)) := by
            intro ⟨a, b⟩; rw [hW'k0_m]; simp only [star_add, star_mul']; ring
          simp_rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum, hR00_e, hR01_e, mul_zero, add_zero]
          by_cases h : d1 = d1' <;> simp [h]
        have hR_m : ∀ c2 d2' d2, (mediatorBlock W' k'0 m * R10ᴴ) (c2, d2') d2 =
            if d2' = d2 then uY (1 - s0) c2 * z11 * β0 else 0 := by
          intro c2 d2' d2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          have hE : ∀ p : Path, W' ((c2, d2'), k'0) (p, m) * star (R10 d2 p) =
              (uY s0 c2 * z10 * β0) * (R00 d2' p * star (R10 d2 p)) +
              (uY (1 - s0) c2 * z11 * β0) * (R10 d2' p * star (R10 d2 p)) := by
            intro ⟨a, b⟩; rw [hW'k1_m]; ring
          simp_rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum, hR01_e, hR10_e, mul_zero, zero_add]
          by_cases h : d2' = d2 <;> simp [h]
        have hL_m1 : ∀ d1 c1 d1', (R00 * (mediatorBlock W' k0 m1)ᴴ) d1 (c1, d1') =
            star (uY s0 c1) * star z00 * star α1 * star (V0 d1' d1) := by
          intro d1 c1 d1'
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          have hV00 : ∀ d' : Qubit, ∑ p : Path, R00 d1 p * star ((V0 * R00) d' p) = star (V0 d' d1) := by
            intro d'
            have h := congrFun (congrFun (show R00 * (V0 * R00)ᴴ = V0ᴴ by
              rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hR00, Matrix.one_mul]) d1) d'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
          have hV10 : ∀ d' : Qubit, ∑ p : Path, R00 d1 p * star ((V0 * R10) d' p) = 0 := by
            intro d'
            have h := congrFun (congrFun (show R00 * (V0 * R10)ᴴ = 0 by
              rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hRorth, Matrix.zero_mul]) d1) d'
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
          have hE : ∀ p : Path, R00 d1 p * star (W' ((c1, d1'), k0) (p, m1)) =
              (star (uY s0 c1) * star z00 * star α1) * (R00 d1 p * star ((V0 * R00) d1' p)) -
              (star (uY (1 - s0) c1) * star z01 * star α1) * (R00 d1 p * star ((V0 * R10) d1' p)) := by
            intro ⟨a, b⟩; rw [hW'k0_m1]; simp only [star_sub, star_mul']; ring
          simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum, hV00, hV10, mul_zero, sub_zero]
        have hR_m1 : ∀ c2 d2' d2, (mediatorBlock W' k'0 m1 * R10ᴴ) (c2, d2') d2 =
            -(uY (1 - s0) c2 * z11 * β1 * V0 d2' d2) := by
          intro c2 d2' d2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
          have hV01 : ∀ d' : Qubit, ∑ p : Path, (V0 * R00) d' p * star (R10 d2 p) = 0 := by
            intro d'
            have h := congrFun (congrFun (show (V0 * R00) * R10ᴴ = 0 by
              rw [Matrix.mul_assoc, hRorth, Matrix.mul_zero]) d') d2
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
          have hV11 : ∀ d' : Qubit, ∑ p : Path, (V0 * R10) d' p * star (R10 d2 p) = V0 d' d2 := by
            intro d'
            have h := congrFun (congrFun (show (V0 * R10) * R10ᴴ = V0 by
              rw [Matrix.mul_assoc, hR10, Matrix.mul_one]) d') d2
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm] using h
          have hE : ∀ p : Path, W' ((c2, d2'), k'0) (p, m1) * star (R10 d2 p) =
              (uY s0 c2 * z10 * β1) * ((V0 * R00) d2' p * star (R10 d2 p)) -
              (uY (1 - s0) c2 * z11 * β1) * ((V0 * R10) d2' p * star (R10 d2 p)) := by
            intro ⟨a, b⟩; rw [hW'k1_m1]; ring
          simp_rw [hE, Finset.sum_sub_distrib, ← Finset.mul_sum, hV01, hV11, mul_zero, zero_sub]
        have hαβ_opp : star α1 * β1 = -(star α0 * β0) := by
          have hSum0 : star α0 * β0 + star α1 * β1 = 0 := by
            have hU : ∀ a b : Qubit, star (UA a 0) * UA b 0 + star (UA a 1) * UA b 1 = if a = b then 1 else 0 := by
              intro a b
              have h := congrFun (congrFun hUAR b) a
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
                mul_comm, eq_comm] using h
            have hExp : star α0 * β0 + star α1 * β1 =
                ∑ a : Qubit, ∑ b : Qubit, uY t0 a * star (uY (1 - t0) b) *
                  (star (UA a 0) * UA b 0 + star (UA a 1) * UA b 1) := by
              simp only [α0, β0, α1, β1, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            rw [hExp]
            simp_rw [hU]
            have hDiag : ∑ a : Qubit, ∑ b : Qubit, uY t0 a * star (uY (1 - t0) b) * (if a = b then 1 else 0) =
                ∑ a : Qubit, star (uY (1 - t0) a) * uY t0 a := by
              refine Finset.sum_congr rfl fun a _ => by simp [mul_comm]
            rw [hDiag, uY_orth, if_neg (by rcases qubit_cases t0 with rfl | rfl <;> decide)]
          linear_combination hSum0
        have hTerm0_eq : R00 * (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m * R10ᴴ =
            (star z00 * z11 * (star α0 * β0)) • omegaBlockB ctx.ω.matrix s0 (1 - s0) := by
          ext d1 d2
          have hAss : (R00 * (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m * R10ᴴ) d1 d2 =
              ∑ p1 : Path, ∑ p2 : Path, (R00 * (mediatorBlock W' k0 m)ᴴ) d1 p1 * ctx.ω.matrix p1 p2 *
                (mediatorBlock W' k'0 m * R10ᴴ) p2 d2 := by
            have hG : R00 * (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m * R10ᴴ =
                ((R00 * (mediatorBlock W' k0 m)ᴴ) * ctx.ω.matrix) * (mediatorBlock W' k'0 m * R10ᴴ) := by
              simp only [Matrix.mul_assoc]
            rw [hG]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hAss, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, hL_m, hR_m]
          simp only [Matrix.smul_apply, smul_eq_mul, omegaBlockB, Matrix.of_apply]
          rcases qubit_cases d1 with rfl | rfl <;> rcases qubit_cases d2 with rfl | rfl <;>
            (simp only [Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
              show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_mul, add_zero, zero_add]; ring)
        have hTerm1_eq : R00 * (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 * R10ᴴ =
            (star z00 * z11 * (star α0 * β0)) • (V0ᴴ * omegaBlockB ctx.ω.matrix s0 (1 - s0) * V0) := by
          ext d1 d2
          have hAss : (R00 * (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 * R10ᴴ) d1 d2 =
              ∑ p1 : Path, ∑ p2 : Path, (R00 * (mediatorBlock W' k0 m1)ᴴ) d1 p1 * ctx.ω.matrix p1 p2 *
                (mediatorBlock W' k'0 m1 * R10ᴴ) p2 d2 := by
            have hG : R00 * (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 * R10ᴴ =
                ((R00 * (mediatorBlock W' k0 m1)ᴴ) * ctx.ω.matrix) * (mediatorBlock W' k'0 m1 * R10ᴴ) := by
              simp only [Matrix.mul_assoc]
            rw [hG]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hAss, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, hL_m1, hR_m1]
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
            omegaBlockB, Matrix.of_apply]
          have hPull :
              ∑ c1 : Qubit, ∑ d1' : Qubit, ∑ c2 : Qubit, ∑ d2' : Qubit,
                (star (uY s0 c1) * star z00 * star α1 * star (V0 d1' d1)) * ctx.ω.matrix (c1, d1') (c2, d2') *
                  -(uY (1 - s0) c2 * z11 * β1 * V0 d2' d2) =
              (star z00 * z11 * (-(star α1 * β1))) *
                ∑ d2' : Qubit, (∑ d1' : Qubit, star (V0 d1' d1) *
                  (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s0 c1) * ctx.ω.matrix (c1, d1') (c2, d2') * uY (1 - s0) c2)) *
                  V0 d2' d2 := by
            simp only [Fin.sum_univ_two]; ring
          rw [hPull, hαβ_opp, neg_neg]
        rw [hTerm0_eq, hTerm1_eq, ← smul_add] at hConjK
        have hTrEq := congrArg Matrix.trace hConjK
        rw [Matrix.trace_zero, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add,
          Matrix.trace_mul_cycle V0ᴴ (omegaBlockB ctx.ω.matrix s0 (1 - s0)) V0, hV0R, Matrix.one_mul] at hTrEq
        have hTrPos := typeII_M01_trace_re_pos data s0 (1 - s0)
        have hTwoTr_nz : Matrix.trace (omegaBlockB ctx.ω.matrix s0 (1 - s0)) +
            Matrix.trace (omegaBlockB ctx.ω.matrix s0 (1 - s0)) ≠ 0 := by
          intro h0; have hRe := congrArg Complex.re h0; simp at hRe; linarith
        have hSc0 : star z00 * z11 * (star α0 * β0) = 0 :=
          (mul_eq_zero.mp hTrEq).resolve_right hTwoTr_nz
        have hαβ0 : star α0 * β0 = 0 :=
          (mul_eq_zero.mp hSc0).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz11))
        -- Reusable builder for `ColSole W' m` on row `k`!
        have hMkSole : ∀ (k : Bus),
            (∀ r : Bus, r ≠ k → mediatorBlock W' r m = 0) →
            (∀ q : Bus, q ≠ m → mediatorBlock W' k q = 0) →
            ColSole W' m := fun k hSC hSR => ⟨k, hSC, hSR⟩
        left
        rcases mul_eq_zero.mp hαβ0 with hα0_star | hβ0_zero
        · -- `α0 = 0` → column `m` collapses to single row `k'0`!
          have hα0_zero : α0 = 0 := star_eq_zero.mp hα0_star
          have h11 : 1 - (1 - t0) = t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
          have hOrth' : ∑ a : Qubit, star (uY (1 - (1 - t0)) a) * UA a 0 = 0 := by rwa [h11]
          obtain ⟨_lam0, lam1, _hlam0, _hlam1, _hUA0, hUA1⟩ := unitary_uY_aligned_cols hUAL hOrth'
          have hβ1_zero : β1 = 0 := by
            dsimp only [β1]; simp_rw [hUA1, h11]
            calc ∑ a : Qubit, star (uY (1 - t0) a) * (lam1 * uY t0 a)
                = lam1 * ∑ a : Qubit, star (uY (1 - t0) a) * uY t0 a := by simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [uY_orth, if_neg (by rcases qubit_cases t0 with rfl | rfl <;> decide), mul_zero]
          refine hMkSole k'0 ?_ ?_
          · intro r hr
            by_cases hr0 : r = k0
            · subst r; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), m) = 0; rw [hW'k0_m, hα0_zero]; ring
            · exact hSuppColK r hr0 hr
          · intro q hqm
            by_cases hqm1 : q = m1
            · subst q; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k'0) ((a, b), m1) = 0; rw [hW'k1_m1, hβ1_zero]; ring
            · exact (hSuppRowK q hqm hqm1).2
        · -- `β0 = 0` → column `m` collapses to single row `k0`!
          obtain ⟨_lam0, lam1, _hlam0, _hlam1, _hUA0, hUA1⟩ := unitary_uY_aligned_cols hUAL hβ0_zero
          have hα1_zero : α1 = 0 := by
            dsimp only [α1]; simp_rw [hUA1]
            calc ∑ a : Qubit, star (uY t0 a) * (lam1 * uY (1 - t0) a)
                = lam1 * ∑ a : Qubit, star (uY t0 a) * uY (1 - t0) a := by simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [uY_orth, if_neg (by rcases qubit_cases t0 with rfl | rfl <;> decide), mul_zero]
          refine hMkSole k0 ?_ ?_
          · intro r hr
            by_cases hr1 : r = k'0
            · subst r; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k'0) ((a, b), m) = 0; rw [hW'k1_m, hβ0_zero]; ring
            · exact hSuppColK r hr hr1
          · intro q hqm
            by_cases hqm1 : q = m1
            · subst q; ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), m1) = 0; rw [hW'k0_m1, hα1_zero]; ring
            · exact (hSuppRowK q hqm hqm1).1
      · -- Subcase 4b: Disjoint `PairA` (`r'0 ≠ r1`) → `ColRayA2`!
        obtain ⟨r'1, k1, k'1, s1, t1, w00, w10, w01, w11, hr'1, hk1,
          hw00, hw10, hw01, hw11, _, hColG1, hColG1', hRowG1, hRowG1'⟩ := hP1
        exact Or.inr (colRayA2_stepA_disjoint_pairA data hKer hW hAuto hg hm1 hr01 hUAL
          hR00 hR10 hRorth hR_eq hR0_det hSuppCol hSuppRow hW00 hW01 hW10 hW11
          hr'0 hShared hk0 hz00 hz10 hz01 hz11 hColG0 hColG0' hRowG0 hRowG0'
          hr'1 hk1 hw00 hw10 hw01 hw11 hColG1 hColG1' hRowG1 hRowG1')

end B1TypeIIRankGe3Ray2

end SixBirdsQGGR.Verdict
