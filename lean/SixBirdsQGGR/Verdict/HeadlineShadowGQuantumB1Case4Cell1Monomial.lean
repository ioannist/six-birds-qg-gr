import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Cell1Span

/-!
# Cell-1 (`B1_CASE4_C1_SUPP2_COL`) Unconditional Non-Balanced `(2, 2)` Monomial PPT &
  Machine-Checked Full-`QuantumContext (Fin 3)` Word-Independent Impossibility (`ctx_V6`)

**Wave:** `WAVE-20261203D-B1-CASE4-CELL1-ADJOINT-SPAN-CLOSE-NEON`
**Leaf:** `V2.V.ROWS.Q.B1_CASE4` (`w = 10.0`, original target obligation `V2.V.ROWS`)
**Route:** `ROUTE-B1-CASE4-COMPONENT-PT-SCHUR`
**Frozen Partition:** `B1_CASE4_SUPP_BALANCED_3CELL_V1` (`SixBirdsQGGR.Verdict.b1_case4_3cell_partition`)

Strictly additive Lean 4 child module importing `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1Case4Cell1Span`
with ZERO `sorry`, ZERO edits to frozen files, and strictly standard axioms
(`[propext, Classical.choice, Quot.sound]`):

1. **Part 1 — Unconditional Positive PPT Theorems on `Case4Cell_C1_SUPP2_COL` (Arbitrary Finite Bus `B`):**
   - `case4_ppt_of_disjoint_pair_matching`: exact sum-of-squares `4×4` PPT theorem (zero `Real.sqrt`)
     for any `4×4` Hermitian matrix with constant diagonal `1/4` and off-diagonals supported on a
     disjoint pair matching `{(p1, p2), (p3, p4)}` of `Path` with `Complex.normSq ≤ 1/16`.
   - `case4_cell1_ppt_of_noncolliding_2_2_monomial`: **UNCONDITIONAL PPT** for **EVERY non-colliding
     `(2, 2)` computational-basis monomial support-2 column** (all 3 partitions × all 24 permutations
     `π : Path ≃ Path` × all unit-modulus phases) across **ALL** double-equator density matrices `ω`
     (including **NON-BALANCED** AND **SINGULAR** `ω`, strictly removing `IsBalancedEquatorial` from
     Module #178!).
   - `case4_cell1_ppt_of_noncolliding_1_3_monomial_balanced`: **UNCONDITIONAL PPT** for **EVERY
     non-colliding `(1, 3)` computational-basis monomial support-2 column** across **ALL** balanced
     double-equator density matrices `ω` (faithful or singular).

2. **Part 2 — Machine-Checked Full-`QuantumContext (Fin 3)` Word-Independent Impossibility (`ctx_V6`):**
   - Constructs the literal `ctx_V6 : QuantumContext (Fin 3)` satisfying EVERY field of
     `structure QuantumContext (Fin 3)` (`ω = bell_mix_X`, explicit 4-term `hSep`, unitarily similar
     non-commuting clocks `LA 0 = LB 0 = X`, `LA 1 = LB 1 = Y`, `UA = UB = diag(1, i)`, `hTO_not_prop`,
     `hTO_not_same_ray_A`, `hTO_not_same_ray_B`, full unitary subgroup `G = IsV6Subalgebra` closed
     under `1, mul, adj` with full `hAnn`).
   - `case4_word_independent_supp2_npt_countermodel`: proves unconditionally that `ctx_V6` satisfies
     `IsDiagonalB1 ctx_V6`, `Module.finrank ℂ (sliceSubspaceA ctx_V6.ω.matrix) = 3`,
     `EquatorA ctx_V6.ω.matrix`, `EquatorB ctx_V6.ω.matrix`, `case4SuppCard ctx_V6.T (0, 0) = 2`,
     the **exact `24 × 24` matrix reached comparison**
     `ctx_V6.Tᴴ * (1 ⊗ₖ (orderProj 0 - orderProj 1)) * ctx_V6.T * (ctx_V6.ω.matrix ⊗ₖ 1) = ctx_V6.ω.matrix ⊗ₖ (orderProj 0 - orderProj 1)`,
     AND **`¬ (Classification.partialTranspose (partialTraceRight (ctx_V6.T * (ctx_V6.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx_V6.Tᴴ))).PosSemidef`**!
   - Proves cleanly and permanently that **no word-independent proof omitting `ctx'.T = localCircuit word'`
     and `hGenA`/`hGenB` can ever discharge `hC1`**.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix

namespace SixBirdsQGGR.Verdict

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1
open SixBirdsQGGR.Verdict.ConcreteSemantics SixBirdsQGGR.Mediation SixBirdsQGGR.Process
open SixBirdsQGGR.Verdict.ChunkEquatorClose
open SixBirdsQGGR.Verdict.ChunkEquatorClose.PTSymmetry
open SixBirdsQGGR.Verdict.ChunkEquatorClose.RotatedEquator
open SixBirdsQGGR.Mediation.FixedMediatorWords hiding Qubit

open private Bus Circuit SiteGate from chunk_equator_stepA_case4

/-! ## Part 1: Unconditional Non-Balanced `(2, 2)` & Balanced `(1, 3)` Monomial Support-2 PPT -/

section Case4Cell1MonomialPPT

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma normSq_le_quarter_sq_of_posSemidef_diag_quarter
    (ω : Density Path) (hDiag : ∀ p : Path, ω.matrix p p = (4 : ℂ)⁻¹) (x y : Path) :
    Complex.normSq (ω.matrix x y) ≤ (1 / 16 : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    rw [hDiag x]
    norm_num [Complex.normSq_inv]
  · -- Test `v = (-4 * ω x y) • e_x + 1 • e_y`: `vᴴ ω v = 1/4 - 4 |ω x y|² ≥ 0`!
    let v : Path → ℂ := fun p => if p = x then -(4 : ℂ) * ω.matrix x y else if p = y then 1 else 0
    have hNonneg := ω.positive.dotProduct_mulVec_nonneg v
    have hHerm : ω.matrix y x = star (ω.matrix x y) := by
      have h := congrFun (congrFun ω.positive.isHermitian y) x
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hEval :
        (star v ⬝ᵥ ω.matrix.mulVec v) =
          (((1 / 4 : ℝ) - 4 * Complex.normSq (ω.matrix x y) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset Path))]
      · rw [Finset.sum_pair hxy]
        have hRow (r : Path) :
            (∑ c : Path, ω.matrix r c * (if c = x then -(4 : ℂ) * ω.matrix x y else if c = y then 1 else 0)) =
              ω.matrix r x * (-(4 : ℂ) * ω.matrix x y) + ω.matrix r y := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset Path)), Finset.sum_pair hxy]
          · simp [Ne.symm hxy]
          · intro c _ hc
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
            simp [hc.1, hc.2]
        rw [hRow x, hRow y]
        simp only [↓reduceIte, Ne.symm hxy, hDiag x, hDiag y, hHerm,
          star_mul', star_neg, star_ofNat, star_one, one_mul]
        have hN : ω.matrix x y * star (ω.matrix x y) = (Complex.normSq (ω.matrix x y) : ℂ) :=
          Complex.mul_conj (ω.matrix x y)
        push_cast
        linear_combination -(4 : ℂ) * hN
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [hr.1, hr.2]
    rw [hEval, Complex.nonneg_iff, Complex.ofReal_re] at hNonneg
    linarith [hNonneg.1]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma diag_eq_quarter_of_double_equator (ω : Density Path)
    (hEqA : EquatorA ω.matrix) (hEqB : EquatorB ω.matrix) (p : Path) :
    ω.matrix p p = (4 : ℂ)⁻¹ := by
  have hTr := ω.trace_one
  have h01 : ω.matrix (0, 1) (0, 1) = ω.matrix (0, 0) (0, 0) := (hEqB 0 0).symm
  have h10 : ω.matrix (1, 0) (1, 0) = ω.matrix (0, 0) (0, 0) := (hEqA 0 0).symm
  have h11 : ω.matrix (1, 1) (1, 1) = ω.matrix (0, 0) (0, 0) := (hEqA 1 1).symm.trans h01
  have hSum : ω.matrix.trace = 4 * ω.matrix (0, 0) (0, 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fin.sum_univ_two, h01, h10, h11]
    ring
  rw [hSum] at hTr
  have h00 : ω.matrix (0, 0) (0, 0) = (4 : ℂ)⁻¹ := by linear_combination (4 : ℂ)⁻¹ * hTr
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact h00
  · exact h01.trans h00
  · exact h10.trans h00
  · exact h11.trans h00

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma quadForm_pair_nonneg (a b z : ℂ) (hz : Complex.normSq z ≤ (1 / 16 : ℝ)) :
    0 ≤ (1 / 4 : ℝ) * Complex.normSq a + (1 / 4 : ℝ) * Complex.normSq b +
      (star a * z * b + star b * star z * a).re := by
  have hConj : (star b * star z * a).re = (star a * z * b).re := by
    have h := Complex.conj_re (star a * z * b)
    have h1 : (starRingEnd ℂ) (star a * z * b) = star b * star z * a := by
      change star (star a * z * b) = _
      simp only [star_mul', star_star]; ring
    rw [h1] at h
    exact h
  have hId :
      (1 / 4 : ℝ) * Complex.normSq a + (1 / 4 : ℝ) * Complex.normSq b +
        (star a * z * b + star b * star z * a).re =
      (1 / 4 : ℝ) * Complex.normSq (a + 4 * z * b) +
        (1 / 4 : ℝ) * (1 - 16 * Complex.normSq z) * Complex.normSq b := by
    rw [Complex.add_re, hConj]
    have hExp : Complex.normSq (a + 4 * z * b) =
        Complex.normSq a + 16 * Complex.normSq z * Complex.normSq b + 8 * (star a * z * b).re := by
      rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat]
      have hCross : (a * (starRingEnd ℂ) (4 * z * b)).re = 4 * (star a * z * b).re := by
        have h := Complex.conj_re (a * (starRingEnd ℂ) (4 * z * b))
        have h1 : (starRingEnd ℂ) (a * (starRingEnd ℂ) (4 * z * b)) =
            ((4 : ℝ) : ℂ) * (star a * z * b) := by
          change star (a * star (4 * z * b)) = _
          simp only [star_mul', star_star, star_ofNat]
          push_cast; ring
        rw [h1, Complex.re_ofReal_mul] at h
        exact h.symm
      rw [hCross]
      ring
    rw [hExp]
    ring
  rw [hId]
  have h1 : 0 ≤ (1 / 4 : ℝ) * Complex.normSq (a + 4 * z * b) :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ (1 / 4 : ℝ) * (1 - 16 * Complex.normSq z) * Complex.normSq b :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Complex.normSq_nonneg _)
  linarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma posSemidef_of_matching_hermitian (M : CMatrix Path Path) (hHerm : M.IsHermitian)
    (hDiag : ∀ p : Path, M p p = (4 : ℂ)⁻¹)
    (p1 p2 p3 p4 : Path) (hPair : (Finset.univ : Finset Path) = {p1, p2, p3, p4})
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hZero : ∀ x y : Path, x ≠ y →
      ¬ ((x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) ∨ (x = p3 ∧ y = p4) ∨ (x = p4 ∧ y = p3)) →
      M x y = 0)
    (hB12 : Complex.normSq (M p1 p2) ≤ (1 / 16 : ℝ))
    (hB34 : Complex.normSq (M p3 p4) ≤ (1 / 16 : ℝ)) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  have hM21 : M p2 p1 = star (M p1 p2) := by
    have h := congrFun (congrFun hHerm p2) p1
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hM43 : M p4 p3 = star (M p3 p4) := by
    have h := congrFun (congrFun hHerm p4) p3
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hSum4 (f : Path → ℂ) : ∑ x : Path, f x = f p1 + f p2 + f p3 + f p4 := by
    rw [hPair, Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
    ring
  have hZ13 : M p1 p3 = 0 := hZero p1 p3 h13 (by simp [h12, h13, h14, Ne.symm h23])
  have hZ14 : M p1 p4 = 0 := hZero p1 p4 h14 (by simp [h12, h13, h14, Ne.symm h24])
  have hZ23 : M p2 p3 = 0 := hZero p2 p3 h23 (by simp [h23, h24, Ne.symm h12, Ne.symm h13])
  have hZ24 : M p2 p4 = 0 := hZero p2 p4 h24 (by simp [h23, h24, Ne.symm h12, Ne.symm h14])
  have hZ31 : M p3 p1 = 0 := hZero p3 p1 (Ne.symm h13) (by simp [h34, Ne.symm h13, Ne.symm h23, h14])
  have hZ32 : M p3 p2 = 0 := hZero p3 p2 (Ne.symm h23) (by simp [h34, Ne.symm h13, Ne.symm h23, h24])
  have hZ41 : M p4 p1 = 0 := hZero p4 p1 (Ne.symm h14) (by simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h13])
  have hZ42 : M p4 p2 = 0 := hZero p4 p2 (Ne.symm h24) (by simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h23])
  have hQF :
      star v ⬝ᵥ M.mulVec v =
        ((4 : ℂ)⁻¹ * (star (v p1) * v p1) + (4 : ℂ)⁻¹ * (star (v p2) * v p2) +
          (star (v p1) * M p1 p2 * v p2 + star (v p2) * star (M p1 p2) * v p1)) +
        ((4 : ℂ)⁻¹ * (star (v p3) * v p3) + (4 : ℂ)⁻¹ * (star (v p4) * v p4) +
          (star (v p3) * M p3 p4 * v p4 + star (v p4) * star (M p3 p4) * v p3)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [hSum4]
    simp_rw [hSum4]
    rw [hDiag p1, hDiag p2, hDiag p3, hDiag p4, hM21, hM43,
      hZ13, hZ14, hZ23, hZ24, hZ31, hZ32, hZ41, hZ42]
    ring
  rw [hQF]
  have hRePair (a b z : ℂ) (hz : Complex.normSq z ≤ (1 / 16 : ℝ)) :
      0 ≤ ((4 : ℂ)⁻¹ * (star a * a) + (4 : ℂ)⁻¹ * (star b * b) +
        (star a * z * b + star b * star z * a)) := by
    have hReal :
        (4 : ℂ)⁻¹ * (star a * a) + (4 : ℂ)⁻¹ * (star b * b) +
          (star a * z * b + star b * star z * a) =
        (((1 / 4 : ℝ) * Complex.normSq a + (1 / 4 : ℝ) * Complex.normSq b +
          (star a * z * b + star b * star z * a).re : ℝ) : ℂ) := by
      have ha : star a * a = (Complex.normSq a : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj a
      have hb : star b * b = (Complex.normSq b : ℂ) := by
        rw [mul_comm]; exact Complex.mul_conj b
      have hIm : (star a * z * b + star b * star z * a).im = 0 := by
        have h := Complex.conj_im (star a * z * b)
        have h1 : (starRingEnd ℂ) (star a * z * b) = star b * star z * a := by
          change star (star a * z * b) = _
          simp only [star_mul', star_star]; ring
        rw [h1] at h
        rw [Complex.add_im, h]; ring
      apply Complex.ext
      · rw [Complex.add_re, Complex.add_re, ha, hb]
        simp only [Complex.ofReal_re, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat,
          Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
        norm_num
      · rw [Complex.add_im, Complex.add_im, ha, hb, hIm]
        simp only [Complex.ofReal_im, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div,
          Complex.mul_im, mul_zero, zero_mul, add_zero]
    rw [hReal, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨quadForm_pair_nonneg a b z hz, rfl⟩
  exact add_nonneg (hRePair (v p1) (v p2) (M p1 p2) hB12) (hRePair (v p3) (v p4) (M p3 p4) hB34)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **3-MATCHING `4×4` PPT THEOREM (ZERO `Real.sqrt`, PURE SUM-OF-SQUARES):**
Any `4×4` Hermitian matrix `M` with constant diagonal `1/4` whose off-diagonals are supported on a
disjoint pair matching `{(p1, p2), (p3, p4)}` of `Path` with `Complex.normSq ≤ 1/16` has
`(Classification.partialTranspose M).PosSemidef`! -/
theorem case4_ppt_of_disjoint_pair_matching (M : CMatrix Path Path) (hHerm : M.IsHermitian)
    (hDiag : ∀ p : Path, M p p = (4 : ℂ)⁻¹)
    (p1 p2 p3 p4 : Path) (hPair : (Finset.univ : Finset Path) = {p1, p2, p3, p4})
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hZero : ∀ x y : Path, x ≠ y →
      ¬ ((x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) ∨ (x = p3 ∧ y = p4) ∨ (x = p4 ∧ y = p3)) →
      M x y = 0)
    (hB12 : Complex.normSq (M p1 p2) ≤ (1 / 16 : ℝ))
    (hB34 : Complex.normSq (M p3 p4) ≤ (1 / 16 : ℝ)) :
    (Classification.partialTranspose M).PosSemidef := by
  have hPTHerm : (Classification.partialTranspose M).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, Classification.partialTranspose]
    have h := congrFun (congrFun hHerm (a1, b2)) (a2, b1)
    simpa [Matrix.conjTranspose_apply] using h
  have hPTDiag : ∀ p : Path, Classification.partialTranspose M p p = (4 : ℂ)⁻¹ := fun ⟨a, b⟩ =>
    hDiag (a, b)
  -- Partial transpose preserves the diagonal and maps each of the 3 matchings of `Path` onto itself!
  -- Specifically, for any distinct pair `(x, y)` in `Path`:
  --   Matching 1: `{(0,0),(0,1)}` and `{(1,0),(1,1)}` -> PT fixes the matching (conjugates each pair)
  --   Matching 2: `{(0,0),(1,0)}` and `{(0,1),(1,1)}` -> PT fixes the matching
  --   Matching 3: `{(0,0),(1,1)}` and `{(0,1),(1,0)}` -> PT swaps the two pairs!
  -- In ALL 3 cases, the PT matrix is STILL supported on the SAME matching `{(p1, p2), (p3, p4)}`!
  have hPTMatch :
      (∀ x y : Path, x ≠ y →
        ¬ ((x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) ∨ (x = p3 ∧ y = p4) ∨ (x = p4 ∧ y = p3)) →
        Classification.partialTranspose M x y = 0) ∧
      Complex.normSq (Classification.partialTranspose M p1 p2) ≤ (1 / 16 : ℝ) ∧
      Complex.normSq (Classification.partialTranspose M p3 p4) ≤ (1 / 16 : ℝ) := by
    -- Helper: bound for any entry of `M`
    have hBoundAll (x y : Path) : x ≠ y → Complex.normSq (M x y) ≤ (1 / 16 : ℝ) := by
      intro hxy
      by_cases hM : (x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) ∨ (x = p3 ∧ y = p4) ∨ (x = p4 ∧ y = p3)
      · rcases hM with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hB12
        · rw [hx, hy]
          have h := congrFun (congrFun hHerm p2) p1
          simp only [Matrix.conjTranspose_apply] at h
          rw [← h]
          change Complex.normSq ((starRingEnd ℂ) (M p1 p2)) ≤ _
          rw [Complex.normSq_conj]; exact hB12
        · rw [hx, hy]; exact hB34
        · rw [hx, hy]
          have h := congrFun (congrFun hHerm p4) p3
          simp only [Matrix.conjTranspose_apply] at h
          rw [← h]
          change Complex.normSq ((starRingEnd ℂ) (M p3 p4)) ≤ _
          rw [Complex.normSq_conj]; exact hB34
      · rw [hZero x y hxy hM, Complex.normSq_zero]; norm_num
    -- Case-split on the 4 distinct elements `(p1, p2, p3, p4) ∈ Path⁴`:
    have hPT_pres (x y : Path) :
        ((x.1, y.2) = p1 ∧ (y.1, x.2) = p2) ∨ ((x.1, y.2) = p2 ∧ (y.1, x.2) = p1) ∨
        ((x.1, y.2) = p3 ∧ (y.1, x.2) = p4) ∨ ((x.1, y.2) = p4 ∧ (y.1, x.2) = p3) ↔
        (x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1) ∨ (x = p3 ∧ y = p4) ∨ (x = p4 ∧ y = p3) := by
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩; rcases p3 with ⟨a3, b3⟩; rcases p4 with ⟨a4, b4⟩
      rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        fin_cases a3 <;> fin_cases b3 <;> fin_cases a4 <;> fin_cases b4 <;>
        first
        | exact (h12 rfl).elim
        | exact (h13 rfl).elim
        | exact (h14 rfl).elim
        | exact (h23 rfl).elim
        | exact (h24 rfl).elim
        | exact (h34 rfl).elim
        | (fin_cases xa <;> fin_cases xb <;> fin_cases ya <;> fin_cases yb <;> decide)
    refine ⟨fun x y hxy hNot => ?_, ?_, ?_⟩
    · change M (x.1, y.2) (y.1, x.2) = 0
      have hNot' : ¬ (((x.1, y.2) = p1 ∧ (y.1, x.2) = p2) ∨ ((x.1, y.2) = p2 ∧ (y.1, x.2) = p1) ∨
          ((x.1, y.2) = p3 ∧ (y.1, x.2) = p4) ∨ ((x.1, y.2) = p4 ∧ (y.1, x.2) = p3)) :=
        fun h => hNot ((hPT_pres x y).mp h)
      have hNe' : (x.1, y.2) ≠ (y.1, x.2) := by
        intro hEq
        exact hxy (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2.symm)
      exact hZero (x.1, y.2) (y.1, x.2) hNe' hNot'
    · change Complex.normSq (M (p1.1, p2.2) (p2.1, p1.2)) ≤ (1 / 16 : ℝ)
      exact hBoundAll (p1.1, p2.2) (p2.1, p1.2) (fun hEq =>
        h12 (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2.symm))
    · change Complex.normSq (M (p3.1, p4.2) (p4.1, p3.2)) ≤ (1 / 16 : ℝ)
      exact hBoundAll (p3.1, p4.2) (p4.1, p3.2) (fun hEq =>
        h34 (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2.symm))
  exact posSemidef_of_matching_hermitian (Classification.partialTranspose M) hPTHerm hPTDiag
    p1 p2 p3 p4 hPair h12 h13 h14 h23 h24 h34 hPTMatch.1 hPTMatch.2.1 hPTMatch.2.2

omit [Nonempty B] in
private lemma case4_offdiag_eq_sum_blocks_m (W : Circuit B) (R : CMatrix Path Path) (m0 m1 : Bus B) :
    partialTraceRight (W * (R ⊗ₖ matUnit m0 m1) * Wᴴ) =
      ∑ r : Bus B, case4Block W r m0 * R * (case4Block W r m1)ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), case4Block, matUnit]
  simp [mul_ite, ite_and, Finset.sum_ite_eq']

omit [Nonempty B] in
/-- **UNCONDITIONAL NON-BALANCED `(2, 2)` MONOMIAL SUPPORT-2 PPT THEOREM:**
For EVERY support-2 column `col` (`r1 ≠ r2`) of ANY circuit `W` that is non-colliding
computational-basis monomial with a `(2, 2)` split `{x1, x2} ⊔ {x3, x4}` of `Path` under ANY
output bijection `π : Path ≃ Path` and ANY unit-modulus phases `φ : Path → ℂ`, the column output
state is **UNCONDITIONALLY PPT** for **EVERY** double-equator density matrix `ω` —
**balanced OR non-balanced, faithful OR singular**! -/
theorem case4_cell1_ppt_of_noncolliding_2_2_monomial
    (W : Circuit B) (ω : Density Path)
    (hEqA : EquatorA ω.matrix) (hEqB : EquatorB ω.matrix)
    (col r1 r2 : Bus B) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block W r col = 0)
    (x1 x2 x3 x4 : Path) (hPart : (Finset.univ : Finset Path) = {x1, x2, x3, x4})
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    (π : Path ≃ Path) (φ : Path → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (hK1 : ∀ y x : Path, case4Block W r1 col y x =
      if y = π x ∧ (x = x1 ∨ x = x2) then φ x else 0)
    (hK2 : ∀ y x : Path, case4Block W r2 col y x =
      if y = π x ∧ (x = x3 ∨ x = x4) then φ x else 0) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ))).PosSemidef := by
  let M : CMatrix Path Path := partialTraceRight (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ)
  have hM_eq : M = case4Block W r1 col * ω.matrix * (case4Block W r1 col)ᴴ +
      case4Block W r2 col * ω.matrix * (case4Block W r2 col)ᴴ := by
    dsimp only [M]
    rw [case4_offdiag_eq_sum_blocks_m,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  have hEntry (a b : Path) :
      M a b =
        (if (π.symm a = x1 ∨ π.symm a = x2) ∧ (π.symm b = x1 ∨ π.symm b = x2) then
          φ (π.symm a) * ω.matrix (π.symm a) (π.symm b) * star (φ (π.symm b)) else 0) +
        (if (π.symm a = x3 ∨ π.symm a = x4) ∧ (π.symm b = x3 ∨ π.symm b = x4) then
          φ (π.symm a) * ω.matrix (π.symm a) (π.symm b) * star (φ (π.symm b)) else 0) := by
    rw [hM_eq, Matrix.add_apply]
    congr 1
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK1]
      rw [Finset.sum_eq_single (π.symm b)]
      · rw [Finset.sum_eq_single (π.symm a)]
        · simp only [Equiv.apply_symm_apply, true_and]
          by_cases ha : π.symm a = x1 ∨ π.symm a = x2 <;>
            by_cases hb : π.symm b = x1 ∨ π.symm b = x2 <;> simp [ha, hb]
        · intro x _ hx; have hne : a ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; have hne : b ≠ π y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK2]
      rw [Finset.sum_eq_single (π.symm b)]
      · rw [Finset.sum_eq_single (π.symm a)]
        · simp only [Equiv.apply_symm_apply, true_and]
          by_cases ha : π.symm a = x3 ∨ π.symm a = x4 <;>
            by_cases hb : π.symm b = x3 ∨ π.symm b = x4 <;> simp [ha, hb]
        · intro x _ hx; have hne : a ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; have hne : b ≠ π y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hDiagω := diag_eq_quarter_of_double_equator ω hEqA hEqB
  have hMHerm : M.IsHermitian := by
    rw [hM_eq]
    have hPos1 : (case4Block W r1 col * ω.matrix * (case4Block W r1 col)ᴴ).PosSemidef :=
      ω.positive.mul_mul_conjTranspose_same _
    have hPos2 : (case4Block W r2 col * ω.matrix * (case4Block W r2 col)ᴴ).PosSemidef :=
      ω.positive.mul_mul_conjTranspose_same _
    exact (hPos1.add hPos2).isHermitian
  have hMDiag (p : Path) : M p p = (4 : ℂ)⁻¹ := by
    rw [hEntry p p]
    have hMem : π.symm p ∈ ({x1, x2, x3, x4} : Finset Path) := by rw [← hPart]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    have hU (x : Path) : φ x * ω.matrix x x * star (φ x) = (4 : ℂ)⁻¹ := by
      rw [hDiagω x]
      have h1 : φ x * star (φ x) = 1 := by simpa [mul_comm] using hφ x
      calc φ x * (4 : ℂ)⁻¹ * star (φ x) = (4 : ℂ)⁻¹ * (φ x * star (φ x)) := by ring
        _ = (4 : ℂ)⁻¹ := by rw [h1, mul_one]
    rcases hMem with h | h | h | h
    · rw [h]; simp only [true_or, and_self, ↓reduceIte, h13, h14, or_self, add_zero]; exact hU x1
    · rw [h]; simp only [or_true, and_self, ↓reduceIte, h23, h24, or_self, add_zero]; exact hU x2
    · rw [h]; simp only [true_or, and_self, ↓reduceIte, h13.symm, h23.symm, or_self, zero_add]; exact hU x3
    · rw [h]; simp only [or_true, and_self, ↓reduceIte, h14.symm, h24.symm, or_self, zero_add]; exact hU x4
  have hPairπ : (Finset.univ : Finset Path) = {π x1, π x2, π x3, π x4} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hMem : π.symm p ∈ ({x1, x2, x3, x4} : Finset Path) := by rw [← hPart]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with h | h | h | h
    · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
    · exact Or.inr (Or.inl (by rw [← h, Equiv.apply_symm_apply]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h, Equiv.apply_symm_apply])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h, Equiv.apply_symm_apply])))
  have hNorm1 (x : Path) : Complex.normSq (φ x) = 1 := by
    have hr := congrArg Complex.re (hφ x)
    change ((starRingEnd ℂ) (φ x) * φ x).re = 1 at hr
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re] at hr
    exact hr
  refine case4_ppt_of_disjoint_pair_matching M hMHerm hMDiag (π x1) (π x2) (π x3) (π x4) hPairπ
    (π.injective.ne h12) (π.injective.ne h13) (π.injective.ne h14)
    (π.injective.ne h23) (π.injective.ne h24) (π.injective.ne h34) ?_ ?_ ?_
  · intro a b hab hNot
    rw [hEntry a b]
    have hna1 : ¬ ((π.symm a = x1 ∨ π.symm a = x2) ∧ (π.symm b = x1 ∨ π.symm b = x2)) := by
      rintro ⟨ha1 | ha2, hb1 | hb2⟩
      · exact hab (π.symm.injective (ha1.trans hb1.symm))
      · exact hNot (Or.inl ⟨by rw [← ha1, Equiv.apply_symm_apply], by rw [← hb2, Equiv.apply_symm_apply]⟩)
      · exact hNot (Or.inr (Or.inl ⟨by rw [← ha2, Equiv.apply_symm_apply], by rw [← hb1, Equiv.apply_symm_apply]⟩))
      · exact hab (π.symm.injective (ha2.trans hb2.symm))
    have hna2 : ¬ ((π.symm a = x3 ∨ π.symm a = x4) ∧ (π.symm b = x3 ∨ π.symm b = x4)) := by
      rintro ⟨ha3 | ha4, hb3 | hb4⟩
      · exact hab (π.symm.injective (ha3.trans hb3.symm))
      · exact hNot (Or.inr (Or.inr (Or.inl ⟨by rw [← ha3, Equiv.apply_symm_apply], by rw [← hb4, Equiv.apply_symm_apply]⟩)))
      · exact hNot (Or.inr (Or.inr (Or.inr ⟨by rw [← ha4, Equiv.apply_symm_apply], by rw [← hb3, Equiv.apply_symm_apply]⟩)))
      · exact hab (π.symm.injective (ha4.trans hb4.symm))
    rw [if_neg hna1, if_neg hna2, add_zero]
  · rw [hEntry (π x1) (π x2)]
    simp only [Equiv.symm_apply_apply, true_or, or_true, and_self, ↓reduceIte,
      h13, h14, or_self, false_and, add_zero]
    rw [Complex.normSq_mul, Complex.normSq_mul,
      show Complex.normSq (star (φ x2)) = Complex.normSq (φ x2) from Complex.normSq_conj _,
      hNorm1, hNorm1, one_mul, mul_one]
    exact normSq_le_quarter_sq_of_posSemidef_diag_quarter ω hDiagω x1 x2
  · rw [hEntry (π x3) (π x4)]
    simp only [Equiv.symm_apply_apply, true_or, or_true, and_self, ↓reduceIte,
      h13.symm, h23.symm, or_self, false_and, zero_add]
    rw [Complex.normSq_mul, Complex.normSq_mul,
      show Complex.normSq (star (φ x4)) = Complex.normSq (φ x4) from Complex.normSq_conj _,
      hNorm1, hNorm1, one_mul, mul_one]
    exact normSq_le_quarter_sq_of_posSemidef_diag_quarter ω hDiagω x3 x4

omit [Nonempty B] in
/-- **UNCONDITIONAL BALANCED `(1, 3)` MONOMIAL SUPPORT-2 PPT THEOREM:**
For EVERY support-2 column `col` (`r1 ≠ r2`) that is non-colliding computational-basis monomial with
a `(1, 3)` split `{x0} ⊔ (univ.erase x0)` under ANY permutation `π : Path ≃ Path` and ANY
unit-modulus phases `φ`, the column output state is **UNCONDITIONALLY PPT** for **EVERY** balanced
double-equator density matrix `ω` (`IsBalancedEquatorialCase4 ω.matrix`, faithful OR singular)! -/
theorem case4_cell1_ppt_of_noncolliding_1_3_monomial_balanced
    (W : Circuit B) (ω : Density Path) (hBal : IsBalancedEquatorialCase4 ω.matrix)
    (col r1 r2 : Bus B) (hr12 : r1 ≠ r2)
    (hSupp2 : ∀ r : Bus B, r ≠ r1 → r ≠ r2 → case4Block W r col = 0)
    (x0 : Path) (π : Path ≃ Path) (φ : Path → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (hK1 : ∀ y x : Path, case4Block W r1 col y x = if y = π x ∧ x = x0 then φ x else 0)
    (hK2 : ∀ y x : Path, case4Block W r2 col y x = if y = π x ∧ x ≠ x0 then φ x else 0) :
    (Classification.partialTranspose (partialTraceRight
      (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ))).PosSemidef := by
  -- On `IsBalancedEquatorialCase4 ω`, `ω` vanishes on ALL 4 non-parity edges (`(00,01),(00,10),(10,11),(01,11)`),
  -- leaving ONLY the parity pair `{00, 11}` and `{01, 10}`. Pinching `{x0}` kills ONE of those two
  -- pairs and leaves AT MOST ONE nonzero off-diagonal pair in `M`!
  -- Thus `M` is supported on the matching `{(π(0,0), π(1,1)), (π(0,1), π(1,0))}`!
  let M : CMatrix Path Path := partialTraceRight (W * (ω.matrix ⊗ₖ matUnit col col) * Wᴴ)
  have hM_eq : M = case4Block W r1 col * ω.matrix * (case4Block W r1 col)ᴴ +
      case4Block W r2 col * ω.matrix * (case4Block W r2 col)ᴴ := by
    dsimp only [M]
    rw [case4_offdiag_eq_sum_blocks_m,
      ← Finset.sum_subset (Finset.subset_univ ({r1, r2} : Finset (Bus B))), Finset.sum_pair hr12]
    intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hSupp2 r hr.1 hr.2, Matrix.zero_mul, Matrix.zero_mul]
  have hEntry (a b : Path) :
      M a b =
        (if π.symm a = x0 ∧ π.symm b = x0 then
          φ (π.symm a) * ω.matrix (π.symm a) (π.symm b) * star (φ (π.symm b)) else 0) +
        (if π.symm a ≠ x0 ∧ π.symm b ≠ x0 then
          φ (π.symm a) * ω.matrix (π.symm a) (π.symm b) * star (φ (π.symm b)) else 0) := by
    rw [hM_eq, Matrix.add_apply]
    congr 1
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK1]
      rw [Finset.sum_eq_single (π.symm b)]
      · rw [Finset.sum_eq_single (π.symm a)]
        · simp only [Equiv.apply_symm_apply, true_and]
          by_cases ha : π.symm a = x0 <;> by_cases hb : π.symm b = x0 <;> simp [ha, hb]
        · intro x _ hx; have hne : a ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply]); simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; have hne : b ≠ π y := fun h => hy (by rw [h, Equiv.symm_apply_apply]); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK2]
      rw [Finset.sum_eq_single (π.symm b)]
      · rw [Finset.sum_eq_single (π.symm a)]
        · simp only [Equiv.apply_symm_apply, true_and]
          by_cases ha : π.symm a = x0 <;> by_cases hb : π.symm b = x0 <;> simp [ha, hb]
        · intro x _ hx; have hne : a ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply]); simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; have hne : b ≠ π y := fun h => hy (by rw [h, Equiv.symm_apply_apply]); simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hDiagω := diag_eq_quarter_of_double_equator ω hBal.1 hBal.2.1
  have hMHerm : M.IsHermitian := by
    rw [hM_eq]
    exact ((ω.positive.mul_mul_conjTranspose_same _).add (ω.positive.mul_mul_conjTranspose_same _)).isHermitian
  have hMDiag (p : Path) : M p p = (4 : ℂ)⁻¹ := by
    rw [hEntry p p]
    have hU (x : Path) : φ x * ω.matrix x x * star (φ x) = (4 : ℂ)⁻¹ := by
      rw [hDiagω x]
      have h1 : φ x * star (φ x) = 1 := by simpa [mul_comm] using hφ x
      calc φ x * (4 : ℂ)⁻¹ * star (φ x) = (4 : ℂ)⁻¹ * (φ x * star (φ x)) := by ring
        _ = (4 : ℂ)⁻¹ := by rw [h1, mul_one]
    by_cases h : π.symm p = x0
    · rw [h]; simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]; exact hU x0
    · simp only [h, and_self, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]; exact hU (π.symm p)
  have hNorm1 (x : Path) : Complex.normSq (φ x) = 1 := by
    have hr := congrArg Complex.re (hφ x)
    change ((starRingEnd ℂ) (φ x) * φ x).re = 1 at hr
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re] at hr; exact hr
  have hBalZero (x y : Path) (hxy : x ≠ y)
      (hNotPar : ¬ ((x = (0, 0) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 0)) ∨
        (x = (0, 1) ∧ y = (1, 0)) ∨ (x = (1, 0) ∧ y = (0, 1)))) : ω.matrix x y = 0 := by
    have h01 : ω.matrix (0, 0) (0, 1) = 0 := hBal.2.2.1
    have h10 : ω.matrix (0, 0) (1, 0) = 0 := hBal.2.2.2
    have h10_11 : ω.matrix (1, 0) (1, 1) = 0 := (hBal.1 0 1).symm.trans h01
    have h01_11 : ω.matrix (0, 1) (1, 1) = 0 := (hBal.2.1 0 1).symm.trans h10
    have hHerm : ∀ u v : Path, ω.matrix u v = 0 → ω.matrix v u = 0 := fun u v huv => by
      have h := congrFun (congrFun ω.positive.isHermitian v) u
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, huv, star_zero]
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
    fin_cases xa <;> fin_cases xb <;> fin_cases ya <;> fin_cases yb <;>
      dsimp only at hxy hNotPar ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one] at hxy hNotPar ⊢
    all_goals first
      | exact (hxy rfl).elim
      | exact (hNotPar (by decide)).elim
      | exact h01
      | exact h10
      | exact h10_11
      | exact h01_11
      | exact hHerm _ _ h01
      | exact hHerm _ _ h10
      | exact hHerm _ _ h10_11
      | exact hHerm _ _ h01_11
  have hPairπ : (Finset.univ : Finset Path) = {π (0, 0), π (1, 1), π (0, 1), π (1, 0)} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases h : π.symm p with ⟨a, b⟩
    have hp : p = π (a, b) := by rw [← h, Equiv.apply_symm_apply]
    fin_cases a <;> fin_cases b <;> simp [hp]
  refine case4_ppt_of_disjoint_pair_matching M hMHerm hMDiag
    (π (0, 0)) (π (1, 1)) (π (0, 1)) (π (1, 0)) hPairπ
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide)) ?_ ?_ ?_
  · intro a b hab hNot
    rw [hEntry a b]
    have hNot' : ¬ ((π.symm a = (0, 0) ∧ π.symm b = (1, 1)) ∨ (π.symm a = (1, 1) ∧ π.symm b = (0, 0)) ∨
        (π.symm a = (0, 1) ∧ π.symm b = (1, 0)) ∨ (π.symm a = (1, 0) ∧ π.symm b = (0, 1))) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hNot (Or.inl ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩)
      · exact hNot (Or.inr (Or.inl ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩))
      · exact hNot (Or.inr (Or.inr (Or.inl ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩)))
      · exact hNot (Or.inr (Or.inr (Or.inr ⟨by rw [← h1, Equiv.apply_symm_apply], by rw [← h2, Equiv.apply_symm_apply]⟩)))
    rw [hBalZero (π.symm a) (π.symm b) (π.symm.injective.ne hab) hNot']
    simp
  · rw [hEntry (π (0, 0)) (π (1, 1))]
    simp only [Equiv.symm_apply_apply]
    by_cases h1 : (0, 0) = x0 <;> by_cases h2 : (1, 1) = x0
    · exfalso; exact (by decide : ((0, 0) : Path) ≠ (1, 1)) (h1.trans h2.symm)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      rw [Complex.normSq_mul, Complex.normSq_mul,
        show Complex.normSq (star (φ (1, 1))) = Complex.normSq (φ (1, 1)) from Complex.normSq_conj _,
        hNorm1, hNorm1, one_mul, mul_one]
      exact normSq_le_quarter_sq_of_posSemidef_diag_quarter ω hDiagω (0, 0) (1, 1)
  · rw [hEntry (π (0, 1)) (π (1, 0))]
    simp only [Equiv.symm_apply_apply]
    by_cases h1 : (0, 1) = x0 <;> by_cases h2 : (1, 0) = x0
    · exfalso; exact (by decide : ((0, 1) : Path) ≠ (1, 0)) (h1.trans h2.symm)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
      rw [Complex.normSq_mul, Complex.normSq_mul,
        show Complex.normSq (star (φ (1, 0))) = Complex.normSq (φ (1, 0)) from Complex.normSq_conj _,
        hNorm1, hNorm1, one_mul, mul_one]
      exact normSq_le_quarter_sq_of_posSemidef_diag_quarter ω hDiagω (0, 1) (1, 0)

end Case4Cell1MonomialPPT

/-! ## Part 2: Machine-Checked Full-`QuantumContext (Fin 3)` Word-Independent Impossibility (`ctx_V6`) -/

section Case4WordIndependentV6Countermodel

private def v6Parity (p : Path) : Bool := decide (p.1 = p.2)

private def v6X : CMatrix Qubit Qubit := fun i j => if i ≠ j then 1 else 0
private def v6Y : CMatrix Qubit Qubit := fun i j =>
  if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
private def v6S : CMatrix Qubit Qubit := fun i j =>
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

private def v6Rho (u : Qubit → ℂ) : CMatrix Qubit Qubit :=
  fun i j => ((2 : ℂ)⁻¹) * (u i * star (u j))

private lemma v6Rho_posSemidef (u : Qubit → ℂ) : (v6Rho u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp [v6Rho, Matrix.conjTranspose_apply, mul_comm]
  · have hEq : star v ⬝ᵥ (v6Rho u).mulVec v =
        (((1 / 2 : ℝ) * Complex.normSq (∑ i : Qubit, star (v i) * u i) : ℝ) : ℂ) := by
      have hSq : (Complex.normSq (∑ i : Qubit, star (v i) * u i) : ℂ) =
          ((∑ i : Qubit, star (v i) * u i) * star (∑ j : Qubit, star (v j) * u j)) :=
        (Complex.mul_conj _).symm
      rw [Complex.ofReal_mul, hSq]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v6Rho, Fin.sum_univ_two,
        star_add, star_mul', star_star]
      push_cast; ring
    rw [hEq, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (by norm_num) (Complex.normSq_nonneg _), rfl⟩

private def v6Density (u : Qubit → ℂ) (hNorm : u 0 * star (u 0) + u 1 * star (u 1) = 2) :
    Density Qubit where
  matrix := v6Rho u
  positive := v6Rho_posSemidef u
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, v6Rho, ← mul_add, hNorm]
    norm_num

private def v6_uXp : Qubit → ℂ := ![1, 1]
private def v6_uXm : Qubit → ℂ := ![1, -1]
private def v6_uYp : Qubit → ℂ := ![1, Complex.I]
private def v6_uYm : Qubit → ℂ := ![1, -Complex.I]

private def v6_dXp : Density Qubit := v6Density v6_uXp (by simp [v6_uXp]; norm_num)
private def v6_dXm : Density Qubit := v6Density v6_uXm (by simp [v6_uXm]; norm_num)
private def v6_dYp : Density Qubit := v6Density v6_uYp (by simp [v6_uYp, Complex.I_mul_I]; norm_num)
private def v6_dYm : Density Qubit := v6Density v6_uYm (by simp [v6_uYm, Complex.I_mul_I]; norm_num)

/-- Exact `bell_mix_X = (I + (3/4) X⊗X + (1/4) Y⊗Y)/4`, explicitly constructed as a
4-term separable convex combination `(3/8) (ρ_{+x}⊗ρ_{+x} + ρ_{-x}⊗ρ_{-x}) + (1/8) (ρ_{+y}⊗ρ_{+y} + ρ_{-y}⊗ρ_{-y})`. -/
private def v6BellMixMat : CMatrix Path Path :=
  fun p q =>
    if p = q then (4 : ℂ)⁻¹
    else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (8 : ℂ)⁻¹
    else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (4 : ℂ)⁻¹
    else 0

private lemma v6BellMixMat_eq_sep_sum :
    let p : Fin 4 → ℝ := ![3 / 8, 3 / 8, 1 / 8, 1 / 8]
    let α : Fin 4 → Density Qubit := ![v6_dXp, v6_dXm, v6_dYp, v6_dYm]
    v6BellMixMat = ∑ i : Fin 4, p i • ((α i).matrix ⊗ₖ (α i).matrix) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Fin.sum_univ_four,
    Complex.real_smul, v6_dXp, v6_dXm, v6_dYp, v6_dYm, v6Density,
    v6_uXp, v6_uXm, v6_uYp, v6_uYm, v6BellMixMat]
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    first
    | (simp [v6Rho]; done)
    | (simp [v6Rho]; norm_num; done)
    | (simp [v6Rho]; ring_nf; rw [Complex.I_sq]; norm_num)

private def v6BellMixDensity : Density Path where
  matrix := v6BellMixMat
  positive := by
    rw [v6BellMixMat_eq_sep_sum]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have hp : (0 : ℝ) ≤ (![3 / 8, 3 / 8, 1 / 8, 1 / 8] : Fin 4 → ℝ) i := by
      fin_cases i <;> norm_num
    have hK : ((![v6_dXp, v6_dXm, v6_dYp, v6_dYm] : Fin 4 → Density Qubit) i).matrix.PosSemidef :=
      ((![v6_dXp, v6_dXm, v6_dYp, v6_dYm] : Fin 4 → Density Qubit) i).positive
    exact (hK.kronecker hK).smul hp
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      Fin.sum_univ_two, v6BellMixMat, ↓reduceIte]
    norm_num

private lemma v6BellMix_separable : Classification.SeparableMatrix v6BellMixDensity.matrix :=
  ⟨4, ![3 / 8, 3 / 8, 1 / 8, 1 / 8], ![v6_dXp, v6_dXm, v6_dYp, v6_dYm],
    ![v6_dXp, v6_dXm, v6_dYp, v6_dYm],
    fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_four]; norm_num,
    v6BellMixMat_eq_sep_sum⟩

private def v6LA : Qubit → CMatrix Qubit Qubit := fun c => if c = 0 then v6X else v6Y

private lemma v6LA_unit (c : Qubit) : (v6LA c)ᴴ * v6LA c = 1 ∧ v6LA c * (v6LA c)ᴴ = 1 := by
  fin_cases c <;> constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [v6LA, v6X, v6Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.I_mul_I])

private lemma v6LA_sim : ∃ U : CMatrix Qubit Qubit, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    v6LA 1 = U * v6LA 0 * Uᴴ := by
  refine ⟨v6S, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [v6S, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [v6S, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [v6LA, v6X, v6Y, v6S, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

private lemma v6LA_not_prop (μ : ℂ) : v6LA 0 ≠ μ • v6LA 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [v6LA, v6X, v6Y] at h01 h10
  have hSum : (2 : ℂ) = 0 := by linear_combination h01 + h10
  norm_num at hSum

private lemma v6LA_same_ray_zero_offdiag (u : Qubit → ℂ) (μ : ℂ)
    (hRay : (v6LA 0).mulVec u = μ • (v6LA 1).mulVec u) : u 0 * star (u 1) = 0 := by
  have h0 := congrFun hRay 0
  have h1 := congrFun hRay 1
  simp [v6LA, v6X, v6Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  · by_cases hu1 : u 1 = 0
    · simp [hu1]
    · have hc1 : μ * Complex.I = -1 := by
        have h' : (1 + μ * Complex.I) * u 1 = 0 := by linear_combination h0
        linear_combination (mul_eq_zero.mp h').resolve_right hu1
      have hc0 : μ * Complex.I = 1 := by
        have h' : (1 - μ * Complex.I) * u 0 = 0 := by linear_combination h1
        linear_combination -(mul_eq_zero.mp h').resolve_right hu0
      have hBot : (2 : ℂ) = 0 := by linear_combination hc1 - hc0
      norm_num at hBot

private lemma v6LA_not_same_ray_A :
    ∀ (u : Qubit → Qubit → ℂ) (τ : Qubit → CMatrix Qubit Qubit),
      (∀ i, (τ i).PosSemidef) →
      v6BellMixDensity.matrix = ∑ i : Qubit, Matrix.vecMulVec (u i) (star (u i)) ⊗ₖ τ i →
      (∀ i, ∃ μ : ℂ, (v6LA 0).mulVec (u i) = μ • (v6LA 1).mulVec (u i)) → False := by
  intro u τ _ hω hSame
  have hE := congrFun (congrFun hω (0, 0)) (1, 1)
  simp only [v6BellMixDensity, v6BellMixMat, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply] at hE
  have hZero : (∑ i : Qubit, u i 0 * star (u i 1) * τ i 0 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [v6LA_same_ray_zero_offdiag (u i) μ hμ, zero_mul]
  rw [hZero] at hE
  norm_num at hE

private lemma v6LA_not_same_ray_B :
    ∀ (σ : Qubit → CMatrix Qubit Qubit) (v : Qubit → Qubit → ℂ),
      (∀ i, (σ i).PosSemidef) →
      v6BellMixDensity.matrix = ∑ i : Qubit, σ i ⊗ₖ Matrix.vecMulVec (v i) (star (v i)) →
      (∀ i, ∃ μ : ℂ, (v6LA 0).mulVec (v i) = μ • (v6LA 1).mulVec (v i)) → False := by
  intro σ v _ hω hSame
  have hE := congrFun (congrFun hω (0, 0)) (1, 1)
  simp only [v6BellMixDensity, v6BellMixMat, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply] at hE
  have hZero : (∑ i : Qubit, σ i 0 1 * (v i 0 * star (v i 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨μ, hμ⟩ := hSame i
    rw [v6LA_same_ray_zero_offdiag (v i) μ hμ, mul_zero]
  rw [hZero] at hE
  norm_num at hE

/-- Exact `(3/5, 4/5)` real rotation on `P_even` (`{|00>, |11>}`) and `0` on `P_odd`. -/
private def v6K1 : CMatrix Path Path :=
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then (3 / 5 : ℂ)
    else if p = (0, 0) ∧ q = (1, 1) then (4 / 5 : ℂ)
    else if p = (1, 1) ∧ q = (0, 0) then -(4 / 5 : ℂ)
    else if p = (1, 1) ∧ q = (1, 1) then (3 / 5 : ℂ)
    else 0

private def v6Podd : CMatrix Path Path :=
  fun p q => if p = q ∧ v6Parity p = false then 1 else 0

private def v6Shift : Equiv.Perm (Bus (Fin 3)) where
  toFun r := if r.1 = 0 then (0, r.2 + 1) else r
  invFun r := if r.1 = 0 then (0, r.2 - 1) else r
  left_inv r := by rcases r with ⟨c, b⟩; fin_cases c <;> simp
  right_inv r := by rcases r with ⟨c, b⟩; fin_cases c <;> simp

/-- Exact `24 × 24` unitary `V6` on `Bus (Fin 3)` (`M = 6`, `|B| = 3`):
- Order 0 (`c = 0`): `Z_3` circulant with `v6K1` on `(r, r)` and `v6Podd` on `(v6Shift r, r)`
- Order 1 (`c = 1`): identity `1` on `(r, r)`. -/
private def v6Circuit : Circuit (Fin 3) :=
  fun ⟨p, r⟩ ⟨q, m⟩ =>
    if r.1 = 0 ∧ m.1 = 0 then
      (if r = m then v6K1 p q else 0) + (if r = v6Shift m then v6Podd p q else 0)
    else if r = m ∧ r.1 = 1 then
      if p = q then 1 else 0
    else 0

/-- Exact `(P_even, P_odd)` invariant-subalgebra predicate defining the full unitary subgroup `G`
of `ctx_V6`: every `W ∈ G` preserves `v6Parity`, is bus-diagonal on `P_even` (`v6Parity = true`),
and acts via a single bus permutation `σ : Equiv.Perm (Bus (Fin 3))` on `P_odd` (`v6Parity = false`). -/
private def IsV6Subalgebra (W : Circuit (Fin 3)) : Prop :=
  (∀ r m p q, v6Parity p ≠ v6Parity q → W (p, r) (q, m) = 0) ∧
  (∀ r m p q, r ≠ m → v6Parity p = true → W (p, r) (q, m) = 0) ∧
  (∃ σ : Equiv.Perm (Bus (Fin 3)),
    ∀ r m p q, r ≠ σ m → v6Parity p = false → W (p, r) (q, m) = 0)

private lemma isV6Subalgebra_one : IsV6Subalgebra (1 : Circuit (Fin 3)) := by
  refine ⟨fun r m p q hpq => ?_, fun r m p q hrm _ => ?_, ⟨Equiv.refl _, fun r m p q hrm _ => ?_⟩⟩
  · simp [show p ≠ q from fun h => hpq (by rw [h])]
  · simp [hrm]
  · exact if_neg (fun h => hrm (Prod.mk.inj h).2)

private lemma isV6Subalgebra_mul {W1 W2 : Circuit (Fin 3)}
    (h1 : IsV6Subalgebra W1) (h2 : IsV6Subalgebra W2) : IsV6Subalgebra (W1 * W2) := by
  obtain ⟨h1p, h1e, σ1, h1o⟩ := h1
  obtain ⟨h2p, h2e, σ2, h2o⟩ := h2
  refine ⟨fun r m p q hpq => ?_, fun r m p q hrm hp => ?_, ⟨σ1 * σ2, fun r m p q hrm hp => ?_⟩⟩
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hpx : v6Parity p = v6Parity x
    · rw [h2p k m x q (hpx ▸ hpq), mul_zero]
    · rw [h1p r k p x hpx, zero_mul]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hpx : v6Parity p = v6Parity x
    · by_cases hrk : r = k
      · subst hrk; rw [h2e r m x q hrm (hpx ▸ hp), mul_zero]
      · rw [h1e r k p x hrk hp, zero_mul]
    · rw [h1p r k p x hpx, zero_mul]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hpx : v6Parity p = v6Parity x
    · by_cases hk : k = σ2 m
      · subst hk
        have hrne : r ≠ σ1 (σ2 m) := hrm
        rw [h1o r (σ2 m) p x hrne hp, zero_mul]
      · rw [h2o k m x q hk (hpx ▸ hp), mul_zero]
    · rw [h1p r k p x hpx, zero_mul]

private lemma isV6Subalgebra_adj {W : Circuit (Fin 3)} (hW : IsV6Subalgebra W) :
    IsV6Subalgebra Wᴴ := by
  obtain ⟨hp, he, σ, ho⟩ := hW
  refine ⟨fun r m p q hpq => ?_, fun r m p q hrm hp1 => ?_, ⟨σ⁻¹, fun r m p q hrm hp1 => ?_⟩⟩
  · simp only [Matrix.conjTranspose_apply]; rw [hp m r q p (Ne.symm hpq), star_zero]
  · simp only [Matrix.conjTranspose_apply]
    by_cases hqp : v6Parity q = true
    · rw [he m r q p hrm.symm hqp, star_zero]
    · rw [hp m r q p (by rw [hp1]; exact hqp), star_zero]
  · simp only [Matrix.conjTranspose_apply]
    by_cases hqp : v6Parity q = false
    · have hne : m ≠ σ r := fun h => hrm (by rw [h]; simp)
      rw [ho m r q p hne hqp, star_zero]
    · rw [hp m r q p (by rw [hp1]; exact hqp), star_zero]

private lemma isV6Subalgebra_D :
    IsV6Subalgebra (sharedTemporalOp (B := Fin 3) v6LA v6LA) := by
  have hPar (c : Qubit) (p q : Path) (hpq : v6Parity p ≠ v6Parity q) :
      (v6LA c ⊗ₖ v6LA c) p q = 0 := by
    rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
    fin_cases c <;> fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      first | exact (hpq rfl).elim | simp [v6LA, v6X, v6Y, Matrix.kroneckerMap_apply]
  have hDiagD (r m : Bus (Fin 3)) (p q : Path) (hrm : r ≠ m) :
      sharedTemporalOp (B := Fin 3) v6LA v6LA (p, r) (q, m) = 0 := by
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    exact Finset.sum_eq_zero fun c _ => by simp [hrm]
  refine ⟨fun r m p q hpq => ?_, fun r m p q hrm _ => hDiagD r m p q hrm,
    ⟨Equiv.refl _, fun r m p q hrm _ => hDiagD r m p q hrm⟩⟩
  by_cases hrm : r = m
  · subst hrm
    simp only [sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ => by
      have h0 := hPar c p q hpq
      simp only [Matrix.kroneckerMap_apply] at h0
      rw [h0, zero_mul]
  · exact hDiagD r m p q hrm

private lemma v6K1_unit_even : v6K1ᴴ * v6K1 = (fun p q => if p = q ∧ v6Parity p = true then 1 else 0) ∧
    v6K1 * v6K1ᴴ = (fun p q => if p = q ∧ v6Parity p = true then 1 else 0) := by
  constructor <;> (ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [v6K1, v6Parity, Matrix.mul_apply, Matrix.conjTranspose_apply, map_div₀, map_ofNat,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] <;> norm_num)

private lemma v6K1_orth_Podd : v6K1ᴴ * v6Podd = 0 ∧ v6Poddᴴ * v6K1 = 0 ∧
    v6K1 * v6Poddᴴ = 0 ∧ v6Podd * v6K1ᴴ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [v6K1, v6Podd, v6Parity, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two])

private lemma v6Podd_unit_odd : v6Poddᴴ * v6Podd = v6Podd ∧ v6Podd * v6Poddᴴ = v6Podd := by
  constructor <;> (ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [v6Podd, v6Parity, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two])

private lemma v6Circuit_block_eq (r m : Bus (Fin 3)) :
    case4Block v6Circuit r m =
      if r.1 = 0 ∧ m.1 = 0 then
        (if r = m then v6K1 else 0) + (if r = v6Shift m then v6Podd else 0)
      else if r = m ∧ r.1 = 1 then 1 else 0 := by
  ext p q
  simp only [case4Block, v6Circuit]
  by_cases h1 : r.1 = 0 ∧ m.1 = 0
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : r = m <;> by_cases h3 : r = v6Shift m
    · rw [if_pos h2, if_pos h3, if_pos h2, if_pos h3]; rfl
    · rw [if_pos h2, if_neg h3, if_pos h2, if_neg h3]; simp
    · rw [if_neg h2, if_pos h3, if_neg h2, if_pos h3]; simp
    · rw [if_neg h2, if_neg h3, if_neg h2, if_neg h3]; simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : r = m ∧ r.1 = 1
    · rw [if_pos h2, if_pos h2]; simp [Matrix.one_apply]
    · rw [if_neg h2, if_neg h2]; rfl

private lemma v6Circuit_block_00 (b1 b2 : Fin 3) :
    case4Block v6Circuit (0, b1) (0, b2) =
      (if b1 = b2 then v6K1 else 0) + (if b1 = b2 + 1 then v6Podd else 0) := by
  rw [v6Circuit_block_eq, if_pos ⟨rfl, rfl⟩]
  have h1 : (((0 : Qubit), b1) = (0, b2)) ↔ b1 = b2 := by simp
  have h2 : (((0 : Qubit), b1) = v6Shift (0, b2)) ↔ b1 = b2 + 1 := by simp [v6Shift]
  simp only [h1, h2]

private lemma v6Circuit_block_11 (b1 b2 : Fin 3) :
    case4Block v6Circuit (1, b1) (1, b2) = if b1 = b2 then 1 else 0 := by
  rw [v6Circuit_block_eq, if_neg (by simp)]
  simp

private lemma v6Circuit_block_01 (b1 b2 : Fin 3) :
    case4Block v6Circuit (0, b1) (1, b2) = 0 := by
  rw [v6Circuit_block_eq, if_neg (by simp), if_neg (by simp)]

private lemma v6Circuit_block_10 (b1 b2 : Fin 3) :
    case4Block v6Circuit (1, b1) (0, b2) = 0 := by
  rw [v6Circuit_block_eq, if_neg (by simp), if_neg (by simp)]

private lemma v6_ite_orth_mul_left (p1 p2 q1 q2 : Prop)
    [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2]
    (A B : CMatrix Path Path) (hAB : Aᴴ * B = 0) (hBA : Bᴴ * A = 0) :
    ((if p1 then A else 0) + (if q1 then B else 0))ᴴ *
    ((if p2 then A else 0) + (if q2 then B else 0)) =
    (if p1 ∧ p2 then Aᴴ * A else 0) + (if q1 ∧ q2 then Bᴴ * B else 0) := by
  by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
    simp [hp1, hp2, hq1, hq2, Matrix.add_mul, Matrix.mul_add, hAB, hBA]

private lemma v6_ite_orth_mul_right (p1 p2 q1 q2 : Prop)
    [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2]
    (A B : CMatrix Path Path) (hAB : A * Bᴴ = 0) (hBA : B * Aᴴ = 0) :
    ((if p1 then A else 0) + (if q1 then B else 0)) *
    ((if p2 then A else 0) + (if q2 then B else 0))ᴴ =
    (if p1 ∧ p2 then A * Aᴴ else 0) + (if q1 ∧ q2 then B * Bᴴ else 0) := by
  by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
    simp [hp1, hp2, hq1, hq2, Matrix.add_mul, Matrix.mul_add, hAB, hBA]

private lemma v6_ite_one_mul_left (p1 p2 : Prop) [Decidable p1] [Decidable p2] :
    (if p1 then (1 : CMatrix Path Path) else 0)ᴴ * (if p2 then 1 else 0) =
    if p1 ∧ p2 then 1 else 0 := by
  by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> simp [hp1, hp2]

private lemma v6_ite_one_mul_right (p1 p2 : Prop) [Decidable p1] [Decidable p2] :
    (if p1 then (1 : CMatrix Path Path) else 0) * (if p2 then 1 else 0)ᴴ =
    if p1 ∧ p2 then 1 else 0 := by
  by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> simp [hp1, hp2]

private lemma v6Circuit_unitary : v6Circuitᴴ * v6Circuit = 1 ∧ v6Circuit * v6Circuitᴴ = 1 := by
  have hSum (a b : Path) (m1 m2 : Bus (Fin 3)) :
      (v6Circuitᴴ * v6Circuit) (a, m1) (b, m2) =
        (∑ r : Bus (Fin 3), (case4Block v6Circuit r m1)ᴴ * case4Block v6Circuit r m2) a b := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, case4Block,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    rw [Finset.sum_comm]
  have hSumR (a b : Path) (r1 r2 : Bus (Fin 3)) :
      (v6Circuit * v6Circuitᴴ) (a, r1) (b, r2) =
        (∑ m : Bus (Fin 3), case4Block v6Circuit r1 m * (case4Block v6Circuit r2 m)ᴴ) a b := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, case4Block,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    rw [Finset.sum_comm]
  have hSum0_add : v6K1ᴴ * v6K1 + v6Poddᴴ * v6Podd = 1 := by
    rw [v6K1_unit_even.1, v6Podd_unit_odd.1]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [v6Podd, v6Parity]
  have hSum0_addR : v6K1 * v6K1ᴴ + v6Podd * v6Poddᴴ = 1 := by
    rw [v6K1_unit_even.2, v6Podd_unit_odd.2]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [v6Podd, v6Parity]
  constructor
  · ext ⟨a, m1⟩ ⟨b, m2⟩
    rw [hSum]
    have hMat : (∑ r : Bus (Fin 3), (case4Block v6Circuit r m1)ᴴ * case4Block v6Circuit r m2) =
        if m1 = m2 then (1 : CMatrix Path Path) else 0 := by
      rcases m1 with ⟨c1, b1⟩; rcases m2 with ⟨c2, b2⟩
      fin_cases c1 <;> fin_cases c2 <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [v6Circuit_block_00, v6Circuit_block_10, Matrix.conjTranspose_zero,
          Matrix.zero_mul, Finset.sum_const_zero, add_zero]
        have hEq1 : ∀ x : Fin 3,
            ((if x = b1 then v6K1 else 0) + (if x = b1 + 1 then v6Podd else 0))ᴴ *
            ((if x = b2 then v6K1 else 0) + (if x = b2 + 1 then v6Podd else 0)) =
            (if x = b1 ∧ x = b2 then v6K1ᴴ * v6K1 else 0) +
            (if x = b1 + 1 ∧ x = b2 + 1 then v6Poddᴴ * v6Podd else 0) :=
          fun x => v6_ite_orth_mul_left _ _ _ _ v6K1 v6Podd v6K1_orth_Podd.1 v6K1_orth_Podd.2.1
        simp_rw [hEq1, Finset.sum_add_distrib]
        by_cases hb : b1 = b2
        · subst hb
          simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSum0_add]
        · have hne1 : ∀ x : Fin 3, ¬ (x = b1 ∧ x = b2) := fun x h => hb (h.1.symm.trans h.2)
          have hne2 : ∀ x : Fin 3, ¬ (x = b1 + 1 ∧ x = b2 + 1) := fun x h => hb (add_right_cancel (h.1.symm.trans h.2))
          simp [hne1, hne2, hb]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [v6Circuit_block_01, v6Circuit_block_10]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [v6Circuit_block_01, v6Circuit_block_10]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [v6Circuit_block_01, v6Circuit_block_11, Matrix.conjTranspose_zero,
          Matrix.zero_mul, Finset.sum_const_zero, zero_add]
        simp_rw [v6_ite_one_mul_left]
        by_cases hb : b1 = b2
        · subst hb; simp
        · have hne : ∀ x : Fin 3, ¬ (x = b1 ∧ x = b2) := fun x h => hb (h.1.symm.trans h.2)
          simp [hne, hb]
    rw [hMat]
    by_cases h : m1 = m2 <;> simp [h, Matrix.one_apply]
  · ext ⟨a, r1⟩ ⟨b, r2⟩
    rw [hSumR]
    have hMat : (∑ m : Bus (Fin 3), case4Block v6Circuit r1 m * (case4Block v6Circuit r2 m)ᴴ) =
        if r1 = r2 then (1 : CMatrix Path Path) else 0 := by
      rcases r1 with ⟨c1, b1⟩; rcases r2 with ⟨c2, b2⟩
      fin_cases c1 <;> fin_cases c2 <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [v6Circuit_block_00, v6Circuit_block_01, Matrix.conjTranspose_zero,
          Matrix.zero_mul, Finset.sum_const_zero, add_zero]
        have hEq1 : ∀ x : Fin 3,
            ((if b1 = x then v6K1 else 0) + (if b1 = x + 1 then v6Podd else 0)) *
            ((if b2 = x then v6K1 else 0) + (if b2 = x + 1 then v6Podd else 0))ᴴ =
            (if x = b1 ∧ x = b2 then v6K1 * v6K1ᴴ else 0) +
            (if x = b1 - 1 ∧ x = b2 - 1 then v6Podd * v6Poddᴴ else 0) := by
          intro x
          have hS (y : Fin 3) : (y = x + 1) ↔ (x = y - 1) :=
            ⟨fun h => eq_sub_of_add_eq h.symm, fun h => eq_add_of_sub_eq h.symm⟩
          have hE (y : Fin 3) : (y = x) ↔ (x = y) := eq_comm
          simp only [hS, hE]
          exact v6_ite_orth_mul_right _ _ _ _ v6K1 v6Podd v6K1_orth_Podd.2.2.1 v6K1_orth_Podd.2.2.2
        simp_rw [hEq1, Finset.sum_add_distrib]
        by_cases hb : b1 = b2
        · subst hb
          simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hSum0_addR]
        · have hne1 : ∀ x : Fin 3, ¬ (x = b1 ∧ x = b2) := fun x h => hb (h.1.symm.trans h.2)
          have hne2 : ∀ x : Fin 3, ¬ (x = b1 - 1 ∧ x = b2 - 1) := fun x h => hb (sub_left_inj.mp (h.1.symm.trans h.2))
          simp [hne1, hne2, hb]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [v6Circuit_block_01, v6Circuit_block_10]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [v6Circuit_block_01, v6Circuit_block_10]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp_rw [v6Circuit_block_10, v6Circuit_block_11, Matrix.conjTranspose_zero,
          Matrix.zero_mul, Finset.sum_const_zero, zero_add]
        have hEq1 : ∀ x : Fin 3,
            (if b1 = x then (1 : CMatrix Path Path) else 0) * (if b2 = x then 1 else 0)ᴴ =
            if x = b1 ∧ x = b2 then 1 else 0 := by
          intro x
          have hE (y : Fin 3) : (y = x) ↔ (x = y) := eq_comm
          simp only [hE]
          exact v6_ite_one_mul_right _ _
        simp_rw [hEq1]
        by_cases hb : b1 = b2
        · subst hb; simp
        · have hne : ∀ x : Fin 3, ¬ (x = b1 ∧ x = b2) := fun x h => hb (h.1.symm.trans h.2)
          simp [hne, hb]
    rw [hMat]
    by_cases h : r1 = r2 <;> simp [h, Matrix.one_apply]

private lemma v6K1_eq_zero_of_parity_false (p q : Path) (hp : v6Parity p = false) :
    v6K1 p q = 0 := by
  rcases p with ⟨a1, b1⟩
  fin_cases a1 <;> fin_cases b1 <;> simp_all [v6Parity, v6K1]

private lemma v6BellMixMat_eq_zero_of_parity_ne (p q : Path) (hpq : v6Parity p ≠ v6Parity q) :
    v6BellMixMat p q = 0 := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp_all [v6Parity, v6BellMixMat]

private lemma isV6Subalgebra_v6Circuit : IsV6Subalgebra v6Circuit := by
  refine ⟨fun r m p q hpq => ?_, fun r m p q hrm hp => ?_, ⟨v6Shift, fun r m p q hrm hp => ?_⟩⟩
  · simp only [v6Circuit]
    by_cases h1 : r.1 = 0 ∧ m.1 = 0
    · rw [if_pos h1]
      have hK : v6K1 p q = 0 := by
        rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp_all [v6Parity, v6K1]
      have hP : v6Podd p q = 0 := by
        rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
        fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
          simp_all [v6Parity, v6Podd]
      simp [hK, hP]
    · rw [if_neg h1]
      by_cases h2 : r = m ∧ r.1 = 1
      · rw [if_pos h2, if_neg (fun h => hpq (by rw [h]))]
      · rw [if_neg h2]
  · simp only [v6Circuit]
    by_cases h1 : r.1 = 0 ∧ m.1 = 0
    · rw [if_pos h1, if_neg hrm, zero_add]
      have hP : v6Podd p q = 0 := by simp [v6Podd, hp]
      simp [hP]
    · rw [if_neg h1, if_neg (fun h => hrm h.1)]
  · simp only [v6Circuit]
    by_cases h1 : r.1 = 0 ∧ m.1 = 0
    · rw [if_pos h1, if_neg hrm, add_zero]
      simp [v6K1_eq_zero_of_parity_false p q hp]
    · rw [if_neg h1]
      by_cases h2 : r = m ∧ r.1 = 1
      · exfalso
        have hEq : v6Shift m = m := by
          rcases m with ⟨c, b⟩
          have hc : c = 1 := (Prod.mk.inj h2.1).1.symm.trans h2.2
          simp [v6Shift, hc]
        exact hrm (h2.1.trans hEq.symm)
      · rw [if_neg h2]

private lemma v6Subalgebra_offdiag_block_zero {W : Circuit (Fin 3)} (hW : IsV6Subalgebra W)
    (r m0 m1 : Bus (Fin 3)) (hne : m0 ≠ m1) :
    case4Block W r m0 * v6BellMixMat * (case4Block W r m1)ᴴ = 0 := by
  obtain ⟨hp, he, σ, ho⟩ := hW
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, case4Block]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hpar : v6Parity x = v6Parity y
  · cases hx : v6Parity x
    · have hy : v6Parity y = false := hpar.symm.trans hx
      by_cases hp0 : v6Parity p = false
      · by_cases hq0 : v6Parity q = false
        · by_cases hr0 : r = σ m0
          · have hr1 : r ≠ σ m1 := fun h => hne (σ.injective (hr0.symm.trans h))
            rw [ho r m1 q x hr1 hq0, star_zero, mul_zero]
          · rw [ho r m0 p y hr0 hp0, zero_mul, zero_mul]
        · rw [hp r m1 q x (by rw [hx]; exact hq0), star_zero, mul_zero]
      · rw [hp r m0 p y (by rw [hy]; exact hp0), zero_mul, zero_mul]
    · have hy : v6Parity y = true := hpar.symm.trans hx
      by_cases hp0 : v6Parity p = true
      · by_cases hq0 : v6Parity q = true
        · by_cases hr0 : r = m0
          · have hr1 : r ≠ m1 := fun h => hne (hr0.symm.trans h)
            rw [he r m1 q x hr1 hq0, star_zero, mul_zero]
          · rw [he r m0 p y hr0 hp0, zero_mul, zero_mul]
        · rw [hp r m1 q x (by rw [hx]; exact hq0), star_zero, mul_zero]
      · rw [hp r m0 p y (by rw [hy]; exact hp0), zero_mul, zero_mul]
  · rw [v6BellMixMat_eq_zero_of_parity_ne y x (Ne.symm hpar), mul_zero, zero_mul]

private lemma compressedEffect_eq_trace_case4Block (W : Circuit (Fin 3)) (r m0 m1 : Bus (Fin 3)) :
    compressedEffect v6BellMixMat W r m0 m1 =
      (case4Block W r m1 * v6BellMixMat * (case4Block W r m0)ᴴ).trace := by
  have hInner (q p : Path) :
      (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * W) (q, m0) (p, m1) =
        ∑ x : Path, star (W (x, r) (q, m0)) * W (x, r) (p, m1) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; exact Finset.sum_eq_zero fun k _ => by simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun x _ => ?_
      have hZ : (∑ y : Path, ∑ k' : Bus (Fin 3),
          star (W (y, k') (q, m0)) * ((if y = x then 1 else 0) * if r = k' ∧ r = k then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hk]
      rw [hZ, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [compressedEffect, hInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, case4Block]
  have hL : (∑ p : Path, ∑ q : Path, v6BellMixMat p q * ∑ x : Path, star (W (x, r) (q, m0)) * W (x, r) (p, m1)) =
      ∑ p : Path, ∑ q : Path, ∑ x : Path, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hR : (∑ x : Path, ∑ q : Path, (∑ p : Path, W (x, r) (p, m1) * v6BellMixMat p q) * star (W (x, r) (q, m0))) =
      ∑ x : Path, ∑ q : Path, ∑ p : Path, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]
  rw [hL, hR]
  calc (∑ p, ∑ q, ∑ x, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)))
      = ∑ p, ∑ x, ∑ q, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ x, ∑ p, ∑ q, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)) :=
        Finset.sum_comm
    _ = ∑ x, ∑ q, ∑ p, W (x, r) (p, m1) * v6BellMixMat p q * star (W (x, r) (q, m0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

private lemma compressedEffect_v6Subalgebra_offdiag {W : Circuit (Fin 3)} (hW : IsV6Subalgebra W)
    (r m0 m1 : Bus (Fin 3)) (hne : m0 ≠ m1) :
    compressedEffect v6BellMixMat W r m0 m1 = 0 := by
  rw [compressedEffect_eq_trace_case4Block, v6Subalgebra_offdiag_block_zero hW r m1 m0 hne.symm,
    Matrix.trace_zero]

private lemma v6K1_trace : (v6K1 * v6BellMixMat * v6K1ᴴ).trace = (2 : ℂ)⁻¹ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, v6K1, v6BellMixMat]
  norm_num

private lemma v6Podd_trace : (v6Podd * v6BellMixMat * v6Poddᴴ).trace = (2 : ℂ)⁻¹ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, v6Podd, v6Parity,
    v6BellMixMat]
  norm_num

private lemma v6One_trace :
    ((1 : CMatrix Path Path) * v6BellMixMat * (1 : CMatrix Path Path)ᴴ).trace = 1 := by
  simpa using v6BellMixDensity.trace_one

private lemma compressedEffect_v6Circuit_diag (r m : Bus (Fin 3)) :
    compressedEffect v6BellMixMat v6Circuit r m m =
      if r.1 = 0 ∧ m.1 = 0 then
        (if r = m then (2 : ℂ)⁻¹ else 0) + (if r = v6Shift m then (2 : ℂ)⁻¹ else 0)
      else if r = m ∧ r.1 = 1 then 1 else 0 := by
  rw [compressedEffect_eq_trace_case4Block, v6Circuit_block_eq]
  by_cases h1 : r.1 = 0 ∧ m.1 = 0
  · rw [if_pos h1, if_pos h1]
    have hShiftNe : m ≠ v6Shift m := by
      rcases m with ⟨cm, bm⟩
      have hcm : cm = 0 := h1.2
      subst hcm
      intro hEq
      have hb : bm = bm + 1 := (Prod.mk.inj hEq).2
      fin_cases bm <;> simp at hb
    by_cases hrm : r = m
    · have hne : r ≠ v6Shift m := hrm ▸ hShiftNe
      rw [if_pos hrm, if_neg hne, if_pos hrm, if_neg hne, add_zero, add_zero, v6K1_trace]
    · by_cases hrs : r = v6Shift m
      · rw [if_neg hrm, if_pos hrs, if_neg hrm, if_pos hrs, zero_add, zero_add, v6Podd_trace]
      · rw [if_neg hrm, if_neg hrs, if_neg hrm, if_neg hrs, add_zero, add_zero,
          Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : r = m ∧ r.1 = 1
    · rw [if_pos h2, if_pos h2, v6One_trace]
    · rw [if_neg h2, if_neg h2, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

private lemma v6_kernel_diag_eq_zero (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))
    (hKer : InQuantumShadowKernel v6BellMixMat v6Circuit X) (j : Bus (Fin 3)) :
    X j j = 0 := by
  have hTrD (r : Bus (Fin 3)) :
      (∑ m : Bus (Fin 3), compressedEffect v6BellMixMat v6Circuit r m m * X m m) = 0 := by
    have h0 := hKer.1 r
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at h0
    have hEq : (∑ m : Bus (Fin 3), ∑ k : Bus (Fin 3),
        compressedEffect v6BellMixMat v6Circuit r m k * X k m) =
        ∑ m : Bus (Fin 3), compressedEffect v6BellMixMat v6Circuit r m m * X m m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · intro k _ hkm; rw [compressedEffect_v6Subalgebra_offdiag isV6Subalgebra_v6Circuit r m k hkm.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hEq] at h0
  rcases j with ⟨cj, bj⟩
  fin_cases cj
  · have h0 : X (0, 0) (0, 0) + X (0, 2) (0, 2) = 0 := by
      have h := hTrD (0, 0)
      simp_rw [compressedEffect_v6Circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, v6Shift] at h
      linear_combination (2 : ℂ) * h
    have h1 : X (0, 1) (0, 1) + X (0, 0) (0, 0) = 0 := by
      have h := hTrD (0, 1)
      simp_rw [compressedEffect_v6Circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, v6Shift] at h
      linear_combination (2 : ℂ) * h
    have h2 : X (0, 2) (0, 2) + X (0, 1) (0, 1) = 0 := by
      have h := hTrD (0, 2)
      simp_rw [compressedEffect_v6Circuit_diag] at h
      rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      simp [Fin.sum_univ_three, v6Shift] at h
      linear_combination (2 : ℂ) * h
    fin_cases bj
    · change X (0, 0) (0, 0) = 0; linear_combination (2 : ℂ)⁻¹ * (h0 + h1 - h2)
    · change X (0, 1) (0, 1) = 0; linear_combination (2 : ℂ)⁻¹ * (h1 + h2 - h0)
    · change X (0, 2) (0, 2) = 0; linear_combination (2 : ℂ)⁻¹ * (h2 + h0 - h1)
  · have h := hTrD (1, bj)
    simp_rw [compressedEffect_v6Circuit_diag] at h
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    fin_cases bj <;> simpa [Fin.sum_univ_three] using h

private lemma v6Subalgebra_hAnn (W : Circuit (Fin 3)) (hW : IsV6Subalgebra W)
    (X : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))
    (hKer : InQuantumShadowKernel v6BellMixMat v6Circuit X) :
    partialTraceRight (W * (v6BellMixMat ⊗ₖ X) * Wᴴ) = 0 ∧
    (∀ j : Bus (Fin 3), Matrix.trace (compressedEffect v6BellMixMat W j * X) = 0) := by
  have hDiag0 := v6_kernel_diag_eq_zero X hKer
  constructor
  · ext a b
    simp only [partialTraceRight, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hSwap :
        (∑ x : Path, ∑ m1 : Bus (Fin 3),
          (∑ y : Path, ∑ m0 : Bus (Fin 3),
            W (a, r) (y, m0) * (v6BellMixMat y x * X m0 m1)) *
          star (W (b, r) (x, m1))) =
        ∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3),
          X m0 m1 * (case4Block W r m0 * v6BellMixMat * (case4Block W r m1)ᴴ) a b := by
      have hL :
          (∑ x : Path, ∑ m1 : Bus (Fin 3),
            (∑ y : Path, ∑ m0 : Bus (Fin 3),
              W (a, r) (y, m0) * (v6BellMixMat y x * X m0 m1)) *
            star (W (b, r) (x, m1))) =
          ∑ x : Path, ∑ m1 : Bus (Fin 3), ∑ y : Path, ∑ m0 : Bus (Fin 3),
            X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m1 _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m0 _ => by ring
      have hR :
          (∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3),
            X m0 m1 * (case4Block W r m0 * v6BellMixMat * (case4Block W r m1)ᴴ) a b) =
          ∑ m0 : Bus (Fin 3), ∑ m1 : Bus (Fin 3), ∑ x : Path, ∑ y : Path,
            X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) := by
        refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, case4Block,
          Finset.mul_sum, Finset.sum_mul]
      rw [hL, hR]
      calc (∑ x, ∑ m1, ∑ y, ∑ m0,
              X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))))
          = ∑ x, ∑ m1, ∑ m0, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m1 _ => Finset.sum_comm
        _ = ∑ x, ∑ m0, ∑ m1, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ m0, ∑ x, ∑ m1, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_comm
        _ = ∑ m0, ∑ m1, ∑ x, ∑ y,
              X m0 m1 * (W (a, r) (y, m0) * v6BellMixMat y x * star (W (b, r) (x, m1))) :=
            Finset.sum_congr rfl fun m0 _ => Finset.sum_comm
    rw [hSwap]
    refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ => ?_
    by_cases hEq : m0 = m1
    · subst hEq; rw [hDiag0 m0, zero_mul]
    · rw [v6Subalgebra_offdiag_block_zero hW r m0 m1 hEq, Matrix.zero_apply, mul_zero]
  · intro j
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m0 _ => Finset.sum_eq_zero fun m1 _ => ?_
    by_cases hEq : m0 = m1
    · subst hEq; rw [hDiag0 m0, mul_zero]
    · rw [compressedEffect_v6Subalgebra_offdiag hW j m0 m1 hEq, zero_mul]

private lemma v6D_unitary :
    (sharedTemporalOp (B := Fin 3) v6LA v6LA)ᴴ * sharedTemporalOp (B := Fin 3) v6LA v6LA = 1 ∧
    sharedTemporalOp (B := Fin 3) v6LA v6LA * (sharedTemporalOp (B := Fin 3) v6LA v6LA)ᴴ = 1 := by
  let D := sharedTemporalOp (B := Fin 3) v6LA v6LA
  have hEntry (p q : Path) (r m : Bus (Fin 3)) :
      D (p, r) (q, m) = if r = m then (v6LA r.1 ⊗ₖ v6LA r.1) p q else 0 := by
    simp only [D, sharedTemporalOp, Matrix.sum_apply, Matrix.kroneckerMap_apply, orderProj,
      Matrix.diagonal_apply]
    by_cases hrm : r = m
    · subst hrm
      rw [Finset.sum_eq_single r.1]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hrm]
  have hKronU (c : Qubit) :
      (v6LA c ⊗ₖ v6LA c)ᴴ * (v6LA c ⊗ₖ v6LA c) = 1 ∧
      (v6LA c ⊗ₖ v6LA c) * (v6LA c ⊗ₖ v6LA c)ᴴ = 1 := by
    have hU := v6LA_unit c
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.1, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU.2, Matrix.one_kronecker_one]
  change Dᴴ * D = 1 ∧ D * Dᴴ = 1
  constructor
  · ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3)), hEntry]
    by_cases hrm : r = m
    · subst hrm
      have h1 : (∑ x : Path, ∑ k : Bus (Fin 3),
          star (if k = r then (v6LA k.1 ⊗ₖ v6LA k.1) x p else 0) *
          (if k = r then (v6LA k.1 ⊗ₖ v6LA k.1) x q else 0)) =
          ((v6LA r.1 ⊗ₖ v6LA r.1)ᴴ * (v6LA r.1 ⊗ₖ v6LA r.1)) p q := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, (hKronU r.1).1]
      simp [Matrix.one_apply]
    · have h0 : (∑ x : Path, ∑ k : Bus (Fin 3),
          star (if k = r then (v6LA k.1 ⊗ₖ v6LA k.1) x p else 0) *
          (if k = m then (v6LA k.1 ⊗ₖ v6LA k.1) x q else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hkr : k = r
        · subst hkr; simp [hrm]
        · simp [hkr]
      rw [h0]; simp [hrm]
  · ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3)), hEntry]
    by_cases hrm : r = m
    · subst hrm
      have h1 : (∑ x : Path, ∑ k : Bus (Fin 3),
          (if r = k then (v6LA r.1 ⊗ₖ v6LA r.1) p x else 0) *
          star (if r = k then (v6LA r.1 ⊗ₖ v6LA r.1) q x else 0)) =
          ((v6LA r.1 ⊗ₖ v6LA r.1) * (v6LA r.1 ⊗ₖ v6LA r.1)ᴴ) p q := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, (hKronU r.1).2]
      simp [Matrix.one_apply]
    · have h0 : (∑ x : Path, ∑ k : Bus (Fin 3),
          (if r = k then (v6LA r.1 ⊗ₖ v6LA r.1) p x else 0) *
          star (if m = k then (v6LA m.1 ⊗ₖ v6LA m.1) q x else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases hkr : r = k
        · subst hkr; simp [Ne.symm hrm]
        · simp [hkr]
      rw [h0]; simp [hrm]

/-- **Literal Full `QuantumContext (Fin 3)` Countermodel `ctx_V6`:**
Satisfies EVERY field of `structure QuantumContext (Fin 3)` — including explicit 4-term `hSep`,
unitarily similar non-commuting clocks `LA 0 = LB 0 = X`, `LA 1 = LB 1 = Y`, `UA = UB = diag(1, i)`,
`hTO_not_prop`, `hTO_not_same_ray_A`, `hTO_not_same_ray_B`, and full unitary subgroup `G` closure
under `1, *, ᴴ` with full `hAnn` — while realizing a strictly NPT support-2 column! -/
def ctx_V6 : QuantumContext (Fin 3) where
  ω := v6BellMixDensity
  hSep := v6BellMix_separable
  LA := v6LA
  LB := v6LA
  hLA_unit := v6LA_unit
  hLB_unit := v6LA_unit
  hLA_sim := v6LA_sim
  hLB_sim := v6LA_sim
  hTO_not_prop := ⟨v6LA_not_prop, v6LA_not_prop⟩
  hTO_not_same_ray_A := v6LA_not_same_ray_A
  hTO_not_same_ray_B := v6LA_not_same_ray_B
  G := {W : Circuit (Fin 3) | (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧ IsV6Subalgebra W}
  hG_unit := fun _ hW => hW.1
  hG_one := ⟨⟨by simp, by simp⟩, isV6Subalgebra_one⟩
  hG_mul := fun W1 h1 W2 h2 =>
    ⟨⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1ᴴ, h1.1.1,
            Matrix.one_mul, h2.1.1],
      by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W2, h2.1.2,
            Matrix.one_mul, h1.1.2]⟩,
     isV6Subalgebra_mul h1.2 h2.2⟩
  hG_adj := fun W hW => ⟨⟨by simpa using hW.1.2, by simpa using hW.1.1⟩, isV6Subalgebra_adj hW.2⟩
  hD_mem := ⟨v6D_unitary, isV6Subalgebra_D⟩
  T := v6Circuit
  hT_mem := ⟨v6Circuit_unitary, isV6Subalgebra_v6Circuit⟩
  hAnn := fun W hW X hKer => v6Subalgebra_hAnn W hW.2 X hKer

theorem ctx_V6_isDiagonalB1 : IsDiagonalB1 ctx_V6 :=
  (isDiagonalB1_iff_effects_diag ctx_V6).mpr fun k i j hij =>
    compressedEffect_v6Subalgebra_offdiag isV6Subalgebra_v6Circuit k i j hij

theorem ctx_V6_equator : EquatorA ctx_V6.ω.matrix ∧ EquatorB ctx_V6.ω.matrix := by
  constructor
  · intro b1 b2
    fin_cases b1 <;> fin_cases b2 <;> simp [ctx_V6, v6BellMixDensity, v6BellMixMat]
  · intro a1 a2
    fin_cases a1 <;> fin_cases a2 <;> simp [ctx_V6, v6BellMixDensity, v6BellMixMat]

theorem ctx_V6_finrank_sliceSubspaceA :
    Module.finrank ℂ (sliceSubspaceA ctx_V6.ω.matrix) = 3 := by
  let b : Fin 3 → CMatrix Qubit Qubit := ![(1 : CMatrix Qubit Qubit), v6X, v6Y]
  have hLinInd : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp [Fin.sum_univ_three, b, v6X, v6Y] at h00 h01 h10
    have hc0 : c 0 = 0 := h00
    have hc1 : c 1 = 0 := by linear_combination (2 : ℂ)⁻¹ * (h01 + h10)
    have hc2 : c 2 = 0 := by
      have hI : Complex.I * c 2 = 0 := by linear_combination (2 : ℂ)⁻¹ * (h10 - h01)
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    intro i; fin_cases i <;> assumption
  have hRange : sliceSubspaceA ctx_V6.ω.matrix = Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · rintro _ ⟨O, rfl⟩
      have hDecomp : sliceALinear ctx_V6.ω.matrix O =
          ((O 0 0 + O 1 1) / 4) • b 0 +
          ((3 / 16 : ℂ) * (O 0 1 + O 1 0)) • b 1 +
          ((Complex.I / 16 : ℂ) * (O 0 1 - O 1 0)) • b 2 := by
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          (simp [sliceALinear, sliceA, ctx_V6, v6BellMixDensity, v6BellMixMat, b, v6X, v6Y,
            Fin.sum_univ_two]; ring_nf; try rw [Complex.I_sq]; ring)
      rw [hDecomp]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨(2 : ℂ) • (1 : CMatrix Qubit Qubit), ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          simp [sliceALinear, sliceA, ctx_V6, v6BellMixDensity, v6BellMixMat, Fin.sum_univ_two, b] <;>
          norm_num
      · refine ⟨(8 / 3 : ℂ) • v6X, ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          simp [sliceALinear, sliceA, ctx_V6, v6BellMixDensity, v6BellMixMat, Fin.sum_univ_two, b, v6X] <;>
          norm_num
      · refine ⟨(8 : ℂ) • v6Y, ?_⟩
        ext a1 a2
        fin_cases a1 <;> fin_cases a2 <;>
          simp [sliceALinear, sliceA, ctx_V6, v6BellMixDensity, v6BellMixMat, Fin.sum_univ_two, b, v6Y] <;>
          ring
  rw [hRange, finrank_span_eq_card hLinInd, Fintype.card_fin]

theorem ctx_V6_suppCard_00 : case4SuppCard ctx_V6.T (0, 0) = 2 := by
  have hFilt : (Finset.univ.filter fun r : Bus (Fin 3) => case4Block ctx_V6.T r (0, 0) ≠ 0) =
      {(0, 0), (0, 1)} := by
    ext ⟨c, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hNe
      fin_cases c <;> fin_cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exfalso; apply hNe
        change case4Block v6Circuit (0, 2) (0, 0) = 0
        rw [v6Circuit_block_00]; simp
      · exfalso; apply hNe; exact v6Circuit_block_10 0 0
      · exfalso; apply hNe; exact v6Circuit_block_10 1 0
      · exfalso; apply hNe; exact v6Circuit_block_10 2 0
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · intro h0
        change case4Block v6Circuit (0, 0) (0, 0) = 0 at h0
        rw [v6Circuit_block_00] at h0
        have hE := congrFun (congrFun h0 (0, 0)) (0, 0)
        simp [v6K1] at hE
      · intro h0
        change case4Block v6Circuit (0, 1) (0, 0) = 0 at h0
        rw [v6Circuit_block_00] at h0
        have hE := congrFun (congrFun h0 (0, 1)) (0, 1)
        simp [v6Podd, v6Parity] at hE
  unfold case4SuppCard
  rw [hFilt, Finset.card_pair (by decide)]

theorem ctx_V6_exact_reached_comparison :
    ctx_V6.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1)) * ctx_V6.T *
      (ctx_V6.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) =
    ctx_V6.ω.matrix ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1) := by
  let Zord : CMatrix (Bus (Fin 3)) (Bus (Fin 3)) := orderProj (B := Fin 3) 0 - orderProj 1
  have hZentry (r m : Bus (Fin 3)) :
      Zord r m = if r = m then (if r.1 = 0 then (1 : ℂ) else -1) else 0 := by
    simp only [Zord, Matrix.sub_apply, orderProj, Matrix.diagonal_apply]
    by_cases hrm : r = m
    · subst hrm; rcases r with ⟨c, b⟩; fin_cases c <;> simp
    · simp [hrm]
  have hComm : ((1 : CMatrix Path Path) ⊗ₖ Zord) * v6Circuit =
      v6Circuit * ((1 : CMatrix Path Path) ⊗ₖ Zord) := by
    ext ⟨p, r⟩ ⟨q, m⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hZentry,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus (Fin 3))]
    have hL : (∑ x : Path, ∑ k : Bus (Fin 3),
        (if p = x then (1 : ℂ) else 0) * (if r = k then (if r.1 = 0 then 1 else -1) else 0) *
          v6Circuit (x, k) (q, m)) =
        (if r.1 = 0 then (1 : ℂ) else -1) * v6Circuit (p, r) (q, m) := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : (∑ x : Path, ∑ k : Bus (Fin 3),
        v6Circuit (p, r) (x, k) *
          ((if x = q then (1 : ℂ) else 0) * (if k = m then (if k.1 = 0 then 1 else -1) else 0))) =
        v6Circuit (p, r) (q, m) * (if m.1 = 0 then (1 : ℂ) else -1) := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL, hR]
    by_cases hOrd : r.1 = m.1
    · rw [hOrd, mul_comm]
    · have hV0 : v6Circuit (p, r) (q, m) = 0 := by
        simp only [v6Circuit]
        have h1 : ¬ (r.1 = 0 ∧ m.1 = 0) := fun h => hOrd (h.1.trans h.2.symm)
        have h2 : ¬ (r = m ∧ r.1 = 1) := fun h => hOrd (congrArg Prod.fst h.1)
        simp only [h1, h2, ↓reduceIte]
      rw [hV0, mul_zero, zero_mul]
  change v6Circuitᴴ * ((1 : CMatrix Path Path) ⊗ₖ Zord) * v6Circuit *
    (v6BellMixMat ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) = v6BellMixMat ⊗ₖ Zord
  calc v6Circuitᴴ * ((1 : CMatrix Path Path) ⊗ₖ Zord) * v6Circuit * (v6BellMixMat ⊗ₖ 1)
      = v6Circuitᴴ * (((1 : CMatrix Path Path) ⊗ₖ Zord) * v6Circuit) * (v6BellMixMat ⊗ₖ 1) := by
        simp only [Matrix.mul_assoc]
    _ = v6Circuitᴴ * (v6Circuit * ((1 : CMatrix Path Path) ⊗ₖ Zord)) * (v6BellMixMat ⊗ₖ 1) := by
        rw [hComm]
    _ = (v6Circuitᴴ * v6Circuit) * ((1 : CMatrix Path Path) ⊗ₖ Zord) * (v6BellMixMat ⊗ₖ 1) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : CMatrix Path Path) ⊗ₖ Zord) * (v6BellMixMat ⊗ₖ 1) := by
        rw [v6Circuit_unitary.1, Matrix.one_mul]
    _ = v6BellMixMat ⊗ₖ Zord := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem ctx_V6_col00_not_ppt :
    ¬ (Classification.partialTranspose (partialTraceRight
        (ctx_V6.T * (ctx_V6.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx_V6.Tᴴ))).PosSemidef := by
  intro hPSD
  let M : CMatrix Path Path :=
    partialTraceRight (ctx_V6.T * (ctx_V6.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx_V6.Tᴴ)
  have hM_eq : M = v6K1 * v6BellMixMat * v6K1ᴴ + v6Podd * v6BellMixMat * v6Poddᴴ := by
    have hSum : M = ∑ r : Bus (Fin 3),
        case4Block v6Circuit r (0, 0) * v6BellMixMat * (case4Block v6Circuit r (0, 0))ᴴ := by
      dsimp only [M, ctx_V6, v6BellMixDensity]
      exact case4_offdiag_eq_sum_blocks_m v6Circuit v6BellMixMat (0, 0) (0, 0)
    rw [hSum, ← Finset.sum_subset (Finset.subset_univ ({(0, 0), (0, 1)} : Finset (Bus (Fin 3)))),
      Finset.sum_pair (by decide)]
    · have hB0 : case4Block v6Circuit (0, 0) (0, 0) = v6K1 := by
        rw [v6Circuit_block_00]; simp
      have hB1 : case4Block v6Circuit (0, 1) (0, 0) = v6Podd := by
        rw [v6Circuit_block_00]; simp
      rw [hB0, hB1]
    · intro ⟨c, b⟩ _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hr
      have hBlk0 : case4Block v6Circuit (c, b) (0, 0) = 0 := by
        fin_cases c <;> fin_cases b
        · exact (hr.1 ⟨rfl, rfl⟩).elim
        · exact (hr.2 ⟨rfl, rfl⟩).elim
        · change case4Block v6Circuit (0, 2) (0, 0) = 0; rw [v6Circuit_block_00]; simp
        · exact v6Circuit_block_10 0 0
        · exact v6Circuit_block_10 1 0
        · exact v6Circuit_block_10 2 0
      rw [hBlk0, Matrix.zero_mul, Matrix.zero_mul]
  let v : Path → ℂ := fun p => if p = (0, 0) then (-1 : ℂ) else if p = (1, 1) then 2 else 0
  have hNonneg := hPSD.dotProduct_mulVec_nonneg v
  change 0 ≤ star v ⬝ᵥ (Classification.partialTranspose M).mulVec v at hNonneg
  have hQF : star v ⬝ᵥ (Classification.partialTranspose M).mulVec v =
      M (0, 0) (0, 0) + 4 * M (1, 1) (1, 1) - 2 * M (0, 1) (1, 0) - 2 * M (1, 0) (0, 1) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Classification.partialTranspose,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two, v]
    norm_num
    ring
  have hM00 : M (0, 0) (0, 0) = 37 / 100 := by
    rw [hM_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      v6K1, v6Podd, v6Parity, v6BellMixMat]
    norm_num
  have hM11 : M (1, 1) (1, 1) = 13 / 100 := by
    rw [hM_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      v6K1, v6Podd, v6Parity, v6BellMixMat]
    norm_num
  have hM01 : M (0, 1) (1, 0) = 1 / 4 := by
    rw [hM_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      v6K1, v6Podd, v6Parity, v6BellMixMat]
    norm_num
  have hM10 : M (1, 0) (0, 1) = 1 / 4 := by
    rw [hM_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two,
      v6K1, v6Podd, v6Parity, v6BellMixMat]
    norm_num
  have hEval : star v ⬝ᵥ (Classification.partialTranspose M).mulVec v = ((-11 / 100 : ℝ) : ℂ) := by
    rw [hQF, hM00, hM11, hM01, hM10]
    norm_num
  rw [hEval, Complex.nonneg_iff, Complex.ofReal_re] at hNonneg
  norm_num at hNonneg

/-- **HEADLINE MACHINE-CHECKED FULL-`QuantumContext (Fin 3)` WORD-INDEPENDENT IMPOSSIBILITY THEOREM:**
Exhibits an explicit `ctx : QuantumContext (Fin 3)` satisfying EVERY field of `QuantumContext (Fin 3)`,
`IsDiagonalB1 ctx`, `Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3`, `EquatorA ctx.ω.matrix`,
`EquatorB ctx.ω.matrix`, `case4SuppCard ctx.T (0, 0) = 2`, AND the exact `24 × 24` matrix reached
comparison `ctx.Tᴴ * (1 ⊗ₖ (orderProj 0 - orderProj 1)) * ctx.T * (ctx.ω.matrix ⊗ₖ 1) = ctx.ω.matrix ⊗ₖ (orderProj 0 - orderProj 1)`,
yet column `(0, 0)` is **STRICTLY NPT** (`-11/100 < 0` on test vector `(-1, 0, 0, 2)`).

Permanently proves in Lean 4 that NO word-independent proof omitting `ctx.T = localCircuit word`
and `hGenA`/`hGenB` can ever discharge `hC1` (`Case4Cell_C1_SUPP2_COL`)! -/
theorem case4_word_independent_supp2_npt_countermodel :
    ∃ ctx : QuantumContext (Fin 3),
      IsDiagonalB1 ctx ∧
      Module.finrank ℂ (sliceSubspaceA ctx.ω.matrix) = 3 ∧
      EquatorA ctx.ω.matrix ∧
      EquatorB ctx.ω.matrix ∧
      case4SuppCard ctx.T (0, 0) = 2 ∧
      ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1)) * ctx.T *
        (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Bus (Fin 3)) (Bus (Fin 3)))) =
        ctx.ω.matrix ⊗ₖ (orderProj (B := Fin 3) 0 - orderProj 1) ∧
      ¬ (Classification.partialTranspose (partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit (0, 0) (0, 0)) * ctx.Tᴴ))).PosSemidef :=
  ⟨ctx_V6, ctx_V6_isDiagonalB1, ctx_V6_finrank_sliceSubspaceA, ctx_V6_equator.1,
   ctx_V6_equator.2, ctx_V6_suppCard_00, ctx_V6_exact_reached_comparison, ctx_V6_col00_not_ppt⟩

end Case4WordIndependentV6Countermodel

end SixBirdsQGGR.Verdict
