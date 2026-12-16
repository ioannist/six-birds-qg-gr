import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3Ray2

/-!
# Cell-1 (`dim ker(ω) ≤ 1`) `ColRayB2` Step Preservation Under `localLiftA g`

Strictly additive child module importing `HeadlineShadowGQuantumB1TypeIIRankGe3Ray2`.
ZERO edits to any frozen Lean file or frozen overlay.

Proves **Section 5 (`colRayB2_stepA`)**:
Every `ColRayB2 W m` column transitions under `localLiftA g` to
`ColRayB2 (localLiftA g * W) m ∨ ColRayAB4 (localLiftA g * W) m`:
- Both `MonoA` → `ColRayB2`
- Mixed `MonoA` + `PairA` → `False` via frozen `#226` `typeII_rayB2_mix_false_of_det`
- Shared `PairA` → `False` via `rayB2_pairA_adj_matter_false`
- Both Disjoint `PairA` → `ColRayAB4` via `L6-Master` (`L_0` inner-product law + Choi rank-2 span + `mA` 4-equation trichotomy).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB1R12 ChunkR2TypeIIStep1
open ChunkR2TypeIIBlocks ChunkR2TypeIIFreeBase ChunkR2TypeIIFreeStep12
open HeadlineShadowGQuantumB1R12TypeII
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

section B1TypeIIRankGe3RayB2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Part 5A: Pure `2×2` Linear-Algebra Helpers for `L6-Master` -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For ANY nonzero traceless `2×2` matrix `A`, `A * Aᴴ + Aᴴ * A = c • 1` with `c ≠ 0`;
hence `C * A = 0 ∧ C * Aᴴ = 0 → C = 0`! -/
lemma mul_eq_zero_of_traceless_ne_zero {A C : CMatrix Qubit Qubit}
    (hTr : Matrix.trace A = 0) (hAne : A ≠ 0) (hCA : C * A = 0) (hCAH : C * Aᴴ = 0) :
    C = 0 := by
  have hDiag : A 1 1 = -A 0 0 := by
    have h := hTr; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    linear_combination h
  let s : ℝ := 2 * ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2
  have hs_pos : 0 < s := by
    by_contra hLe; push_neg at hLe
    have h00 : A 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖]))
    have h01 : A 0 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖]))
    have h10 : A 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖, sq_nonneg ‖A 1 0‖]))
    have h11 : A 1 1 = 0 := by rw [hDiag, h00, neg_zero]
    apply hAne; ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;> assumption
  have hMulStar : ∀ z : ℂ, z * star z = ((‖z‖ : ℂ) ^ 2) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hSum : A * Aᴴ + Aᴴ * A = (s : ℂ) • (1 : CMatrix Qubit Qubit) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simp only [ite_true, mul_one, s]; push_cast
      rw [← hMulStar (A 0 0), ← hMulStar (A 0 1), ← hMulStar (A 1 0)]; ring
    · simp only [show (0 : Qubit) ≠ 1 by decide, ite_false, mul_zero, hDiag, star_neg]; ring
    · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, mul_zero, hDiag, star_neg]; ring
    · simp only [ite_true, mul_one, s, hDiag, star_neg]; push_cast
      rw [← hMulStar (A 0 0), ← hMulStar (A 0 1), ← hMulStar (A 1 0)]; ring
  have hCS : (s : ℂ) • C = 0 := by
    calc (s : ℂ) • C = C * ((s : ℂ) • (1 : CMatrix Qubit Qubit)) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = C * (A * Aᴴ + Aᴴ * A) := by rw [hSum]
      _ = (C * A) * Aᴴ + (C * Aᴴ) * A := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hCA, hCAH, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  exact (smul_eq_zero.mp hCS).resolve_left (Complex.ofReal_ne_zero.mpr hs_pos.ne')

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Unitarity of `uYMat`. -/
lemma uYMat_unitary : uYMatᴴ * uYMat = 1 ∧ uYMat * uYMatᴴ = 1 := by
  have hL : uYMatᴴ * uYMat = 1 := by
    ext s1 s2
    simpa [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using uY_orth s1 s2
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- `uYMatᴴ * |uY t⟩⟨uY (1-t)| * uYMat = matUnit t (1-t)`. -/
lemma uYMat_conj_nilp (t : Qubit) :
    uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat = matUnit t (1 - t) := by
  ext s1 s2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    uYMat, matUnit, Pi.star_apply]
  have hFac :
      (∑ b2 : Qubit, (∑ b1 : Qubit, star (uY s1 b1) * (uY t b1 * star (uY (1 - t) b2))) * uY s2 b2) =
      (∑ b1 : Qubit, star (uY s1 b1) * uY t b1) * (∑ b2 : Qubit, star (uY (1 - t) b2) * uY s2 b2) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hFac, uY_orth s1 t, uY_orth (1 - t) s2]
  by_cases h1 : s1 = t <;> by_cases h2 : s2 = 1 - t
  · rw [if_pos h1, if_pos h2.symm, if_pos ⟨h1, h2⟩, one_mul]
  · rw [if_neg (Ne.symm h2), mul_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- `pauliOp 2` conjugates `|uY t⟩⟨uY (1-t)|` to `-|uY t⟩⟨uY (1-t)|`. -/
lemma pauliY_conj_uY_nilp (t : Qubit) :
    (pauliOp 2)ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * pauliOp 2 =
      -Matrix.vecMulVec (uY t) (star (uY (1 - t))) := by
  have hY : pauliOp 2 = uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ := by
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
  obtain ⟨hUL, hUR⟩ := uYMat_unitary
  have hD : Matrix.diagonal ![(1 : ℂ), -1] * matUnit t (1 - t) * Matrix.diagonal ![(1 : ℂ), -1] =
      -matUnit t (1 - t) := by
    ext i j; rcases qubit_cases t with rfl | rfl <;> rcases qubit_cases i with rfl | rfl <;>
      rcases qubit_cases j with rfl | rfl <;> simp [matUnit, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : Matrix.vecMulVec (uY t) (star (uY (1 - t))) = uYMat * matUnit t (1 - t) * uYMatᴴ := by
    rw [← uYMat_conj_nilp t]
    calc Matrix.vecMulVec (uY t) (star (uY (1 - t)))
        = (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * (uYMat * uYMatᴴ) := by
            rw [hUR, Matrix.one_mul, Matrix.mul_one]
      _ = uYMat * (uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat) * uYMatᴴ := by
            simp only [Matrix.mul_assoc]
  have hY_herm : (pauliOp 2)ᴴ = pauliOp 2 := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [pauliOp, pauliY, Matrix.conjTranspose_apply]
  rw [hY_herm, hY, hE]
  calc uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ * (uYMat * matUnit t (1 - t) * uYMatᴴ) *
          (uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ)
      = uYMat * Matrix.diagonal ![(1 : ℂ), -1] * (uYMatᴴ * uYMat) * matUnit t (1 - t) *
          (uYMatᴴ * uYMat) * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ := by simp only [Matrix.mul_assoc]
    _ = uYMat * (Matrix.diagonal ![(1 : ℂ), -1] * matUnit t (1 - t) * Matrix.diagonal ![(1 : ℂ), -1]) * uYMatᴴ := by
          rw [hUL]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = uYMat * (-matUnit t (1 - t)) * uYMatᴴ := by rw [hD]
    _ = -(uYMat * matUnit t (1 - t) * uYMatᴴ) := by rw [Matrix.mul_neg, Matrix.neg_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Choi Rank-2 Span Lemma (`choi_span_of_rank2_eq`):**
If `U0, Q0, Q1, Q0', Q1' ∈ U(2)`, `U0 ∉ ℂ · I_2`, `d0, d1, d0', d1' ≠ 0`, and for ALL `X ∈ M_2(ℂ)`:
`d0 • X - d1 • (U0ᴴ * X * U0) + (d0' • (Q0ᴴ * X * Q0') - d1' • (Q1ᴴ * X * Q1')) = 0`,
then BOTH `Q0` AND `Q1` lie in `span_ℂ {1, U0}`! -/
lemma choi_span_of_rank2_eq
    {d0 d1 d0' d1' : ℂ} (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) (hd0' : d0' ≠ 0) (hd1' : d1' ≠ 0)
    {U0 Q0 Q1 Q0' Q1' : CMatrix Qubit Qubit}
    (hU0L : U0ᴴ * U0 = 1) (hQ0'L : Q0'ᴴ * Q0' = 1) (hQ1'L : Q1'ᴴ * Q1' = 1)
    (hNotScal : ∀ γ : ℂ, U0 ≠ γ • (1 : CMatrix Qubit Qubit))
    (hSuper : ∀ X : CMatrix Qubit Qubit,
      d0 • X - d1 • (U0ᴴ * X * U0) + (d0' • (Q0ᴴ * X * Q0') - d1' • (Q1ᴴ * X * Q1')) = 0) :
    (∃ a0 b0 : ℂ, Q0 = a0 • (1 : CMatrix Qubit Qubit) + b0 • U0) ∧
    (∃ a1 b1 : ℂ, Q1 = a1 • (1 : CMatrix Qubit Qubit) + b1 • U0) := by
  -- Extract entrywise Choi identity on `i, p, j, q : Qubit` via `X = matUnit i j`!
  have hChoi : ∀ i p j q : Qubit,
      d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
      d1 * star (U0 i p) * U0 j q +
      (d0' * star (Q0 i p) * Q0' j q - d1' * star (Q1 i p) * Q1' j q) = 0 := by
    intro i p j q
    have hMat := congrFun (congrFun (hSuper (matUnit i j)) p) q
    have hConj : ∀ (P Q : CMatrix Qubit Qubit), (Pᴴ * matUnit i j * Q) p q = star (P i p) * Q j q := by
      intro P Q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exact (h0 (Finset.mem_univ i)).elim
      · intro k _ hk; rw [Finset.sum_eq_zero (fun k' _ => by simp [hk]), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ j)).elim
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, hConj] at hMat
    have hMij : (matUnit i j) p q = (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) := by
      simp only [matUnit]; by_cases h1 : i = p <;> by_cases h2 : j = q <;>
        simp [h1, h2, eq_comm]
    rw [hMij] at hMat
    linear_combination hMat
  -- Frobenius norm squared of any `2×2` unitary is `2`!
  have hFrobU : ∀ {M : CMatrix Qubit Qubit}, Mᴴ * M = 1 →
      ∑ j : Qubit, ∑ q : Qubit, star (M j q) * M j q = 2 := by
    intro M hML
    have h0 := congrFun (congrFun hML 0) 0
    have h1 := congrFun (congrFun hML 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
      Fin.sum_univ_two] at h0 h1 ⊢
    linear_combination h0 + h1
  have hQ0'F : ∑ j : Qubit, ∑ q : Qubit, star (Q0' j q) * Q0' j q = 2 := hFrobU hQ0'L
  have hQ1'F : ∑ j : Qubit, ∑ q : Qubit, star (Q1' j q) * Q1' j q = 2 := hFrobU hQ1'L
  have hU0F : ∑ j : Qubit, ∑ q : Qubit, star (U0 j q) * U0 j q = 2 := hFrobU hU0L
  -- First prove `Q0'` and `Q1'` are NOT proportional (`∀ μ, Q0' ≠ μ • Q1'`)!
  have hNotPropQ : ∀ μ : ℂ, Q0' ≠ μ • Q1' := by
    intro μ hEq
    -- If `Q0' = μ • Q1'`, then the RHS of `hChoi` has rank ≤ 1 in `((i,p), (j,q))`, contradicting `hNotScal`!
    -- Specifically, pick `v : Qubit → Qubit → ℂ` orthogonal to `Q1'` with `⟨1, v⟩ ≠ 0` and `⟨U0, v⟩ ≠ 0`?
    -- Even simpler: let `M_v := (2 : ℂ) • (1 : CMatrix Qubit Qubit) - (Matrix.trace U0) • U0ᴴ` (nope, `⟨U0, 1⟩ = Tr U0`)!
    -- Project out `Q1'` from BOTH `1` and `U0`!
    -- For ANY `A`, define `c(A) := ∑ j q, star (Q1' j q) * A j q`, and `A_perp j q := A j q - (c(A) / 2) * Q1' j q`!
    -- Then `∑ j q, Q1' j q * star (A_perp j q) = 0`, so dotting `hChoi` with `star (A_perp j q)` kills BOTH `Q0'` AND `Q1'`!
    have hKill : ∀ (V : CMatrix Qubit Qubit),
        (∑ j : Qubit, ∑ q : Qubit, Q1' j q * star (V j q) = 0) →
        ∀ i p : Qubit,
          d0 * (if i = p then (1 : ℂ) else 0) * (∑ j : Qubit, star (V j j)) -
          d1 * star (U0 i p) * (∑ j : Qubit, ∑ q : Qubit, U0 j q * star (V j q)) = 0 := by
      intro V hV i p
      have hS : ∑ j : Qubit, ∑ q : Qubit, star (V j q) *
          (d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
           d1 * star (U0 i p) * U0 j q +
           (d0' * star (Q0 i p) * Q0' j q - d1' * star (Q1 i p) * Q1' j q)) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => by rw [hChoi i p j q, mul_zero]
      have hQ0'V : ∑ j : Qubit, ∑ q : Qubit, Q0' j q * star (V j q) = 0 := by
        have h1 : ∀ j q, Q0' j q = μ * Q1' j q := fun j q => congrFun (congrFun hEq j) q
        simp_rw [h1]
        calc ∑ j : Qubit, ∑ q : Qubit, μ * Q1' j q * star (V j q)
            = μ * ∑ j : Qubit, ∑ q : Qubit, Q1' j q * star (V j q) := by simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [hV, mul_zero]
      have hExp : ∑ j : Qubit, ∑ q : Qubit, star (V j q) *
          (d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
           d1 * star (U0 i p) * U0 j q +
           (d0' * star (Q0 i p) * Q0' j q - d1' * star (Q1 i p) * Q1' j q)) =
          d0 * (if i = p then (1 : ℂ) else 0) * (∑ j : Qubit, star (V j j)) -
          d1 * star (U0 i p) * (∑ j : Qubit, ∑ q : Qubit, U0 j q * star (V j q)) +
          d0' * star (Q0 i p) * (∑ j : Qubit, ∑ q : Qubit, Q0' j q * star (V j q)) -
          d1' * star (Q1 i p) * (∑ j : Qubit, ∑ q : Qubit, Q1' j q * star (V j q)) := by
        simp only [Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
          show (1 : Qubit) ≠ 0 by decide]; ring
      rw [hExp, hQ0'V, hV, mul_zero, mul_zero, add_zero, sub_zero] at hS
      exact hS
    -- Construct `V` orthogonal to `Q1'` and `U0`, OR orthogonal to `Q1'` and `1`!
    -- Wait: in 4D `M_2(ℂ)`, `{1, U0}` is 2D (`hNotScal`), so its orthogonal complement in `{1, U0}` against `Q1'` has dim ≥ 1:
    -- Specifically, let `a := ∑ j q, Q1' j q * star (U0 j q)`, `b := ∑ j q, Q1' j q * (if j = q then 1 else 0)` = `Tr Q1'`!
    -- Put `V := (star a) • (1 : CMatrix Qubit Qubit) - (star b) • U0`? Check!
    -- `∑ j q, Q1' j q * star (V j q) = a * b - b * a = 0`!!
    let a : ℂ := ∑ j : Qubit, ∑ q : Qubit, Q1' j q * star (U0 j q)
    let b : ℂ := Matrix.trace Q1'
    have hVorth : ∀ (α β : ℂ), α * b + β * a = 0 →
        ∑ j : Qubit, ∑ q : Qubit, Q1' j q * star ((star α • (1 : CMatrix Qubit Qubit) + star β • U0) j q) = 0 := by
      intro α β hAB
      have h1 : ∑ j : Qubit, ∑ q : Qubit, Q1' j q * star ((star α • (1 : CMatrix Qubit Qubit) + star β • U0) j q) =
          α * b + β * a := by
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_add,
          star_mul', star_star, star_one, star_zero, b, a, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
          ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide, show (1 : Qubit) ≠ 0 by decide]
        ring
      rw [h1, hAB]
    -- Choose `(α, β) ≠ (0, 0)` with `α * b + β * a = 0`!
    have hExAB : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * b + β * a = 0 := by
      by_cases hb : b = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hb]⟩
      · exact ⟨a, -b, Or.inr (neg_ne_zero.mpr hb), by ring⟩
    obtain ⟨α, β, hNZ, hAB⟩ := hExAB
    let V : CMatrix Qubit Qubit := star α • (1 : CMatrix Qubit Qubit) + star β • U0
    have hV_nz : V ≠ 0 := by
      intro hZ
      rcases hNZ with hα | hβ
      · by_cases hβ0 : β = 0
        · have hAt := congrFun (congrFun hZ 0) 0
          simp [V, hβ0] at hAt; exact hα hAt
        · apply hNotScal (-(star α / star β))
          ext i j
          have hAt := congrFun (congrFun hZ i) j
          simp only [V, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Matrix.zero_apply] at hAt ⊢
          have hSβ : star β ≠ 0 := star_ne_zero.mpr hβ0
          have h1 : star β * U0 i j = -(star α * (if i = j then (1 : ℂ) else 0)) := by linear_combination hAt
          calc U0 i j = (star β)⁻¹ * (star β * U0 i j) := by rw [← mul_assoc, inv_mul_cancel₀ hSβ, one_mul]
            _ = (star β)⁻¹ * -(star α * (if i = j then (1 : ℂ) else 0)) := by rw [h1]
            _ = -(star α / star β) * (if i = j then (1 : ℂ) else 0) := by ring
      · apply hNotScal (-(star α / star β))
        ext i j
        have hAt := congrFun (congrFun hZ i) j
        simp only [V, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.zero_apply] at hAt ⊢
        have hSβ : star β ≠ 0 := star_ne_zero.mpr hβ
        have h1 : star β * U0 i j = -(star α * (if i = j then (1 : ℂ) else 0)) := by linear_combination hAt
        calc U0 i j = (star β)⁻¹ * (star β * U0 i j) := by rw [← mul_assoc, inv_mul_cancel₀ hSβ, one_mul]
          _ = (star β)⁻¹ * -(star α * (if i = j then (1 : ℂ) else 0)) := by rw [h1]
          _ = -(star α / star β) * (if i = j then (1 : ℂ) else 0) := by ring
    -- Since `V ∈ span{1, U0}` and `V ≠ 0`, `⟨V, V⟩ > 0`, so at least one of `⟨1, V⟩` or `⟨U0, V⟩` is nonzero!
    have hK := hKill V (hVorth α β hAB)
    let cI : ℂ := ∑ j : Qubit, star (V j j)
    let cU : ℂ := ∑ j : Qubit, ∑ q : Qubit, U0 j q * star (V j q)
    have hAtLeast : cI ≠ 0 ∨ cU ≠ 0 := by
      by_contra hBoth; push_neg at hBoth
      have hVV : ∑ j : Qubit, ∑ q : Qubit, V j q * star (V j q) = 0 := by
        have hExp : ∑ j : Qubit, ∑ q : Qubit, V j q * star (V j q) = star α * cI + star β * cU := by
          simp only [V, cI, cU, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
            show (1 : Qubit) ≠ 0 by decide]; ring
        rw [hExp, hBoth.1, hBoth.2]; ring
      have hRe := congrArg Complex.re hVV
      have hSumNorm : ∑ j : Qubit, ∑ q : Qubit, ‖V j q‖ ^ 2 = 0 := by
        have hE : ∀ j q : Qubit, (V j q * star (V j q)).re = ‖V j q‖ ^ 2 := fun j q => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.re_sum, hE] at hRe; exact hRe
      apply hV_nz; ext j q
      have h0 : ‖V j q‖ ^ 2 = 0 := by
        simp only [Fin.sum_univ_two] at hSumNorm
        rcases qubit_cases j with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          nlinarith [sq_nonneg ‖V 0 0‖, sq_nonneg ‖V 0 1‖, sq_nonneg ‖V 1 0‖, sq_nonneg ‖V 1 1‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    -- From `hK`: `d0 * cI • 1 = d1 * cU • U0ᴴ` (entrywise `star (U0 i p)`), contradicting `hNotScal`!
    rcases hAtLeast with hcI | hcU
    · have hcU_nz : cU ≠ 0 := by
        intro hcU0
        have h0 := hK 0 0
        change d0 * (if (0 : Qubit) = 0 then (1 : ℂ) else 0) * cI - d1 * star (U0 0 0) * cU = 0 at h0
        simp only [ite_true, mul_one, hcU0, mul_zero, sub_zero] at h0
        exact mul_ne_zero hd0 hcI h0
      apply hNotScal (star (d0 * cI / (d1 * cU)))
      ext i p
      have hAt := hK i p
      have hdU : d1 * cU ≠ 0 := mul_ne_zero hd1 hcU_nz
      have hStar : star (U0 i p) = (d0 * cI / (d1 * cU)) * (if i = p then (1 : ℂ) else 0) := by
        have h1 : (d1 * cU) * star (U0 i p) = (d0 * cI) * (if i = p then (1 : ℂ) else 0) := by
          linear_combination -hAt
        calc star (U0 i p) = (d1 * cU)⁻¹ * ((d1 * cU) * star (U0 i p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdU, one_mul]
          _ = (d1 * cU)⁻¹ * ((d0 * cI) * (if i = p then (1 : ℂ) else 0)) := by rw [h1]
          _ = (d0 * cI / (d1 * cU)) * (if i = p then (1 : ℂ) else 0) := by ring
      have hUnstar := congrArg star hStar
      simp only [star_star, star_mul', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hUnstar ⊢
      by_cases hip : i = p <;> simp [hip] at hUnstar ⊢ <;> exact hUnstar
    · apply hNotScal (star (d0 * cI / (d1 * cU)))
      ext i p
      have hAt := hK i p
      have hdU : d1 * cU ≠ 0 := mul_ne_zero hd1 hcU
      have hStar : star (U0 i p) = (d0 * cI / (d1 * cU)) * (if i = p then (1 : ℂ) else 0) := by
        have h1 : (d1 * cU) * star (U0 i p) = (d0 * cI) * (if i = p then (1 : ℂ) else 0) := by
          linear_combination -hAt
        calc star (U0 i p) = (d1 * cU)⁻¹ * ((d1 * cU) * star (U0 i p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hdU, one_mul]
          _ = (d1 * cU)⁻¹ * ((d0 * cI) * (if i = p then (1 : ℂ) else 0)) := by rw [h1]
          _ = (d0 * cI / (d1 * cU)) * (if i = p then (1 : ℂ) else 0) := by ring
      have hUnstar := congrArg star hStar
      simp only [star_star, star_mul', Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hUnstar ⊢
      by_cases hip : i = p <;> simp [hip] at hUnstar ⊢ <;> exact hUnstar
  -- Now `Q0', Q1'` are linearly independent! Gram-Schmidt gives `V0 ⊥ Q1'` (non-orth to `Q0'`) and `V1 ⊥ Q0'` (non-orth to `Q1'`)!
  have hSpanOf : ∀ (Qa Qb Qa' Qb' : CMatrix Qubit Qubit) (da' db' : ℂ),
      da' ≠ 0 →
      (∑ j : Qubit, ∑ q : Qubit, star (Qa' j q) * Qa' j q = 2) →
      (∑ j : Qubit, ∑ q : Qubit, star (Qb' j q) * Qb' j q = 2) →
      (∀ μ : ℂ, Qa' ≠ μ • Qb') →
      (∀ i p j q : Qubit,
        d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
        d1 * star (U0 i p) * U0 j q +
        (da' * star (Qa i p) * Qa' j q + db' * star (Qb i p) * Qb' j q) = 0) →
      ∃ a b : ℂ, Qa = a • (1 : CMatrix Qubit Qubit) + b • U0 := by
    intro Qa Qb Qa' Qb' da' db' hda' hQa'F hQb'F hNP hEq
    let ip : ℂ := ∑ j : Qubit, ∑ q : Qubit, star (Qb' j q) * Qa' j q
    let V : CMatrix Qubit Qubit := Qa' - (ip / 2) • Qb'
    have hVb : ∑ j : Qubit, ∑ q : Qubit, Qb' j q * star (V j q) = 0 := by
      have h1 : ∑ j : Qubit, ∑ q : Qubit, Qb' j q * star (V j q) =
          star ip - star ip / 2 * (∑ j : Qubit, ∑ q : Qubit, star (Qb' j q) * Qb' j q) := by
        simp only [V, ip, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul',
          star_div₀, star_ofNat, Fin.sum_univ_two, star_add, star_star]; ring
      rw [h1, hQb'F]; ring
    have hVa_nz : ∑ j : Qubit, ∑ q : Qubit, Qa' j q * star (V j q) ≠ 0 := by
      intro h0
      have hVV : ∑ j : Qubit, ∑ q : Qubit, V j q * star (V j q) = 0 := by
        have h1 : ∑ j : Qubit, ∑ q : Qubit, V j q * star (V j q) =
            (∑ j : Qubit, ∑ q : Qubit, Qa' j q * star (V j q)) -
            (ip / 2) * (∑ j : Qubit, ∑ q : Qubit, Qb' j q * star (V j q)) := by
          simp only [V, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        rw [h1, h0, hVb]; ring
      have hRe := congrArg Complex.re hVV
      have hSumNorm : ∑ j : Qubit, ∑ q : Qubit, ‖V j q‖ ^ 2 = 0 := by
        have hE : ∀ j q : Qubit, (V j q * star (V j q)).re = ‖V j q‖ ^ 2 := fun j q => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.re_sum, hE] at hRe; exact hRe
      apply hNP (ip / 2); ext j q
      have hN0 : ‖V j q‖ ^ 2 = 0 := by
        simp only [Fin.sum_univ_two] at hSumNorm
        rcases qubit_cases j with rfl | rfl <;> rcases qubit_cases q with rfl | rfl <;>
          nlinarith [sq_nonneg ‖V 0 0‖, sq_nonneg ‖V 0 1‖, sq_nonneg ‖V 1 0‖, sq_nonneg ‖V 1 1‖]
      have hVjq : V j q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hN0)
      simpa [V, sub_eq_zero] using hVjq
    let β : ℂ := ∑ j : Qubit, ∑ q : Qubit, Qa' j q * star (V j q)
    let cI : ℂ := ∑ j : Qubit, star (V j j)
    let cU : ℂ := ∑ j : Qubit, ∑ q : Qubit, U0 j q * star (V j q)
    have hDen : da' * β ≠ 0 := mul_ne_zero hda' hVa_nz
    refine ⟨star (-(d0 * cI) / (da' * β)), star ((d1 * cU) / (da' * β)), ?_⟩
    ext i p
    have hS : ∑ j : Qubit, ∑ q : Qubit, star (V j q) *
        (d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
         d1 * star (U0 i p) * U0 j q +
         (da' * star (Qa i p) * Qa' j q + db' * star (Qb i p) * Qb' j q)) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => by rw [hEq i p j q, mul_zero]
    have hExp : ∑ j : Qubit, ∑ q : Qubit, star (V j q) *
        (d0 * (if i = p then (1 : ℂ) else 0) * (if j = q then (1 : ℂ) else 0) -
         d1 * star (U0 i p) * U0 j q +
         (da' * star (Qa i p) * Qa' j q + db' * star (Qb i p) * Qb' j q)) =
        d0 * cI * (if i = p then (1 : ℂ) else 0) - d1 * cU * star (U0 i p) +
        (da' * β) * star (Qa i p) + db' * star (Qb i p) * (∑ j : Qubit, ∑ q : Qubit, Qb' j q * star (V j q)) := by
      simp only [cI, cU, β, Fin.sum_univ_two, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
        show (1 : Qubit) ≠ 0 by decide]; ring
    rw [hExp, hVb, mul_zero, add_zero] at hS
    have hStar : star (Qa i p) =
        (-(d0 * cI) / (da' * β)) * (if i = p then (1 : ℂ) else 0) +
        ((d1 * cU) / (da' * β)) * star (U0 i p) := by
      have h1 : (da' * β) * star (Qa i p) =
          -(d0 * cI) * (if i = p then (1 : ℂ) else 0) + (d1 * cU) * star (U0 i p) := by linear_combination hS
      calc star (Qa i p) = (da' * β)⁻¹ * ((da' * β) * star (Qa i p)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hDen, one_mul]
        _ = (da' * β)⁻¹ * (-(d0 * cI) * (if i = p then (1 : ℂ) else 0) + (d1 * cU) * star (U0 i p)) := by rw [h1]
        _ = (-(d0 * cI) / (da' * β)) * (if i = p then (1 : ℂ) else 0) + ((d1 * cU) / (da' * β)) * star (U0 i p) := by ring
    have hUnstar := congrArg star hStar
    simp only [star_star, star_add, star_mul', Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hUnstar ⊢
    by_cases hip : i = p <;> simp [hip] at hUnstar ⊢ <;> linear_combination hUnstar
  constructor
  · exact hSpanOf Q0 Q1 Q0' Q1' d0' (-d1') hd0' hQ0'F hQ1'F hNotPropQ
      (fun i p j q => by have h := hChoi i p j q; linear_combination h)
  · have hNotPropRev : ∀ μ : ℂ, Q1' ≠ μ • Q0' := fun μ hEq => by
      by_cases hμ : μ = 0
      · rw [hμ, zero_smul] at hEq
        have h := congrFun (congrFun hQ1'L 0) 0; simp [hEq] at h
      · exact hNotPropQ μ⁻¹ (by rw [hEq, smul_smul, inv_mul_cancel₀ hμ, one_smul])
    exact hSpanOf Q1 Q0 Q1' Q0' (-d1') d0' (neg_ne_zero.mpr hd1') hQ1'F hQ0'F hNotPropRev
      (fun i p j q => by have h := hChoi i p j q; linear_combination h)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **3-Line `L_0` Inner-Product Contradiction (`uY_L0_inner_product_false`):**
If `c0, c1, c0', c1' > 0`, `U0, Q0, Q1 ∈ U(2)` with `Q0, Q1 ∈ span_ℂ {1, U0}`, and
`c0 • E_{01} + c1 • U0ᴴ E_{01} U0 + c0' • Q0ᴴ E_{01} Q0 + c1' • Q1ᴴ E_{01} Q1 = 0`
(`E_{01} = |uY t⟩⟨uY (1-t)|`), then `U0` MUST be `uY`-diagonal! -/
lemma uY_diag_of_L0_sum_zero {t : Qubit}
    {c0 c1 c0' c1' : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) (hc0' : 0 < c0') (hc1' : 0 < c1')
    {U0 Q0 Q1 : CMatrix Qubit Qubit}
    (hU0L : U0ᴴ * U0 = 1) (hQ0L : Q0ᴴ * Q0 = 1) (hQ1L : Q1ᴴ * Q1 = 1)
    (hQ0span : ∃ a0 b0 : ℂ, Q0 = a0 • (1 : CMatrix Qubit Qubit) + b0 • U0)
    (hQ1span : ∃ a1 b1 : ℂ, Q1 = a1 • (1 : CMatrix Qubit Qubit) + b1 • U0)
    (hEq : (c0 : ℂ) • Matrix.vecMulVec (uY t) (star (uY (1 - t))) +
      (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * U0) +
      (c0' : ℂ) • (Q0ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * Q0) +
      (c1' : ℂ) • (Q1ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * Q1) = 0) :
    (uYMatᴴ * U0 * uYMat) 0 1 = 0 ∧ (uYMatᴴ * U0 * uYMat) 1 0 = 0 := by
  obtain ⟨hUL, hUR⟩ := uYMat_unitary
  let Uy : CMatrix Qubit Qubit := uYMatᴴ * U0 * uYMat
  let Q0y : CMatrix Qubit Qubit := uYMatᴴ * Q0 * uYMat
  let Q1y : CMatrix Qubit Qubit := uYMatᴴ * Q1 * uYMat
  have hConjU : ∀ {M : CMatrix Qubit Qubit}, Mᴴ * M = 1 → (uYMatᴴ * M * uYMat)ᴴ * (uYMatᴴ * M * uYMat) = 1 := by
    intro M hML
    calc (uYMatᴴ * M * uYMat)ᴴ * (uYMatᴴ * M * uYMat)
        = uYMatᴴ * Mᴴ * (uYMat * uYMatᴴ) * M * uYMat := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = uYMatᴴ * (Mᴴ * M) * uYMat := by rw [hUR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hML, Matrix.mul_one, hUL]
  have hUyL : Uyᴴ * Uy = 1 := hConjU hU0L
  have hUyR : Uy * Uyᴴ = 1 := mul_eq_one_comm.mp hUyL
  have hQ0yL : Q0yᴴ * Q0y = 1 := hConjU hQ0L
  have hQ1yL : Q1yᴴ * Q1y = 1 := hConjU hQ1L
  have hEconj : ∀ (M : CMatrix Qubit Qubit),
      uYMatᴴ * (Mᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * M) * uYMat =
      (uYMatᴴ * M * uYMat)ᴴ * matUnit t (1 - t) * (uYMatᴴ * M * uYMat) := by
    intro M
    rw [← uYMat_conj_nilp t]
    calc uYMatᴴ * (Mᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * M) * uYMat
        = uYMatᴴ * Mᴴ * (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) *
            (uYMat * uYMatᴴ) * M * uYMat := by rw [hUR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (uYMatᴴ * M * uYMat)ᴴ * (uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat) *
            (uYMatᴴ * M * uYMat) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hEqY : (c0 : ℂ) • matUnit t (1 - t) +
      (c1 : ℂ) • (Uyᴴ * matUnit t (1 - t) * Uy) +
      (c0' : ℂ) • (Q0yᴴ * matUnit t (1 - t) * Q0y) +
      (c1' : ℂ) • (Q1yᴴ * matUnit t (1 - t) * Q1y) = 0 := by
    have h1 := congrArg (fun Z => uYMatᴴ * Z * uYMat) hEq
    dsimp only at h1
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, uYMat_conj_nilp, hEconj] at h1
    exact h1
  -- For any `2×2` unitary `Uy`, `Uy 0 1 = 0 ↔ Uy 1 0 = 0`!
  have hOffIff : Uy 0 1 = 0 ↔ Uy 1 0 = 0 := by
    have hL0 := congrFun (congrFun hUyL 0) 0
    have hR0 := congrFun (congrFun hUyR 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Fin.sum_univ_two] at hL0 hR0
    have hNormEq : ‖Uy 1 0‖ ^ 2 = ‖Uy 0 1‖ ^ 2 := by
      have h1 : (star (Uy 1 0) * Uy 1 0).re = (Uy 0 1 * star (Uy 0 1)).re := by
        have hSub : star (Uy 1 0) * Uy 1 0 = Uy 0 1 * star (Uy 0 1) := by linear_combination hL0 - hR0
        exact congrArg Complex.re hSub
      rw [mul_comm (star (Uy 1 0)), Complex.star_def, Complex.mul_conj, Complex.mul_conj,
        Complex.ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
      exact h1
    constructor <;> intro h0
    · rw [h0, norm_zero, zero_pow (by norm_num)] at hNormEq; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNormEq)
    · rw [h0, norm_zero, zero_pow (by norm_num)] at hNormEq; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hNormEq.symm)
  by_contra hNotDiag
  have h01_nz : Uy 0 1 ≠ 0 := fun h0 => hNotDiag ⟨h0, hOffIff.mp h0⟩
  have h10_nz : Uy 1 0 ≠ 0 := fun h0 => hNotDiag ⟨hOffIff.mpr h0, h0⟩
  -- Factor `Uy = δ • S` with `S ∈ SU(2)`, `‖δ‖ = 1`!
  have hDetNorm : ‖Uy.det‖ = 1 := by
    have h1 := congrArg Matrix.det hUyL
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    have hRe := congrArg Complex.re h1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg Uy.det]
  let δ : ℂ := Complex.exp ((Complex.arg Uy.det / 2 : ℝ) * Complex.I)
  have hδ_norm : ‖δ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hδ_sq : δ ^ 2 = Uy.det := by
    dsimp only [δ]
    calc (Complex.exp ((Complex.arg Uy.det / 2 : ℝ) * Complex.I)) ^ 2
        = Complex.exp (2 * ((Complex.arg Uy.det / 2 : ℝ) * Complex.I)) := by rw [← Complex.exp_nat_mul]; simp
      _ = Complex.exp ((Complex.arg Uy.det : ℂ) * Complex.I) := by congr 1; push_cast; ring
      _ = (‖Uy.det‖ : ℂ) * Complex.exp ((Complex.arg Uy.det : ℂ) * Complex.I) := by rw [hDetNorm]; simp
      _ = Uy.det := Complex.norm_mul_exp_arg_mul_I Uy.det
  let S : CMatrix Qubit Qubit := (star δ) • Uy
  have hSL : Sᴴ * S = 1 := by
    simp only [S, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_star, hUyL]
    rw [mul_comm, norm_one_mul_star hδ_norm, one_smul]
  have hSdet : S.det = 1 := by
    simp only [S, Matrix.det_smul, Fintype.card_fin]
    have hS2 : (star δ) ^ 2 * δ ^ 2 = 1 := by
      calc (star δ) ^ 2 * δ ^ 2 = (δ * star δ) ^ 2 := by ring
        _ = 1 := by rw [norm_one_mul_star hδ_norm]; norm_num
    rw [← hδ_sq, hS2]
  -- For `S ∈ SU(2)`: `S 1 1 = star (S 0 0)` and `S 1 0 = - star (S 0 1)`!
  have hS_inv : Sᴴ = S.adjugate := by
    have h := Matrix.mul_adjugate S; rw [hSdet, one_smul] at h
    calc Sᴴ = Sᴴ * (S * S.adjugate) := by rw [h, Matrix.mul_one]
      _ = (Sᴴ * S) * S.adjugate := by rw [← Matrix.mul_assoc]
      _ = S.adjugate := by rw [hSL, Matrix.one_mul]
  have hS11 : S 1 1 = star (S 0 0) := by
    have h := congrFun (congrFun hS_inv 0) 0
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero] at h
    exact h.symm
  have hS10 : S 1 0 = -star (S 0 1) := by
    have h := congrFun (congrFun hS_inv 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h2 := congrArg star h
    simp only [star_star, star_neg] at h2
    exact h2
  have hS01_nz : S 0 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hδ_norm)) h01_nz
  let r : ℝ := Real.sqrt ((S 0 0).im ^ 2 + ‖S 0 1‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (S 0 0).im, norm_pos_iff.mpr hS01_nz])
  have hr_sq : (r : ℂ) ^ 2 = ((S 0 0).im : ℂ) ^ 2 + S 0 1 * star (S 0 1) := by
    have hR : r ^ 2 = (S 0 0).im ^ 2 + ‖S 0 1‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    calc (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by norm_cast
      _ = (((S 0 0).im ^ 2 + ‖S 0 1‖ ^ 2 : ℝ) : ℂ) := by rw [hR]
      _ = ((S 0 0).im : ℂ) ^ 2 + S 0 1 * star (S 0 1) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  let Hy : CMatrix Qubit Qubit := (r⁻¹ : ℂ) • !![((S 0 0).im : ℂ), -Complex.I * S 0 1;
    Complex.I * star (S 0 1), -((S 0 0).im : ℂ)]
  have hHy_herm : Hyᴴ = Hy := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      (simp only [Hy, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_mul', star_inv₀,
        star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]; try ring)
  have hHy_sq : Hy * Hy = 1 := by
    have hr_nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hDiag1 : ((r : ℂ)⁻¹) ^ 2 * (((S 0 0).im : ℂ) ^ 2 + S 0 1 * star (S 0 1)) = 1 := by
      rw [← hr_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_nz)]
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      (simp only [Hy, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ite_true, ite_false, show (0 : Qubit) ≠ 1 by decide,
        show (1 : Qubit) ≠ 0 by decide]; try ring)
    · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hDiag1 - ((r : ℂ)⁻¹ ^ 2 * S 0 1 * star (S 0 1)) * hI2
    · have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hDiag1 - ((r : ℂ)⁻¹ ^ 2 * S 0 1 * star (S 0 1)) * hI2
  have hS_eq : S = ((S 0 0).re : ℂ) • (1 : CMatrix Qubit Qubit) + (Complex.I * (r : ℂ)) • Hy := by
    have hr_nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
    · simp only [Hy, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
        mul_one, Matrix.of_apply, Matrix.cons_val_zero]
      have hC : (Complex.I * (r : ℂ)) * ((r : ℂ)⁻¹ * ((S 0 0).im : ℂ)) = ((S 0 0).im : ℂ) * Complex.I := by
        calc (Complex.I * (r : ℂ)) * ((r : ℂ)⁻¹ * ((S 0 0).im : ℂ))
            = ((r : ℂ) * (r : ℂ)⁻¹) * (((S 0 0).im : ℂ) * Complex.I) := by ring
          _ = ((S 0 0).im : ℂ) * Complex.I := by rw [mul_inv_cancel₀ hr_nz, one_mul]
      rw [hC, Complex.re_add_im]
    · simp only [Hy, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        show (0 : Qubit) ≠ 1 by decide, ite_false, mul_zero, zero_add, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc S 0 1 = ((r : ℂ) * (r : ℂ)⁻¹) * (-(Complex.I * Complex.I) * S 0 1) := by
            rw [mul_inv_cancel₀ hr_nz, Complex.I_mul_I]; ring
        _ = Complex.I * (r : ℂ) * ((r : ℂ)⁻¹ * (-Complex.I * S 0 1)) := by ring
    · rw [hS10]; simp only [Hy, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        show (1 : Qubit) ≠ 0 by decide, ite_false, mul_zero, zero_add, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc -star (S 0 1) = ((r : ℂ) * (r : ℂ)⁻¹) * ((Complex.I * Complex.I) * star (S 0 1)) := by
            rw [mul_inv_cancel₀ hr_nz, Complex.I_mul_I]; ring
        _ = Complex.I * (r : ℂ) * ((r : ℂ)⁻¹ * (Complex.I * star (S 0 1))) := by ring
    · rw [hS11]; simp only [Hy, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, mul_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hC : (Complex.I * (r : ℂ)) * ((r : ℂ)⁻¹ * -((S 0 0).im : ℂ)) = -(((S 0 0).im : ℂ) * Complex.I) := by
        calc (Complex.I * (r : ℂ)) * ((r : ℂ)⁻¹ * -((S 0 0).im : ℂ))
            = ((r : ℂ) * (r : ℂ)⁻¹) * -(((S 0 0).im : ℂ) * Complex.I) := by ring
          _ = -(((S 0 0).im : ℂ) * Complex.I) := by rw [mul_inv_cancel₀ hr_nz, one_mul]
      rw [hC]
      apply Complex.ext <;> simp
  have hUy_span : ∃ a b : ℂ, Uy = a • (1 : CMatrix Qubit Qubit) + b • Hy := by
    refine ⟨δ * (S 0 0).re, δ * (Complex.I * (r : ℂ)), ?_⟩
    calc Uy = δ • S := by simp only [S, smul_smul, norm_one_mul_star hδ_norm, one_smul]
      _ = δ • (((S 0 0).re : ℂ) • (1 : CMatrix Qubit Qubit) + (Complex.I * (r : ℂ)) • Hy) := by
            conv_lhs => rw [hS_eq]
      _ = (δ * (S 0 0).re) • (1 : CMatrix Qubit Qubit) + (δ * (Complex.I * (r : ℂ))) • Hy := by
            rw [smul_add, smul_smul, smul_smul]
  have hSpanToHy : ∀ {M : CMatrix Qubit Qubit},
      (∃ a b : ℂ, M = a • (1 : CMatrix Qubit Qubit) + b • U0) →
      ∃ a' b' : ℂ, uYMatᴴ * M * uYMat = a' • (1 : CMatrix Qubit Qubit) + b' • Hy := by
    rintro M ⟨a, b, rfl⟩
    obtain ⟨au, bu, hUy⟩ := hUy_span
    refine ⟨a + b * au, b * bu, ?_⟩
    have h1 : uYMatᴴ * (a • (1 : CMatrix Qubit Qubit) + b • U0) * uYMat =
        a • (1 : CMatrix Qubit Qubit) + b • Uy := by
      simp only [Uy, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUL]
    rw [h1, hUy, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  -- Define `L0y := matUnit t (1-t) + Hy * matUnit t (1-t) * Hy`!
  let E : CMatrix Qubit Qubit := matUnit t (1 - t)
  let L0y : CMatrix Qubit Qubit := E + Hy * E * Hy
  have hHy_L0y : Hy * L0y = L0y * Hy := by
    simp only [L0y, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hHy_sq, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hHy_sq, Matrix.mul_one, add_comm]
  have hL0yH_Hy : L0yᴴ * Hy = Hy * L0yᴴ := by
    have h := congrArg Matrix.conjTranspose hHy_L0y
    simpa [Matrix.conjTranspose_mul, hHy_herm] using h
  have hHy_L0yH_Hy : Hy * L0yᴴ * Hy = L0yᴴ := by
    rw [← hL0yH_Hy, Matrix.mul_assoc, hHy_sq, Matrix.mul_one]
  -- Core 3-Line `L_0` Inner-Product Identity: for ANY unitary `Q = a • 1 + b • Hy`,
  -- `Tr(L0yᴴ * (Qᴴ * E * Q)) = (1/2) * Tr(L0yᴴ * L0y)`!
  have hIP : ∀ {Q : CMatrix Qubit Qubit}, Qᴴ * Q = 1 →
      (∃ a b : ℂ, Q = a • (1 : CMatrix Qubit Qubit) + b • Hy) →
      Matrix.trace (L0yᴴ * (Qᴴ * E * Q)) = (2 : ℂ)⁻¹ * Matrix.trace (L0yᴴ * L0y) := by
    rintro Q hQL ⟨a, b, rfl⟩
    -- From `(a • 1 + b • Hy)ᴴ * (a • 1 + b • Hy) = 1` and `Hy 0 1 ≠ 0`, deduce `star a * a + star b * b = 1` AND `star a * b + star b * a = 0`!
    have hQexp : (star a * a + star b * b) • (1 : CMatrix Qubit Qubit) + (star a * b + star b * a) • Hy = 1 := by
      conv_rhs => rw [← hQL]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hHy_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hHy_sq]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hHy01_nz : Hy 0 1 ≠ 0 := by
      simp only [Hy, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
        (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hS01_nz)
    have hab_skew : star a * b + star b * a = 0 := by
      have h01 := congrFun (congrFun hQexp 0) 1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        show (0 : Qubit) ≠ 1 by decide, ite_false, mul_zero, zero_add] at h01
      exact (mul_eq_zero.mp h01).resolve_right hHy01_nz
    have hab_norm : star a * a + star b * b = 1 := by
      rw [hab_skew, zero_smul, add_zero] at hQexp
      have h00 := congrFun (congrFun hQexp 0) 0
      simpa using h00
    have hTr_comm : Matrix.trace (L0yᴴ * (E * Hy)) = Matrix.trace (L0yᴴ * (Hy * E)) := by
      calc Matrix.trace (L0yᴴ * (E * Hy))
          = Matrix.trace ((L0yᴴ * E) * Hy) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Hy * (L0yᴴ * E)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Hy * L0yᴴ) * E) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((L0yᴴ * Hy) * E) := by rw [← hL0yH_Hy]
        _ = Matrix.trace (L0yᴴ * (Hy * E)) := by rw [Matrix.mul_assoc]
    have hTr_HEH : Matrix.trace (L0yᴴ * (Hy * E * Hy)) = Matrix.trace (L0yᴴ * E) := by
      calc Matrix.trace (L0yᴴ * (Hy * E * Hy))
          = Matrix.trace ((L0yᴴ * Hy * E) * Hy) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Hy * (L0yᴴ * Hy * E)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Hy * L0yᴴ * Hy) * E) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (L0yᴴ * E) := by rw [hHy_L0yH_Hy]
    have hTr_L0y : Matrix.trace (L0yᴴ * L0y) = 2 * Matrix.trace (L0yᴴ * E) := by
      dsimp only [L0y]; rw [Matrix.mul_add, Matrix.trace_add, hTr_HEH]; ring
    have hExpand : Matrix.trace (L0yᴴ * ((a • (1 : CMatrix Qubit Qubit) + b • Hy)ᴴ * E * (a • 1 + b • Hy))) =
        (star a * a + star b * b) * Matrix.trace (L0yᴴ * E) +
        (star a * b + star b * a) * Matrix.trace (L0yᴴ * (E * Hy)) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hHy_herm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hTr_HEH, hTr_comm]
      ring
    rw [hExpand, hab_norm, hab_skew, one_mul, zero_mul, add_zero, hTr_L0y]; ring
  -- Take `Tr(L0yᴴ * ·)` of `hEqY`!
  have hTr0 := congrArg (fun Z => Matrix.trace (L0yᴴ * Z)) hEqY
  simp only [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul] at hTr0
  have h1I : Matrix.trace (L0yᴴ * E) = (2 : ℂ)⁻¹ * Matrix.trace (L0yᴴ * L0y) := by
    simpa using hIP (Q := 1) (by simp) ⟨1, 0, by simp⟩
  have h1U := hIP hUyL hUy_span
  have h1Q0 := hIP hQ0yL (hSpanToHy hQ0span)
  have h1Q1 := hIP hQ1yL (hSpanToHy hQ1span)
  change (c0 : ℂ) * Matrix.trace (L0yᴴ * E) + (c1 : ℂ) * Matrix.trace (L0yᴴ * (Uyᴴ * E * Uy)) +
      (c0' : ℂ) * Matrix.trace (L0yᴴ * (Q0yᴴ * E * Q0y)) +
      (c1' : ℂ) * Matrix.trace (L0yᴴ * (Q1yᴴ * E * Q1y)) = 0 at hTr0
  rw [h1I, h1U, h1Q0, h1Q1] at hTr0
  have hSumPos : ((c0 + c1 + c0' + c1' : ℝ) : ℂ) * (2 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)) (by norm_num)
  have hFrob0 : Matrix.trace (L0yᴴ * L0y) = 0 := by
    have hFac : (((c0 + c1 + c0' + c1' : ℝ) : ℂ) * (2 : ℂ)⁻¹) * Matrix.trace (L0yᴴ * L0y) = 0 := by
      push_cast; linear_combination hTr0
    exact (mul_eq_zero.mp hFac).resolve_left hSumPos
  -- Yet `L0y (1 - t) t = (Hy (1 - t) t) ^ 2 ≠ 0`, so `Re(Tr(L0yᴴ * L0y)) > 0`!
  have hL0y_entry_nz : L0y (1 - t) t ≠ 0 := by
    have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
    have hE0 : E (1 - t) t = 0 := by simp [E, matUnit, ht_ne.symm]
    have hHEH : (Hy * E * Hy) (1 - t) t = Hy (1 - t) t * Hy (1 - t) t := by
      simp only [E, Matrix.mul_apply, matUnit]
      rw [Finset.sum_eq_single (1 - t)]
      · rw [Finset.sum_eq_single t]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exact (h0 (Finset.mem_univ t)).elim
      · intro k _ hk; rw [Finset.sum_eq_zero (fun k' _ => by simp [hk]), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
    have hHy_off_nz : Hy (1 - t) t ≠ 0 := by
      rcases qubit_cases t with rfl | rfl
      · simp only [sub_zero, Hy, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
          (mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hS01_nz))
      · simp only [sub_self, Hy, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
          (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hS01_nz)
    dsimp only [L0y]; rw [Matrix.add_apply, hE0, zero_add, hHEH]
    exact mul_ne_zero hHy_off_nz hHy_off_nz
  have hRe := congrArg Complex.re hFrob0
  have hNormSq : (Matrix.trace (L0yᴴ * L0y)).re = ∑ i : Qubit, ∑ j : Qubit, ‖L0y j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hNormSq, Complex.zero_re] at hRe
  have hZeroEntry : ‖L0y (1 - t) t‖ ^ 2 = 0 := by
    simp only [Fin.sum_univ_two] at hRe
    rcases qubit_cases t with rfl | rfl <;>
      (simp only [sub_zero, sub_self];
       nlinarith [sq_nonneg ‖L0y 0 0‖, sq_nonneg ‖L0y 0 1‖, sq_nonneg ‖L0y 1 0‖, sq_nonneg ‖L0y 1 1‖])
  exact hL0y_entry_nz (norm_eq_zero.mp (sq_eq_zero_iff.mp hZeroEntry))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For a `2×2` unitary `W0`, if `W0ᴴ * |uY t⟩⟨uY (1-t)| * W0 = κ • |uY t⟩⟨uY (1-t)|` (`κ ≠ 0`),
then `uYMatᴴ * W0 * uYMat` is diagonal! -/
lemma uY_diag_of_conj_nilp_smul {t : Qubit} {κ : ℂ} (hκ : κ ≠ 0)
    {W0 : CMatrix Qubit Qubit} (hW0L : W0ᴴ * W0 = 1)
    (hEq : W0ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * W0 =
      κ • Matrix.vecMulVec (uY t) (star (uY (1 - t)))) :
    (uYMatᴴ * W0 * uYMat) 0 1 = 0 ∧ (uYMatᴴ * W0 * uYMat) 1 0 = 0 := by
  obtain ⟨hUL, hUR⟩ := uYMat_unitary
  let Wy : CMatrix Qubit Qubit := uYMatᴴ * W0 * uYMat
  have hWyL : Wyᴴ * Wy = 1 := by
    calc Wyᴴ * Wy = uYMatᴴ * W0ᴴ * (uYMat * uYMatᴴ) * W0 * uYMat := by
          simp only [Wy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = uYMatᴴ * (W0ᴴ * W0) * uYMat := by rw [hUR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hW0L, Matrix.mul_one, hUL]
  have hConj : Wyᴴ * matUnit t (1 - t) * Wy = κ • matUnit t (1 - t) := by
    have h1 := congrArg (fun Z => uYMatᴴ * Z * uYMat) hEq
    dsimp only at h1
    rw [Matrix.mul_smul, Matrix.smul_mul, uYMat_conj_nilp t] at h1
    have hL : uYMatᴴ * (W0ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * W0) * uYMat =
        Wyᴴ * matUnit t (1 - t) * Wy := by
      rw [← uYMat_conj_nilp t]
      calc uYMatᴴ * (W0ᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * W0) * uYMat
          = uYMatᴴ * W0ᴴ * (uYMat * uYMatᴴ) * Matrix.vecMulVec (uY t) (star (uY (1 - t))) *
              (uYMat * uYMatᴴ) * W0 * uYMat := by rw [hUR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Wyᴴ * (uYMatᴴ * Matrix.vecMulVec (uY t) (star (uY (1 - t))) * uYMat) * Wy := by
            simp only [Wy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rwa [hL] at h1
  have hEntry : ∀ i j : Qubit, (Wyᴴ * matUnit t (1 - t) * Wy) i j = star (Wy t i) * Wy (1 - t) j := by
    intro i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
    rw [Finset.sum_eq_single (1 - t)]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hk; simp [hk]
      · intro h0; exact (h0 (Finset.mem_univ t)).elim
    · intro k _ hk; rw [Finset.sum_eq_zero (fun k' _ => by simp [hk]), zero_mul]
    · intro h0; exact (h0 (Finset.mem_univ (1 - t))).elim
  have ht_ne : t ≠ 1 - t := by rcases qubit_cases t with rfl | rfl <;> decide
  have hAt := congrFun (congrFun hConj t) (1 - t)
  simp only [hEntry, Matrix.smul_apply, smul_eq_mul, matUnit, and_self, ite_true, mul_one] at hAt
  have hWtt_nz : Wy t t ≠ 0 := fun h0 => hκ (by rw [h0, star_zero, zero_mul] at hAt; exact hAt.symm)
  have hW11_nz : Wy (1 - t) (1 - t) ≠ 0 := fun h0 => hκ (by rw [h0, mul_zero] at hAt; exact hAt.symm)
  have hOff1 : Wy (1 - t) t = 0 := by
    have h := congrFun (congrFun hConj t) t
    simp only [hEntry, Matrix.smul_apply, smul_eq_mul, matUnit, ht_ne, and_false, ite_false, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hWtt_nz)
  have hOff2 : Wy t (1 - t) = 0 := by
    have h := congrFun (congrFun hConj (1 - t)) (1 - t)
    simp only [hEntry, Matrix.smul_apply, smul_eq_mul, matUnit, ht_ne.symm, false_and, ite_false, mul_zero] at h
    exact star_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hW11_nz)
  rcases qubit_cases t with rfl | rfl
  · exact ⟨by simpa using hOff2, by simpa using hOff1⟩
  · exact ⟨by simpa using hOff1, by simpa using hOff2⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- For a `2×2` unitary `U` whose `uY`-conjugate is diagonal, extract its `uY`-eigenvalues `lam 0, lam 1`
with `‖lam a‖ = 1` and `∑ a', star (uY s a') * (U * L) a' p = lam s * ∑ a', star (uY s a') * L a' p`! -/
lemma uY_diag_eigenvalues {U : CMatrix Qubit Qubit} (hUL : Uᴴ * U = 1)
    (h01 : (uYMatᴴ * U * uYMat) 0 1 = 0) (h10 : (uYMatᴴ * U * uYMat) 1 0 = 0) :
    ∃ lam : Qubit → ℂ, (∀ s, ‖lam s‖ = 1) ∧
      U = uYMat * Matrix.diagonal lam * uYMatᴴ ∧
      (∀ (s : Qubit) (v : Qubit → ℂ),
        ∑ a' : Qubit, star (uY s a') * (∑ b' : Qubit, U a' b' * v b') =
        lam s * ∑ b' : Qubit, star (uY s b') * v b') := by
  obtain ⟨huL, huR⟩ := uYMat_unitary
  let Uy := uYMatᴴ * U * uYMat
  let lam : Qubit → ℂ := fun s => Uy s s
  have hUyL : Uyᴴ * Uy = 1 := by
    calc Uyᴴ * Uy = uYMatᴴ * Uᴴ * (uYMat * uYMatᴴ) * U * uYMat := by
          simp only [Uy, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = uYMatᴴ * (Uᴴ * U) * uYMat := by rw [huR]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, huL]
  have hNorm : ∀ s, ‖lam s‖ = 1 := by
    intro s
    have h := congrFun (congrFun hUyL s) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Fin.sum_univ_two] at h
    have hSq : star (lam s) * lam s = 1 := by
      rcases qubit_cases s with rfl | rfl
      · simpa [lam, Uy, h10] using h
      · simpa [lam, Uy, h01] using h
    have hRe := congrArg Complex.re hSq
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hRe
    nlinarith [norm_nonneg (lam s)]
  have hDiag : Uy = Matrix.diagonal lam := by
    ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp [lam, Uy, h01, h10]
  have hUeq : U = uYMat * Matrix.diagonal lam * uYMatᴴ := by
    calc U = (uYMat * uYMatᴴ) * U * (uYMat * uYMatᴴ) := by rw [huR, Matrix.one_mul, Matrix.mul_one]
      _ = uYMat * Uy * uYMatᴴ := by simp only [Uy, Matrix.mul_assoc]
      _ = uYMat * Matrix.diagonal lam * uYMatᴴ := by rw [hDiag]
  refine ⟨lam, hNorm, hUeq, fun s v => ?_⟩
  have hRow : ∀ b' : Qubit, ∑ a' : Qubit, star (uY s a') * U a' b' = lam s * star (uY s b') := by
    intro b'
    have hAt := congrFun (congrFun (show uYMatᴴ * U = Matrix.diagonal lam * uYMatᴴ by
      rw [hUeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, huL, Matrix.one_mul]) s) b'
    simpa [uYMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two] using hAt
  calc ∑ a' : Qubit, star (uY s a') * (∑ b' : Qubit, U a' b' * v b')
      = ∑ b' : Qubit, (∑ a' : Qubit, star (uY s a') * U a' b') * v b' := by
          simp only [Fin.sum_univ_two]; ring
    _ = ∑ b' : Qubit, (lam s * star (uY s b')) * v b' := by simp_rw [hRow]
    _ = lam s * ∑ b' : Qubit, star (uY s b') * v b' := by simp only [Fin.sum_univ_two]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- **Positive-Definite `uY`-Diagonal Trace Nonvanishing (`trace_posDef_mul_uY_diag_ne_zero`):**
If `L0 : CMatrix Qubit Qubit` is positive semidefinite with `L0.det ≠ 0`, and `U0 = uYMat * diag(lam) * uYMatᴴ`
with `‖lam 0‖ = ‖lam 1‖ = 1` and `∀ γ, U0 ≠ γ • pauliOp 2`, then `Matrix.trace (L0 * U0ᴴ) ≠ 0`! -/
lemma trace_posDef_mul_uY_diag_ne_zero
    {L0 U0 : CMatrix Qubit Qubit} {lam : Qubit → ℂ}
    (hL0_psd : L0.PosSemidef) (hL0_det : L0.det ≠ 0)
    (hLamNorm : ∀ s, ‖lam s‖ = 1)
    (hU0_eq : U0 = uYMat * Matrix.diagonal lam * uYMatᴴ)
    (hNoY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2) :
    Matrix.trace (L0 * U0ᴴ) ≠ 0 := by
  obtain ⟨huL, huR⟩ := uYMat_unitary
  let L0y : CMatrix Qubit Qubit := uYMatᴴ * L0 * uYMat
  have hTrEq : Matrix.trace (L0 * U0ᴴ) = L0y 0 0 * star (lam 0) + L0y 1 1 * star (lam 1) := by
    have hU0H : U0ᴴ = uYMat * (Matrix.diagonal lam)ᴴ * uYMatᴴ := by
      rw [hU0_eq]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hU0H]
    calc Matrix.trace (L0 * (uYMat * (Matrix.diagonal lam)ᴴ * uYMatᴴ))
        = Matrix.trace ((L0 * uYMat * (Matrix.diagonal lam)ᴴ) * uYMatᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (uYMatᴴ * (L0 * uYMat * (Matrix.diagonal lam)ᴴ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (L0y * (Matrix.diagonal lam)ᴴ) := by simp only [L0y, Matrix.mul_assoc]
      _ = L0y 0 0 * star (lam 0) + L0y 1 1 * star (lam 1) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  -- Each `L0y s s` is a strictly positive real!
  have hDiagPos : ∀ s : Qubit, ∃ r : ℝ, 0 < r ∧ L0y s s = (r : ℂ) := by
    intro s
    let v : Qubit → ℂ := uY s
    have hv_nz : v ≠ 0 := fun h => uY_ne_zero s 0 (congrFun h 0)
    have hEqV : L0y s s = star v ⬝ᵥ L0.mulVec v := by
      simp only [L0y, v, uYMat, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, Fin.sum_univ_two]; ring
    have hPSD := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL0_psd).2 v
    have hReal : (L0y s s).im = 0 ∧ 0 ≤ (L0y s s).re := by
      rw [hEqV]; rw [Complex.le_def] at hPSD; exact ⟨hPSD.2.symm, hPSD.1⟩
    have hNe0 : L0y s s ≠ 0 := by
      intro h0
      rw [hEqV] at h0
      have hLv : L0.mulVec v = 0 := by
        -- Elementary Cauchy-Schwarz on `0 ≤ ⟨v + t w | L0 | v + t w⟩` (`w = L0 *ᵥ v`, `t : ℝ`)!
        let w : Qubit → ℂ := L0.mulVec v
        have hHerm : L0ᴴ = L0 := hL0_psd.1.eq
        have hWV : star w ⬝ᵥ L0.mulVec v = star w ⬝ᵥ w := rfl
        have hVW : star v ⬝ᵥ L0.mulVec w = star w ⬝ᵥ w := by
          have h1 : star v ⬝ᵥ L0.mulVec w = star (L0ᴴ.mulVec v) ⬝ᵥ w := by
            simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
              Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          rw [h1, hHerm]
        have hWnorm : (star w ⬝ᵥ w).re = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Complex.add_re]
          rw [mul_comm (star (w 0)), mul_comm (star (w 1)), Complex.star_def,
            Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hNonneg : ∀ t : ℝ, 0 ≤ 2 * t * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) + t ^ 2 * (star w ⬝ᵥ L0.mulVec w).re := by
          intro t
          have hP := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL0_psd).2 (v + (t : ℂ) • w)
          rw [Complex.le_def] at hP
          have hExp : star (v + (t : ℂ) • w) ⬝ᵥ L0.mulVec (v + (t : ℂ) • w) =
              (star v ⬝ᵥ L0.mulVec v) + (t : ℂ) * (star v ⬝ᵥ L0.mulVec w) +
              (t : ℂ) * (star w ⬝ᵥ L0.mulVec v) + ((t : ℂ) ^ 2) * (star w ⬝ᵥ L0.mulVec w) := by
            simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
              smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two]
            ring
          have hRe := hP.1
          rw [hExp, h0, hVW, hWV, zero_add] at hRe
          have hSimp : ((t : ℂ) * (star w ⬝ᵥ w) + (t : ℂ) * (star w ⬝ᵥ w) +
              (t : ℂ) ^ 2 * (star w ⬝ᵥ L0.mulVec w)).re =
              2 * t * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) + t ^ 2 * (star w ⬝ᵥ L0.mulVec w).re := by
            have hT2 : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by norm_cast
            rw [hT2, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hWnorm]
            ring
          rwa [hSimp] at hRe
        have hWquad_nn : 0 ≤ (star w ⬝ᵥ L0.mulVec w).re := by
          have hP := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL0_psd).2 w
          rw [Complex.le_def] at hP; exact hP.1
        have hN0 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 0 := by
          by_contra hNe
          have hPos : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hNe)
          let M : ℝ := 1 + (star w ⬝ᵥ L0.mulVec w).re
          have hM : 0 < M := by linarith
          have hAt := hNonneg (-(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) / M)
          have hMul := mul_nonneg hAt (sq_nonneg M)
          have hAlg : (2 * (-(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) / M) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) +
              (-(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) / M) ^ 2 * (star w ⬝ᵥ L0.mulVec w).re) * M ^ 2 =
              -(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) ^ 2 * (2 * M - (star w ⬝ᵥ L0.mulVec w).re) := by
            field_simp [hM.ne']; ring
          rw [hAlg] at hMul
          nlinarith [sq_pos_of_pos hPos]
        ext i; rcases qubit_cases i with rfl | rfl <;>
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]))
      exact hL0_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_nz, hLv⟩)
    refine ⟨(L0y s s).re, lt_of_le_of_ne hReal.2 (fun h => hNe0 (Complex.ext h.symm hReal.1)),
      Complex.ext rfl (by simp [hReal.1])⟩
  obtain ⟨r0, hr0, hL00⟩ := hDiagPos 0
  obtain ⟨r1, hr1, hL11⟩ := hDiagPos 1
  rw [hTrEq, hL00, hL11]
  intro hZ
  have hEq : (r0 : ℂ) * star (lam 0) = -((r1 : ℂ) * star (lam 1)) := eq_neg_of_add_eq_zero_left hZ
  have hN := congrArg norm hEq
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hr1.le,
    norm_star, norm_star, hLamNorm 0, hLamNorm 1, mul_one, mul_one] at hN
  subst hN
  have hLamOpp : lam 1 = -lam 0 := by
    have hS : star (lam 0) + star (lam 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination hZ : (r0 : ℂ) * (star (lam 0) + star (lam 1)) = 0)).resolve_left
        (Complex.ofReal_ne_zero.mpr hr0.ne')
    have hUn := congrArg star hS
    simp only [star_add, star_star, star_zero] at hUn
    linear_combination hUn
  apply hNoY (lam 0)
  have hY : pauliOp 2 = uYMat * Matrix.diagonal ![(1 : ℂ), -1] * uYMatᴴ := by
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
  rw [hU0_eq, hY, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1; congr 1
  ext i j; rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
    simp [hLamOpp]

/-! ### Part 5B: Unpacking `ColRayB2` in Direct (`A, B`) Coordinates & `L6-Master` -/

/-- Direct `(A, B)`-coordinate unpacking of `ColRayB2 W m` under `TypeIICell_RankGe3 ctx`. -/
lemma colRayB2_unpack
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) {m : Bus} (hB2 : ColRayB2 W m) :
    ∃ (m1 r0 r1 : Bus) (UB U0 : CMatrix Qubit Qubit) (L00 L10 : CMatrix Qubit Path),
      m1 ≠ m ∧ r0 ≠ r1 ∧
      UBᴴ * UB = 1 ∧ UB * UBᴴ = 1 ∧
      U0ᴴ * U0 = 1 ∧ U0 * U0ᴴ = 1 ∧
      L00 * L00ᴴ = 1 ∧ L10 * L10ᴴ = 1 ∧ L00 * L10ᴴ = 0 ∧
      L00 * ctx.ω.matrix * L00ᴴ = L10 * ctx.ω.matrix * L10ᴴ ∧
      (L00 * ctx.ω.matrix * L00ᴴ).det ≠ 0 ∧
      (∀ γ : ℂ, U0 ≠ γ • pauliOp 2) ∧
      (∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0) ∧
      (∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0) ∧
      (∀ a b c d, W ((c, d), r0) ((a, b), m) = UB d 0 * L00 c (a, b)) ∧
      (∀ a b c d, W ((c, d), r0) ((a, b), m1) = UB d 1 * (U0 * L00) c (a, b)) ∧
      (∀ a b c d, W ((c, d), r1) ((a, b), m) = UB d 0 * L10 c (a, b)) ∧
      (∀ a b c d, W ((c, d), r1) ((a, b), m1) = -(UB d 1 * (U0 * L10) c (a, b))) := by
  obtain ⟨m1, r0, r1, UB, U0, U1, L00s, L10s, hm1, hr01, hUBL, hUBR,
    hU0L, hU0R, hU1L, hU1R, hL00s, hL10s, hLorths, hSuppColS, hSuppRowS,
    hW00s, hW01s, hW10s, hW11s⟩ := hB2
  have hW_swap : swapWholeMatrix W ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G; rwa [swapWholeMatrix_involutive]
  obtain ⟨hLeqS, hLdetS, hUeq, hNoY⟩ := colRayA2_props data.swap ((typeIICell_RankGe3_swap ctx).mpr hKer)
    hW_swap hm1 hr01 hUBL hUBR hU0L hU0R hU1L hU1R hL00s hL10s hLorths hSuppColS hSuppRowS
    hW00s hW01s hW10s hW11s
  subst U1
  let L00 : CMatrix Qubit Path := Matrix.of fun c p => L00s c (p.2, p.1)
  let L10 : CMatrix Qubit Path := Matrix.of fun c p => L10s c (p.2, p.1)
  have hSwProd : ∀ (L M : CMatrix Qubit Path),
      (Matrix.of fun (c : Qubit) (p : Path) => L c (p.2, p.1)) *
        (Matrix.of fun (c : Qubit) (p : Path) => M c (p.2, p.1))ᴴ = L * Mᴴ := by
    intro L M; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have hSwOmega : ∀ (L : CMatrix Qubit Path),
      (Matrix.of fun (c : Qubit) (p : Path) => L c (p.2, p.1)) * ctx.ω.matrix *
        (Matrix.of fun (c : Qubit) (p : Path) => L c (p.2, p.1))ᴴ = L * ctx.swap.ω.matrix * Lᴴ := by
    intro L; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ => rfl
  have hU_eff : ∀ (L : CMatrix Qubit Path) (c a b : Qubit),
      (U0 * (Matrix.of fun (c : Qubit) (p : Path) => L c (p.2, p.1))) c (a, b) = (U0 * L) c (b, a) := by
    intro L c a b; simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨m1, r0, r1, UB, U0, L00, L10, hm1, hr01, hUBL, hUBR, hU0L, hU0R,
    by rw [hSwProd, hL00s], by rw [hSwProd, hL10s], by rw [hSwProd, hLorths],
    by rw [hSwOmega, hSwOmega, hLeqS], by rw [hSwOmega]; exact hLdetS, hNoY,
    fun r h0 h1 => ⟨by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppColS r h0 h1).1,
                    by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppColS r h0 h1).2⟩,
    fun c h0 h1 => ⟨by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppRowS c h0 h1).1,
                    by simpa [swapWholeMatrix_involutive] using mediatorBlock_swapWholeMatrix_zero (hSuppRowS c h0 h1).2⟩,
    fun a b c d => by simpa [L00, swapWholeMatrix, swapWholeEquiv] using hW00s b a d c,
    fun a b c d => by rw [hU_eff]; simpa [swapWholeMatrix, swapWholeEquiv] using hW01s b a d c,
    fun a b c d => by simpa [L10, swapWholeMatrix, swapWholeEquiv] using hW10s b a d c,
    fun a b c d => by rw [hU_eff]; simpa [swapWholeMatrix, swapWholeEquiv] using hW11s b a d c⟩

/-- **Sub-Lemma `rayB2_disjoint_pairA_partner` (`L6-Master` Step 1):**
When row `r0` of `ColRayB2 W m` is paired by `g` with `r'0 ∉ {r0, r1}` (`{r0, r'0} → {k0, k'0}`),
`r'0` MUST belong to a `ColRayB2 W n0` block (`n0 ∉ {m, m1}`, partner `n0' ≠ n0`, rows `{r'0, r''0}`)
with `L'00 = W0 * L00` (`W0 ∈ U(2)`) satisfying `(Eq K₀')`:
`c_+ • E_{01} + c_- • U0ᴴ E_{01} U0 + c'_+ • Q0ᴴ E_{01} Q0 + c'_- • Q1ᴴ E_{01} Q1 = 0`! -/
lemma rayB2_disjoint_pairA_partner
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) (hKer : TypeIICell_RankGe3 ctx)
    {W : JointMat} (hW : W ∈ ctx.G) (hAuto : AutoStateRankGe3 W)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {m m1 r0 r1 : Bus} {UB U0 : CMatrix Qubit Qubit} {L00 L10 : CMatrix Qubit Path}
    (hm1 : m1 ≠ m) (_hr01 : r0 ≠ r1)
    (hUBL : UBᴴ * UB = 1) (hU0L : U0ᴴ * U0 = 1) (hNoY : ∀ γ : ℂ, U0 ≠ γ • pauliOp 2)
    (hL00 : L00 * L00ᴴ = 1) (hL10 : L10 * L10ᴴ = 1) (hLorth : L00 * L10ᴴ = 0)
    (hSuppCol : ∀ r : Bus, r ≠ r0 → r ≠ r1 → mediatorBlock W r m = 0 ∧ mediatorBlock W r m1 = 0)
    (hSuppRow : ∀ c : Bus, c ≠ m → c ≠ m1 → mediatorBlock W r0 c = 0 ∧ mediatorBlock W r1 c = 0)
    (hW00 : ∀ a b c d, W ((c, d), r0) ((a, b), m) = UB d 0 * L00 c (a, b))
    (hW01 : ∀ a b c d, W ((c, d), r0) ((a, b), m1) = UB d 1 * (U0 * L00) c (a, b))
    {r'0 k0 k'0 : Bus} {s0 t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hr'0 : r'0 ≠ r0) (hr'0_ne1 : r'0 ≠ r1) (hk0 : k0 ≠ k'0)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hzOrth : z00 * star z01 + z10 * star z11 = 0)
    (hColG0 : ∀ a c r, g (c, r) (a, r0) =
      uY s0 c * (if r = k0 then z00 * star (uY t0 a) else if r = k'0 then z10 * star (uY (1 - t0) a) else 0))
    (hColG0' : ∀ a c r, g (c, r) (a, r'0) =
      uY (1 - s0) c * (if r = k0 then z01 * star (uY t0 a) else if r = k'0 then z11 * star (uY (1 - t0) a) else 0))
    (hRowG0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0)
    (hRowG0' : ∀ a c i', g (c, k'0) (a, i') ≠ 0 → i' = r0 ∨ i' = r'0) :
    ∃ (n0 n0' r''0 : Bus) (UB' U'0 W0 : CMatrix Qubit Qubit) (L'00 L'10 : CMatrix Qubit Path)
      (sgn' : ℂ) (c0 c1 c0' c1' : ℝ),
      n0 ≠ m ∧ n0 ≠ m1 ∧ n0' ≠ m ∧ n0' ≠ m1 ∧ n0' ≠ n0 ∧ r''0 ≠ r'0 ∧
      UB'ᴴ * UB' = 1 ∧ UB' * UB'ᴴ = 1 ∧
      U'0ᴴ * U'0 = 1 ∧ U'0 * U'0ᴴ = 1 ∧ (∀ γ : ℂ, U'0 ≠ γ • pauliOp 2) ∧
      W0ᴴ * W0 = 1 ∧ W0 * W0ᴴ = 1 ∧
      L'00 * L'00ᴴ = 1 ∧ L'10 * L'10ᴴ = 1 ∧ L'00 * L'10ᴴ = 0 ∧
      L'00 = W0 * L00 ∧ (sgn' = 1 ∨ sgn' = -1) ∧
      0 < c0 ∧ 0 < c1 ∧ 0 < c0' ∧ 0 < c1' ∧
      (∀ r : Bus, r ≠ r'0 → r ≠ r''0 → mediatorBlock W r n0 = 0 ∧ mediatorBlock W r n0' = 0) ∧
      (∀ c : Bus, c ≠ n0 → c ≠ n0' → mediatorBlock W r'0 c = 0 ∧ mediatorBlock W r''0 c = 0) ∧
      (∀ a b c d, W ((c, d), r'0) ((a, b), n0) = UB' d 0 * L'00 c (a, b)) ∧
      (∀ a b c d, W ((c, d), r'0) ((a, b), n0') = sgn' * (UB' d 1 * (U'0 * L'00) c (a, b))) ∧
      (∀ a b c d, W ((c, d), r''0) ((a, b), n0) = UB' d 0 * L'10 c (a, b)) ∧
      (∀ a b c d, W ((c, d), r''0) ((a, b), n0') = (-sgn') * (UB' d 1 * (U'0 * L'10) c (a, b))) ∧
      ((c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
       (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) +
       (c0' : ℂ) • ((pauliOp 2 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * W0)) +
       (c1' : ℂ) • ((pauliOp 2 * U'0 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * U'0 * W0)) = 0) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hW'adj : W'ᴴ ∈ ctx.G := ctx.hG_adj _ hW'mem
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk0 hr'0 hColG0 hColG0' hRowG0 hRowG0'
  -- Positive real weights from `reducedB_posDef data`!
  have hQuadPos : ∀ (U : CMatrix Qubit Qubit), Uᴴ * U = 1 → ∀ j : Qubit,
      ∃ c : ℝ, 0 < c ∧
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY s0 c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s0 c2 * U d2 j = (c : ℂ) ∧
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY (1 - s0) c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s0) c2 * U d2 j = (c : ℂ) := by
    intro U hUL j
    let v : Qubit → ℂ := fun d => U d j
    have hv_nz : v ≠ 0 := fun h0 => by
      have h := congrFun (congrFun hUL j) j
      have hE : ∀ d, U d j = 0 := fun d => congrFun h0 d
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hE] at h
    have hRedHerm : (reducedB ctx.ω.matrix).IsHermitian := (reducedB_posDef data).isHermitian
    have hQuadReal : (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).im = 0 := by
      have hH : star (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) = star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
        have hE := congrFun (congrFun hRedHerm.eq d1) d2
        simp only [Matrix.conjTranspose_apply] at hE; rw [hE]; ring
      exact Complex.conj_eq_iff_im.mp hH
    have hP := (Matrix.posDef_iff_dotProduct_mulVec.mp (reducedB_posDef data)).2 (x := v) hv_nz
    have hRe : 0 < (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).re := by rw [Complex.lt_def] at hP; exact hP.1
    let c : ℝ := (2 : ℝ)⁻¹ * (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v).re
    have hc_eq : (c : ℂ) = (2 : ℂ)⁻¹ * (star v ⬝ᵥ (reducedB ctx.ω.matrix).mulVec v) := by
      apply Complex.ext
      · simp [c, Complex.mul_re]
      · rw [Complex.ofReal_im, Complex.mul_im, hQuadReal]; norm_num
    have hEval : ∀ s : Qubit,
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY s c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2 * U d2 j = (c : ℂ) := by
      intro s; rw [hc_eq]
      have h1 :
          ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
            star (uY s c1) * star (U d1 j) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2 * U d2 j =
          ∑ d1 : Qubit, ∑ d2 : Qubit, star (v d1) *
            (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY s c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2) * v d2 := by
        simp only [v, Fin.sum_univ_two]; ring
      rw [h1]; simp_rw [data.hDiagA s]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
    exact ⟨c, by dsimp only [c]; linarith, hEval s0, hEval (1 - s0)⟩
  obtain ⟨c0, hc0, hc0_s, _⟩ := hQuadPos UB hUBL 0
  obtain ⟨c1, hc1, hc1_s, _⟩ := hQuadPos UB hUBL 1
  -- Compute `{m, m1}` terms in `ctx.hAnn W'ᴴ (matUnit k0 k'0) = 0`!
  have hAdjK := (ctx.hAnn W'ᴴ hW'adj (matUnit k0 k'0) (data.hB1 k0 k'0 hk0)).1
  rw [partialTraceRight_mul_matUnit] at hAdjK
  have hBlk : ∀ r q, mediatorBlock W'ᴴ q r = (mediatorBlock W' r q)ᴴ := fun _ _ => by ext p1 p2; rfl
  have hAdjSum : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q = 0 := by
    convert hAdjK using 2 with q; simp only [hBlk, Matrix.conjTranspose_conjTranspose]
  have hW'k0_m : ∀ a b c d, W' ((c, d), k0) ((a, b), m) =
      uY s0 c * z00 * UB d 0 * ∑ a' : Qubit, star (uY t0 a') * L00 a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring
  have hW'k1_m : ∀ a b c d, W' ((c, d), k'0) ((a, b), m) =
      uY s0 c * z10 * UB d 0 * ∑ a' : Qubit, star (uY (1 - t0) a') * L00 a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW00]; simp only [Fin.sum_univ_two]; ring
  have hW'k0_m1 : ∀ a b c d, W' ((c, d), k0) ((a, b), m1) =
      uY s0 c * z00 * UB d 1 * ∑ a' : Qubit, star (uY t0 a') * (U0 * L00) a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m1) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW01]; simp only [Fin.sum_univ_two]; ring
  have hW'k1_m1 : ∀ a b c d, W' ((c, d), k'0) ((a, b), m1) =
      uY s0 c * z10 * UB d 1 * ∑ a' : Qubit, star (uY (1 - t0) a') * (U0 * L00) a' (a, b) := by
    intro a b c d; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), m1) = 0 := fun a' =>
      congrFun (congrFun (hSuppCol r'0 hr'0 hr'0_ne1).2 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hW01]; simp only [Fin.sum_univ_two]; ring
  have hW'k0_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), k0) ((a, b), q) = uY (1 - s0) c * z01 * ∑ a' : Qubit, star (uY t0 a') * W ((a', d), r'0) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hK0]
    have hz : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  have hW'k1_other : ∀ q : Bus, q ≠ m → q ≠ m1 → ∀ a b c d,
      W' ((c, d), k'0) ((a, b), q) = uY (1 - s0) c * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * W ((a', d), r'0) ((a, b), q) := by
    intro q hqm hqm1 a b c d; dsimp only [W']; rw [hK1]
    have hz : ∀ a', W ((a', d), r0) ((a, b), q) = 0 := fun a' =>
      congrFun (congrFun (hSuppRow q hqm hqm1).1 (a', d)) (a, b)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]
  -- Evaluate `(W'_{k0, q})ᴴ * ω * W'_{k'0, q}` for `q = m` and `q = m1`!
  have hBlockEval : ∀ (q : Bus) (s : Qubit) (za zb : ℂ) (c_val : ℝ) (U_B : CMatrix Qubit Qubit)
      (j_b : Qubit) (L_mat : CMatrix Qubit Path) (sgn : ℂ),
      sgn * star sgn = 1 →
      (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY s c1) * star (U_B d1 j_b) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2 * U_B d2 j_b = (c_val : ℂ)) →
      (∀ a b c d, W' ((c, d), k0) ((a, b), q) = sgn * (uY s c * za * U_B d j_b * ∑ a' : Qubit, star (uY t0 a') * L_mat a' (a, b))) →
      (∀ a b c d, W' ((c, d), k'0) ((a, b), q) = sgn * (uY s c * zb * U_B d j_b * ∑ a' : Qubit, star (uY (1 - t0) a') * L_mat a' (a, b))) →
      (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
        (star za * zb) • ((c_val : ℂ) • (L_matᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L_mat)) := by
    intro q s za zb c_val U_B j_b L_mat sgn hsgn hcEq hE0 hE1
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, mediatorBlock]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hE0, hE1]
    have hL :
        ∑ c2 : Qubit, ∑ d2 : Qubit,
          (∑ c1 : Qubit, ∑ d1 : Qubit,
            star (sgn * (uY s c1 * za * U_B d1 j_b * ∑ a' : Qubit, star (uY t0 a') * L_mat a' (a1, b1))) *
              ctx.ω.matrix (c1, d1) (c2, d2)) *
          (sgn * (uY s c2 * zb * U_B d2 j_b * ∑ a' : Qubit, star (uY (1 - t0) a') * L_mat a' (a2, b2))) =
        (sgn * star sgn) * (star za * zb) *
          (∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
            star (uY s c1) * star (U_B d1 j_b) * ctx.ω.matrix (c1, d1) (c2, d2) * uY s c2 * U_B d2 j_b) *
          (∑ a2' : Qubit, (∑ a1' : Qubit, star (L_mat a1' (a1, b1)) * (uY t0 a1' * star (uY (1 - t0) a2'))) * L_mat a2' (a2, b2)) := by
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [hL, hsgn, one_mul, hcEq]; ring
  let A0 : CMatrix Qubit Qubit :=
    (c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
    (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0)
  have hA0_ne : A0 ≠ 0 := fun hZ => by
    obtain ⟨γ, hγ⟩ := uY_nilp_neg_conj_eq_Y hc0 hc1 hU0L hZ
    exact hNoY γ hγ
  have hA0_tr : Matrix.trace A0 = 0 := by
    have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
    have hEtr : Matrix.trace (Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))) = 0 := by
      have h := uY_orth (1 - t0) t0; rw [if_neg ht_ne.symm] at h
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using h
    have hUtr : Matrix.trace (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) = 0 := by
      rw [Matrix.trace_mul_cycle, hU0L |> fun _ => mul_eq_one_comm.mp hU0L, Matrix.one_mul, hEtr]
    simp [A0, Matrix.trace_add, Matrix.trace_smul, hEtr, hUtr]
  have hTermM_sum : (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m +
      (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 =
      (star z00 * z10) • (L00ᴴ * A0 * L00) := by
    have hTm := hBlockEval m s0 z00 z10 c0 UB 0 L00 1 (by simp) hc0_s
      (fun a b c d => by simp [hW'k0_m]) (fun a b c d => by simp [hW'k1_m])
    have hTm1 := hBlockEval m1 s0 z00 z10 c1 UB 1 (U0 * L00) 1 (by simp) hc1_s
      (fun a b c d => by simp [hW'k0_m1]) (fun a b c d => by simp [hW'k1_m1])
    rw [hTm, hTm1]
    simp only [A0, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
  have hLA0L_ne : (star z00 * z10) • (L00ᴴ * A0 * L00) ≠ 0 := by
    intro h0
    have h1 : L00ᴴ * A0 * L00 = 0 :=
      (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10))
    have h2 : A0 = 0 := by
      calc A0 = (L00 * L00ᴴ) * A0 * (L00 * L00ᴴ) := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
        _ = L00 * (L00ᴴ * A0 * L00) * L00ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
    exact hA0_ne h2
  -- Hence there exists `n0 ∉ {m, m1}` with `W'|_{k0, n0} ≠ 0 ∧ W'|_{k'0, n0} ≠ 0` (so `W|_{r'0, n0} ≠ 0`)!
  have hExN : ∃ n0 : Bus, n0 ≠ m ∧ n0 ≠ m1 ∧ mediatorBlock W' k0 n0 ≠ 0 ∧ mediatorBlock W' k'0 n0 ≠ 0 := by
    by_contra hAll; push_neg at hAll
    have hSub : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
        (mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m +
        (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1 := by
      have h1 : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
          ∑ q ∈ ({m, m1} : Finset Bus), (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        by_cases h0 : mediatorBlock W' k0 q = 0
        · rw [h0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
        · rw [hAll q hq.1 hq.2 h0, Matrix.mul_zero]
      rw [h1, Finset.sum_pair hm1.symm]
    rw [hSub, hTermM_sum] at hAdjSum; exact hLA0L_ne hAdjSum
  obtain ⟨n0, hn0_m, hn0_m1, hW'k0_n0_nz, hW'k1_n0_nz⟩ := hExN
  have hWr'0_n0_nz : mediatorBlock W r'0 n0 ≠ 0 := fun hZ => hW'k0_n0_nz <| by
    ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), n0) = 0; rw [hW'k0_other n0 hn0_m hn0_m1]
    have hz : ∀ a', W ((a', d), r'0) ((a, b), n0) = 0 := fun a' => congrFun (congrFun hZ (a', d)) (a, b)
    simp [hz]
  -- Helper kills for `RowRayA2`-shaped `r'0` and `RowRayAB4 W r'0`!
  have hKillRowA2 : ∀ (UAn : CMatrix Qubit Qubit) (Rn : CMatrix Qubit Path),
      Rn * Rnᴴ = 1 → (∀ a b c d, W ((c, d), r'0) ((a, b), n0) = UAn c 0 * Rn d (a, b)) → False := by
    intro UAn Rn hRn hWr'0_n0
    have h11 : 1 - (1 - s0) = s0 := by rcases qubit_cases s0 with rfl | rfl <;> decide
    have hAlign := colRayA2_disjoint_pairA_align data hW hg hr'0.symm hk0 hz01 hz11 hRn hWr'0_n0
      (hSuppRow n0 hn0_m hn0_m1).1 hColG0' (fun a c r => by rw [h11]; exact hColG0 a c r)
      (fun a c i' h => (hRowG0 a c i' h).symm) (fun a c i' h => (hRowG0' a c i' h).symm)
    rcases hAlign with hA | hB
    · apply hW'k0_n0_nz
      ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), n0) = 0; rw [hW'k0_other n0 hn0_m hn0_m1]
      simp_rw [hWr'0_n0]
      calc uY (1 - s0) c * z01 * ∑ a' : Qubit, star (uY t0 a') * (UAn a' 0 * Rn d (a, b))
          = uY (1 - s0) c * z01 * Rn d (a, b) * ∑ a' : Qubit, star (uY t0 a') * UAn a' 0 := by
              simp only [Fin.sum_univ_two]; ring
        _ = 0 := by rw [hA, mul_zero]
    · apply hW'k1_n0_nz
      ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k'0) ((a, b), n0) = 0; rw [hW'k1_other n0 hn0_m hn0_m1]
      simp_rw [hWr'0_n0]
      calc uY (1 - s0) c * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * (UAn a' 0 * Rn d (a, b))
          = uY (1 - s0) c * z11 * Rn d (a, b) * ∑ a' : Qubit, star (uY (1 - t0) a') * UAn a' 0 := by
              simp only [Fin.sum_univ_two]; ring
        _ = 0 := by rw [hB, mul_zero]
  have hKillRowAB4 : RowRayAB4 W r'0 → False := by
    intro hRowG0'
    obtain ⟨ψ0, f0, hf0⟩ := rowRayAB4_rank1_input hRowG0'
    let sc : ℂ := ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s0) c1 * z01 * ∑ a' : Qubit, star (uY t0 a') * f0 q (a', d1)) *
          ctx.ω.matrix (c1, d1) (c2, d2) *
          (uY (1 - s0) c2 * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * f0 q (a', d2))
    have hRank1 : (star z00 * z10) • (L00ᴴ * A0 * L00) = (-sc) • Matrix.vecMulVec ψ0 (star ψ0) := by
      ext p1 p2
      have hAt := congrFun (congrFun hAdjSum p1) p2
      have hSplit :
          (∑ q : Bus, ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2) =
          (((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m) p1 p2 +
           ((mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) p1 p2) +
          ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Bus => q ≠ m ∧ q ≠ m1)]
        have hRest : ∑ q ∈ Finset.univ.filter (fun q : Bus => ¬(q ≠ m ∧ q ≠ m1)),
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 =
            ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m) p1 p2 +
            ((mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) p1 p2 := by
          have hSet : Finset.univ.filter (fun q : Bus => ¬(q ≠ m ∧ q ≠ m1)) = {m, m1} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]; tauto
          rw [hSet, Finset.sum_pair hm1.symm]
        rw [hRest, add_comm]
      have hOther : ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
          ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 =
          sc * (ψ0 p1 * star (ψ0 p2)) := by
        dsimp only [sc]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have h0 : ∀ c1 d1, W' ((c1, d1), k0) (p1, q) =
            star (ψ0 p1) * (uY (1 - s0) c1 * z01 * ∑ a' : Qubit, star (uY t0 a') * f0 q (a', d1)) := fun c1 d1 => by
          rcases p1 with ⟨a1, b1⟩; rw [hW'k0_other q hq.1 hq.2 a1 b1 c1 d1]; simp_rw [hf0]
          simp only [Fin.sum_univ_two]; ring
        have h1 : ∀ c2 d2, W' ((c2, d2), k'0) (p2, q) =
            star (ψ0 p2) * (uY (1 - s0) c2 * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * f0 q (a', d2)) := fun c2 d2 => by
          rcases p2 with ⟨a2, b2⟩; rw [hW'k1_other q hq.1 hq.2 a2 b2 c2 d2]; simp_rw [hf0]
          simp only [Fin.sum_univ_two]; ring
        simp_rw [h0, h1, star_mul', star_star]; simp only [Fin.sum_univ_two]; ring
      rw [Matrix.zero_apply, Matrix.sum_apply, hSplit, ← Matrix.add_apply, hTermM_sum, hOther] at hAt
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply] at hAt ⊢
      linear_combination hAt
    let v : Qubit → ℂ := L00.mulVec ψ0
    have hZ_nz : star z00 * z10 ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)
    have hA0_rank1 : A0 = ((star z00 * z10)⁻¹ * (-sc)) • Matrix.vecMulVec v (star v) := by
      have h1 := congrArg (fun M => L00 * M * L00ᴴ) hRank1
      dsimp only at h1
      have hL : L00 * ((star z00 * z10) • (L00ᴴ * A0 * L00)) * L00ᴴ = (star z00 * z10) • A0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
        calc L00 * (L00ᴴ * A0 * L00) * L00ᴴ = (L00 * L00ᴴ) * A0 * (L00 * L00ᴴ) := by simp only [Matrix.mul_assoc]
          _ = A0 := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
      have hR : L00 * ((-sc) • Matrix.vecMulVec ψ0 (star ψ0)) * L00ᴴ = (-sc) • Matrix.vecMulVec v (star v) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
        ext i j; simp only [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by ring
      rw [hL, hR] at h1
      calc A0 = (star z00 * z10)⁻¹ • ((star z00 * z10) • A0) := by rw [smul_smul, inv_mul_cancel₀ hZ_nz, one_smul]
        _ = (star z00 * z10)⁻¹ • ((-sc) • Matrix.vecMulVec v (star v)) := by rw [h1]
        _ = ((star z00 * z10)⁻¹ * (-sc)) • Matrix.vecMulVec v (star v) := by rw [smul_smul]
    have hTr0 := hA0_tr
    rw [hA0_rank1, Matrix.trace_smul, smul_eq_mul] at hTr0
    rcases mul_eq_zero.mp hTr0 with hK0_z | hVv_z
    · exact hA0_ne (by rw [hA0_rank1, hK0_z, zero_smul])
    · have hV0 : v = 0 := by
        have hRe := congrArg Complex.re hVv_z
        have hSum : (Matrix.trace (Matrix.vecMulVec v (star v))).re = ∑ i : Qubit, ‖v i‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hSum, Complex.zero_re] at hRe
        ext i
        have hN0 : ‖v i‖ ^ 2 = 0 := by
          simp only [Fin.sum_univ_two] at hRe
          rcases qubit_cases i with rfl | rfl <;> nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hN0)
      exact hA0_ne (by rw [hA0_rank1, hV0]; ext i j; simp)
  -- Classify `hAuto n0 : AutoColRankGe3 W n0`!
  rcases hAuto n0 with hSoleN | hRayA2N | hRayB2N | hRayAB4N | hHMAN | hHMBN
  · -- Kill `ColSole W n0` via `nilp_rank2_ne_coisom_conj`!
    exfalso
    obtain ⟨rn, hSuppColN, hSuppRowN⟩ := hSoleN
    have hrn : r'0 = rn := by by_contra h; exact hWr'0_n0_nz (hSuppColN r'0 h)
    subst hrn
    obtain ⟨hXL, hXR⟩ := colSole_unitary (ctx.hG_unit W hW).1 (ctx.hG_unit W hW).2 hSuppColN hSuppRowN
    set X : CMatrix Path Path := mediatorBlock W r'0 n0
    have hSub : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
        ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m +
         (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) +
        (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 := by
      have h1 : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
          ∑ q ∈ ({n0, m, m1} : Finset Bus), (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        have hZ : mediatorBlock W' k0 q = 0 := by
          ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), q) = 0
          rw [hW'k0_other q hq.2.1 hq.2.2]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), q) = 0 := fun a' =>
            congrFun (congrFun (hSuppRowN q hq.1) (a', d)) (a, b)
          simp [hz]
        rw [hZ, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [h1, Finset.sum_insert (by simp [hn0_m, hn0_m1]), Finset.sum_pair hm1.symm, add_comm]
    have hTermN : (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 =
        (star z01 * z11) • (Xᴴ * (Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) ⊗ₖ
          omegaBlockB ctx.ω.matrix (1 - s0) (1 - s0)) * X) := by
      ext p1 p2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, mediatorBlock,
        omegaBlockB, Matrix.of_apply, X]
      rw [Fintype.sum_prod_type]
      have hE0 : ∀ c1 d1, W' ((c1, d1), k0) (p1, n0) =
          uY (1 - s0) c1 * z01 * ∑ a' : Qubit, star (uY t0 a') * W ((a', d1), r'0) (p1, n0) := fun c1 d1 => by
        rcases p1 with ⟨a1, b1⟩; exact hW'k0_other n0 hn0_m hn0_m1 a1 b1 c1 d1
      have hE1 : ∀ c2 d2, W' ((c2, d2), k'0) (p2, n0) =
          uY (1 - s0) c2 * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * W ((a', d2), r'0) (p2, n0) := fun c2 d2 => by
        rcases p2 with ⟨a2, b2⟩; exact hW'k1_other n0 hn0_m hn0_m1 a2 b2 c2 d2
      simp_rw [Fintype.sum_prod_type, hE0, hE1]
      simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [hSub, hTermM_sum, hTermN] at hAdjSum
    have hZrel : star z01 * z11 = -(star z00 * z10) := by
      have h1 : star z00 * z11 * (z00 * star z01 + z10 * star z11) = 0 := by rw [hzOrth, mul_zero]
      have h2 : (z00 * star z00) * (star z01 * z11) + (z11 * star z11) * (star z00 * z10) = 0 := by
        linear_combination h1
      rw [norm_one_mul_star hz00, norm_one_mul_star hz11, one_mul, one_mul] at h2
      linear_combination h2
    rw [hZrel, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hAdjSum
    have hEqX := sub_eq_zero.mp ((smul_eq_zero.mp hAdjSum).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)))
    exact nilp_rank2_ne_coisom_conj (typeII_M01_det_ne_zero data (1 - s0) (1 - s0)) hXL hXR hL00 A0 hEqX.symm
  · -- Kill `ColRayA2 W n0` via `hKillRowA2`!
    exfalso
    obtain ⟨n1, ra, rb, UAn, _, _, Ra, Rb, _, _, _, _, _, _, _, _, hRa, hRb, _, hSuppColN, _,
      hWa0, _, hWb0, _⟩ := hRayA2N
    have hr'0_in : r'0 = ra ∨ r'0 = rb := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n0_nz (hSuppColN r'0 hNot.1 hNot.2).1
    rcases hr'0_in with rfl | rfl
    · exact hKillRowA2 UAn Ra hRa hWa0
    · exact hKillRowA2 UAn Rb hRb hWb0
  · -- **`ColRayB2 W n0`**! Extract `L'00 = W0 * L00` via `mul_eq_zero_of_traceless_ne_zero` + `(Eq K₀')`!
    obtain ⟨n0', ra, rb, UB', U'0, La, Lb, hn0', hrab, hUB'L, hUB'R, hU'0L, hU'0R,
      hLa, hLb, hLaborth, _hLeq', _hLdet', hNoY', hSuppColN, hSuppRowN,
      hWa0, hWa1, hWb0, hWb1⟩ := colRayB2_unpack data hKer hW hRayB2N
    have hr'0_in : r'0 = ra ∨ r'0 = rb := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n0_nz (hSuppColN r'0 hNot.1 hNot.2).1
    have hPackB : ∃ (r''0 : Bus) (L'00 L'10 : CMatrix Qubit Path) (sgn' : ℂ),
        r''0 ≠ r'0 ∧ L'00 * L'00ᴴ = 1 ∧ L'10 * L'10ᴴ = 1 ∧ L'00 * L'10ᴴ = 0 ∧ (sgn' = 1 ∨ sgn' = -1) ∧
        (∀ r : Bus, r ≠ r'0 → r ≠ r''0 → mediatorBlock W r n0 = 0 ∧ mediatorBlock W r n0' = 0) ∧
        (∀ c : Bus, c ≠ n0 → c ≠ n0' → mediatorBlock W r'0 c = 0 ∧ mediatorBlock W r''0 c = 0) ∧
        (∀ a b c d, W ((c, d), r'0) ((a, b), n0) = UB' d 0 * L'00 c (a, b)) ∧
        (∀ a b c d, W ((c, d), r'0) ((a, b), n0') = sgn' * (UB' d 1 * (U'0 * L'00) c (a, b))) ∧
        (∀ a b c d, W ((c, d), r''0) ((a, b), n0) = UB' d 0 * L'10 c (a, b)) ∧
        (∀ a b c d, W ((c, d), r''0) ((a, b), n0') = (-sgn') * (UB' d 1 * (U'0 * L'10) c (a, b))) := by
      rcases hr'0_in with rfl | rfl
      · exact ⟨rb, La, Lb, 1, hrab.symm, hLa, hLb, hLaborth, Or.inl rfl, hSuppColN, hSuppRowN,
          hWa0, fun a b c d => by simp [hWa1], hWb0, fun a b c d => by simp [hWb1]⟩
      · have hLba : Lb * Laᴴ = 0 := by
          have h := congrArg Matrix.conjTranspose hLaborth; simpa [Matrix.conjTranspose_mul] using h
        exact ⟨ra, Lb, La, -1, hrab, hLb, hLa, hLba, Or.inr rfl,
          fun r h1 h2 => hSuppColN r h2 h1,
          fun c h1 h2 => ⟨(hSuppRowN c h1 h2).2, (hSuppRowN c h1 h2).1⟩,
          hWb0, fun a b c d => by simp [hWb1], hWa0, fun a b c d => by simp [hWa1]⟩
    obtain ⟨r''0, L'00, L'10, sgn', hr''0, hL'00, hL'10, hL'orth, hsgn', hSuppColN', hSuppRowN',
      hW'0n0, hW'0n0', hW'1n0, hW'1n0'⟩ := hPackB
    have hsgn_mul : sgn' * star sgn' = 1 := by rcases hsgn' with rfl | rfl <;> simp
    have hWr'0_n0'_nz : mediatorBlock W r'0 n0' ≠ 0 := by
      intro hZ
      have hsgn_nz : sgn' ≠ 0 := by rcases hsgn' with rfl | rfl <;> norm_num
      have hUB1 : ∃ d, UB' d 1 ≠ 0 := by
        by_contra hA; push_neg at hA
        have h := congrFun (congrFun hUB'L 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
      have hUL : ∃ c p, (U'0 * L'00) c p ≠ 0 := by
        by_contra hA; push_neg at hA
        have h1 : (U'0 * L'00) * (U'0 * L'00)ᴴ = 1 := by
          calc (U'0 * L'00) * (U'0 * L'00)ᴴ = U'0 * (L'00 * L'00ᴴ) * U'0ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hL'00, Matrix.mul_one, hU'0R]
        have hZ2 : U'0 * L'00 = 0 := by ext c p; exact hA c p
        rw [hZ2, Matrix.zero_mul] at h1; have := congrFun (congrFun h1 0) 0; simp at this
      obtain ⟨d, hd⟩ := hUB1; obtain ⟨c, ⟨a, b⟩, hc⟩ := hUL
      have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), r'0) ((a, b), n0') = 0 at hAt
      rw [hW'0n0'] at hAt; exact mul_ne_zero hsgn_nz (mul_ne_zero hd hc) hAt
    have hn0'_m : n0' ≠ m := fun hEq => hWr'0_n0'_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).1)
    have hn0'_m1 : n0' ≠ m1 := fun hEq => hWr'0_n0'_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).2)
    obtain ⟨c0', hc0', _, hc0'_s⟩ := hQuadPos UB' hUB'L 0
    obtain ⟨c1', hc1', _, hc1'_s⟩ := hQuadPos UB' hUB'L 1
    let B0 : CMatrix Qubit Qubit :=
      (c0' : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
      (c1' : ℂ) • (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0)
    have hB0_ne : B0 ≠ 0 := fun hZ => by
      obtain ⟨γ, hγ⟩ := uY_nilp_neg_conj_eq_Y hc0' hc1' hU'0L hZ; exact hNoY' γ hγ
    have hB0_tr : Matrix.trace B0 = 0 := by
      have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
      have hEtr : Matrix.trace (Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))) = 0 := by
        have h := uY_orth (1 - t0) t0; rw [if_neg ht_ne.symm] at h
        simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using h
      have hUtr : Matrix.trace (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) = 0 := by
        rw [Matrix.trace_mul_cycle, hU'0R, Matrix.one_mul, hEtr]
      simp [B0, Matrix.trace_add, Matrix.trace_smul, hEtr, hUtr]
    have hTermN_sum : (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 +
        (mediatorBlock W' k0 n0')ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0' =
        (star z01 * z11) • (L'00ᴴ * B0 * L'00) := by
      have hTn0 := hBlockEval n0 (1 - s0) z01 z11 c0' UB' 0 L'00 1 (by simp) hc0'_s
        (fun a b c d => by rw [one_mul, hW'k0_other n0 hn0_m hn0_m1]; simp_rw [hW'0n0]; simp only [Fin.sum_univ_two]; ring)
        (fun a b c d => by rw [one_mul, hW'k1_other n0 hn0_m hn0_m1]; simp_rw [hW'0n0]; simp only [Fin.sum_univ_two]; ring)
      have hTn0' := hBlockEval n0' (1 - s0) z01 z11 c1' UB' 1 (U'0 * L'00) sgn' hsgn_mul hc1'_s
        (fun a b c d => by rw [hW'k0_other n0' hn0'_m hn0'_m1]; simp_rw [hW'0n0']; simp only [Fin.sum_univ_two]; ring)
        (fun a b c d => by rw [hW'k1_other n0' hn0'_m hn0'_m1]; simp_rw [hW'0n0']; simp only [Fin.sum_univ_two]; ring)
      rw [hTn0, hTn0']
      simp only [B0, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
    have hSub : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
        ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m +
         (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) +
        ((mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 +
         (mediatorBlock W' k0 n0')ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0') := by
      have h1 : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
          ∑ q ∈ ({m, m1, n0, n0'} : Finset Bus),
            (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        have hZ : mediatorBlock W' k0 q = 0 := by
          ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), q) = 0
          rw [hW'k0_other q hq.1 hq.2.1]
          have hz : ∀ a', W ((a', d), r'0) ((a, b), q) = 0 := fun a' =>
            congrFun (congrFun (hSuppRowN' q hq.2.2.1 hq.2.2.2).1 (a', d)) (a, b)
          simp [hz]
        rw [hZ, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
      rw [h1, Finset.sum_insert (by simp [hm1.symm, hn0_m.symm, hn0'_m.symm]),
        Finset.sum_insert (by simp [hn0_m1.symm, hn0'_m1.symm]), Finset.sum_pair hn0'.symm]
      abel
    have hZrel : star z01 * z11 = -(star z00 * z10) := by
      have h1 : star z00 * z11 * (z00 * star z01 + z10 * star z11) = 0 := by rw [hzOrth, mul_zero]
      have h2 : (z00 * star z00) * (star z01 * z11) + (z11 * star z11) * (star z00 * z10) = 0 := by
        linear_combination h1
      rw [norm_one_mul_star hz00, norm_one_mul_star hz11, one_mul, one_mul] at h2
      linear_combination h2
    rw [hSub, hTermM_sum, hTermN_sum, hZrel, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hAdjSum
    have hEqAB : L00ᴴ * A0 * L00 = L'00ᴴ * B0 * L'00 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hAdjSum).resolve_left
        (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)))
    -- Deduce `L10 * L'00ᴴ = 0` via `mul_eq_zero_of_traceless_ne_zero`!
    have hL10_L'00 : L10 * L'00ᴴ = 0 := by
      have hL10_0 : L10 * L00ᴴ = 0 := by
        have h := congrArg Matrix.conjTranspose hLorth; simpa [Matrix.conjTranspose_mul] using h
      have hCA : (L10 * L'00ᴴ) * B0 = 0 := by
        have h1 := congrArg (fun M => L10 * M * L'00ᴴ) hEqAB
        dsimp only at h1
        have hL : L10 * (L00ᴴ * A0 * L00) * L'00ᴴ = 0 := by
          calc L10 * (L00ᴴ * A0 * L00) * L'00ᴴ = (L10 * L00ᴴ) * A0 * L00 * L'00ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hL10_0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        have hR : L10 * (L'00ᴴ * B0 * L'00) * L'00ᴴ = (L10 * L'00ᴴ) * B0 := by
          calc L10 * (L'00ᴴ * B0 * L'00) * L'00ᴴ = (L10 * L'00ᴴ) * B0 * (L'00 * L'00ᴴ) := by simp only [Matrix.mul_assoc]
            _ = (L10 * L'00ᴴ) * B0 := by rw [hL'00, Matrix.mul_one]
        rw [hL, hR] at h1; exact h1.symm
      have hCAH : (L10 * L'00ᴴ) * B0ᴴ = 0 := by
        have h1 := congrArg (fun M => L'00 * M * L10ᴴ) hEqAB
        dsimp only at h1
        have hL : L'00 * (L00ᴴ * A0 * L00) * L10ᴴ = 0 := by
          calc L'00 * (L00ᴴ * A0 * L00) * L10ᴴ = L'00 * L00ᴴ * A0 * (L00 * L10ᴴ) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hLorth, Matrix.mul_zero]
        have hR : L'00 * (L'00ᴴ * B0 * L'00) * L10ᴴ = B0 * (L'00 * L10ᴴ) := by
          calc L'00 * (L'00ᴴ * B0 * L'00) * L10ᴴ = (L'00 * L'00ᴴ) * B0 * (L'00 * L10ᴴ) := by simp only [Matrix.mul_assoc]
            _ = B0 * (L'00 * L10ᴴ) := by rw [hL'00, Matrix.one_mul]
        rw [hL, hR] at h1
        have h2 := congrArg Matrix.conjTranspose h1.symm
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h2
      exact mul_eq_zero_of_traceless_ne_zero hB0_tr hB0_ne hCA hCAH
    have hCompL := coisom_pair_complete hL00 hL10 hLorth
    let W0 : CMatrix Qubit Qubit := L'00 * L00ᴴ
    have hL'00_L10 : L'00 * L10ᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose hL10_L'00; simpa [Matrix.conjTranspose_mul] using h
    have hL'00_eq : L'00 = W0 * L00 := by
      calc L'00 = L'00 * (L00ᴴ * L00 + L10ᴴ * L10) := by rw [hCompL, Matrix.mul_one]
        _ = (L'00 * L00ᴴ) * L00 + (L'00 * L10ᴴ) * L10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = W0 * L00 := by rw [hL'00_L10, Matrix.zero_mul, add_zero]
    have hW0R : W0 * W0ᴴ = 1 := by
      calc W0 * W0ᴴ = L'00 * (L00ᴴ * L00) * L'00ᴴ := by
            simp only [W0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = L'00 * (L00ᴴ * L00 + L10ᴴ * L10) * L'00ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
            have h0 : L'00 * (L10ᴴ * L10) * L'00ᴴ = 0 := by
              calc L'00 * (L10ᴴ * L10) * L'00ᴴ = (L'00 * L10ᴴ) * (L10 * L'00ᴴ) := by simp only [Matrix.mul_assoc]
                _ = 0 := by rw [hL'00_L10, Matrix.zero_mul]
            rw [h0, add_zero]
        _ = 1 := by rw [hCompL, Matrix.mul_one, hL'00]
    have hW0L : W0ᴴ * W0 = 1 := mul_eq_one_comm.mp hW0R
    -- Plug `L'00 = W0 * L00` into `hEqAB` and use `pauliY_conj_uY_nilp` to obtain `(Eq K₀')`!
    have hEqK0 : A0 = W0ᴴ * B0 * W0 := by
      have h1 := congrArg (fun M => L00 * M * L00ᴴ) hEqAB
      dsimp only at h1
      have hL : L00 * (L00ᴴ * A0 * L00) * L00ᴴ = A0 := by
        calc L00 * (L00ᴴ * A0 * L00) * L00ᴴ = (L00 * L00ᴴ) * A0 * (L00 * L00ᴴ) := by simp only [Matrix.mul_assoc]
          _ = A0 := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
      have hR : L00 * (L'00ᴴ * B0 * L'00) * L00ᴴ = W0ᴴ * B0 * W0 := by
        rw [hL'00_eq]
        calc L00 * ((W0 * L00)ᴴ * B0 * (W0 * L00)) * L00ᴴ
            = (L00 * L00ᴴ) * W0ᴴ * B0 * W0 * (L00 * L00ᴴ) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = W0ᴴ * B0 * W0 := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
      rwa [hL, hR] at h1
    have hEqK0' :
        (c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
        (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) +
        (c0' : ℂ) • ((pauliOp 2 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * W0)) +
        (c1' : ℂ) • ((pauliOp 2 * U'0 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * U'0 * W0)) = 0 := by
      have hQ0 : (pauliOp 2 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * W0) =
          -(W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0) := by
        calc (pauliOp 2 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * W0)
            = W0ᴴ * ((pauliOp 2)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * pauliOp 2) * W0 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = W0ᴴ * (-Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))) * W0 := by rw [pauliY_conj_uY_nilp t0]
          _ = -(W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0) := by rw [Matrix.mul_neg, Matrix.neg_mul]
      have hQ1 : (pauliOp 2 * U'0 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * U'0 * W0) =
          -(W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0) := by
        calc (pauliOp 2 * U'0 * W0)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (pauliOp 2 * U'0 * W0)
            = W0ᴴ * U'0ᴴ * ((pauliOp 2)ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * pauliOp 2) * U'0 * W0 := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = W0ᴴ * U'0ᴴ * (-Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))) * U'0 * W0 := by rw [pauliY_conj_uY_nilp t0]
          _ = -(W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0) := by
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [hQ0, hQ1]
      have hBexp : W0ᴴ * B0 * W0 =
          (c0' : ℂ) • (W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0) +
          (c1' : ℂ) • (W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0) := by
        simp only [B0, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hBexp] at hEqK0
      have hAsub : A0 - ((c0' : ℂ) • (W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0) +
          (c1' : ℂ) • (W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0)) = 0 :=
        sub_eq_zero.mpr hEqK0
      dsimp only [A0] at hAsub
      rw [smul_neg, smul_neg]
      calc (c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
            (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) +
            -((c0' : ℂ) • (W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0)) +
            -((c1' : ℂ) • (W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0))
          = (c0 : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
            (c1 : ℂ) • (U0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U0) -
            ((c0' : ℂ) • (W0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * W0) +
             (c1' : ℂ) • (W0ᴴ * (U'0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U'0) * W0)) := by abel
        _ = 0 := hAsub
    exact ⟨n0, n0', r''0, UB', U'0, W0, L'00, L'10, sgn', c0, c1, c0', c1',
      hn0_m, hn0_m1, hn0'_m, hn0'_m1, hn0', hr''0, hUB'L, hUB'R, hU'0L, hU'0R, hNoY',
      hW0L, hW0R, hL'00, hL'10, hL'orth, hL'00_eq, hsgn', hc0, hc1, hc0', hc1',
      hSuppColN', hSuppRowN', hW'0n0, hW'0n0', hW'1n0, hW'1n0', hEqK0'⟩
  · -- Kill `ColRayAB4 W n0` in 6 lines: `rowRayAB4_rank1_input` gives `A0 = sc • |v⟩⟨v|`, contradicting `Tr A0 = 0 ∧ A0 ≠ 0`!
    exfalso
    obtain ⟨rGrid, _, _, _, _, _, _, _, _, _, _, _, _, _, hSuppColG, _, _, _, _, _, hRowG, _⟩ := hRayAB4N
    have hr'0_in : ∃ a0 b0, r'0 = rGrid a0 b0 := by
      by_contra hNot; push_neg at hNot; exact hWr'0_n0_nz (hSuppColG r'0 hNot)
    obtain ⟨a0, b0, rfl⟩ := hr'0_in
    obtain ⟨ψ0, f0, hf0⟩ := rowRayAB4_rank1_input (hRowG a0 b0)
    -- Every `q ∉ {m, m1}` contributes a scalar multiple of `|ψ0⟩⟨ψ0|`!
    let sc : ℂ := ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s0) c1 * z01 * ∑ a' : Qubit, star (uY t0 a') * f0 q (a', d1)) *
          ctx.ω.matrix (c1, d1) (c2, d2) *
          (uY (1 - s0) c2 * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * f0 q (a', d2))
    have hRank1 : (star z00 * z10) • (L00ᴴ * A0 * L00) = (-sc) • Matrix.vecMulVec ψ0 (star ψ0) := by
      ext p1 p2
      have hAt := congrFun (congrFun hAdjSum p1) p2
      have hSplit :
          (∑ q : Bus, ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2) =
          (((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m) p1 p2 +
           ((mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) p1 p2) +
          ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Bus => q ≠ m ∧ q ≠ m1)]
        have hRest : ∑ q ∈ Finset.univ.filter (fun q => ¬(q ≠ m ∧ q ≠ m1)),
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 =
            ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m) p1 p2 +
            ((mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) p1 p2 := by
          have hSet : Finset.univ.filter (fun q : Bus => ¬(q ≠ m ∧ q ≠ m1)) = {m, m1} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]; tauto
          rw [hSet, Finset.sum_pair hm1.symm]
        rw [hRest, add_comm]
      have hOther : ∑ q ∈ Finset.univ.filter (fun q => q ≠ m ∧ q ≠ m1),
          ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q) p1 p2 =
          sc * (ψ0 p1 * star (ψ0 p2)) := by
        dsimp only [sc]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have h0 : ∀ c1 d1, W' ((c1, d1), k0) (p1, q) =
            star (ψ0 p1) * (uY (1 - s0) c1 * z01 * ∑ a' : Qubit, star (uY t0 a') * f0 q (a', d1)) := fun c1 d1 => by
          rcases p1 with ⟨a1, b1⟩; rw [hW'k0_other q hq.1 hq.2 a1 b1 c1 d1]; simp_rw [hf0]
          simp only [Fin.sum_univ_two]; ring
        have h1 : ∀ c2 d2, W' ((c2, d2), k'0) (p2, q) =
            star (ψ0 p2) * (uY (1 - s0) c2 * z11 * ∑ a' : Qubit, star (uY (1 - t0) a') * f0 q (a', d2)) := fun c2 d2 => by
          rcases p2 with ⟨a2, b2⟩; rw [hW'k1_other q hq.1 hq.2 a2 b2 c2 d2]; simp_rw [hf0]
          simp only [Fin.sum_univ_two]; ring
        simp_rw [h0, h1, star_mul', star_star]; simp only [Fin.sum_univ_two]; ring
      rw [Matrix.zero_apply, Matrix.sum_apply, hSplit, ← Matrix.add_apply, hTermM_sum, hOther] at hAt
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply] at hAt ⊢
      linear_combination hAt
    -- Conjugate by `L00 · L00ᴴ`: `A0 = κ • |v⟩⟨v|` (`v = L00 *ᵥ ψ0`); `Tr A0 = 0` forces `A0 = 0`!
    let v : Qubit → ℂ := L00.mulVec ψ0
    have hZ_nz : star z00 * z10 ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)
    have hA0_rank1 : A0 = ((star z00 * z10)⁻¹ * (-sc)) • Matrix.vecMulVec v (star v) := by
      have h1 := congrArg (fun M => L00 * M * L00ᴴ) hRank1
      dsimp only at h1
      have hL : L00 * ((star z00 * z10) • (L00ᴴ * A0 * L00)) * L00ᴴ = (star z00 * z10) • A0 := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc L00 * (L00ᴴ * A0 * L00) * L00ᴴ = (L00 * L00ᴴ) * A0 * (L00 * L00ᴴ) := by simp only [Matrix.mul_assoc]
          _ = A0 := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
      have hR : L00 * ((-sc) • Matrix.vecMulVec ψ0 (star ψ0)) * L00ᴴ = (-sc) • Matrix.vecMulVec v (star v) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
        ext i j; simp only [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => by ring
      rw [hL, hR] at h1
      calc A0 = (star z00 * z10)⁻¹ • ((star z00 * z10) • A0) := by rw [smul_smul, inv_mul_cancel₀ hZ_nz, one_smul]
        _ = (star z00 * z10)⁻¹ • ((-sc) • Matrix.vecMulVec v (star v)) := by rw [h1]
        _ = ((star z00 * z10)⁻¹ * (-sc)) • Matrix.vecMulVec v (star v) := by rw [smul_smul]
    have hTr0 := hA0_tr
    rw [hA0_rank1, Matrix.trace_smul, smul_eq_mul] at hTr0
    rcases mul_eq_zero.mp hTr0 with hK0_z | hVv_z
    · exact hA0_ne (by rw [hA0_rank1, hK0_z, zero_smul])
    · have hV0 : v = 0 := by
        have hRe := congrArg Complex.re hVv_z
        have hSum : (Matrix.trace (Matrix.vecMulVec v (star v))).re = ∑ i : Qubit, ‖v i‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hSum, Complex.zero_re] at hRe
        ext i
        have hN0 : ‖v i‖ ^ 2 = 0 := by
          simp only [Fin.sum_univ_two] at hRe
          rcases qubit_cases i with rfl | rfl <;> nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hN0)
      exact hA0_ne (by rw [hA0_rank1, hV0]; ext i j; simp)
  · -- Kill `ColHalfMergeA W n0`: `l0, l1` killed by `hKillRowAB4`; `k0` killed by `det(L_hm ω L_hmᴴ) = 0 ≠ det(L00 ω L00ᴴ)`!
    exfalso
    have hUnitVecNZ : ∀ {v : Qubit → ℂ}, (∑ i : Qubit, star (v i) * v i = 1) → ∃ i : Qubit, v i ≠ 0 := by
      intro v hv; by_contra h; push_neg at h; simp [h] at hv
    obtain ⟨mB, _, k0_h, l0_h, l1_h, wA, _, vB, vBp, _, L_hm, V0_hm, η0, η1, ηB0, ηB1, _, _, ψ0, ψ1,
      hmB, _, _, hk0l0, hk0l1, hl0l1, _, _, _, hvB, hvBp, hvBorth, _, hLhm, hV0hmL, hV0hmR,
      _, _, _, _, _, _, _, _, _, _, _, hRowl0, hRowl1, hSuppH, hSuppK0,
      hWk0, hWk0B, hWl0, hWl1, hWl0B, hWl1B, _⟩ := hHMAN
    by_cases hl0 : r'0 = l0_h
    · exact hKillRowAB4 (hl0 ▸ hRowl0)
    · by_cases hl1 : r'0 = l1_h
      · exact hKillRowAB4 (hl1 ▸ hRowl1)
      · have hrk0 : r'0 = k0_h := by
          by_contra hk0'; exact hWr'0_n0_nz (hSuppH r'0 hk0' hl0 hl1).1
        subst hrk0
        have hDetLhm0 : (L_hm * ctx.ω.matrix * L_hmᴴ).det = 0 := by
          have hAnnMB := (ctx.hAnn W hW (matUnit n0 mB) (data.hB1 n0 mB hmB.symm)).1
          rw [partialTraceRight_mul_matUnit] at hAnnMB
          have hSum3 : ∑ r : Bus, mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r mB)ᴴ =
              mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ +
              mediatorBlock W l0_h n0 * ctx.ω.matrix * (mediatorBlock W l0_h mB)ᴴ +
              mediatorBlock W l1_h n0 * ctx.ω.matrix * (mediatorBlock W l1_h mB)ᴴ := by
            have h1 : ∑ r : Bus, mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r mB)ᴴ =
                ∑ r ∈ ({r'0, l0_h, l1_h} : Finset Bus),
                  mediatorBlock W r n0 * ctx.ω.matrix * (mediatorBlock W r mB)ᴴ := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              rw [(hSuppH r hr.1 hr.2.1 hr.2.2).1, Matrix.zero_mul, Matrix.zero_mul]
            rw [h1, Finset.sum_insert (by simp [hk0l0, hk0l1]), Finset.sum_pair hl0l1, add_assoc]
          rw [hSum3] at hAnnMB
          let p0 : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ0 x1) * ctx.ω.matrix x1 x2 * ψ0 x2
          let p1 : ℂ := ∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2
          let sc : ℂ := -(η0 * star ηB0 * p0 + η1 * star ηB1 * p1)
          have hMatEq : L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ = sc • Matrix.vecMulVec wA (star wA) := by
            ext c1 c2
            have hSand : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ +
                 mediatorBlock W l0_h n0 * ctx.ω.matrix * (mediatorBlock W l0_h mB)ᴴ +
                 mediatorBlock W l1_h n0 * ctx.ω.matrix * (mediatorBlock W l1_h mB)ᴴ) (c1, d1) (c2, d2) * vBp d2 = 0 := by
              rw [hAnnMB]; simp
            have hEvalK0 : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                (mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ) (c1, d1) (c2, d2) * vBp d2 =
                (L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ) c1 c2 := by
              have hEntry : ∀ d1 d2 : Qubit,
                  (mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ) (c1, d1) (c2, d2) =
                  (vB d1 * star (vBp d2)) * (L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ) c1 c2 := fun d1 d2 => by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
                have h1 : ∀ p1 : Path, W ((c1, d1), r'0) (p1, n0) = vB d1 * L_hm c1 p1 := fun ⟨x, y⟩ => hWk0 x y c1 d1
                have h2 : ∀ p2 : Path, W ((c2, d2), r'0) (p2, mB) = vBp d2 * (V0_hm * L_hm) c2 p2 := fun ⟨x, y⟩ => hWk0B x y c2 d2
                have h3 : ∑ p2 : Path, (∑ p1 : Path, W ((c1, d1), r'0) (p1, n0) * ctx.ω.matrix p1 p2) *
                      star (W ((c2, d2), r'0) (p2, mB)) =
                    (vB d1 * star (vBp d2)) *
                      ∑ p2 : Path, (∑ p1 : Path, L_hm c1 p1 * ctx.ω.matrix p1 p2) * star ((V0_hm * L_hm) c2 p2) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ => ?_
                  rw [h2 p2, star_mul']
                  have hIn : (∑ p1 : Path, W ((c1, d1), r'0) (p1, n0) * ctx.ω.matrix p1 p2) =
                      vB d1 * ∑ p1 : Path, L_hm c1 p1 * ctx.ω.matrix p1 p2 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p1 _ => by rw [h1 p1]; ring
                  rw [hIn]; ring
                rw [h3]; congr 1
                have hExp : ∀ p2 : Path, star ((V0_hm * L_hm) c2 p2) =
                    ∑ k : Qubit, star (L_hm k p2) * star (V0_hm c2 k) := fun p2 => by
                  simp only [Matrix.mul_apply, star_sum, star_mul', mul_comm]
                simp_rw [hExp]
                calc ∑ p2 : Path, (∑ p1 : Path, L_hm c1 p1 * ctx.ω.matrix p1 p2) *
                      ∑ k : Qubit, star (L_hm k p2) * star (V0_hm c2 k)
                    = ∑ k : Qubit, (∑ p2 : Path, (∑ p1 : Path, L_hm c1 p1 * ctx.ω.matrix p1 p2) * star (L_hm k p2)) *
                        star (V0_hm c2 k) := by
                      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p2 _ => by ring
                  _ = _ := rfl
              simp_rw [hEntry]
              have hS : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                    ((vB d1 * star (vBp d2)) * (L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ) c1 c2) * vBp d2 =
                  ((∑ d1, star (vB d1) * vB d1) * (∑ d2, star (vBp d2) * vBp d2)) *
                    (L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ) c1 c2 := by simp only [Fin.sum_univ_two]; ring
              rw [hS, hvB, hvBp, one_mul, one_mul]
            have hEvalL : ∀ (l : Bus) (ηa ηb : ℂ) (ψ : Path → ℂ),
                (∀ x y c d, W ((c, d), l) ((x, y), n0) = ηa * wA c * vB d * star (ψ (x, y))) →
                (∀ x y c d, W ((c, d), l) ((x, y), mB) = ηb * wA c * vBp d * star (ψ (x, y))) →
                ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                  (mediatorBlock W l n0 * ctx.ω.matrix * (mediatorBlock W l mB)ᴴ) (c1, d1) (c2, d2) * vBp d2 =
                ηa * star ηb * (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) *
                  (wA c1 * star (wA c2)) := by
              intro l ηa ηb ψ hWa hWb
              have hEntry : ∀ d1 d2 : Qubit,
                  (mediatorBlock W l n0 * ctx.ω.matrix * (mediatorBlock W l mB)ᴴ) (c1, d1) (c2, d2) =
                  (vB d1 * star (vBp d2)) * (ηa * star ηb *
                    (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) * (wA c1 * star (wA c2))) := fun d1 d2 => by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock]
                have h1 : ∀ p1 : Path, W ((c1, d1), l) (p1, n0) = ηa * wA c1 * vB d1 * star (ψ p1) := fun ⟨x, y⟩ => hWa x y c1 d1
                have h2 : ∀ p2 : Path, W ((c2, d2), l) (p2, mB) = ηb * wA c2 * vBp d2 * star (ψ p2) := fun ⟨x, y⟩ => hWb x y c2 d2
                simp_rw [h1, h2, star_mul', star_star]
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
              simp_rw [hEntry]
              have hS : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                    ((vB d1 * star (vBp d2)) * (ηa * star ηb *
                      (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) * (wA c1 * star (wA c2)))) * vBp d2 =
                  ((∑ d1, star (vB d1) * vB d1) * (∑ d2, star (vBp d2) * vBp d2)) *
                    (ηa * star ηb * (∑ x1 : Path, ∑ x2 : Path, star (ψ x1) * ctx.ω.matrix x1 x2 * ψ x2) *
                      (wA c1 * star (wA c2))) := by simp only [Fin.sum_univ_two]; ring
              rw [hS, hvB, hvBp, one_mul, one_mul]
            have hDist : ∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) *
                  (mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ +
                   mediatorBlock W l0_h n0 * ctx.ω.matrix * (mediatorBlock W l0_h mB)ᴴ +
                   mediatorBlock W l1_h n0 * ctx.ω.matrix * (mediatorBlock W l1_h mB)ᴴ) (c1, d1) (c2, d2) * vBp d2 =
                (∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W r'0 n0 * ctx.ω.matrix * (mediatorBlock W r'0 mB)ᴴ) (c1, d1) (c2, d2) * vBp d2) +
                (∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W l0_h n0 * ctx.ω.matrix * (mediatorBlock W l0_h mB)ᴴ) (c1, d1) (c2, d2) * vBp d2) +
                (∑ d1, ∑ d2, star (vB d1) * (mediatorBlock W l1_h n0 * ctx.ω.matrix * (mediatorBlock W l1_h mB)ᴴ) (c1, d1) (c2, d2) * vBp d2) := by
              simp only [Matrix.add_apply, Fin.sum_univ_two]; ring
            rw [hDist, hEvalK0, hEvalL l0_h η0 ηB0 ψ0 hWl0 hWl0B, hEvalL l1_h η1 ηB1 ψ1 hWl1 hWl1B] at hSand
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, sc, p0, p1]
            linear_combination hSand
          have hDetR : (L_hm * ctx.ω.matrix * L_hmᴴ * V0_hmᴴ).det = 0 := by
            rw [hMatEq, Matrix.det_fin_two]; simp [Matrix.smul_apply, Matrix.vecMulVec_apply]; ring
          rw [Matrix.det_mul] at hDetR
          have hVdet : V0_hmᴴ.det ≠ 0 := by
            intro hZ; have h1 := congrArg Matrix.det hV0hmR
            rw [Matrix.det_mul, Matrix.det_one, hZ, mul_zero] at h1; exact one_ne_zero h1.symm
          exact (mul_eq_zero.mp hDetR).resolve_right hVdet
        have hB2_m : ColRayB2 W m := by
          have hWm0_nz : mediatorBlock W r0 m ≠ 0 := by
            intro hZ
            have hU0 : ∃ d, UB d 0 ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            have hLnz : ∃ c p, L00 c p ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hL00 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            obtain ⟨d, hd⟩ := hU0; obtain ⟨c, ⟨a, b⟩, hc⟩ := hLnz
            have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), r0) ((a, b), m) = 0 at hAt
            rw [hW00] at hAt; exact mul_ne_zero hd hc hAt
          have hWm1_nz : mediatorBlock W r0 m1 ≠ 0 := by
            intro hZ
            have hU1 : ∃ d, UB d 1 ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hUBL 1) 1; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            have hUL : ∃ c p, (U0 * L00) c p ≠ 0 := by
              by_contra hA; push_neg at hA
              have h1 : (U0 * L00) * (U0 * L00)ᴴ = 1 := by
                calc (U0 * L00) * (U0 * L00)ᴴ = U0 * (L00 * L00ᴴ) * U0ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                  _ = 1 := by rw [hL00, Matrix.mul_one, mul_eq_one_comm.mp hU0L]
              have hZ2 : U0 * L00 = 0 := by ext c p; exact hA c p
              rw [hZ2, Matrix.zero_mul] at h1; have := congrFun (congrFun h1 0) 0; simp at this
            obtain ⟨d, hd⟩ := hU1; obtain ⟨c, ⟨a, b⟩, hc⟩ := hUL
            have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), r0) ((a, b), m1) = 0 at hAt
            rw [hW01] at hAt; exact mul_ne_zero hd hc hAt
          rcases hAuto m with ⟨rn, hColN, hRowN⟩ | hA2m | hB2m | hAB4m | hHMAm | hHMBm
          · exfalso; have hrn : r0 = rn := by by_contra h; exact hWm0_nz (hColN r0 h)
            subst hrn; exact hWm1_nz (hRowN m1 hm1)
          · exfalso
            obtain ⟨_, ra, rb, UAm, _, _, Ram, Rbm, _, _, hUAmL, _, _, _, _, _, _, _, _, hSuppCm, _,
              hWam0, _, hWbm0, _⟩ := hA2m
            have hr0_in : r0 = ra ∨ r0 = rb := by
              by_contra hNot; push_neg at hNot; exact hWm0_nz (hSuppCm r0 hNot.1 hNot.2).1
            have hExistsR : ∃ Rm : CMatrix Qubit Path, ∀ a b c d, W ((c, d), r0) ((a, b), m) = UAm c 0 * Rm d (a, b) := by
              rcases hr0_in with rfl | rfl; exact ⟨Ram, hWam0⟩; exact ⟨Rbm, hWbm0⟩
            obtain ⟨Rm, hRm⟩ := hExistsR
            have hU0 : ∃ d, UB d 0 ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            obtain ⟨d0, hd0⟩ := hU0
            have hOrthA : ∑ c, star (UAm c 1) * UAm c 0 = 0 := by
              have h := congrFun (congrFun hUAmL 1) 0
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, show (1 : Qubit) ≠ 0 by decide] using h
            have hL0_zero : ∀ p : Path, ∑ c : Qubit, star (UAm c 1) * L00 c p = 0 := fun ⟨a, b⟩ => by
              have h1 : UB d0 0 * ∑ c : Qubit, star (UAm c 1) * L00 c (a, b) = 0 := by
                calc UB d0 0 * ∑ c : Qubit, star (UAm c 1) * L00 c (a, b)
                    = ∑ c : Qubit, star (UAm c 1) * W ((c, d0), r0) ((a, b), m) := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [hW00]; ring
                  _ = Rm d0 (a, b) * ∑ c : Qubit, star (UAm c 1) * UAm c 0 := by
                      simp_rw [hRm]; simp only [Fin.sum_univ_two]; ring
                  _ = 0 := by rw [hOrthA, mul_zero]
              exact (mul_eq_zero.mp h1).resolve_left hd0
            have hNorm : ∑ c : Qubit, star (UAm c 1) * UAm c 1 = 1 := by
              have h := congrFun (congrFun hUAmL 1) 1; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            have hZero1 : ∑ c1 : Qubit, ∑ c2 : Qubit, star (UAm c1 1) * (L00 * L00ᴴ) c1 c2 * UAm c2 1 = 0 := by
              have hE : ∑ c1 : Qubit, ∑ c2 : Qubit, star (UAm c1 1) * (L00 * L00ᴴ) c1 c2 * UAm c2 1 =
                  ∑ p : Path, (∑ c1 : Qubit, star (UAm c1 1) * L00 c1 p) *
                    star (∑ c2 : Qubit, star (UAm c2 1) * L00 c2 p) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
                  Finset.sum_mul, Finset.mul_sum]
                have hInner : ∀ c1 : Qubit,
                    ∑ c2 : Qubit, ∑ p : Path, star (UAm c1 1) * (L00 c1 p * star (L00 c2 p)) * UAm c2 1 =
                    ∑ p : Path, ∑ c2 : Qubit, star (UAm c1 1) * L00 c1 p * (UAm c2 1 * star (L00 c2 p)) := fun c1 => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c2 _ => by ring
                simp_rw [hInner]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
              rw [hE]; exact Finset.sum_eq_zero fun p _ => by rw [hL0_zero p, zero_mul]
            rw [hL00] at hZero1
            have hEq1 : ∑ c1 : Qubit, ∑ c2 : Qubit, star (UAm c1 1) * (1 : CMatrix Qubit Qubit) c1 c2 * UAm c2 1 = 1 := by
              simpa [Matrix.one_apply, Fin.sum_univ_two] using hNorm
            exact one_ne_zero (hEq1.symm.trans hZero1)
          · exact hB2m
          · exfalso
            obtain ⟨rGrid, vA, vB, ηG, ψG, _, _, _, _, _, _, _, _, hInjG, _, hvA, hvB, hηG, hψG, hWG, _⟩ := hAB4m
            have hNZ : ∀ a b, mediatorBlock W (rGrid a b) m ≠ 0 := fun a b hZ => by
              obtain ⟨c, hc⟩ := hUnitVecNZ hvA; obtain ⟨d, hd⟩ := hUnitVecNZ hvB
              have hp : ∃ p, ψG a b p ≠ 0 := by
                by_contra h; push_neg at h; have := hψG a b a b; simp [h] at this
              obtain ⟨⟨x, y⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun hZ (c, d)) (x, y); change W ((c, d), rGrid a b) ((x, y), m) = 0 at hAt
              rw [hWG] at hAt
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero (hηG a b)) hc) hd) (star_ne_zero.mpr hxy) hAt
            have hIn : ∀ a b, rGrid a b = r0 ∨ rGrid a b = r1 := fun a b => by
              by_contra hNot; push_neg at hNot; exact hNZ a b (hSuppCol (rGrid a b) hNot.1 hNot.2).1
            rcases hIn 0 0 with h00 | h00 <;> rcases hIn 0 1 with h01 | h01 <;> rcases hIn 1 0 with h10 | h10
            all_goals first
              | exact absurd (hInjG 0 0 0 1 (h00.trans h01.symm)).2 (by decide)
              | exact absurd (hInjG 0 0 1 0 (h00.trans h10.symm)).1 (by decide)
              | exact absurd (hInjG 0 1 1 0 (h01.trans h10.symm)).1 (by decide)
          · exfalso
            obtain ⟨_, _, kh, l0h, l1h, wAh, _, vBh, _, _, L0h, _, η0h, η1h, _, _, _, _, ψ0h, ψ1h,
              _, _, _, hkl0, hkl1, hl01, hwAh, _, _, hvBh, _, _, _, hL0h, _, _, hη0h, hη1h, _, _, _, _,
              hψ0h, hψ1h, _, _, _, _, _, _, _, hWkh, _, hWl0h, hWl1h, _⟩ := hHMAm
            have hNZk : mediatorBlock W kh m ≠ 0 := fun hZ => by
              obtain ⟨d, hd⟩ := hUnitVecNZ hvBh
              have hLnz : ∃ c p, L0h c p ≠ 0 := by
                by_contra hA; push_neg at hA
                have h := congrFun (congrFun hL0h 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
              obtain ⟨c, ⟨a, b⟩, hc⟩ := hLnz
              have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), kh) ((a, b), m) = 0 at hAt
              rw [hWkh] at hAt; exact mul_ne_zero hd hc hAt
            have hNZ0 : mediatorBlock W l0h m ≠ 0 := fun hZ => by
              obtain ⟨c, hc⟩ := hUnitVecNZ hwAh; obtain ⟨d, hd⟩ := hUnitVecNZ hvBh
              have hp : ∃ p, ψ0h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0h
              obtain ⟨⟨x, y⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun hZ (c, d)) (x, y); change W ((c, d), l0h) ((x, y), m) = 0 at hAt
              rw [hWl0h] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη0h) hc) hd) (star_ne_zero.mpr hxy) hAt
            have hNZ1 : mediatorBlock W l1h m ≠ 0 := fun hZ => by
              obtain ⟨c, hc⟩ := hUnitVecNZ hwAh; obtain ⟨d, hd⟩ := hUnitVecNZ hvBh
              have hp : ∃ p, ψ1h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1h
              obtain ⟨⟨x, y⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun hZ (c, d)) (x, y); change W ((c, d), l1h) ((x, y), m) = 0 at hAt
              rw [hWl1h] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1h) hc) hd) (star_ne_zero.mpr hxy) hAt
            have hInk : kh = r0 ∨ kh = r1 := by by_contra h; push_neg at h; exact hNZk (hSuppCol kh h.1 h.2).1
            have hIn0 : l0h = r0 ∨ l0h = r1 := by by_contra h; push_neg at h; exact hNZ0 (hSuppCol l0h h.1 h.2).1
            have hIn1 : l1h = r0 ∨ l1h = r1 := by by_contra h; push_neg at h; exact hNZ1 (hSuppCol l1h h.1 h.2).1
            rcases hInk with hk | hk <;> rcases hIn0 with h0 | h0 <;> rcases hIn1 with h1 | h1
            all_goals first | exact hkl0 (hk.trans h0.symm) | exact hkl1 (hk.trans h1.symm) | exact hl01 (h0.trans h1.symm)
          · exfalso
            obtain ⟨_, _, kh, l0h, l1h, wAh, _, vBh, _, _, L0h, _, η0h, η1h, _, _, _, _, ψ0h, ψ1h,
              _, _, _, hkl0, hkl1, hl01, hwAh, _, _, hvBh, _, _, _, hL0h, _, _, hη0h, hη1h, _, _, _, _,
              hψ0h, hψ1h, _, _, _, _, _, _, _, hWkh, _, hWl0h, hWl1h, _⟩ := hHMBm
            have hNZk : mediatorBlock W kh m ≠ 0 := fun hZ => by
              obtain ⟨c, hc⟩ := hUnitVecNZ hvBh
              have hLnz : ∃ d p, L0h d p ≠ 0 := by
                by_contra hA; push_neg at hA
                have h := congrFun (congrFun hL0h 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
              obtain ⟨d, ⟨b, a⟩, hd⟩ := hLnz
              have hAt := congrFun (congrFun hZ (c, d)) (a, b); change swapWholeMatrix W ((d, c), kh) ((b, a), m) = 0 at hAt
              rw [hWkh] at hAt; exact mul_ne_zero hc hd hAt
            have hNZ0 : mediatorBlock W l0h m ≠ 0 := fun hZ => by
              obtain ⟨d, hd⟩ := hUnitVecNZ hwAh; obtain ⟨c, hc⟩ := hUnitVecNZ hvBh
              have hp : ∃ p, ψ0h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0h
              obtain ⟨⟨y, x⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun hZ (c, d)) (x, y); change swapWholeMatrix W ((d, c), l0h) ((y, x), m) = 0 at hAt
              rw [hWl0h] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη0h) hd) hc) (star_ne_zero.mpr hxy) hAt
            have hNZ1 : mediatorBlock W l1h m ≠ 0 := fun hZ => by
              obtain ⟨d, hd⟩ := hUnitVecNZ hwAh; obtain ⟨c, hc⟩ := hUnitVecNZ hvBh
              have hp : ∃ p, ψ1h p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1h
              obtain ⟨⟨y, x⟩, hxy⟩ := hp
              have hAt := congrFun (congrFun hZ (c, d)) (x, y); change swapWholeMatrix W ((d, c), l1h) ((y, x), m) = 0 at hAt
              rw [hWl1h] at hAt; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1h) hd) hc) (star_ne_zero.mpr hxy) hAt
            have hInk : kh = r0 ∨ kh = r1 := by by_contra h; push_neg at h; exact hNZk (hSuppCol kh h.1 h.2).1
            have hIn0 : l0h = r0 ∨ l0h = r1 := by by_contra h; push_neg at h; exact hNZ0 (hSuppCol l0h h.1 h.2).1
            have hIn1 : l1h = r0 ∨ l1h = r1 := by by_contra h; push_neg at h; exact hNZ1 (hSuppCol l1h h.1 h.2).1
            rcases hInk with hk | hk <;> rcases hIn0 with h0 | h0 <;> rcases hIn1 with h1 | h1
            all_goals first | exact hkl0 (hk.trans h0.symm) | exact hkl1 (hk.trans h1.symm) | exact hl01 (h0.trans h1.symm)
        obtain ⟨_, ra_m, rb_m, UB_m, _, La_m, Lb_m, _, _, _, _, _, _, hLa_m, hLb_m, _, hLeq_m, hLdet_m, _,
          hSuppColM, _, hWam, _, hWbm, _⟩ := colRayB2_unpack data hKer hW hB2_m
        have hL00_det : (L00 * ctx.ω.matrix * L00ᴴ).det ≠ 0 := by
          have hr0_in : r0 = ra_m ∨ r0 = rb_m := by
            by_contra hNot; push_neg at hNot
            have hU0 : ∃ d, UB d 0 ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hUBL 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            have hLnz : ∃ c p, L00 c p ≠ 0 := by
              by_contra hA; push_neg at hA
              have h := congrFun (congrFun hL00 0) 0; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hA] at h
            obtain ⟨d, hd⟩ := hU0; obtain ⟨c, ⟨a, b⟩, hc⟩ := hLnz
            have hAt := congrFun (congrFun (hSuppColM r0 hNot.1 hNot.2).1 (c, d)) (a, b)
            change W ((c, d), r0) ((a, b), m) = 0 at hAt; rw [hW00] at hAt; exact mul_ne_zero hd hc hAt
          have hExistsL : ∃ Lm : CMatrix Qubit Path, Lm * Lmᴴ = 1 ∧ (Lm * ctx.ω.matrix * Lmᴴ).det ≠ 0 ∧
              ∀ a b c d, W ((c, d), r0) ((a, b), m) = UB_m d 0 * Lm c (a, b) := by
            rcases hr0_in with rfl | rfl
            · exact ⟨La_m, hLa_m, hLdet_m, hWam⟩
            · exact ⟨Lb_m, hLb_m, hLeq_m ▸ hLdet_m, hWbm⟩
          obtain ⟨Lm, hLm, hLm_det, hWm_eq⟩ := hExistsL
          let γ : ℂ := ∑ d : Qubit, star (UB d 0) * UB_m d 0
          have hL_sc : L00 = γ • Lm := by
            ext c ⟨a, b⟩; simp only [Matrix.smul_apply, smul_eq_mul, γ]
            have hUB0 : ∑ d : Qubit, star (UB d 0) * UB d 0 = 1 := by
              have h := congrFun (congrFun hUBL 0) 0; simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
            calc L00 c (a, b) = (∑ d : Qubit, star (UB d 0) * UB d 0) * L00 c (a, b) := by rw [hUB0, one_mul]
              _ = ∑ d : Qubit, star (UB d 0) * W ((c, d), r0) ((a, b), m) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by rw [hW00]; ring
              _ = (∑ d : Qubit, star (UB d 0) * UB_m d 0) * Lm c (a, b) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by rw [hWm_eq]; ring
          have hγ1 : γ * star γ = 1 := by
            have h1 := congrFun (congrFun hL00 0) 0
            rw [hL_sc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hLm] at h1
            simpa [Matrix.smul_apply, Matrix.one_apply, mul_comm] using h1
          have hEqM : L00 * ctx.ω.matrix * L00ᴴ = Lm * ctx.ω.matrix * Lmᴴ := by
            rw [hL_sc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul, mul_comm (star γ), hγ1, one_smul]
          rw [hEqM]; exact hLm_det
        let UB' : CMatrix Qubit Qubit := fun d j => if j = 0 then vB d else vBp d
        have hUB'L : UB'ᴴ * UB' = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, UB']
          rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl
          · simpa using hvB
          · simpa using hvBorth
          · have hs := congrArg star hvBorth; simp only [star_sum, star_mul', star_star, star_zero] at hs
            simpa [Fin.sum_univ_two, mul_comm] using hs
          · simpa using hvBp
        have hW'0n0 : ∀ a b c d, W ((c, d), r'0) ((a, b), n0) = UB' d 0 * L_hm c (a, b) := fun a b c d => by
          simpa [UB'] using hWk0 a b c d
        have hW'0mB : ∀ a b c d, W ((c, d), r'0) ((a, b), mB) = 1 * (UB' d 1 * (V0_hm * L_hm) c (a, b)) := fun a b c d => by
          simpa [UB'] using hWk0B a b c d
        have hWr'0_mB_nz : mediatorBlock W r'0 mB ≠ 0 := by
          intro hZ
          obtain ⟨d, hd⟩ := hUnitVecNZ hvBp
          have hUL : ∃ c p, (V0_hm * L_hm) c p ≠ 0 := by
            by_contra hA; push_neg at hA
            have h1 : (V0_hm * L_hm) * (V0_hm * L_hm)ᴴ = 1 := by
              calc (V0_hm * L_hm) * (V0_hm * L_hm)ᴴ = V0_hm * (L_hm * L_hmᴴ) * V0_hmᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = 1 := by rw [hLhm, Matrix.mul_one, hV0hmR]
            have hZ2 : V0_hm * L_hm = 0 := by ext c p; exact hA c p
            rw [hZ2, Matrix.zero_mul] at h1; have := congrFun (congrFun h1 0) 0; simp at this
          obtain ⟨c, ⟨a, b⟩, hc⟩ := hUL
          have hAt := congrFun (congrFun hZ (c, d)) (a, b); change W ((c, d), r'0) ((a, b), mB) = 0 at hAt
          rw [hWk0B] at hAt; exact mul_ne_zero hd hc hAt
        have hmB_m : mB ≠ m := fun hEq => hWr'0_mB_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).1)
        have hmB_m1 : mB ≠ m1 := fun hEq => hWr'0_mB_nz (hEq ▸ (hSuppCol r'0 hr'0 hr'0_ne1).2)
        obtain ⟨c0', _, _, hc0'_s⟩ := hQuadPos UB' hUB'L 0
        obtain ⟨c1', _, _, hc1'_s⟩ := hQuadPos UB' hUB'L 1
        let B0 : CMatrix Qubit Qubit :=
          (c0' : ℂ) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
          (c1' : ℂ) • (V0_hmᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0_hm)
        have hB0_tr : Matrix.trace B0 = 0 := by
          have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
          have hEtr : Matrix.trace (Matrix.vecMulVec (uY t0) (star (uY (1 - t0)))) = 0 := by
            have h := uY_orth (1 - t0) t0; rw [if_neg ht_ne.symm] at h
            simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using h
          have hUtr : Matrix.trace (V0_hmᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0_hm) = 0 := by
            rw [Matrix.trace_mul_cycle, hV0hmR, Matrix.one_mul, hEtr]
          simp [B0, Matrix.trace_add, Matrix.trace_smul, hEtr, hUtr]
        have hTermN_sum : (mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 +
            (mediatorBlock W' k0 mB)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 mB =
            (star z01 * z11) • (L_hmᴴ * B0 * L_hm) := by
          have hTn0 := hBlockEval n0 (1 - s0) z01 z11 c0' UB' 0 L_hm 1 (by simp) hc0'_s
            (fun a b c d => by rw [one_mul, hW'k0_other n0 hn0_m hn0_m1]; simp_rw [hW'0n0]; simp only [Fin.sum_univ_two]; ring)
            (fun a b c d => by rw [one_mul, hW'k1_other n0 hn0_m hn0_m1]; simp_rw [hW'0n0]; simp only [Fin.sum_univ_two]; ring)
          have hTn0' := hBlockEval mB (1 - s0) z01 z11 c1' UB' 1 (V0_hm * L_hm) 1 (by simp) hc1'_s
            (fun a b c d => by rw [hW'k0_other mB hmB_m hmB_m1]; simp_rw [hW'0mB]; simp only [Fin.sum_univ_two]; ring)
            (fun a b c d => by rw [hW'k1_other mB hmB_m hmB_m1]; simp_rw [hW'0mB]; simp only [Fin.sum_univ_two]; ring)
          rw [hTn0, hTn0']
          simp only [B0, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
        have hSub : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
            ((mediatorBlock W' k0 m)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m +
             (mediatorBlock W' k0 m1)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 m1) +
            ((mediatorBlock W' k0 n0)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 n0 +
             (mediatorBlock W' k0 mB)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 mB) := by
          have h1 : ∑ q : Bus, (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q =
              ∑ q ∈ ({m, m1, n0, mB} : Finset Bus),
                (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k'0 q := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            have hZ : mediatorBlock W' k0 q = 0 := by
              ext ⟨c, d⟩ ⟨a, b⟩; change W' ((c, d), k0) ((a, b), q) = 0
              rw [hW'k0_other q hq.1 hq.2.1]
              have hz : ∀ a', W ((a', d), r'0) ((a, b), q) = 0 := fun a' =>
                congrFun (congrFun (hSuppK0 q hq.2.2.1 hq.2.2.2) (a', d)) (a, b)
              simp [hz]
            rw [hZ, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul]
          rw [h1, Finset.sum_insert (by simp [hm1.symm, hn0_m.symm, hmB_m.symm]),
            Finset.sum_insert (by simp [hn0_m1.symm, hmB_m1.symm]), Finset.sum_pair hmB.symm]
          abel
        have hZrel : star z01 * z11 = -(star z00 * z10) := by
          have h1 : star z00 * z11 * (z00 * star z01 + z10 * star z11) = 0 := by rw [hzOrth, mul_zero]
          have h2 : (z00 * star z00) * (star z01 * z11) + (z11 * star z11) * (star z00 * z10) = 0 := by linear_combination h1
          rw [norm_one_mul_star hz00, norm_one_mul_star hz11, one_mul, one_mul] at h2; linear_combination h2
        rw [hSub, hTermM_sum, hTermN_sum, hZrel, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hAdjSum
        have hEqAB : L00ᴴ * A0 * L00 = L_hmᴴ * B0 * L_hm :=
          sub_eq_zero.mp ((smul_eq_zero.mp hAdjSum).resolve_left
            (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz00)) (norm_one_ne_zero hz10)))
        by_cases hB0z : B0 = 0
        · rw [hB0z, Matrix.mul_zero, Matrix.zero_mul] at hEqAB
          have hA0z : A0 = 0 := by
            calc A0 = (L00 * L00ᴴ) * A0 * (L00 * L00ᴴ) := by rw [hL00, Matrix.one_mul, Matrix.mul_one]
              _ = L00 * (L00ᴴ * A0 * L00) * L00ᴴ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hEqAB, Matrix.mul_zero, Matrix.zero_mul]
          exact hA0_ne hA0z
        · have hL10_Lhm : L10 * L_hmᴴ = 0 := by
            have hL10_0 : L10 * L00ᴴ = 0 := by
              have h := congrArg Matrix.conjTranspose hLorth; simpa [Matrix.conjTranspose_mul] using h
            have hCA : (L10 * L_hmᴴ) * B0 = 0 := by
              have h1 := congrArg (fun M => L10 * M * L_hmᴴ) hEqAB; dsimp only at h1
              have hL : L10 * (L00ᴴ * A0 * L00) * L_hmᴴ = 0 := by
                calc L10 * (L00ᴴ * A0 * L00) * L_hmᴴ = (L10 * L00ᴴ) * A0 * L00 * L_hmᴴ := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hL10_0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
              have hR : L10 * (L_hmᴴ * B0 * L_hm) * L_hmᴴ = (L10 * L_hmᴴ) * B0 := by
                calc L10 * (L_hmᴴ * B0 * L_hm) * L_hmᴴ = (L10 * L_hmᴴ) * B0 * (L_hm * L_hmᴴ) := by simp only [Matrix.mul_assoc]
                  _ = (L10 * L_hmᴴ) * B0 := by rw [hLhm, Matrix.mul_one]
              rw [hL, hR] at h1; exact h1.symm
            have hCAH : (L10 * L_hmᴴ) * B0ᴴ = 0 := by
              have h1 := congrArg (fun M => L_hm * M * L10ᴴ) hEqAB; dsimp only at h1
              have hL : L_hm * (L00ᴴ * A0 * L00) * L10ᴴ = 0 := by
                calc L_hm * (L00ᴴ * A0 * L00) * L10ᴴ = L_hm * L00ᴴ * A0 * (L00 * L10ᴴ) := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hLorth, Matrix.mul_zero]
              have hR : L_hm * (L_hmᴴ * B0 * L_hm) * L10ᴴ = B0 * (L_hm * L10ᴴ) := by
                calc L_hm * (L_hmᴴ * B0 * L_hm) * L10ᴴ = (L_hm * L_hmᴴ) * B0 * (L_hm * L10ᴴ) := by simp only [Matrix.mul_assoc]
                  _ = B0 * (L_hm * L10ᴴ) := by rw [hLhm, Matrix.one_mul]
              rw [hL, hR] at h1
              have h2 := congrArg Matrix.conjTranspose h1.symm
              simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h2
            exact mul_eq_zero_of_traceless_ne_zero hB0_tr hB0z hCA hCAH
          have hCompL := coisom_pair_complete hL00 hL10 hLorth
          let W0 : CMatrix Qubit Qubit := L_hm * L00ᴴ
          have hLhm_L10 : L_hm * L10ᴴ = 0 := by
            have h := congrArg Matrix.conjTranspose hL10_Lhm; simpa [Matrix.conjTranspose_mul] using h
          have hLhm_eq : L_hm = W0 * L00 := by
            calc L_hm = L_hm * (L00ᴴ * L00 + L10ᴴ * L10) := by rw [hCompL, Matrix.mul_one]
              _ = (L_hm * L00ᴴ) * L00 + (L_hm * L10ᴴ) * L10 := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
              _ = W0 * L00 := by rw [hLhm_L10, Matrix.zero_mul, add_zero]
          have hW0R : W0 * W0ᴴ = 1 := by
            calc W0 * W0ᴴ = L_hm * (L00ᴴ * L00) * L_hmᴴ := by
                  simp only [W0, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
              _ = L_hm * (L00ᴴ * L00 + L10ᴴ * L10) * L_hmᴴ := by
                  rw [Matrix.mul_add, Matrix.add_mul]
                  have h0 : L_hm * (L10ᴴ * L10) * L_hmᴴ = 0 := by
                    calc L_hm * (L10ᴴ * L10) * L_hmᴴ = (L_hm * L10ᴴ) * (L10 * L_hmᴴ) := by simp only [Matrix.mul_assoc]
                      _ = 0 := by rw [hLhm_L10, Matrix.zero_mul]
                  rw [h0, add_zero]
              _ = 1 := by rw [hCompL, Matrix.mul_one, hLhm]
          have hConj : L_hm * ctx.ω.matrix * L_hmᴴ = W0 * (L00 * ctx.ω.matrix * L00ᴴ) * W0ᴴ := by
            rw [hLhm_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [hConj, Matrix.det_mul, Matrix.det_mul] at hDetLhm0
          have hWdet : W0.det ≠ 0 := by
            intro hZ; have h1 := congrArg Matrix.det hW0R
            rw [Matrix.det_mul, Matrix.det_one, hZ, zero_mul] at h1; exact one_ne_zero h1.symm
          have hWHdet : W0ᴴ.det ≠ 0 := by
            intro hZ; have h1 := congrArg Matrix.det hW0R
            rw [Matrix.det_mul, Matrix.det_one, hZ, mul_zero] at h1; exact one_ne_zero h1.symm
          exact hL00_det ((mul_eq_zero.mp ((mul_eq_zero.mp hDetLhm0).resolve_right hWHdet)).resolve_left hWdet)
  · -- Kill `ColHalfMergeB W n0`: `k0` killed by `hKillRowA2`, `l0, l1` killed by `hKillRowAB4`!
    exfalso
    obtain ⟨_, _, k0_h, l0_h, l1_h, _, _, vA, vAp, _, R0, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hR0, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hRowl0, hRowl1, hSuppH, _, hWk0, _⟩ := hHMBN
    by_cases hl0 : r'0 = l0_h
    · exact hKillRowAB4 (hl0 ▸ rowRayAB4_swap.mp hRowl0)
    · by_cases hl1 : r'0 = l1_h
      · exact hKillRowAB4 (hl1 ▸ rowRayAB4_swap.mp hRowl1)
      · have hrk0 : r'0 = k0_h := by
          by_contra hk0'
          have hz := mediatorBlock_swapWholeMatrix_zero (hSuppH r'0 hk0' hl0 hl1).1
          rw [swapWholeMatrix_involutive] at hz; exact hWr'0_n0_nz hz
        subst hrk0
        let UAn : CMatrix Qubit Qubit := fun c j => if j = 0 then vA c else vAp c
        let Rsw : CMatrix Qubit Path := Matrix.of fun d p => R0 d p.swap
        have hRsw : Rsw * Rswᴴ = 1 := by
          ext d1 d2
          have h1 := congrFun (congrFun hR0 d1) d2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Rsw, Matrix.of_apply] at h1 ⊢
          have hSw := Equiv.sum_comp (Equiv.prodComm Qubit Qubit) (fun p : Path => R0 d1 p * star (R0 d2 p))
          simpa using hSw.trans h1
        exact hKillRowA2 UAn Rsw hRsw (fun a b c d => by simpa [UAn, Rsw] using hWk0 b a d c)

end B1TypeIIRankGe3RayB2

end SixBirdsQGGR.Verdict
