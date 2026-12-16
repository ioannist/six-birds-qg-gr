import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB1TypeIIRankGe3RayAB4Disj

/-!
# Diagonal B1 Type II — `ColRayAB4` Disjoint-Pair Partner Elimination (`RayAB4Disj3A`)

Eliminates `ColSole`, `ColRayA2`, `ColHalfMergeA k0_h`, and `ColHalfMergeB k0_h` as partner rows `r'`
of a `Disjoint PairA` row `r a b` of `ColRayAB4 W m`, proving:
1. `colHalfMergeA_k0_pairA_false` (universal kill of `k0_h` of `ColHalfMergeA W q` paired with any
   `RowRayAB4 W r0` row whose shared ket has `⟨ψ_r0 | ω | ψ_r0⟩ ≠ 0`, reused in `HalfMergeStep`).
2. `colHalfMergeB_k0_pairA_with_ab4_false` (kill of `k0_h` of `ColHalfMergeB W q` paired with `r a b`
   of `ColRayAB4 W m`, using `adj_pop` alignment + `fwd(q, qA)` + `adj(k0, l_out)` + `1/(2√2)` vs `±1/4 ± 1/4`).
3. `ab4_disj_pairA_partner_row_or_out`: for every `Disjoint PairA` row `r a b` paired with `r'` into
   `{k0, k1}`, either `RowRayAB4 W r'` or `RowRayAB4 (localLiftA g * W) k0`.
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

section B1TypeIIRankGe3RayAB4Disj3A

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "Bus" => Qubit × B
local notation "JointMat" => CMatrix (Whole Bus) (Whole Bus)
local notation "SiteMat" => CMatrix (Qubit × Bus) (Qubit × Bus)

/-! ### Section 1: Adjoint Readout & `RowRayAB4` Shared-Ket Helpers -/

lemma adj_mat_ann_eq
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {U : JointMat} (hU : U ∈ ctx.G)
    {k0 k1 : Bus} (hk : k0 ≠ k1) :
    ∑ q : Bus, (mediatorBlock U k0 q)ᴴ * ctx.ω.matrix * mediatorBlock U k1 q = 0 := by
  have hAnn := (ctx.hAnn Uᴴ (ctx.hG_adj U hU) (matUnit k0 k1) (data.hB1 k0 k1 hk)).1
  rw [partialTraceRight_mul_matUnit] at hAnn
  have hBlk : ∀ q k, mediatorBlock Uᴴ q k = (mediatorBlock U k q)ᴴ := fun _ _ => by ext p1 p2; rfl
  simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hAnn

lemma adj_pop_ann_eq
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {U : JointMat} (hU : U ∈ ctx.G)
    {k0 k1 : Bus} (hk : k0 ≠ k1) (q : Bus) :
    Matrix.trace ((mediatorBlock U k0 q)ᴴ * ctx.ω.matrix * mediatorBlock U k1 q) = 0 := by
  have hPop := (ctx.hAnn Uᴴ (ctx.hG_adj U hU) (matUnit k0 k1) (data.hB1 k0 k1 hk)).2 q
  rw [trace_compressedEffect_mul_matUnit_eq] at hPop
  have hBlk : ∀ k, mediatorBlock Uᴴ q k = (mediatorBlock U k q)ᴴ := fun _ => by ext p1 p2; rfl
  simpa [hBlk, Matrix.conjTranspose_conjTranspose] using hPop

omit [Fintype B] [Nonempty B] in
/-- Every `RowRayAB4 W r0` row has a single shared unit ket `ψ0 : Path → ℂ` across all columns. -/
lemma rowRayAB4_shared_ket {W : JointMat} {r0 : Bus} (hRow : RowRayAB4 W r0) :
    ∃ (ψ0 : Path → ℂ) (F : Bus → Path → ℂ),
      (∑ p : Path, star (ψ0 p) * ψ0 p = 1) ∧
      (∀ q c d x y, W ((c, d), r0) ((x, y), q) = F q (c, d) * star (ψ0 (x, y))) := by
  rcases hRow with ⟨col, UA, UB, ζ, ψ, _, _, _, _, _, hψ, hSupp, hW⟩ |
      ⟨col, UA, UB, ζ, ψ, _, _, _, _, _, hψ, hSupp, hW⟩
  · refine ⟨ψ, fun q p => if h : ∃ i j, q = col i j then
        ζ h.choose h.choose_spec.choose * UA p.1 h.choose * UB h.choose p.2 h.choose_spec.choose else 0, hψ, ?_⟩
    intro q c d x y
    by_cases h : ∃ i j, q = col i j
    · dsimp only; rw [dif_pos h]
      have hq : q = col h.choose h.choose_spec.choose := h.choose_spec.choose_spec
      rw [show W ((c, d), r0) ((x, y), q) = W ((c, d), r0) ((x, y), col h.choose h.choose_spec.choose) from
        congrArg (fun q' => W ((c, d), r0) ((x, y), q')) hq]
      simpa [mul_assoc] using hW h.choose h.choose_spec.choose x y c d
    · dsimp only; rw [dif_neg h, zero_mul]; push_neg at h
      exact congrFun (congrFun (hSupp q h) (c, d)) (x, y)
  · refine ⟨fun p => ψ p.swap, fun q p => if h : ∃ i j, q = col i j then
        ζ h.choose h.choose_spec.choose * UA p.2 h.choose * UB h.choose p.1 h.choose_spec.choose else 0, ?_, ?_⟩
    · simpa [Fintype.sum_prod_type, Prod.swap, Fin.sum_univ_two] using
        (show ∑ x : Qubit, ∑ y : Qubit, star (ψ (y, x)) * ψ (y, x) = 1 by
          rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hψ)
    · intro q c d x y
      by_cases h : ∃ i j, q = col i j
      · dsimp only; rw [dif_pos h]
        have hq : q = col h.choose h.choose_spec.choose := h.choose_spec.choose_spec
        rw [show W ((c, d), r0) ((x, y), q) = W ((c, d), r0) ((x, y), col h.choose h.choose_spec.choose) from
          congrArg (fun q' => W ((c, d), r0) ((x, y), q')) hq]
        have hW' := hW h.choose h.choose_spec.choose y x d c
        simpa [swapWholeMatrix, Prod.swap, mul_assoc] using hW'
      · dsimp only; rw [dif_neg h, zero_mul]; push_neg at h
        exact congrFun (congrFun (hSupp q h) (d, c)) (y, x)

omit [Fintype B] [Nonempty B] in
/-- If a `RowRayAB4 W r0` row has a nonzero column `m` with unit ket `ψm`, then `ψ0` is proportional to `ψm`. -/
lemma rowRayAB4_ket_eq_of_col {W : JointMat} {r0 m : Bus}
    (hRow : RowRayAB4 W r0) {vA vB : Qubit → ℂ} {η : ℂ} {ψm : Path → ℂ}
    (hvA : ∑ c, star (vA c) * vA c = 1) (hvB : ∑ d, star (vB d) * vB d = 1) (hη : ‖η‖ = 1)
    (hψm : ∑ p, star (ψm p) * ψm p = 1)
    (hWm : ∀ x y c d, W ((c, d), r0) ((x, y), m) = η * vA c * vB d * star (ψm (x, y))) :
    ∃ (F : Bus → Path → ℂ),
      ∀ q c d x y, W ((c, d), r0) ((x, y), q) = F q (c, d) * star (ψm (x, y)) := by
  obtain ⟨ψ0, F0, hψ0, hF0⟩ := rowRayAB4_shared_ket hRow
  obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hvA
  obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
  have hLne : η * vA c0 * vB d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη) hc0) hd0
  have hFne : F0 m (c0, d0) ≠ 0 := by
    intro h0
    obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p, ψm p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψm
    have h1 := (hWm x y c0 d0).symm.trans (hF0 m c0 d0 x y)
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hLne (star_ne_zero.mpr hxy) h1
  let lam : ℂ := (η * vA c0 * vB d0) / F0 m (c0, d0)
  have hStar : ∀ p : Path, star (ψ0 p) = lam * star (ψm p) := fun ⟨x, y⟩ => by
    have h1 := (hWm x y c0 d0).symm.trans (hF0 m c0 d0 x y)
    dsimp only [lam]; field_simp [hFne]; linear_combination -h1
  exact ⟨fun q p => F0 q p * lam, fun q c d x y => by rw [hF0 q c d x y, hStar (x, y)]; ring⟩

/-- A `2×2` unitary `V0` satisfying `a • E01 + b • (V0ᴴ * E01 * V0) = 0` with `a.re > 0, b.re > 0, a.im = 0, b.im = 0`
in an ONB `{u0, u1}` MUST be diagonal in `{u0, u1}` with opposite-sign eigenvalues (`γ0 * star γ1 = -1`) and `a = b`. -/
lemma unitary_e01_anti_diag
    {V0 : CMatrix Qubit Qubit} {t0 : Qubit} {a b : ℂ}
    (hV0L : V0ᴴ * V0 = 1) (_hV0R : V0 * V0ᴴ = 1)
    (ha_re : 0 < a.re) (ha_im : a.im = 0) (hb_re : 0 < b.re) (hb_im : b.im = 0)
    (hEq : a • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
      b • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) = 0) :
    a = b ∧ ∃ γ0 γ1 : ℂ, ‖γ0‖ = 1 ∧ ‖γ1‖ = 1 ∧ γ0 * star γ1 = -1 ∧
      (∀ c, V0.mulVec (uY t0) c = γ0 * uY t0 c) ∧
      (∀ c, V0.mulVec (uY (1 - t0)) c = γ1 * uY (1 - t0) c) := by
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have hu00 : ∑ c, star (uY t0 c) * uY t0 c = 1 := by simpa using uY_orth t0 t0
  have hu11 : ∑ c, star (uY (1 - t0) c) * uY (1 - t0) c = 1 := by simpa using uY_orth (1 - t0) (1 - t0)
  have hu01 : ∑ c, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have hu10 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  let U : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY t0 c else uY (1 - t0) c
  have hUL : Uᴴ * U = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, U]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false]
    · exact hu00
    · exact hu01
    · exact hu10
    · exact hu11
  have hUR : U * Uᴴ = 1 := mul_eq_one_comm.mp hUL
  let M : CMatrix Qubit Qubit := Uᴴ * V0 * U
  have hML : Mᴴ * M = 1 := by
    dsimp only [M]
    calc (Uᴴ * V0 * U)ᴴ * (Uᴴ * V0 * U)
        = Uᴴ * V0ᴴ * (U * Uᴴ) * V0 * U := by simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (V0ᴴ * V0) * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV0L, Matrix.mul_one, hUL]
  -- Express `Uᴴ * (|uY t0⟩⟨uY (1 - t0)|) * U = E01`:
  let E01 : CMatrix Qubit Qubit := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  have hUEU : Uᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * U = E01 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, U, E01]
    have hFac : ∑ x : Qubit, (∑ y : Qubit, star (if i = 0 then uY t0 y else uY (1 - t0) y) * (uY t0 y * star (uY (1 - t0) x))) *
        (if j = 0 then uY t0 x else uY (1 - t0) x) =
        (∑ y : Qubit, star (if i = 0 then uY t0 y else uY (1 - t0) y) * uY t0 y) *
        (∑ x : Qubit, star (uY (1 - t0) x) * (if j = 0 then uY t0 x else uY (1 - t0) x)) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hFac]
    rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
      simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false,
        and_self, false_and, and_false, hu00, hu11, hu10, mul_zero, mul_one]
  have hConj : a • E01 + b • (Mᴴ * E01 * M) = 0 := by
    have h1 := congrArg (fun X => Uᴴ * X * U) hEq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero, Matrix.zero_mul] at h1
    have h2 : Uᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * U = Mᴴ * E01 * M := by
      rw [← hUEU]; dsimp only [M]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc Uᴴ * (V0ᴴ * (Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (V0 * U)))
          = Uᴴ * (V0ᴴ * ((U * Uᴴ) * (Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * ((U * Uᴴ) * (V0 * U))))) := by
              rw [hUR, Matrix.one_mul, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hUEU, h2] at h1; exact h1
  have hb_ne : b ≠ 0 := fun h => by rw [h] at hb_re; simp at hb_re
  have ha_ne : a ≠ 0 := fun h => by rw [h] at ha_re; simp at ha_re
  have hE11 : star (M 0 1) * M 1 1 = 0 := by
    have h := congrFun (congrFun hConj 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.zero_apply, E01, Fin.sum_univ_two, smul_eq_mul,
      ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false,
      true_and, false_and, and_true, zero_mul, mul_zero, add_zero, zero_add, mul_one] at h
    exact (mul_eq_zero.mp (show b * (star (M 0 1) * M 1 1) = 0 by linear_combination h)).resolve_left hb_ne
  have hE00' : star (M 0 0) * M 1 0 = 0 := by
    have h := congrFun (congrFun hConj 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.zero_apply, E01, Fin.sum_univ_two, smul_eq_mul,
      ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false,
      true_and, false_and, and_false, zero_mul, mul_zero, add_zero, zero_add, mul_one] at h
    exact (mul_eq_zero.mp (show b * (star (M 0 0) * M 1 0) = 0 by linear_combination h)).resolve_left hb_ne
  have hE01 : a + b * (star (M 0 0) * M 1 1) = 0 := by
    have h := congrFun (congrFun hConj 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.zero_apply, E01, Fin.sum_univ_two, smul_eq_mul,
      ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false,
      and_self, true_and, false_and, zero_mul, mul_zero, add_zero, zero_add, mul_one] at h
    linear_combination h
  have hM00_ne : M 0 0 ≠ 0 := fun h => by rw [h, star_zero, zero_mul, mul_zero, add_zero] at hE01; exact ha_ne hE01
  have hM11_ne : M 1 1 ≠ 0 := fun h => by rw [h, mul_zero, mul_zero, add_zero] at hE01; exact ha_ne hE01
  have hM10 : M 1 0 = 0 := (mul_eq_zero.mp hE00').resolve_left (star_ne_zero.mpr hM00_ne)
  have hM01 : M 0 1 = 0 := star_eq_zero.mp ((mul_eq_zero.mp hE11).resolve_right hM11_ne)
  have hN00 : ‖M 0 0‖ = 1 := by
    have h := congrFun (congrFun hML 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hM10, star_zero, mul_zero, add_zero] at h
    have hre := congrArg Complex.re h
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hre
    nlinarith [norm_nonneg (M 0 0)]
  have hN11 : ‖M 1 1‖ = 1 := by
    have h := congrFun (congrFun hML 1) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Fin.sum_univ_two, hM01, star_zero, mul_zero, zero_add] at h
    have hre := congrArg Complex.re h
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hre
    nlinarith [norm_nonneg (M 1 1)]
  have hProd : star (M 0 0) * M 1 1 = -1 ∧ a = b := by
    have hEq1 : b * (star (M 0 0) * M 1 1) = -a := by linear_combination hE01
    have hNorm : ‖b‖ = ‖a‖ := by
      have h := congrArg norm hEq1
      rw [norm_mul, norm_mul, norm_star, hN00, hN11, mul_one, mul_one, norm_neg] at h
      exact h
    have ha_norm : ‖a‖ = a.re := by
      have hsq := Complex.sq_norm a; rw [Complex.normSq_apply, ha_im] at hsq
      nlinarith [norm_nonneg a]
    have hb_norm : ‖b‖ = b.re := by
      have hsq := Complex.sq_norm b; rw [Complex.normSq_apply, hb_im] at hsq
      nlinarith [norm_nonneg b]
    have hab : a = b := Complex.ext (by linarith) (by linarith)
    rw [hab] at hEq1
    have h1 : b * (star (M 0 0) * M 1 1 + 1) = 0 := by linear_combination hEq1
    have h2 := (mul_eq_zero.mp h1).resolve_left hb_ne
    exact ⟨by linear_combination h2, hab⟩
  have hV0_eq : V0 = U * M * Uᴴ := by
    dsimp only [M]; simp only [Matrix.mul_assoc, hUR, Matrix.mul_one]
    rw [← Matrix.mul_assoc U, hUR, Matrix.one_mul]
  refine ⟨hProd.2, M 0 0, M 1 1, hN00, hN11, ?_, ?_, ?_⟩
  · have := congrArg star hProd.1; simpa [star_mul', star_star, mul_comm] using this
  · intro c
    have h1 : V0.mulVec (uY t0) c = (U * M * Uᴴ).mulVec (uY t0) c := by rw [← hV0_eq]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hU0 : Uᴴ.mulVec (uY t0) = fun i => if i = 0 then 1 else 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, U]
      rcases qubit_cases i with rfl | rfl
      · simp only [ite_true]; exact hu00
      · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false]; exact hu10
    rw [hU0]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, U, Fin.sum_univ_two, hM10, hM01,
      ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
  · intro c
    have h1 : V0.mulVec (uY (1 - t0)) c = (U * M * Uᴴ).mulVec (uY (1 - t0)) c := by rw [← hV0_eq]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hU1 : Uᴴ.mulVec (uY (1 - t0)) = fun i => if i = 1 then 1 else 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, U]
      rcases qubit_cases i with rfl | rfl
      · simp only [ite_true, show (0 : Qubit) ≠ 1 by decide, ite_false]; exact hu01
      · simp only [show (1 : Qubit) ≠ 0 by decide, ite_false, ite_true]; exact hu11
    rw [hU1]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, U, Fin.sum_univ_two, hM10, hM01,
      ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false]; ring

/-! ### Section 2: Universal Kill of `ColHalfMergeA k0_h` Under `PairA` -/

/-- The rank-2 row `k0_h` of `ColHalfMergeA W q` CANNOT be paired via `PairA` with any `RowRayAB4 W r0`
row whose shared unit ket `ψ_r0` satisfies `⟨ψ_r0 | ω | ψ_r0⟩ ≠ 0`. -/
private theorem colHalfMergeA_k0_pairA_align
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {q qB qA1 k0_h l0_h l1_h r0 k0 k1 : Bus}
    {wA wAp vB vBp vBA : Qubit → ℂ} {L0 : CMatrix Qubit Path} {V0 : CMatrix Qubit Qubit}
    {η0 η1 ηB0 ηB1 ηA0 ηA1 : ℂ} {ψ0 ψ1 : Path → ℂ}
    {s t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hqB : qB ≠ q) (hqA1 : qA1 ≠ q) (hqBA1 : qA1 ≠ qB)
    (hk0l0 : k0_h ≠ l0_h) (hk0l1 : k0_h ≠ l1_h) (hl01 : l0_h ≠ l1_h)
    (hwA : ∑ c, star (wA c) * wA c = 1) (hwAp : ∑ c, star (wAp c) * wAp c = 1)
    (hwAorth : ∑ c, star (wA c) * wAp c = 0)
    (hvB : ∑ d, star (vB d) * vB d = 1) (hvBp : ∑ d, star (vBp d) * vBp d = 1)
    (_hvBorth : ∑ d, star (vB d) * vBp d = 0)
    (hvBA : ∑ d, star (vBA d) * vBA d = 1)
    (hL0 : L0 * L0ᴴ = 1) (hV0L : V0ᴴ * V0 = 1) (hV0R : V0 * V0ᴴ = 1)
    (hη0 : ‖η0‖ = 1) (hη1 : ‖η1‖ = 1) (hηB0 : ‖ηB0‖ = 1) (hηB1 : ‖ηB1‖ = 1)
    (hηA0 : ‖ηA0‖ = 1) (hηA1 : ‖ηA1‖ = 1)
    (hψ0 : ∑ p, star (ψ0 p) * ψ0 p = 1) (hψ1 : ∑ p, star (ψ1 p) * ψ1 p = 1)
    (hψ01 : ∑ p, star (ψ0 p) * ψ1 p = 0)
    (hL0ψ0 : L0.mulVec ψ0 = 0) (hL0ψ1 : L0.mulVec ψ1 = 0)
    (hSupp : ∀ r : Bus, r ≠ k0_h → r ≠ l0_h → r ≠ l1_h → mediatorBlock W r q = 0 ∧ mediatorBlock W r qB = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qB → mediatorBlock W k0_h c = 0)
    (hWk0q : ∀ x y c d, W ((c, d), k0_h) ((x, y), q) = vB d * L0 c (x, y))
    (hWk0B : ∀ x y c d, W ((c, d), k0_h) ((x, y), qB) = vBp d * (V0 * L0) c (x, y))
    (hWl0q : ∀ x y c d, W ((c, d), l0_h) ((x, y), q) = η0 * wA c * vB d * star (ψ0 (x, y)))
    (hWl1q : ∀ x y c d, W ((c, d), l1_h) ((x, y), q) = η1 * wA c * vB d * star (ψ1 (x, y)))
    (hWl0B : ∀ x y c d, W ((c, d), l0_h) ((x, y), qB) = ηB0 * wA c * vBp d * star (ψ0 (x, y)))
    (hWl1B : ∀ x y c d, W ((c, d), l1_h) ((x, y), qB) = ηB1 * wA c * vBp d * star (ψ1 (x, y)))
    (hWl0A : ∀ x y c d, W ((c, d), l0_h) ((x, y), qA1) = ηA0 * wAp c * vBA d * star (ψ0 (x, y)))
    (hWl1A : ∀ x y c d, W ((c, d), l1_h) ((x, y), qA1) = ηA1 * wAp c * vBA d * star (ψ1 (x, y)))
    (hSignA : η0 * star ηA0 + η1 * star ηA1 = 0) (hLamB : η0 * star ηB0 = η1 * star ηB1)
    {ψr0 : Path → ℂ} {Fr0 : Bus → Path → ℂ}
    (hψr0_norm : ∑ p, star (ψr0 p) * ψr0 p = 1)
    (_hψr0_om : ∑ x1 : Path, ∑ x2 : Path, star (ψr0 x1) * ctx.ω.matrix x1 x2 * ψr0 x2 ≠ 0)
    (hWr0 : ∀ c' c d x y, W ((c, d), r0) ((x, y), c') = Fr0 c' (c, d) * star (ψr0 (x, y)))
    (hr0ne : k0_h ≠ r0) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hG' : ∀ a c m', g (c, m') (a, k0_h) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hR0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h)
    (hR1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) :
    ∃ (t_w : Qubit) (k_live k_dead : Bus) (z_l0 z_d0 z_l1 z_d1 φw α : ℂ),
      k_live ≠ k_dead ∧ ‖z_l0‖ = 1 ∧ ‖z_d0‖ = 1 ∧ ‖z_l1‖ = 1 ∧ ‖z_d1‖ = 1 ∧ ‖φw‖ = 1 ∧ ‖α‖ = 1 ∧
      (∑ x1 : Path, ∑ x2 : Path, star (ψ0 x1) * ctx.ω.matrix x1 x2 * ψ0 x2 = (4 : ℂ)⁻¹) ∧
      (∑ x1 : Path, ∑ x2 : Path, star (ψ1 x1) * ctx.ω.matrix x1 x2 * ψ1 x2 = (4 : ℂ)⁻¹) ∧
      L0 * ctx.ω.matrix * L0ᴴ = (2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA) ∧
      η0 * star ηB0 = -star α ∧ η1 * star ηB1 = -star α ∧
      (∀ c, wA c = φw * uY t_w c) ∧
      (∀ c, V0.mulVec (uY t_w) c = α * uY t_w c) ∧
      (∀ c, V0.mulVec (uY (1 - t_w)) c = -α * uY (1 - t_w) c) ∧
      (∀ a c m', g (c, m') (a, r0) =
        uY s c * (if m' = k_live then z_l0 * star (uY t_w a) else if m' = k_dead then z_d0 * star (uY (1 - t_w) a) else 0)) ∧
      (∀ a c m', g (c, m') (a, k0_h) =
        uY (1 - s) c * (if m' = k_live then z_l1 * star (uY t_w a) else if m' = k_dead then z_d1 * star (uY (1 - t_w) a) else 0)) ∧
      (∀ a c i', g (c, k_live) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) ∧
      (∀ a c i', g (c, k_dead) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  obtain ⟨hP0, hP1, hL0ω, α, hα, hV0wA, _, hη0B, hη1B⟩ :=
    colHalfMergeA_L0_omega_rank1 data hW hqB hqA1 hqBA1 hk0l0 hk0l1 hl01
      hwA hwAp hwAorth hvB hvBp hvBA hL0 hV0L hV0R hη0 hη1 hηB0 hηB1 hηA0 hηA1
      hψ0 hψ1 hψ01 hL0ψ0 hL0ψ1 hSupp hSuppK0 hWk0q hWk0B hWl0q hWl1q hWl0B hWl1B hWl0A hWl1A hSignA hLamB
  obtain ⟨hK0, hK1⟩ := localLiftA_mul_row_pair g W hk01 hr0ne hG0 hG' hR0 hR1
  -- Define `a_q := ⟨uY(1-s), vB | ω | uY(1-s), vB⟩` and `b_q := ⟨uY(1-s), vBp | ω | uY(1-s), vBp⟩` (both real > 0!):
  let a_q : ℂ := ∑ d1, ∑ d2, star (vB d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * vB d2
  let b_q : ℂ := ∑ d1, ∑ d2, star (vBp d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * vBp d2
  have hQuadPos : ∀ (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
      0 < (∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2).re := by
    intro v hv
    have hvne : v ≠ 0 := by
      intro h0; obtain ⟨d, hd⟩ := unit_vec_ne_zero hv; exact hd (congrFun h0 d)
    have hPos := typeII_M01_quad_re_pos data (1 - s) (1 - s) hvne
    have hEq : star v ⬝ᵥ (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec v =
        ∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
    rw [← hEq]; exact hPos
  have ha_re : 0 < a_q.re := hQuadPos vB hvB
  have hb_re : 0 < b_q.re := hQuadPos vBp hvBp
  have hQuadIm : ∀ (v : Qubit → ℂ),
      (∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2).im = 0 := by
    intro v
    have hEq : ∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2 =
        ∑ p1 : Path, ∑ p2 : Path, star (uY (1 - s) p1.1 * v p1.2) * ctx.ω.matrix p1 p2 * (uY (1 - s) p2.1 * v p2.2) := by
      simp only [omegaBlockB, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']; ring
    rw [hEq]
    have hHerm : star (∑ p1 : Path, ∑ p2 : Path, star (uY (1 - s) p1.1 * v p1.2) * ctx.ω.matrix p1 p2 * (uY (1 - s) p2.1 * v p2.2)) =
        ∑ p1 : Path, ∑ p2 : Path, star (uY (1 - s) p1.1 * v p1.2) * ctx.ω.matrix p1 p2 * (uY (1 - s) p2.1 * v p2.2) := by
      have hOmH : ∀ p1 p2 : Path, star (ctx.ω.matrix p2 p1) = ctx.ω.matrix p1 p2 := fun p1 p2 => by
        have h := congrFun (congrFun ctx.ω.positive.1.eq p1) p2; simpa [Matrix.conjTranspose_apply] using h
      rw [star_sum]; simp_rw [star_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      rw [star_mul', star_mul', star_star, hOmH p1 p2]; ring
    have him := congrArg Complex.im hHerm
    change (starRingEnd ℂ _).im = _ at him
    rw [Complex.conj_im] at him; linarith
  have ha_im : a_q.im = 0 := hQuadIm vB
  have hb_im : b_q.im = 0 := hQuadIm vBp
  -- Step 1: Extract `a_q • |uY t0⟩⟨uY (1 - t0)| + b_q • V0ᴴ |uY t0⟩⟨uY (1 - t0)| V0 = 0` from `adj_mat_ann_eq (k0, k1)`!
  have hAdj := adj_mat_ann_eq data hW'mem hk01
  -- Compute the `k0_h`-`k0_h` part of `(W'_{k0, q})ᴴ ω W'_{k1, q}` and `(W'_{k0, qB})ᴴ ω W'_{k1, qB}`:
  have hDiagM : a_q • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
      b_q • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) = 0 := by
    -- Split `r0 = l0_h ∨ r0 = l1_h` (where `L0 *ᵥ ψr0 = 0`) vs `r0 ≠ l0_h ∧ r0 ≠ l1_h` (where `W_{r0, q} = W_{r0, qB} = 0`!).
    -- Actually, in BOTH cases let's compute the `(k0_h, k0_h)` contribution to `∑ c', (W'_{k0, c'})ᴴ ω W'_{k1, c'}`:
    let M0 : CMatrix Path Path :=
      (star z01 * z11) • (a_q • (L0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L0) +
        b_q • (L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0))
    have hStep1 : M0 = 0 := by
      by_cases hInL : r0 = l0_h ∨ r0 = l1_h
      · -- `L0 *ᵥ ψr0 = 0`: multiply `hAdj` on left by `L0` and right by `L0ᴴ`, killing EVERY `r0` term!
        have hL0ψr0 : L0.mulVec ψr0 = 0 := by
          rcases hInL with rfl | rfl
          · -- `ψr0` proportional to `ψ0`!
            obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hwA; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
            have hne : η0 * wA c0 * vB d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη0) hc0) hd0
            have hFne : Fr0 q (c0, d0) ≠ 0 := fun h0 => by
              obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p, ψ0 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ0
              have h1 := (hWl0q x y c0 d0).symm.trans (hWr0 q c0 d0 x y)
              rw [h0, zero_mul] at h1; exact mul_ne_zero hne (star_ne_zero.mpr hxy) h1
            have hProp : ∀ p, ψr0 p = star ((η0 * wA c0 * vB d0) / Fr0 q (c0, d0)) * ψ0 p := fun ⟨x, y⟩ => by
              have h1 := (hWl0q x y c0 d0).symm.trans (hWr0 q c0 d0 x y)
              have h2 : star (ψr0 (x, y)) = ((η0 * wA c0 * vB d0) / Fr0 q (c0, d0)) * star (ψ0 (x, y)) := by
                field_simp [hFne]; linear_combination -h1
              have h3 := congrArg star h2; simpa [star_mul', star_star] using h3
            ext i; simp only [Matrix.mulVec, dotProduct, hProp, Pi.zero_apply]
            have h0 := congrFun hL0ψ0 i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
            calc ∑ x, L0 i x * (star (η0 * wA c0 * vB d0 / Fr0 q (c0, d0)) * ψ0 x)
                = star (η0 * wA c0 * vB d0 / Fr0 q (c0, d0)) * ∑ x, L0 i x * ψ0 x := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
              _ = 0 := by rw [h0, mul_zero]
          · obtain ⟨c0, hc0⟩ := unit_vec_ne_zero hwA; obtain ⟨d0, hd0⟩ := unit_vec_ne_zero hvB
            have hne : η1 * wA c0 * vB d0 ≠ 0 := mul_ne_zero (mul_ne_zero (norm_one_ne_zero hη1) hc0) hd0
            have hFne : Fr0 q (c0, d0) ≠ 0 := fun h0 => by
              obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p, ψ1 p ≠ 0 := by by_contra h; push_neg at h; simp [h] at hψ1
              have h1 := (hWl1q x y c0 d0).symm.trans (hWr0 q c0 d0 x y)
              rw [h0, zero_mul] at h1; exact mul_ne_zero hne (star_ne_zero.mpr hxy) h1
            have hProp : ∀ p, ψr0 p = star ((η1 * wA c0 * vB d0) / Fr0 q (c0, d0)) * ψ1 p := fun ⟨x, y⟩ => by
              have h1 := (hWl1q x y c0 d0).symm.trans (hWr0 q c0 d0 x y)
              have h2 : star (ψr0 (x, y)) = ((η1 * wA c0 * vB d0) / Fr0 q (c0, d0)) * star (ψ1 (x, y)) := by
                field_simp [hFne]; linear_combination -h1
              have h3 := congrArg star h2; simpa [star_mul', star_star] using h3
            ext i; simp only [Matrix.mulVec, dotProduct, hProp, Pi.zero_apply]
            have h0 := congrFun hL0ψ1 i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
            calc ∑ x, L0 i x * (star (η1 * wA c0 * vB d0 / Fr0 q (c0, d0)) * ψ1 x)
                = star (η1 * wA c0 * vB d0 / Fr0 q (c0, d0)) * ∑ x, L0 i x * ψ1 x := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
              _ = 0 := by rw [h0, mul_zero]
        have hL0ψr0_star : ∀ i, ∑ p : Path, star (ψr0 p) * star (L0 i p) = 0 := fun i => by
          have h := congrArg star (congrFun hL0ψr0 i)
          simpa [Matrix.mulVec, dotProduct, star_sum, star_mul', mul_comm] using h
        -- Every `c' ∉ {q, qB}` has `L0 * ((W'_{k0, c'})ᴴ ω W'_{k1, c'}) * L0ᴴ = 0` (only `r0` appears, and `L0 *ᵥ ψr0 = 0`!)
        -- And on `q, qB`, `L0 * (·) * L0ᴴ` kills the `r0` part and keeps ONLY `k0_h`!
        have hProj : L0 * (∑ c' : Bus, (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c') * L0ᴴ =
            (star z01 * z11) • (a_q • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
              b_q • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0)) := by
          rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_add q qB hqB.symm]
          · -- `q` term + `qB` term!
            have hQ : L0 * ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) * L0ᴴ =
                (star z01 * z11 * a_q) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) := by
              have hL0_k0 : ∀ c d i, ∑ p : Path, L0 i p * star (W' ((c, d), k0) (p, q)) =
                  star (uY (1 - s) c * z01 * vB d) * uY t0 i := by
                intro c d i
                have hE : ∀ p : Path, W' ((c, d), k0) (p, q) =
                    uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 q (a', d)) * star (ψr0 p) +
                    uY (1 - s) c * z01 * vB d * (∑ a', star (uY t0 a') * L0 a' p) := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
                  simp_rw [hWr0 q, hWk0q]; simp only [Fin.sum_univ_two]; ring
                simp_rw [hE, star_add, mul_add, Finset.sum_add_distrib]
                have hZ1 : ∑ p : Path, L0 i p * star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 q (a', d)) * star (ψr0 p)) = 0 := by
                  have h1 : ∀ p, L0 i p * star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 q (a', d)) * star (ψr0 p)) =
                      star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 q (a', d))) * (L0 i p * ψr0 p) := fun p => by
                    rw [star_mul', star_star]; ring
                  simp_rw [h1, ← Finset.mul_sum]
                  have h0 := congrFun hL0ψr0 i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
                  rw [h0, mul_zero]
                rw [hZ1, zero_add]
                have h2 : ∑ p : Path, L0 i p * star (uY (1 - s) c * z01 * vB d * ∑ a', star (uY t0 a') * L0 a' p) =
                    star (uY (1 - s) c * z01 * vB d) * ∑ a', uY t0 a' * (L0 * L0ᴴ) i a' := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
                  calc _ = ∑ p : Path, (star (uY (1 - s) c) * star z01 * star (vB d) * uY t0 0 * (L0 i p * star (L0 0 p)) +
                            star (uY (1 - s) c) * star z01 * star (vB d) * uY t0 1 * (L0 i p * star (L0 1 p))) :=
                        Finset.sum_congr rfl fun p _ => by ring
                    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
                rw [h2, hL0]; simp only [Matrix.one_apply, Fin.sum_univ_two]
                rcases qubit_cases i with rfl | rfl <;> simp
              have hL0_k1 : ∀ c d j, ∑ p : Path, W' ((c, d), k1) (p, q) * star (L0 j p) =
                  uY (1 - s) c * z11 * vB d * star (uY (1 - t0) j) := by
                intro c d j
                have hE : ∀ p : Path, W' ((c, d), k1) (p, q) =
                    uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 q (a', d)) * star (ψr0 p) +
                    uY (1 - s) c * z11 * vB d * (∑ a', star (uY (1 - t0) a') * L0 a' p) := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((c, d), k1) ((x, y), q) = _; rw [hK1]
                  simp_rw [hWr0 q, hWk0q]; simp only [Fin.sum_univ_two]; ring
                simp_rw [hE, add_mul, Finset.sum_add_distrib]
                have hZ1 : ∑ p : Path, uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 q (a', d)) * star (ψr0 p) * star (L0 j p) = 0 := by
                  have h1 : ∀ p, uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 q (a', d)) * star (ψr0 p) * star (L0 j p) =
                      (uY s c * z10 * ∑ a', star (uY (1 - t0) a') * Fr0 q (a', d)) * (star (ψr0 p) * star (L0 j p)) := fun p => by ring
                  simp_rw [h1, ← Finset.mul_sum, hL0ψr0_star j, mul_zero]
                rw [hZ1, zero_add]
                have h2 : ∑ p : Path, uY (1 - s) c * z11 * vB d * (∑ a', star (uY (1 - t0) a') * L0 a' p) * star (L0 j p) =
                    uY (1 - s) c * z11 * vB d * ∑ a', star (uY (1 - t0) a') * (L0 * L0ᴴ) a' j := by
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
                  calc _ = ∑ p : Path, (uY (1 - s) c * z11 * vB d * star (uY (1 - t0) 0) * (L0 0 p * star (L0 j p)) +
                            uY (1 - s) c * z11 * vB d * star (uY (1 - t0) 1) * (L0 1 p * star (L0 j p))) :=
                        Finset.sum_congr rfl fun p _ => by ring
                    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
                rw [h2, hL0]; simp only [Matrix.one_apply, Fin.sum_univ_two]
                rcases qubit_cases j with rfl | rfl <;> simp
              ext i j
              have hExp : (L0 * ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q) * L0ᴴ) i j =
                  ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
                    (∑ p1 : Path, L0 i p1 * star (W' ((c1, d1), k0) (p1, q))) *
                    ctx.ω.matrix (c1, d1) (c2, d2) *
                    (∑ p2 : Path, W' ((c2, d2), k1) (p2, q) * star (L0 j p2)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
              rw [hExp]; simp_rw [hL0_k0, hL0_k1]
              simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, a_q,
                omegaBlockB, Matrix.of_apply, star_mul', Fin.sum_univ_two]; ring
            have hQB : L0 * ((mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB) * L0ᴴ =
                (star z01 * z11 * b_q) • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) := by
              have hL0_k0 : ∀ c d i, ∑ p : Path, L0 i p * star (W' ((c, d), k0) (p, qB)) =
                  star (uY (1 - s) c * z01 * vBp d) * (V0ᴴ.mulVec (uY t0) i) := by
                intro c d i
                have hE : ∀ p : Path, W' ((c, d), k0) (p, qB) =
                    uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 qB (a', d)) * star (ψr0 p) +
                    uY (1 - s) c * z01 * vBp d * (∑ a', star (uY t0 a') * (V0 * L0) a' p) := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((c, d), k0) ((x, y), qB) = _; rw [hK0]
                  simp_rw [hWr0 qB, hWk0B]; simp only [Fin.sum_univ_two]; ring
                simp_rw [hE, star_add, mul_add, Finset.sum_add_distrib]
                have hZ1 : ∑ p : Path, L0 i p * star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 qB (a', d)) * star (ψr0 p)) = 0 := by
                  have h1 : ∀ p, L0 i p * star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 qB (a', d)) * star (ψr0 p)) =
                      star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 qB (a', d))) * (L0 i p * ψr0 p) := fun p => by
                    rw [star_mul', star_star]; ring
                  simp_rw [h1, ← Finset.mul_sum]
                  have h0 := congrFun hL0ψr0 i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
                  rw [h0, mul_zero]
                rw [hZ1, zero_add]
                have h2 : ∑ p : Path, L0 i p * star (uY (1 - s) c * z01 * vBp d * ∑ a', star (uY t0 a') * (V0 * L0) a' p) =
                    star (uY (1 - s) c * z01 * vBp d) * ∑ a', uY t0 a' * (L0 * (V0 * L0)ᴴ) i a' := by
                  let VL := V0 * L0
                  change ∑ p : Path, L0 i p * star (uY (1 - s) c * z01 * vBp d * ∑ a', star (uY t0 a') * VL a' p) =
                    star (uY (1 - s) c * z01 * vBp d) * ∑ a', uY t0 a' * (L0 * VLᴴ) i a'
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
                  calc _ = ∑ p : Path, (star (uY (1 - s) c) * star z01 * star (vBp d) * uY t0 0 * (L0 i p * star (VL 0 p)) +
                            star (uY (1 - s) c) * star z01 * star (vBp d) * uY t0 1 * (L0 i p * star (VL 1 p))) :=
                        Finset.sum_congr rfl fun p _ => by ring
                    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
                have hLV : L0 * (V0 * L0)ᴴ = V0ᴴ := by
                  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hL0, Matrix.one_mul]
                rw [h2, hLV]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
              have hL0_k1 : ∀ c d j, ∑ p : Path, W' ((c, d), k1) (p, qB) * star (L0 j p) =
                  uY (1 - s) c * z11 * vBp d * star (V0ᴴ.mulVec (uY (1 - t0)) j) := by
                intro c d j
                have hE : ∀ p : Path, W' ((c, d), k1) (p, qB) =
                    uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 qB (a', d)) * star (ψr0 p) +
                    uY (1 - s) c * z11 * vBp d * (∑ a', star (uY (1 - t0) a') * (V0 * L0) a' p) := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((c, d), k1) ((x, y), qB) = _; rw [hK1]
                  simp_rw [hWr0 qB, hWk0B]; simp only [Fin.sum_univ_two]; ring
                simp_rw [hE, add_mul, Finset.sum_add_distrib]
                have hZ1 : ∑ p : Path, uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 qB (a', d)) * star (ψr0 p) * star (L0 j p) = 0 := by
                  have h1 : ∀ p, uY s c * z10 * (∑ a', star (uY (1 - t0) a') * Fr0 qB (a', d)) * star (ψr0 p) * star (L0 j p) =
                      (uY s c * z10 * ∑ a', star (uY (1 - t0) a') * Fr0 qB (a', d)) * (star (ψr0 p) * star (L0 j p)) := fun p => by ring
                  simp_rw [h1, ← Finset.mul_sum, hL0ψr0_star j, mul_zero]
                rw [hZ1, zero_add]
                have h2 : ∑ p : Path, uY (1 - s) c * z11 * vBp d * (∑ a', star (uY (1 - t0) a') * (V0 * L0) a' p) * star (L0 j p) =
                    uY (1 - s) c * z11 * vBp d * ∑ a', star (uY (1 - t0) a') * ((V0 * L0) * L0ᴴ) a' j := by
                  let VL := V0 * L0
                  change ∑ p : Path, uY (1 - s) c * z11 * vBp d * (∑ a', star (uY (1 - t0) a') * VL a' p) * star (L0 j p) =
                    uY (1 - s) c * z11 * vBp d * ∑ a', star (uY (1 - t0) a') * (VL * L0ᴴ) a' j
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
                  calc _ = ∑ p : Path, (uY (1 - s) c * z11 * vBp d * star (uY (1 - t0) 0) * (VL 0 p * star (L0 j p)) +
                            uY (1 - s) c * z11 * vBp d * star (uY (1 - t0) 1) * (VL 1 p * star (L0 j p))) :=
                        Finset.sum_congr rfl fun p _ => by ring
                    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
                have hVL : (V0 * L0) * L0ᴴ = V0 := by rw [Matrix.mul_assoc, hL0, Matrix.mul_one]
                rw [h2, hVL]; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
              ext i j
              have hExp : (L0 * ((mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB) * L0ᴴ) i j =
                  ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
                    (∑ p1 : Path, L0 i p1 * star (W' ((c1, d1), k0) (p1, qB))) *
                    ctx.ω.matrix (c1, d1) (c2, d2) *
                    (∑ p2 : Path, W' ((c2, d2), k1) (p2, qB) * star (L0 j p2)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
              rw [hExp]; simp_rw [hL0_k0, hL0_k1]
              simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
                Matrix.mulVec, dotProduct, Pi.star_apply, smul_eq_mul, b_q, omegaBlockB, Matrix.of_apply,
                Fin.sum_univ_two, star_add, star_mul', star_star]; ring
            have hQ' : L0 * (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q * L0ᴴ =
                (star z01 * z11 * a_q) • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) := by
              simpa [Matrix.mul_assoc] using hQ
            have hQB' : L0 * (mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB * L0ᴴ =
                (star z01 * z11 * b_q) • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) := by
              simpa [Matrix.mul_assoc] using hQB
            simp only [← Matrix.mul_assoc] at hQ' hQB' ⊢
            rw [hQ', hQB']
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          · intro c' _ ⟨hcq, hcqB⟩
            have hZ : L0 * ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c') * L0ᴴ = 0 := by
              have hL0_k0 : ∀ c d i, ∑ p : Path, L0 i p * star (W' ((c, d), k0) (p, c')) = 0 := by
                intro c d i
                have hE : ∀ p : Path, W' ((c, d), k0) (p, c') =
                    uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 c' (a', d)) * star (ψr0 p) := fun ⟨x, y⟩ => by
                  change (localLiftA g * W) ((c, d), k0) ((x, y), c') = _; rw [hK0]
                  have hz : ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 := fun a' =>
                    congrFun (congrFun (hSuppK0 c' hcq hcqB) (a', d)) (x, y)
                  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWr0 c']; simp only [Fin.sum_univ_two]; ring
                simp_rw [hE]
                have h1 : ∀ p, L0 i p * star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 c' (a', d)) * star (ψr0 p)) =
                    star (uY s c * z00 * (∑ a', star (uY t0 a') * Fr0 c' (a', d))) * (L0 i p * ψr0 p) := fun p => by
                  rw [star_mul', star_star]; ring
                simp_rw [h1, ← Finset.mul_sum]
                have h0 := congrFun hL0ψr0 i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
                rw [h0, mul_zero]
              ext i j
              have hExp : (L0 * ((mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c') * L0ᴴ) i j =
                  ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
                    (∑ p1 : Path, L0 i p1 * star (W' ((c1, d1), k0) (p1, c'))) *
                    ctx.ω.matrix (c1, d1) (c2, d2) *
                    (∑ p2 : Path, W' ((c2, d2), k1) (p2, c') * star (L0 j p2)) := by
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
              rw [hExp]; simp_rw [hL0_k0]; simp
            simpa [Matrix.mul_assoc] using hZ
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hAdj, Matrix.mul_zero, Matrix.zero_mul] at hProj
        have hInner : (star z01 * z11) • (a_q • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
            b_q • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0)) = 0 := hProj.symm
        dsimp only [M0]
        calc (star z01 * z11) • (a_q • (L0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L0) +
              b_q • (L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0))
            = L0ᴴ * ((star z01 * z11) • (a_q • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
              b_q • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0))) * L0 := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 0 := by rw [hInner, Matrix.mul_zero, Matrix.zero_mul]
      · -- `r0 ≠ l0_h ∧ r0 ≠ l1_h`: `W_{r0, q} = 0 ∧ W_{r0, qB} = 0`!
        -- So `∑ c' ∉ {q, qB}` is `C_r0 • |ψr0⟩⟨ψr0|` and `{q, qB}` is `M0` (with `Tr(M0) = 0`)!
        -- Taking `Matrix.trace` of `hAdj` gives `C_r0 = 0`, hence `M0 = 0`!
        push_neg at hInL
        obtain ⟨hWr0q, hWr0B⟩ := hSupp r0 hr0ne.symm hInL.1 hInL.2
        have hSumSplit : ∑ c' : Bus, (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c' =
            ((mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q +
             (mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB) +
            ∑ c' ∈ Finset.univ.erase q |>.erase qB, (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c' := by
          have h1 := Finset.add_sum_erase Finset.univ (fun c' => (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c') (Finset.mem_univ q)
          have h2 := Finset.add_sum_erase (Finset.univ.erase q) (fun c' => (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c')
            (Finset.mem_erase.mpr ⟨hqB, Finset.mem_univ qB⟩)
          rw [← h1, ← h2, add_assoc]
        have hQB_eq : (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q +
            (mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB = M0 := by
          have hQ : (mediatorBlock W' k0 q)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 q =
              (star z01 * z11 * a_q) • (L0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L0) := by
            have hE0 : ∀ c d x y, W' ((c, d), k0) ((x, y), q) =
                uY (1 - s) c * z01 * vB d * ∑ a', star (uY t0 a') * L0 a' (x, y) := fun c d x y => by
              change (localLiftA g * W) ((c, d), k0) ((x, y), q) = _; rw [hK0]
              have hz : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
              simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]; simp only [Fin.sum_univ_two]; ring
            have hE1 : ∀ c d x y, W' ((c, d), k1) ((x, y), q) =
                uY (1 - s) c * z11 * vB d * ∑ a', star (uY (1 - t0) a') * L0 a' (x, y) := fun c d x y => by
              change (localLiftA g * W) ((c, d), k1) ((x, y), q) = _; rw [hK1]
              have hz : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
              simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]; simp only [Fin.sum_univ_two]; ring
            ext ⟨x1, y1⟩ ⟨x2, y2⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, a_q, omegaBlockB, Matrix.of_apply,
              Fintype.sum_prod_type]
            simp_rw [hE0, hE1]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          have hQB : (mediatorBlock W' k0 qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k1 qB =
              (star z01 * z11 * b_q) • (L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0) := by
            let VL : CMatrix Qubit Path := V0 * L0
            have hE0 : ∀ c d x y, W' ((c, d), k0) ((x, y), qB) =
                uY (1 - s) c * z01 * vBp d * ∑ a', star (uY t0 a') * VL a' (x, y) := fun c d x y => by
              change (localLiftA g * W) ((c, d), k0) ((x, y), qB) = _; rw [hK0]
              have hz : ∀ a', W ((a', d), r0) ((x, y), qB) = 0 := fun a' => congrFun (congrFun hWr0B (a', d)) (x, y)
              simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0B]; simp only [VL, Fin.sum_univ_two]; ring
            have hE1 : ∀ c d x y, W' ((c, d), k1) ((x, y), qB) =
                uY (1 - s) c * z11 * vBp d * ∑ a', star (uY (1 - t0) a') * VL a' (x, y) := fun c d x y => by
              change (localLiftA g * W) ((c, d), k1) ((x, y), qB) = _; rw [hK1]
              have hz : ∀ a', W ((a', d), r0) ((x, y), qB) = 0 := fun a' => congrFun (congrFun hWr0B (a', d)) (x, y)
              simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0B]; simp only [VL, Fin.sum_univ_two]; ring
            have hRHS : L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0 =
                VLᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * VL := by
              dsimp only [VL]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [hRHS]
            ext ⟨x1, y1⟩ ⟨x2, y2⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Matrix.smul_apply,
              Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, b_q, omegaBlockB, Matrix.of_apply,
              Fintype.sum_prod_type]
            simp_rw [hE0, hE1]; simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
          rw [hQ, hQB]; ext i j; simp only [M0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        -- Every `c' ∈ univ.erase q |>.erase qB` has `((W'_{k0, c'})ᴴ ω W'_{k1, c'}) = C(c') • |ψr0⟩⟨ψr0|`!
        have hOther : ∃ C_r0 : ℂ,
            ∑ c' ∈ (Finset.univ.erase q).erase qB, (mediatorBlock W' k0 c')ᴴ * ctx.ω.matrix * mediatorBlock W' k1 c' =
              C_r0 • Matrix.vecMulVec ψr0 (star ψr0) := by
          let fC : Bus → ℂ := fun c' =>
            ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
              star (uY s c1 * z00 * ∑ a', star (uY t0 a') * Fr0 c' (a', d1)) *
              ctx.ω.matrix (c1, d1) (c2, d2) *
              (uY s c2 * z10 * ∑ a', star (uY (1 - t0) a') * Fr0 c' (a', d2))
          refine ⟨∑ c' ∈ (Finset.univ.erase q).erase qB, fC c', ?_⟩
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun c' hc' => ?_
          have hcqB : c' ≠ qB := (Finset.mem_erase.mp hc').1
          have hcq : c' ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
          have hE0 : ∀ c d x y, W' ((c, d), k0) ((x, y), c') =
              (uY s c * z00 * ∑ a', star (uY t0 a') * Fr0 c' (a', d)) * star (ψr0 (x, y)) := fun c d x y => by
            change (localLiftA g * W) ((c, d), k0) ((x, y), c') = _; rw [hK0]
            have hz : ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 := fun a' => congrFun (congrFun (hSuppK0 c' hcq hcqB) (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWr0 c']; simp only [Fin.sum_univ_two]; ring
          have hE1 : ∀ c d x y, W' ((c, d), k1) ((x, y), c') =
              (uY s c * z10 * ∑ a', star (uY (1 - t0) a') * Fr0 c' (a', d)) * star (ψr0 (x, y)) := fun c d x y => by
            change (localLiftA g * W) ((c, d), k1) ((x, y), c') = _; rw [hK1]
            have hz : ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 := fun a' => congrFun (congrFun (hSuppK0 c' hcq hcqB) (a', d)) (x, y)
            simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWr0 c']; simp only [Fin.sum_univ_two]; ring
          ext ⟨x1, y1⟩ ⟨x2, y2⟩
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Matrix.smul_apply,
            Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, fC, Fintype.sum_prod_type]
          simp_rw [hE0, hE1]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
        obtain ⟨C_r0, hOther_eq⟩ := hOther
        rw [hSumSplit, hQB_eq, hOther_eq] at hAdj
        -- Take `Matrix.trace` of `hAdj : M0 + C_r0 • |ψr0⟩⟨ψr0| = 0`!
        have hTrM0 : Matrix.trace M0 = 0 := by
          have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
          have hu10 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
          have hT1 : Matrix.trace (L0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L0) = 0 := by
            rw [Matrix.trace_mul_cycle, hL0, Matrix.one_mul]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
            simpa [mul_comm] using hu10
          have hT2 : Matrix.trace (L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0) = 0 := by
            rw [Matrix.trace_mul_cycle, hL0, Matrix.one_mul, Matrix.trace_mul_cycle, hV0R, Matrix.one_mul]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
            simpa [mul_comm] using hu10
          dsimp only [M0]
          rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hT1, hT2]
          simp
        have hTrPsi : Matrix.trace (Matrix.vecMulVec ψr0 (star ψr0)) = 1 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
          simpa [mul_comm] using hψr0_norm
        have hC0 : C_r0 = 0 := by
          have h := congrArg Matrix.trace (show M0 + C_r0 • Matrix.vecMulVec ψr0 (star ψr0) = 0 from hAdj)
          rw [Matrix.trace_add, hTrM0, zero_add, Matrix.trace_smul, hTrPsi, smul_eq_mul, mul_one] at h
          simpa using h
        rw [hC0, zero_smul, add_zero] at hAdj; exact hAdj
    -- Multiply `M0 = 0` on left by `L0` and right by `L0ᴴ`, and cancel `star z01 * z11 ≠ 0`!
    have hL : L0 * M0 * L0ᴴ = 0 := by rw [hStep1, Matrix.mul_zero, Matrix.zero_mul]
    have hL_eq : L0 * M0 * L0ᴴ = (star z01 * z11) • (a_q • Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) +
        b_q • (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0)) := by
      dsimp only [M0]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      have h1 : L0 * (L0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * L0) * L0ᴴ =
          Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) := by
        calc _ = (L0 * L0ᴴ) * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * (L0 * L0ᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hL0, Matrix.one_mul, Matrix.mul_one]
      have h2 : L0 * (L0ᴴ * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * L0) * L0ᴴ =
          V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0 := by
        calc _ = (L0 * L0ᴴ) * (V0ᴴ * Matrix.vecMulVec (uY t0) (star (uY (1 - t0))) * V0) * (L0 * L0ᴴ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hL0, Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2]
    rw [hL_eq] at hL
    have hz_ne : star z01 * z11 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz01)) (norm_one_ne_zero hz11)
    ext i j; have h := congrFun (congrFun hL i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hz_ne
  -- Step 2: `V0` is diagonal in `{uY t0, uY (1-t0)}` with `γ0 * star γ1 = -1` (hence `γ0 ≠ γ1`) and `a_q = b_q`!
  obtain ⟨hab_eq, γ0, γ1, hγ0, hγ1, hγ_opp, hV0_0, hV0_1⟩ :=
    unitary_e01_anti_diag hV0L hV0R ha_re ha_im hb_re hb_im hDiagM
  -- Step 3: Since `V0 *ᵥ wA = α • wA` and `γ0 ≠ γ1`, `wA` aligns with `uY t_w` (`t_w ∈ {t0, 1 - t0}`)!
  have hγ_ne : γ0 ≠ γ1 := fun hEq => by
    rw [hEq, norm_one_mul_star hγ1] at hγ_opp; norm_num at hγ_opp
  have ht_ne : t0 ≠ 1 - t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
  have huY_self : ∀ q' : Qubit, ∑ c, star (uY q' c) * uY q' c = 1 := fun q' => by simpa using uY_orth q' q'
  have huY_01 : ∑ c, star (uY t0 c) * uY (1 - t0) c = 0 := by simpa [ht_ne] using uY_orth t0 (1 - t0)
  have huY_10 : ∑ c, star (uY (1 - t0) c) * uY t0 c = 0 := by simpa [ht_ne.symm] using uY_orth (1 - t0) t0
  have hAlign_wA : (∃ φw : ℂ, ‖φw‖ = 1 ∧ (∀ c, wA c = φw * uY t0 c) ∧ α = γ0) ∨
      (∃ φw : ℂ, ‖φw‖ = 1 ∧ (∀ c, wA c = φw * uY (1 - t0) c) ∧ α = γ1) := by
    let c0 := ∑ c, star (uY t0 c) * wA c
    let c1 := ∑ c, star (uY (1 - t0) c) * wA c
    have hV0H_0 : ∀ c, V0ᴴ.mulVec (uY t0) c = star γ0 * uY t0 c := fun c => by
      have h1 : (V0ᴴ * V0).mulVec (uY t0) c = uY t0 c := by rw [hV0L, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec] at h1
      have h2 : V0ᴴ.mulVec (V0.mulVec (uY t0)) c = γ0 * V0ᴴ.mulVec (uY t0) c := by
        rw [show V0.mulVec (uY t0) = γ0 • uY t0 by ext i; exact hV0_0 i, Matrix.mulVec_smul]; rfl
      rw [h2] at h1
      have h3 := congrArg (fun z => star γ0 * z) h1
      have hgs : star γ0 * γ0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hγ0
      calc V0ᴴ.mulVec (uY t0) c = (star γ0 * γ0) * V0ᴴ.mulVec (uY t0) c := by rw [hgs, one_mul]
        _ = star γ0 * (γ0 * V0ᴴ.mulVec (uY t0) c) := by ring
        _ = star γ0 * uY t0 c := h3
    have hV0H_1 : ∀ c, V0ᴴ.mulVec (uY (1 - t0)) c = star γ1 * uY (1 - t0) c := fun c => by
      have h1 : (V0ᴴ * V0).mulVec (uY (1 - t0)) c = uY (1 - t0) c := by rw [hV0L, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec] at h1
      have h2 : V0ᴴ.mulVec (V0.mulVec (uY (1 - t0))) c = γ1 * V0ᴴ.mulVec (uY (1 - t0)) c := by
        rw [show V0.mulVec (uY (1 - t0)) = γ1 • uY (1 - t0) by ext i; exact hV0_1 i, Matrix.mulVec_smul]; rfl
      rw [h2] at h1
      have h3 := congrArg (fun z => star γ1 * z) h1
      have hgs : star γ1 * γ1 = 1 := by rw [mul_comm]; exact norm_one_mul_star hγ1
      calc V0ᴴ.mulVec (uY (1 - t0)) c = (star γ1 * γ1) * V0ᴴ.mulVec (uY (1 - t0)) c := by rw [hgs, one_mul]
        _ = star γ1 * (γ1 * V0ᴴ.mulVec (uY (1 - t0)) c) := by ring
        _ = star γ1 * uY (1 - t0) c := h3
    have hc0_eq : α * c0 = γ0 * c0 := by
      have h1 : ∑ c, star (uY t0 c) * V0.mulVec wA c = α * c0 := by
        simp_rw [hV0wA]; simp only [c0, Fin.sum_univ_two]; ring
      have h2 : ∑ c, star (uY t0 c) * V0.mulVec wA c = γ0 * c0 := by
        have h3 : ∑ c, star (uY t0 c) * V0.mulVec wA c = ∑ d, star (V0ᴴ.mulVec (uY t0) d) * wA d := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [h3]; simp_rw [hV0H_0, star_mul', star_star]; simp only [c0, Fin.sum_univ_two]; ring
      exact h1.symm.trans h2
    have hc1_eq : α * c1 = γ1 * c1 := by
      have h1 : ∑ c, star (uY (1 - t0) c) * V0.mulVec wA c = α * c1 := by
        simp_rw [hV0wA]; simp only [c1, Fin.sum_univ_two]; ring
      have h2 : ∑ c, star (uY (1 - t0) c) * V0.mulVec wA c = γ1 * c1 := by
        have h3 : ∑ c, star (uY (1 - t0) c) * V0.mulVec wA c = ∑ d, star (V0ᴴ.mulVec (uY (1 - t0)) d) * wA d := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [h3]; simp_rw [hV0H_1, star_mul', star_star]; simp only [c1, Fin.sum_univ_two]; ring
      exact h1.symm.trans h2
    have hDec : ∀ c, wA c = c0 * uY t0 c + c1 * uY (1 - t0) c := by
      let U : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY t0 c else uY (1 - t0) c
      have hUL : Uᴴ * U = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, U]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
          simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false]
        · exact huY_self t0
        · exact huY_01
        · exact huY_10
        · exact huY_self (1 - t0)
      have hUR := mul_eq_one_comm.mp hUL
      intro c; have h := congrFun (show (U * Uᴴ).mulVec wA = wA by rw [hUR, Matrix.one_mulVec]) c
      rw [← Matrix.mulVec_mulVec] at h
      have hExp : (U.mulVec (Uᴴ.mulVec wA)) c = c0 * uY t0 c + c1 * uY (1 - t0) c := by
        simp only [U, c0, c1, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
          ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
      exact h.symm.trans hExp
    have hSum : c0 * star c0 + c1 * star c1 = 1 := by
      have h := hwA; simp_rw [hDec] at h
      have hExp : ∑ c, star (c0 * uY t0 c + c1 * uY (1 - t0) c) * (c0 * uY t0 c + c1 * uY (1 - t0) c) =
          (c0 * star c0) * (∑ c, star (uY t0 c) * uY t0 c) + (c1 * star c1) * (∑ c, star (uY (1 - t0) c) * uY (1 - t0) c) +
          (star c0 * c1) * (∑ c, star (uY t0 c) * uY (1 - t0) c) + (star c1 * c0) * (∑ c, star (uY (1 - t0) c) * uY t0 c) := by
        simp only [Fin.sum_univ_two, star_add, star_mul']; ring
      rw [hExp, huY_self t0, huY_self (1 - t0), huY_01, huY_10] at h; linear_combination h
    by_cases hc0 : c0 = 0
    · have hc1_n : ‖c1‖ = 1 := by
        rw [hc0, zero_mul, zero_add] at hSum
        have hre := congrArg Complex.re hSum
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hre
        nlinarith [norm_nonneg c1]
      have hα1 : α = γ1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (α - γ1) * c1 = 0 by linear_combination hc1_eq)).resolve_right (norm_one_ne_zero hc1_n))
      exact Or.inr ⟨c1, hc1_n, fun c => by rw [hDec c, hc0, zero_mul, zero_add], hα1⟩
    · have hα0 : α = γ0 := sub_eq_zero.mp ((mul_eq_zero.mp (show (α - γ0) * c0 = 0 by linear_combination hc0_eq)).resolve_right hc0)
      have hc1 : c1 = 0 := (mul_eq_zero.mp (show (γ0 - γ1) * c1 = 0 by rw [← hα0]; linear_combination hc1_eq)).resolve_left (sub_ne_zero.mpr hγ_ne)
      have hc0_n : ‖c0‖ = 1 := by
        rw [hc1, zero_mul, add_zero] at hSum
        have hre := congrArg Complex.re hSum
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re] at hre
        nlinarith [norm_nonneg c0]
      exact Or.inl ⟨c0, hc0_n, fun c => by rw [hDec c, hc1, zero_mul, add_zero], hα0⟩
  -- Unify the two orientations (`t_w = t0` vs `t_w = 1 - t0`) into `(t_w, k_live, k_dead, z_l0, z_d0, z_l1, z_d1)`:
  have hUnified : ∃ (t_w : Qubit) (k_live k_dead : Bus) (z_l0 z_d0 z_l1 z_d1 φw : ℂ),
      k_live ≠ k_dead ∧ ‖z_l0‖ = 1 ∧ ‖z_d0‖ = 1 ∧ ‖z_l1‖ = 1 ∧ ‖z_d1‖ = 1 ∧ ‖φw‖ = 1 ∧
      (∀ c, wA c = φw * uY t_w c) ∧
      (∀ c, V0.mulVec (uY t_w) c = α * uY t_w c) ∧
      (∀ c, V0.mulVec (uY (1 - t_w)) c = -α * uY (1 - t_w) c) ∧
      (∀ a c m', g (c, m') (a, r0) =
        uY s c * (if m' = k_live then z_l0 * star (uY t_w a) else if m' = k_dead then z_d0 * star (uY (1 - t_w) a) else 0)) ∧
      (∀ a c m', g (c, m') (a, k0_h) =
        uY (1 - s) c * (if m' = k_live then z_l1 * star (uY t_w a) else if m' = k_dead then z_d1 * star (uY (1 - t_w) a) else 0)) ∧
      (∀ a c i', g (c, k_live) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) ∧
      (∀ a c i', g (c, k_dead) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) := by
    have hγ1_eq : γ1 = -γ0 := by
      have := congrArg (fun z => star γ0 * z) hγ_opp
      have hgs : star γ0 * γ0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hγ0
      have h1 : star γ1 = -star γ0 := by
        calc star γ1 = (star γ0 * γ0) * star γ1 := by rw [hgs, one_mul]
          _ = star γ0 * (γ0 * star γ1) := by ring
          _ = -star γ0 := by rw [hγ_opp]; ring
      have h2 := congrArg star h1; simpa [star_star] using h2
    rcases hAlign_wA with ⟨φw, hφw, hwA_eq, rfl⟩ | ⟨φw, hφw, hwA_eq, rfl⟩
    · exact ⟨t0, k0, k1, z00, z10, z01, z11, φw, hk01, hz00, hz10, hz01, hz11, hφw,
        hwA_eq, hV0_0, fun c => by rw [hV0_1 c, hγ1_eq], hG0, hG', hR0, hR1⟩
    · have h11t : 1 - (1 - t0) = t0 := by rcases qubit_cases t0 with rfl | rfl <;> decide
      have hγ0_eq : γ0 = -α := by linear_combination hγ1_eq
      refine ⟨1 - t0, k1, k0, z10, z00, z11, z01, φw, hk01.symm, hz10, hz00, hz11, hz01, hφw,
        hwA_eq, hV0_1, fun c => by rw [h11t, hV0_0 c, hγ0_eq], ?_, ?_, hR1, hR0⟩
      · intro a c m'; rw [hG0 a c m', h11t]
        by_cases h1 : m' = k1
        · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
        · by_cases h0 : m' = k0
          · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]
      · intro a c m'; rw [hG' a c m', h11t]
        by_cases h1 : m' = k1
        · subst h1; rw [if_neg hk01.symm, if_pos rfl, if_pos rfl]
        · by_cases h0 : m' = k0
          · subst h0; rw [if_pos rfl, if_neg h1, if_pos rfl]
          · rw [if_neg h0, if_neg h1, if_neg h1, if_neg h0]
  obtain ⟨t_w, k_live, k_dead, z_l0, z_d0, z_l1, z_d1, φw, hk_ld, hz_l0, hz_d0, hz_l1, hz_d1, hφw,
    hwA_eq, hV0_live, hV0_dead, hGl, hGl', hRl, hRd⟩ := hUnified
  exact ⟨t_w, k_live, k_dead, z_l0, z_d0, z_l1, z_d1, φw, α, hk_ld, hz_l0, hz_d0, hz_l1, hz_d1, hφw, hα,
    hP0, hP1, hL0ω, hη0B, hη1B, hwA_eq, hV0_live, hV0_dead, hGl, hGl', hRl, hRd⟩

theorem colHalfMergeA_k0_pairA_false
    {ctx : QuantumContext B} {VA VB : CMatrix Qubit Qubit}
    (data : TypeIIContextData ctx VA VB) {W : JointMat} (hW : W ∈ ctx.G)
    {g : SiteMat} (hg : localLiftA g ∈ ctx.G)
    {q qB qA1 k0_h l0_h l1_h r0 k0 k1 : Bus}
    {wA wAp vB vBp vBA : Qubit → ℂ} {L0 : CMatrix Qubit Path} {V0 : CMatrix Qubit Qubit}
    {η0 η1 ηB0 ηB1 ηA0 ηA1 : ℂ} {ψ0 ψ1 : Path → ℂ}
    {s t0 : Qubit} {z00 z10 z01 z11 : ℂ}
    (hqB : qB ≠ q) (hqA1 : qA1 ≠ q) (hqBA1 : qA1 ≠ qB)
    (hk0l0 : k0_h ≠ l0_h) (hk0l1 : k0_h ≠ l1_h) (hl01 : l0_h ≠ l1_h)
    (hwA : ∑ c, star (wA c) * wA c = 1) (hwAp : ∑ c, star (wAp c) * wAp c = 1)
    (hwAorth : ∑ c, star (wA c) * wAp c = 0)
    (hvB : ∑ d, star (vB d) * vB d = 1) (hvBp : ∑ d, star (vBp d) * vBp d = 1)
    (_hvBorth : ∑ d, star (vB d) * vBp d = 0)
    (hvBA : ∑ d, star (vBA d) * vBA d = 1)
    (hL0 : L0 * L0ᴴ = 1) (hV0L : V0ᴴ * V0 = 1) (hV0R : V0 * V0ᴴ = 1)
    (hη0 : ‖η0‖ = 1) (hη1 : ‖η1‖ = 1) (hηB0 : ‖ηB0‖ = 1) (hηB1 : ‖ηB1‖ = 1)
    (hηA0 : ‖ηA0‖ = 1) (hηA1 : ‖ηA1‖ = 1)
    (hψ0 : ∑ p, star (ψ0 p) * ψ0 p = 1) (hψ1 : ∑ p, star (ψ1 p) * ψ1 p = 1)
    (hψ01 : ∑ p, star (ψ0 p) * ψ1 p = 0)
    (hL0ψ0 : L0.mulVec ψ0 = 0) (hL0ψ1 : L0.mulVec ψ1 = 0)
    (hSupp : ∀ r : Bus, r ≠ k0_h → r ≠ l0_h → r ≠ l1_h → mediatorBlock W r q = 0 ∧ mediatorBlock W r qB = 0)
    (hSuppK0 : ∀ c : Bus, c ≠ q → c ≠ qB → mediatorBlock W k0_h c = 0)
    (hWk0q : ∀ x y c d, W ((c, d), k0_h) ((x, y), q) = vB d * L0 c (x, y))
    (hWk0B : ∀ x y c d, W ((c, d), k0_h) ((x, y), qB) = vBp d * (V0 * L0) c (x, y))
    (hWl0q : ∀ x y c d, W ((c, d), l0_h) ((x, y), q) = η0 * wA c * vB d * star (ψ0 (x, y)))
    (hWl1q : ∀ x y c d, W ((c, d), l1_h) ((x, y), q) = η1 * wA c * vB d * star (ψ1 (x, y)))
    (hWl0B : ∀ x y c d, W ((c, d), l0_h) ((x, y), qB) = ηB0 * wA c * vBp d * star (ψ0 (x, y)))
    (hWl1B : ∀ x y c d, W ((c, d), l1_h) ((x, y), qB) = ηB1 * wA c * vBp d * star (ψ1 (x, y)))
    (hWl0A : ∀ x y c d, W ((c, d), l0_h) ((x, y), qA1) = ηA0 * wAp c * vBA d * star (ψ0 (x, y)))
    (hWl1A : ∀ x y c d, W ((c, d), l1_h) ((x, y), qA1) = ηA1 * wAp c * vBA d * star (ψ1 (x, y)))
    (hSignA : η0 * star ηA0 + η1 * star ηA1 = 0) (hLamB : η0 * star ηB0 = η1 * star ηB1)
    {ψr0 : Path → ℂ} {Fr0 : Bus → Path → ℂ}
    (hψr0_norm : ∑ p, star (ψr0 p) * ψr0 p = 1)
    (hψr0_om : ∑ x1 : Path, ∑ x2 : Path, star (ψr0 x1) * ctx.ω.matrix x1 x2 * ψr0 x2 ≠ 0)
    (hWr0 : ∀ c' c d x y, W ((c, d), r0) ((x, y), c') = Fr0 c' (c, d) * star (ψr0 (x, y)))
    (hr0ne : k0_h ≠ r0) (hk01 : k0 ≠ k1)
    (hz00 : ‖z00‖ = 1) (hz10 : ‖z10‖ = 1) (hz01 : ‖z01‖ = 1) (hz11 : ‖z11‖ = 1)
    (hG0 : ∀ a c m', g (c, m') (a, r0) =
      uY s c * (if m' = k0 then z00 * star (uY t0 a) else if m' = k1 then z10 * star (uY (1 - t0) a) else 0))
    (hG' : ∀ a c m', g (c, m') (a, k0_h) =
      uY (1 - s) c * (if m' = k0 then z01 * star (uY t0 a) else if m' = k1 then z11 * star (uY (1 - t0) a) else 0))
    (hR0 : ∀ a c i', g (c, k0) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h)
    (hR1 : ∀ a c i', g (c, k1) (a, i') ≠ 0 → i' = r0 ∨ i' = k0_h) :
    False := by
  set W' : JointMat := localLiftA g * W
  have hW'mem : W' ∈ ctx.G := ctx.hG_mul _ hg _ hW
  obtain ⟨hgUnitR, _⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
  obtain ⟨t_w, k_live, k_dead, z_l0, z_d0, z_l1, z_d1, φw, α, hk_ld, hz_l0, _hz_d0, hz_l1, hz_d1, hφw, hα,
    hP0, hP1, hL0ω, hη0B, hη1B, hwA_eq, hV0_live, hV0_dead, hGl, hGl', hRl, hRd⟩ :=
    colHalfMergeA_k0_pairA_align data hW hg hqB hqA1 hqBA1 hk0l0 hk0l1 hl01
      hwA hwAp hwAorth hvB hvBp _hvBorth hvBA hL0 hV0L hV0R hη0 hη1 hηB0 hηB1 hηA0 hηA1
      hψ0 hψ1 hψ01 hL0ψ0 hL0ψ1 hSupp hSuppK0 hWk0q hWk0B hWl0q hWl1q hWl0B hWl1B hWl0A hWl1A hSignA hLamB
      hψr0_norm hψr0_om hWr0 hr0ne hk01 hz00 hz10 hz01 hz11 hG0 hG' hR0 hR1
  let a_q : ℂ := ∑ d1, ∑ d2, star (vB d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * vB d2
  let b_q : ℂ := ∑ d1, ∑ d2, star (vBp d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * vBp d2
  have hQuadPos : ∀ (v : Qubit → ℂ), (∑ d, star (v d) * v d = 1) →
      0 < (∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2).re := by
    intro v hv
    have hvne : v ≠ 0 := fun h0 => by obtain ⟨d, hd⟩ := unit_vec_ne_zero hv; exact hd (congrFun h0 d)
    have hPos := typeII_M01_quad_re_pos data (1 - s) (1 - s) hvne
    have hEq : star v ⬝ᵥ (omegaBlockB ctx.ω.matrix (1 - s) (1 - s)).mulVec v =
        ∑ d1, ∑ d2, star (v d1) * omegaBlockB ctx.ω.matrix (1 - s) (1 - s) d1 d2 * v d2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]; ring
    rw [← hEq]; exact hPos
  have ha_re : 0 < a_q.re := hQuadPos vB hvB
  have hb_re : 0 < b_q.re := hQuadPos vBp hvBp
  have huY_self : ∀ q' : Qubit, ∑ c, star (uY q' c) * uY q' c = 1 := fun q' => by simpa using uY_orth q' q'
  have htw_ne : t_w ≠ 1 - t_w := by rcases qubit_cases t_w with rfl | rfl <;> decide
  have huYw_01 : ∑ c, star (uY t_w c) * uY (1 - t_w) c = 0 := by simpa [htw_ne] using uY_orth t_w (1 - t_w)
  have huYw_10 : ∑ c, star (uY (1 - t_w) c) * uY t_w c = 0 := by simpa [htw_ne.symm] using uY_orth (1 - t_w) t_w
  -- Step 4: `u_ker := L0ᴴ *ᵥ uY (1 - t_w)` is a unit vector in `ker(ω)` (`ω *ᵥ u_ker = 0`)!
  let u_ker : Path → ℂ := L0ᴴ.mulVec (uY (1 - t_w))
  have hu_ker_norm : ∑ p : Path, star (u_ker p) * u_ker p = 1 := by
    have h1 : ∑ p : Path, star (u_ker p) * u_ker p = ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - t_w) a1) * (L0 * L0ᴴ) a1 a2 * uY (1 - t_w) a2 := by
      simp only [u_ker, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star]
      calc _ = ∑ p : Path, (star (uY (1 - t_w) 0) * uY (1 - t_w) 0 * (L0 0 p * star (L0 0 p)) +
                star (uY (1 - t_w) 0) * uY (1 - t_w) 1 * (L0 0 p * star (L0 1 p)) +
                star (uY (1 - t_w) 1) * uY (1 - t_w) 0 * (L0 1 p * star (L0 0 p)) +
                star (uY (1 - t_w) 1) * uY (1 - t_w) 1 * (L0 1 p * star (L0 1 p))) :=
            Finset.sum_congr rfl fun p _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [h1, hL0]; simpa [Matrix.one_apply, Fin.sum_univ_two] using huY_self (1 - t_w)
  have hu_ker_quad : ∑ x1 : Path, ∑ x2 : Path, star (u_ker x1) * ctx.ω.matrix x1 x2 * u_ker x2 = 0 := by
    have h1 : ∑ x1 : Path, ∑ x2 : Path, star (u_ker x1) * ctx.ω.matrix x1 x2 * u_ker x2 =
        ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - t_w) a1) * (L0 * ctx.ω.matrix * L0ᴴ) a1 a2 * uY (1 - t_w) a2 := by
      simp only [u_ker, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [h1, hL0ω]
    have h2 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY (1 - t_w) a1) * ((2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA)) a1 a2 * uY (1 - t_w) a2 =
        (2 : ℂ)⁻¹ * (∑ a1, star (uY (1 - t_w) a1) * wA a1) * star (∑ a2, star (uY (1 - t_w) a2) * wA a2) := by
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul', star_star, Fin.sum_univ_two]; ring
    rw [h2]
    have hZ : ∑ a1, star (uY (1 - t_w) a1) * wA a1 = 0 := by
      simp_rw [hwA_eq]
      calc ∑ a1, star (uY (1 - t_w) a1) * (φw * uY t_w a1)
          = φw * ∑ a1, star (uY (1 - t_w) a1) * uY t_w a1 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => by ring
        _ = 0 := by rw [huYw_10, mul_zero]
    rw [hZ, mul_zero, zero_mul]
  have hu_ker_zero : ctx.ω.matrix.mulVec u_ker = 0 := omega_mulVec_zero_of_quad_zero (ctx := ctx) (by
    have hEq : star u_ker ⬝ᵥ ctx.ω.matrix.mulVec u_ker =
        ∑ x1 : Path, ∑ x2 : Path, star (u_ker x1) * ctx.ω.matrix x1 x2 * u_ker x2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hEq]; exact hu_ker_quad)
  -- Step 5: Compute `fwd_{W'}(q, qB) = 0` contracted with `vB, vBp` and evaluated at `(uY(1-s), uY(1-s))`!
  -- This forces BOTH `l0_h` and `l1_h` to map `wA` to `uY(1-s)` (and kills `r0 ∈ {l0_h, l1_h}` AND `{l0_h, l1_h}` shared pair!).
  -- Specifically, for each `l ∈ {l0_h, l1_h}`, `W'_{row, q}` and `W'_{row, qB}` come ONLY from `k0_h, l0_h, l1_h`!
  -- Let's evaluate `∑ row, ⟨uY(1-s), vB | W'_{row, q} * ω * (W'_{row, qB})ᴴ | uY(1-s), vBp⟩ = 0`:
  have hFwd := (ctx.hAnn W' hW'mem (matUnit q qB) (data.hB1 q qB hqB.symm)).1
  rw [partialTraceRight_mul_matUnit] at hFwd
  -- For EVERY row `row`, compute the `(uY(1-s), vB ; uY(1-s), vBp)` contraction of `W'_{row, q} * ω * (W'_{row, qB})ᴴ`!
  -- Let `A(row) := (∑ c1 d1 c2 d2, star (uY(1-s) c1) * star (vB d1) * (W'_{row, q} ω W'_{row, qB}ᴴ)_{(c1,d1),(c2,d2)} * uY(1-s) c2 * vBp d2)`.
  -- For ANY `row`: since `W` on `{q, qB}` is supported ONLY on `{k0_h, l0_h, l1_h}`,
  --   `W'_{row, q}` only receives `k0_h` (with `L0`), `l0_h` (with `η0 |wA, vB⟩⟨ψ0|`), `l1_h` (with `η1 |wA, vB⟩⟨ψ1|`).
  --   Define `μ_l(row) := ∑ a, g(uY(1-s), row; a, l) * wA a`? Better: `β(row, l) := ∑ c a, star (uY(1-s) c) * g (c, row) (a, l) * wA a`!
  --   Wait: because `g` is unitary on `(Qubit × Bus)`, `∑ row, |β(row, l)|² = 1` for EVERY `l ∈ {l0_h, l1_h}`!!
  --   AND on `k0_h`, `k_live` gets `uY(1-s)` with `z_l1`, `k_dead` gets `u_ker ∈ ker(ω)`!
  --   AND since `k_live` ONLY receives `r0` (which has `uY s ⊥ uY(1-s)`!) and `k0_h` (which has `uY(1-s)`!),
  --   `⟨uY(1-s) | W'_{k_live, q}` ONLY receives `k0_h` (EVEN IF `r0 ∈ {l0_h, l1_h}`!!)!
  --   AND for `row ≠ k_live, k_dead`, `W'_{row, q}` ONLY receives `l0_h` and `l1_h` (with ZERO `k0_h`!),
  --   where `β(row, l0_h)` and `β(row, l1_h)` satisfy `|β(row, l0_h)|² + |β(row, l1_h)|²`:
  --   WAIT A SECOND!! WHAT ABOUT `⟨ψ0 | ω | ψ1⟩` IF `l0_h` AND `l1_h` HIT THE SAME `row`?!
  --   If `l0_h` and `l1_h` hit the SAME `row` (`{l0_h, l1_h}` shared PairA pair!), then `l0_h` gets `uY s_l` and `l1_h` gets `uY(1-s_l)`,
  --   so AT MOST ONE of `β(row, l0_h), β(row, l1_h)` is nonzero (`β(row, l0_h) * β(row, l1_h) = 0`)!!
  --   OH!! THAT MEANS THERE ARE **NEVER** ANY `ψ0`-`ψ1` CROSS TERMS IN `⟨uY(1-s) | W'_{row, q} ω W'_{row, qB}ᴴ | uY(1-s)⟩`!!
  --   SO THE SUM OVER ALL `row` IS LITERALLY:
  --     `(1/2) * star α  +  (1/4) * (η0 star ηB0) * (∑ row ≠ k_live, |β(row, l0_h)|²)  +  (1/4) * (η1 star ηB1) * (∑ row ≠ k_live, |β(row, l1_h)|²) = 0`!
  --   Since `η0 star ηB0 = η1 star ηB1 = -star α` (and `star α ≠ 0`):
  --     `(∑ row ≠ k_live, |β(row, l0_h)|²) + (∑ row ≠ k_live, |β(row, l1_h)|²) = 2`!
  --   Since EACH sum is `≤ ∑_row |β(row, l)|² = 1` (by unitarity of `g`!), BOTH sums MUST EQUAL `1`!!
  --   THAT IMMEDIATELY FORCES:
  --     1. `l0_h ≠ r0` (because if `l0_h = r0`, `r0` ONLY has `uY s ⊥ uY(1-s)`, so `∑ |β(row, l0_h)|² = 0 < 1`!!),
  --     2. `l0_h` sends `wA = φw uY t_w` EXCLUSIVELY to `uY (1 - s)` (i.e., `‖∑_c star (uY (1-s) c) * g(c, k_l)(a, l0_h) * wA a‖ = 1` on its unique output row `k_l ≠ k_live, k_dead`!)!!
  -- WHOA!! THAT HANDLES `MonoA`, `Disjoint PairA`, `Shared PairA`, AND `r0 ∈ {l0_h, l1_h}` ALL AT ONCE IN ONE SINGLE 40-LINE SUM!!
  let β : Bus → Bus → ℂ := fun row l => ∑ c : Qubit, ∑ a : Qubit, star (uY (1 - s) c) * g (c, row) (a, l) * wA a
  let β' : Bus → Bus → ℂ := fun row l => ∑ c : Qubit, ∑ a : Qubit, star (uY s c) * g (c, row) (a, l) * wA a
  have hs_ne : 1 - s ≠ s := by rcases qubit_cases s with rfl | rfl <;> decide
  have huYs_00 : ∑ c, star (uY (1 - s) c) * uY (1 - s) c = 1 := huY_self (1 - s)
  have huYs_11 : ∑ c, star (uY s c) * uY s c = 1 := huY_self s
  have huYs_01 : ∑ c, star (uY (1 - s) c) * uY s c = 0 := by simpa [hs_ne] using uY_orth (1 - s) s
  have huYs_10 : ∑ c, star (uY s c) * uY (1 - s) c = 0 := by simpa [hs_ne.symm] using uY_orth s (1 - s)
  -- Parseval identity via `gᴴ * g = 1`: `∑ row, (‖β row l‖² + ‖β' row l‖²) = 1`!
  have hParseval : ∀ l : Bus, ∑ row : Bus, (‖β row l‖ ^ 2 + ‖β' row l‖ ^ 2) = 1 := by
    intro l
    obtain ⟨_, hgUnitL⟩ := localLiftA_unitary g (ctx.hG_unit _ hg).1
    have hProj : ∀ c1 c2 : Qubit, uY (1 - s) c1 * star (uY (1 - s) c2) + uY s c1 * star (uY s c2) =
        if c1 = c2 then 1 else 0 := by
      let Us : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY (1 - s) c else uY s c
      have hUL : Usᴴ * Us = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Us]
        rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
          simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false]
        · exact huYs_00
        · exact huYs_01
        · exact huYs_10
        · exact huYs_11
      have hUR := mul_eq_one_comm.mp hUL
      intro c1 c2; have h := congrFun (congrFun hUR c1) c2
      simpa [Us, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two] using h
    have hC : ∑ row : Bus, (β row l * star (β row l) + β' row l * star (β' row l)) = (1 : ℂ) := by
      have hTerm : ∀ row : Bus, β row l * star (β row l) + β' row l * star (β' row l) =
          ∑ c : Qubit, (∑ a : Qubit, g (c, row) (a, l) * wA a) * star (∑ a : Qubit, g (c, row) (a, l) * wA a) := by
        intro row
        have h1 : β row l * star (β row l) + β' row l * star (β' row l) =
            ∑ c1 : Qubit, ∑ c2 : Qubit,
              (uY (1 - s) c2 * star (uY (1 - s) c1) + uY s c2 * star (uY s c1)) *
              ((∑ a : Qubit, g (c1, row) (a, l) * wA a) * star (∑ a : Qubit, g (c2, row) (a, l) * wA a)) := by
          simp only [β, β', Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [h1]; simp_rw [hProj]; simp only [Fin.sum_univ_two, ite_true, show (1 : Qubit) ≠ 0 by decide,
          show (0 : Qubit) ≠ 1 by decide, ite_false]; ring
      simp_rw [hTerm]
      have hSwap : ∑ row : Bus, ∑ c : Qubit, (∑ a : Qubit, g (c, row) (a, l) * wA a) * star (∑ a : Qubit, g (c, row) (a, l) * wA a) =
          ∑ a1 : Qubit, ∑ a2 : Qubit, star (wA a1) * wA a2 * ((gᴴ * g) (a1, l) (a2, l)) := by
        have hGG : ∀ a1 a2 : Qubit, (gᴴ * g) (a1, l) (a2, l) =
            ∑ row : Bus, star (g (0, row) (a1, l)) * g (0, row) (a2, l) +
            ∑ row : Bus, star (g (1, row) (a1, l)) * g (1, row) (a2, l) := fun a1 a2 => by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [Matrix.conjTranspose_apply]
        simp_rw [hGG]
        simp only [Fin.sum_univ_two, star_add, star_mul']
        have hF : ∀ (a1 a2 : Qubit),
            ∑ row : Bus, (g (0, row) (a2, l) * wA a2 * (star (g (0, row) (a1, l)) * star (wA a1)) +
              g (1, row) (a2, l) * wA a2 * (star (g (1, row) (a1, l)) * star (wA a1))) =
            star (wA a1) * wA a2 * (∑ row : Bus, star (g (0, row) (a1, l)) * g (0, row) (a2, l) +
              ∑ row : Bus, star (g (1, row) (a1, l)) * g (1, row) (a2, l)) := fun a1 a2 => by
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun row _ => by ring
        calc ∑ row : Bus, ((g (0, row) (0, l) * wA 0 + g (0, row) (1, l) * wA 1) *
              (star (g (0, row) (0, l)) * star (wA 0) + star (g (0, row) (1, l)) * star (wA 1)) +
              (g (1, row) (0, l) * wA 0 + g (1, row) (1, l) * wA 1) *
              (star (g (1, row) (0, l)) * star (wA 0) + star (g (1, row) (1, l)) * star (wA 1)))
            = (∑ row : Bus, (g (0, row) (0, l) * wA 0 * (star (g (0, row) (0, l)) * star (wA 0)) +
                g (1, row) (0, l) * wA 0 * (star (g (1, row) (0, l)) * star (wA 0)))) +
              (∑ row : Bus, (g (0, row) (1, l) * wA 1 * (star (g (0, row) (0, l)) * star (wA 0)) +
                g (1, row) (1, l) * wA 1 * (star (g (1, row) (0, l)) * star (wA 0)))) +
              (∑ row : Bus, (g (0, row) (0, l) * wA 0 * (star (g (0, row) (1, l)) * star (wA 1)) +
                g (1, row) (0, l) * wA 0 * (star (g (1, row) (1, l)) * star (wA 1)))) +
              (∑ row : Bus, (g (0, row) (1, l) * wA 1 * (star (g (0, row) (1, l)) * star (wA 1)) +
                g (1, row) (1, l) * wA 1 * (star (g (1, row) (1, l)) * star (wA 1)))) := by
                simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun row _ => by ring
          _ = _ := by rw [hF 0 0, hF 0 1, hF 1 0, hF 1 1]; ring
      rw [hSwap, hgUnitL]
      simpa [Matrix.one_apply, Prod.mk.injEq, Fin.sum_univ_two] using hwA
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.add_re, Complex.one_re] at hre
    have hN : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hN] at hre; exact hre
  have hβ_le : ∀ l : Bus, ∑ row : Bus, ‖β row l‖ ^ 2 ≤ 1 := fun l => by
    have h := hParseval l
    have hnn : 0 ≤ ∑ row : Bus, ‖β' row l‖ ^ 2 := Finset.sum_nonneg fun row _ => sq_nonneg _
    rw [Finset.sum_add_distrib] at h; linarith
  -- Show `β k_live l = 0` and `β k_dead l = 0` for `l ∈ {l0_h, l1_h}`!
  have hβ_zero_ld : ∀ l : Bus, l ≠ k0_h → β k_live l = 0 ∧ β k_dead l = 0 := by
    intro l hlk
    constructor
    · by_cases hlr : l = r0
      · subst hlr; simp only [β, hGl, ite_true]
        calc ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * (z_l0 * star (uY t_w a))) * wA a
            = (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, z_l0 * star (uY t_w a) * wA a := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huYs_01, zero_mul]
      · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
        have hg0 : g (c, k_live) (a, l) = 0 := by
          by_contra hne; rcases hRl a c l hne with h | h; exact hlr h; exact hlk h
        rw [hg0, mul_zero, zero_mul]
    · by_cases hlr : l = r0
      · subst hlr; simp only [β, hGl, if_neg hk_ld.symm, ite_true]
        calc ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * (z_d0 * star (uY (1 - t_w) a))) * wA a
            = (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, z_d0 * star (uY (1 - t_w) a) * wA a := by
                simp only [Fin.sum_univ_two]; ring
          _ = 0 := by rw [huYs_01, zero_mul]
      · refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
        have hg0 : g (c, k_dead) (a, l) = 0 := by
          by_contra hne; rcases hRd a c l hne with h | h; exact hlr h; exact hlk h
        rw [hg0, mul_zero, zero_mul]
  -- Show for EVERY `row : Bus`, `β row l0_h = 0 ∨ β row l1_h = 0` (via `r2_typeII_gate_of_mem_G`)!
  have hgDich := r2_typeII_gate_of_mem_G ctx data.hB1 data.αA data.hαA0 data.hαA1 data.hSliceA g hg
  have hβ_disj : ∀ row : Bus, β row l0_h = 0 ∨ β row l1_h = 0 := by
    intro row
    rcases hgDich l0_h with ⟨l_out, U, _, hUR, hCG⟩ |
        ⟨r'', ka, kb, sl, tl, w00, w10, w01, w11, _, hkab, _, _, _, _, _, hG0l, hG'l, hRal, hRbl⟩
    · by_cases hr : row = l_out
      · subst hr; right
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
        rw [isMonomialCol_row_zero hgUnitR hUR hCG a c l1_h hl01.symm, mul_zero, zero_mul]
      · left; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
        rw [hCG a c row, if_neg hr, mul_zero, zero_mul]
    · by_cases hr : row = ka ∨ row = kb
      · by_cases hr'' : r'' = l1_h
        · subst hr''
          by_cases hsl : sl = 1 - s
          · right; rw [hsl] at hG'l; simp only [β]
            have h1s : 1 - (1 - s) = s := by rcases qubit_cases s with rfl | rfl <;> decide
            simp_rw [hG'l, h1s]
            calc ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * _) * wA a
                = (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, (if row = ka then w01 * star (uY tl a) else if row = kb then w11 * star (uY (1 - tl) a) else 0) * wA a := by
                    simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huYs_01, zero_mul]
          · left; have hsl' : sl = s := by
              have := qubit_eq_one_sub_of_ne hsl; rcases qubit_cases s with rfl | rfl <;> simpa using this
            rw [hsl'] at hG0l; simp only [β]; simp_rw [hG0l]
            calc ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * _) * wA a
                = (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, (if row = ka then w00 * star (uY tl a) else if row = kb then w10 * star (uY (1 - tl) a) else 0) * wA a := by
                    simp only [Fin.sum_univ_two]; ring
              _ = 0 := by rw [huYs_01, zero_mul]
        · right; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
          have hg0 : g (c, row) (a, l1_h) = 0 := by
            by_contra hne; rcases hr with rfl | rfl
            · rcases hRal a c l1_h hne with h | h; exact hl01.symm h; exact hr'' h.symm
            · rcases hRbl a c l1_h hne with h | h; exact hl01.symm h; exact hr'' h.symm
          rw [hg0, mul_zero, zero_mul]
      · push_neg at hr; left; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
        rw [hG0l a c row, if_neg hr.1, if_neg hr.2, mul_zero, mul_zero, zero_mul]
  -- Evaluate `∑ row, ⟨uY(1-s), vB | W'_{row, q} ω W'_{row, qB}ᴴ | uY(1-s), vBp⟩ = 0`!
  have hFwd_con : ∑ row : Bus,
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 = 0 := by
    have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (∑ row : Bus, mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 = 0 := by rw [hFwd]; simp
    rw [← h0]
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  -- Compute the contraction at `row = k_live`, `row = k_dead`, and `row ≠ k_live, k_dead`!
  have hRow_live : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uY (1 - s) c1) * star (vB d1) *
        (mediatorBlock W' k_live q * ctx.ω.matrix * (mediatorBlock W' k_live qB)ᴴ) (c1, d1) (c2, d2) *
        uY (1 - s) c2 * vBp d2 = (2 : ℂ)⁻¹ * star α := by
    obtain ⟨hKl, _⟩ := localLiftA_mul_row_pair g W hk_ld hr0ne hGl hGl' hRl hRd
    have hL1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), k_live) (p1, q) =
        z_l1 * ∑ a', star (uY t_w a') * L0 a' p1 := by
      intro ⟨x1, y1⟩
      have hE : ∀ c1 d1, W' ((c1, d1), k_live) ((x1, y1), q) =
          uY s c1 * z_l0 * (∑ a', star (uY t_w a') * W ((a', d1), r0) ((x1, y1), q)) +
          uY (1 - s) c1 * z_l1 * vB d1 * (∑ a', star (uY t_w a') * L0 a' (x1, y1)) := fun c1 d1 => by
        change (localLiftA g * W) ((c1, d1), k_live) ((x1, y1), q) = _; rw [hKl]; simp_rw [hWk0q]; simp only [Fin.sum_univ_two]; ring
      simp_rw [hE]
      have h1 : ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) *
          (uY s c1 * z_l0 * (∑ a', star (uY t_w a') * W ((a', d1), r0) ((x1, y1), q)) +
           uY (1 - s) c1 * z_l1 * vB d1 * (∑ a', star (uY t_w a') * L0 a' (x1, y1))) =
          (∑ c1, star (uY (1 - s) c1) * uY s c1) * (∑ d1, star (vB d1) * z_l0 * ∑ a', star (uY t_w a') * W ((a', d1), r0) ((x1, y1), q)) +
          (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (vB d1) * vB d1) * (z_l1 * ∑ a', star (uY t_w a') * L0 a' (x1, y1)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [h1, huYs_01, huYs_00, hvB]; ring
    have hL2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k_live) (p2, qB)) * uY (1 - s) c2 * vBp d2 =
        star z_l1 * star α * star (∑ a', star (uY t_w a') * L0 a' p2) := by
      intro ⟨x2, y2⟩
      have hV0L_tw : ∑ a', star (uY t_w a') * (V0 * L0) a' (x2, y2) = α * ∑ a', star (uY t_w a') * L0 a' (x2, y2) := by
        have hV0H : ∀ a, V0ᴴ.mulVec (uY t_w) a = star α * uY t_w a := fun a => by
          have h1 : (V0ᴴ * V0).mulVec (uY t_w) a = uY t_w a := by rw [hV0L, Matrix.one_mulVec]
          rw [← Matrix.mulVec_mulVec] at h1
          have h2 : V0ᴴ.mulVec (V0.mulVec (uY t_w)) a = α * V0ᴴ.mulVec (uY t_w) a := by
            rw [show V0.mulVec (uY t_w) = α • uY t_w by ext i; exact hV0_live i, Matrix.mulVec_smul]; rfl
          rw [h2] at h1
          have h3 := congrArg (fun z => star α * z) h1
          have hgs : star α * α = 1 := by rw [mul_comm]; exact norm_one_mul_star hα
          calc V0ᴴ.mulVec (uY t_w) a = (star α * α) * V0ᴴ.mulVec (uY t_w) a := by rw [hgs, one_mul]
            _ = star α * (α * V0ᴴ.mulVec (uY t_w) a) := by ring
            _ = star α * uY t_w a := h3
        have hEq : ∑ a', star (uY t_w a') * (V0 * L0) a' (x2, y2) = ∑ b', star (V0ᴴ.mulVec (uY t_w) b') * L0 b' (x2, y2) := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [hEq]; simp_rw [hV0H, star_mul', star_star]; simp only [Fin.sum_univ_two]; ring
      have hE : ∀ c2 d2, W' ((c2, d2), k_live) ((x2, y2), qB) =
          uY s c2 * z_l0 * (∑ a', star (uY t_w a') * W ((a', d2), r0) ((x2, y2), qB)) +
          uY (1 - s) c2 * z_l1 * vBp d2 * (α * ∑ a', star (uY t_w a') * L0 a' (x2, y2)) := fun c2 d2 => by
        change (localLiftA g * W) ((c2, d2), k_live) ((x2, y2), qB) = _; rw [hKl]; simp_rw [hWk0B]
        rw [show ∑ a', star (uY t_w a') * (vBp d2 * (V0 * L0) a' (x2, y2)) = vBp d2 * ∑ a', star (uY t_w a') * (V0 * L0) a' (x2, y2) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring, hV0L_tw]; ring
      simp_rw [hE]
      have h1 : ∑ c2 : Qubit, ∑ d2 : Qubit, star (uY s c2 * z_l0 * (∑ a', star (uY t_w a') * W ((a', d2), r0) ((x2, y2), qB)) +
          uY (1 - s) c2 * z_l1 * vBp d2 * (α * ∑ a', star (uY t_w a') * L0 a' (x2, y2))) * uY (1 - s) c2 * vBp d2 =
          (∑ c2, star (uY s c2) * uY (1 - s) c2) * (∑ d2, star (z_l0 * ∑ a', star (uY t_w a') * W ((a', d2), r0) ((x2, y2), qB)) * vBp d2) +
          (∑ c2, star (uY (1 - s) c2) * uY (1 - s) c2) * (∑ d2, star (vBp d2) * vBp d2) * (star z_l1 * star α * star (∑ a', star (uY t_w a') * L0 a' (x2, y2))) := by
        simp only [Fin.sum_univ_two, star_add, star_mul']; ring
      rw [h1, huYs_10, huYs_00, hvBp]; ring
    have hExp : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' k_live q * ctx.ω.matrix * (mediatorBlock W' k_live qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 =
        ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
          (∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), k_live) (p1, q)) *
          (∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k_live) (p2, qB)) * uY (1 - s) c2 * vBp d2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hExp]; simp_rw [hL1, hL2]
    have hQuad : ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
        (z_l1 * ∑ a', star (uY t_w a') * L0 a' p1) * (star z_l1 * star α * star (∑ a', star (uY t_w a') * L0 a' p2)) =
        (z_l1 * star z_l1) * star α * ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t_w a1) * (L0 * ctx.ω.matrix * L0ᴴ) a1 a2 * uY t_w a2 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    rw [hQuad, norm_one_mul_star hz_l1, hL0ω]
    have hLw : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t_w a1) * ((2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA)) a1 a2 * uY t_w a2 = (2 : ℂ)⁻¹ := by
      have h1 : ∑ a1 : Qubit, ∑ a2 : Qubit, star (uY t_w a1) * ((2 : ℂ)⁻¹ • Matrix.vecMulVec wA (star wA)) a1 a2 * uY t_w a2 =
          (2 : ℂ)⁻¹ * (φw * star φw) * (∑ a1, star (uY t_w a1) * uY t_w a1) * (∑ a2, star (uY t_w a2) * uY t_w a2) := by
        simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, hwA_eq, star_mul', Fin.sum_univ_two]; ring
      rw [h1, norm_one_mul_star hφw, huY_self t_w]; ring
    rw [hLw]; ring
  have hRow_dead : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
      star (uY (1 - s) c1) * star (vB d1) *
        (mediatorBlock W' k_dead q * ctx.ω.matrix * (mediatorBlock W' k_dead qB)ᴴ) (c1, d1) (c2, d2) *
        uY (1 - s) c2 * vBp d2 = 0 := by
    obtain ⟨_, hKd⟩ := localLiftA_mul_row_pair g W hk_ld hr0ne hGl hGl' hRl hRd
    have hL1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), k_dead) (p1, q) =
        z_d1 * star (u_ker p1) := by
      intro ⟨x1, y1⟩
      have hE : ∀ c1 d1, W' ((c1, d1), k_dead) ((x1, y1), q) =
          uY s c1 * z_d0 * (∑ a', star (uY (1 - t_w) a') * W ((a', d1), r0) ((x1, y1), q)) +
          uY (1 - s) c1 * z_d1 * vB d1 * (∑ a', star (uY (1 - t_w) a') * L0 a' (x1, y1)) := fun c1 d1 => by
        change (localLiftA g * W) ((c1, d1), k_dead) ((x1, y1), q) = _; rw [hKd]; simp_rw [hWk0q]; simp only [Fin.sum_univ_two]; ring
      simp_rw [hE]
      have h1 : ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) *
          (uY s c1 * z_d0 * (∑ a', star (uY (1 - t_w) a') * W ((a', d1), r0) ((x1, y1), q)) +
           uY (1 - s) c1 * z_d1 * vB d1 * (∑ a', star (uY (1 - t_w) a') * L0 a' (x1, y1))) =
          (∑ c1, star (uY (1 - s) c1) * uY s c1) * (∑ d1, star (vB d1) * z_d0 * ∑ a', star (uY (1 - t_w) a') * W ((a', d1), r0) ((x1, y1), q)) +
          (∑ c1, star (uY (1 - s) c1) * uY (1 - s) c1) * (∑ d1, star (vB d1) * vB d1) * (z_d1 * ∑ a', star (uY (1 - t_w) a') * L0 a' (x1, y1)) := by
        simp only [Fin.sum_univ_two]; ring
      rw [h1, huYs_01, huYs_00, hvB]
      simp only [u_ker, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
    have hExp : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' k_dead q * ctx.ω.matrix * (mediatorBlock W' k_dead qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 =
        ∑ p2 : Path, (∑ p1 : Path, star (u_ker p1) * ctx.ω.matrix p1 p2) * z_d1 *
          (∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k_dead) (p2, qB)) * uY (1 - s) c2 * vBp d2) := by
      have h0 : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY (1 - s) c1) * star (vB d1) *
            (mediatorBlock W' k_dead q * ctx.ω.matrix * (mediatorBlock W' k_dead qB)ᴴ) (c1, d1) (c2, d2) *
            uY (1 - s) c2 * vBp d2 =
          ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
            (∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), k_dead) (p1, q)) *
            (∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), k_dead) (p2, qB)) * uY (1 - s) c2 * vBp d2) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      rw [h0]; simp_rw [hL1]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hExp]
    have hOmL : ∀ p2 : Path, ∑ p1 : Path, star (u_ker p1) * ctx.ω.matrix p1 p2 = 0 := fun p2 => by
      have h0 := congrArg star (congrFun hu_ker_zero p2)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, star_sum, star_mul', star_zero] at h0
      have hOmH : ∀ p1 : Path, star (ctx.ω.matrix p2 p1) = ctx.ω.matrix p1 p2 := fun p1 => by
        have h := congrFun (congrFun ctx.ω.positive.1.eq p1) p2; simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hOmH] at h0; simpa [mul_comm] using h0
    simp_rw [hOmL]; simp
  have hRow_other : ∀ row : Bus, row ≠ k_live → row ≠ k_dead →
      ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 =
      -(4 : ℂ)⁻¹ * star α * ((‖β row l0_h‖ ^ 2 : ℝ) + (‖β row l1_h‖ ^ 2 : ℝ)) := by
    intro row hrl hrd
    have hGk0 : ∀ c a, g (c, row) (a, k0_h) = 0 := fun c a => by
      rw [hGl' a c row, if_neg hrl, if_neg hrd, mul_zero]
    have hL1 : ∀ p1 : Path, ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), row) (p1, q) =
        β row l0_h * η0 * star (ψ0 p1) + β row l1_h * η1 * star (ψ1 p1) := by
      intro ⟨x1, y1⟩
      have hE : ∀ c1 d1, W' ((c1, d1), row) ((x1, y1), q) =
          (∑ a', g (c1, row) (a', l0_h) * (η0 * wA a' * vB d1 * star (ψ0 (x1, y1)))) +
          (∑ a', g (c1, row) (a', l1_h) * (η1 * wA a' * vB d1 * star (ψ1 (x1, y1)))) := fun c1 d1 => by
        change (localLiftA g * W) ((c1, d1), row) ((x1, y1), q) = _; rw [localLiftA_mul_apply]
        rw [Finset.sum_eq_add l0_h l1_h hl01]
        · simp_rw [hWl0q, hWl1q]
        · intro r' _ ⟨hr0, hr1⟩
          by_cases hrk : r' = k0_h
          · subst hrk; apply Finset.sum_eq_zero; intro a' _; rw [hGk0 c1 a', zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d1), r') ((x1, y1), q) = 0 := congrFun (congrFun (hSupp r' hrk hr0 hr1).1 (a', d1)) (x1, y1)
            rw [hz, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      simp_rw [hE]
      have h1 : ∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) *
          ((∑ a', g (c1, row) (a', l0_h) * (η0 * wA a' * vB d1 * star (ψ0 (x1, y1)))) +
           (∑ a', g (c1, row) (a', l1_h) * (η1 * wA a' * vB d1 * star (ψ1 (x1, y1))))) =
          (∑ d1, star (vB d1) * vB d1) * (β row l0_h * η0 * star (ψ0 (x1, y1)) + β row l1_h * η1 * star (ψ1 (x1, y1))) := by
        simp only [β, Fin.sum_univ_two]; ring
      rw [h1, hvB, one_mul]
    have hL2 : ∀ p2 : Path, ∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), row) (p2, qB)) * uY (1 - s) c2 * vBp d2 =
        star (β row l0_h) * star ηB0 * ψ0 p2 + star (β row l1_h) * star ηB1 * ψ1 p2 := by
      intro ⟨x2, y2⟩
      have hE : ∀ c2 d2, W' ((c2, d2), row) ((x2, y2), qB) =
          (∑ a', g (c2, row) (a', l0_h) * (ηB0 * wA a' * vBp d2 * star (ψ0 (x2, y2)))) +
          (∑ a', g (c2, row) (a', l1_h) * (ηB1 * wA a' * vBp d2 * star (ψ1 (x2, y2)))) := fun c2 d2 => by
        change (localLiftA g * W) ((c2, d2), row) ((x2, y2), qB) = _; rw [localLiftA_mul_apply]
        rw [Finset.sum_eq_add l0_h l1_h hl01]
        · simp_rw [hWl0B, hWl1B]
        · intro r' _ ⟨hr0, hr1⟩
          by_cases hrk : r' = k0_h
          · subst hrk; apply Finset.sum_eq_zero; intro a' _; rw [hGk0 c2 a', zero_mul]
          · apply Finset.sum_eq_zero; intro a' _
            have hz : W ((a', d2), r') ((x2, y2), qB) = 0 := congrFun (congrFun (hSupp r' hrk hr0 hr1).2 (a', d2)) (x2, y2)
            rw [hz, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      simp_rw [hE]
      have h1 : ∑ c2 : Qubit, ∑ d2 : Qubit, star ((∑ a', g (c2, row) (a', l0_h) * (ηB0 * wA a' * vBp d2 * star (ψ0 (x2, y2)))) +
          (∑ a', g (c2, row) (a', l1_h) * (ηB1 * wA a' * vBp d2 * star (ψ1 (x2, y2))))) * uY (1 - s) c2 * vBp d2 =
          (∑ d2, star (vBp d2) * vBp d2) * (star (β row l0_h) * star ηB0 * ψ0 (x2, y2) + star (β row l1_h) * star ηB1 * ψ1 (x2, y2)) := by
        simp only [β, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      rw [h1, hvBp, one_mul]
    have hExp : ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2 =
        ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 *
          (∑ c1 : Qubit, ∑ d1 : Qubit, star (uY (1 - s) c1) * star (vB d1) * W' ((c1, d1), row) (p1, q)) *
          (∑ c2 : Qubit, ∑ d2 : Qubit, star (W' ((c2, d2), row) (p2, qB)) * uY (1 - s) c2 * vBp d2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
    rw [hExp]; simp_rw [hL1, hL2]
    have hNormSq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rcases hβ_disj row with h0 | h1
    · simp only [h0, zero_mul, zero_add, star_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero]
      have hCalc : ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 * (β row l1_h * η1 * star (ψ1 p1)) * (star (β row l1_h) * star ηB1 * ψ1 p2) =
          (β row l1_h * star (β row l1_h)) * (η1 * star ηB1) * ∑ p1 : Path, ∑ p2 : Path, star (ψ1 p1) * ctx.ω.matrix p1 p2 * ψ1 p2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      rw [hCalc, hNormSq, hη1B, hP1]; ring
    · simp only [h1, zero_mul, add_zero, star_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero]
      have hCalc : ∑ p1 : Path, ∑ p2 : Path, ctx.ω.matrix p1 p2 * (β row l0_h * η0 * star (ψ0 p1)) * (star (β row l0_h) * star ηB0 * ψ0 p2) =
          (β row l0_h * star (β row l0_h)) * (η0 * star ηB0) * ∑ p1 : Path, ∑ p2 : Path, star (ψ0 p1) * ctx.ω.matrix p1 p2 * ψ0 p2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring
      rw [hCalc, hNormSq, hη0B, hP0]; ring
  -- Sum over all `row : Bus`!
  have hSumEq : (2 : ℂ)⁻¹ * star α +
      -(4 : ℂ)⁻¹ * star α * ((∑ row : Bus, (‖β row l0_h‖ ^ 2 : ℝ) : ℝ) + (∑ row : Bus, (‖β row l1_h‖ ^ 2 : ℝ) : ℝ)) = 0 := by
    have hSplit := Finset.add_sum_erase Finset.univ
      (fun row => ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2) (Finset.mem_univ k_live)
    have hSplit2 := Finset.add_sum_erase (Finset.univ.erase k_live)
      (fun row => ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
        star (uY (1 - s) c1) * star (vB d1) *
          (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
          uY (1 - s) c2 * vBp d2) (Finset.mem_erase.mpr ⟨hk_ld.symm, Finset.mem_univ k_dead⟩)
    dsimp only at hSplit hSplit2
    rw [← hSplit, ← hSplit2, hRow_live, hRow_dead, zero_add] at hFwd_con
    have hRem : ∑ row ∈ (Finset.univ.erase k_live).erase k_dead,
        ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
          star (uY (1 - s) c1) * star (vB d1) *
            (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
            uY (1 - s) c2 * vBp d2 =
        -(4 : ℂ)⁻¹ * star α * ((∑ row : Bus, (‖β row l0_h‖ ^ 2 : ℝ) : ℝ) + (∑ row : Bus, (‖β row l1_h‖ ^ 2 : ℝ) : ℝ)) := by
      have h1 : ∀ row ∈ (Finset.univ.erase k_live).erase k_dead,
          ∑ c1 : Qubit, ∑ d1 : Qubit, ∑ c2 : Qubit, ∑ d2 : Qubit,
            star (uY (1 - s) c1) * star (vB d1) *
              (mediatorBlock W' row q * ctx.ω.matrix * (mediatorBlock W' row qB)ᴴ) (c1, d1) (c2, d2) *
              uY (1 - s) c2 * vBp d2 =
          -(4 : ℂ)⁻¹ * star α * ((‖β row l0_h‖ ^ 2 : ℝ) + (‖β row l1_h‖ ^ 2 : ℝ)) := fun row hr =>
        hRow_other row (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      have hExt : ∀ l : Bus, l ≠ k0_h →
          ∑ row ∈ (Finset.univ.erase k_live).erase k_dead, ((‖β row l‖ ^ 2 : ℝ) : ℂ) =
          ((∑ row : Bus, ‖β row l‖ ^ 2 : ℝ) : ℂ) := fun l hlk => by
        rw [Complex.ofReal_sum]
        refine Finset.sum_subset (fun x _ => Finset.mem_univ x) fun row _ hNot => ?_
        have hOr : row = k_live ∨ row = k_dead := by
          by_contra h; push_neg at h; exact hNot (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ row⟩⟩)
        rcases hOr with rfl | rfl
        · rw [(hβ_zero_ld l hlk).1]; simp
        · rw [(hβ_zero_ld l hlk).2]; simp
      rw [Finset.sum_add_distrib, hExt l0_h hk0l0.symm, hExt l1_h hk0l1.symm]
    rw [hRem] at hFwd_con; exact hFwd_con
  have hSum2_C : (((∑ row : Bus, ‖β row l0_h‖ ^ 2 : ℝ) + (∑ row : Bus, ‖β row l1_h‖ ^ 2 : ℝ) : ℝ) : ℂ) = (2 : ℂ) := by
    have hMul : ((4 : ℂ)⁻¹ * star α) * (2 - (((∑ row : Bus, ‖β row l0_h‖ ^ 2 : ℝ) + (∑ row : Bus, ‖β row l1_h‖ ^ 2 : ℝ) : ℝ) : ℂ)) = 0 := by
      rw [Complex.ofReal_add]; linear_combination hSumEq
    have h0 := (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num) (star_ne_zero.mpr (norm_one_ne_zero hα)))
    linear_combination -h0
  have hSum2 : (∑ row : Bus, ‖β row l0_h‖ ^ 2) + (∑ row : Bus, ‖β row l1_h‖ ^ 2) = 2 := by
    have h := congrArg Complex.re hSum2_C
    rw [Complex.ofReal_re, Complex.re_ofNat] at h; exact h
  have hβ0_eq1 : ∑ row : Bus, ‖β row l0_h‖ ^ 2 = 1 := by linarith [hβ_le l0_h, hβ_le l1_h]
  have hβ1_eq1 : ∑ row : Bus, ‖β row l1_h‖ ^ 2 = 1 := by linarith [hβ_le l0_h, hβ_le l1_h]
  have hβ'0_zero : ∀ row : Bus, β' row l0_h = 0 := by
    have hP := hParseval l0_h; rw [Finset.sum_add_distrib, hβ0_eq1] at hP
    have hZ : ∑ row : Bus, ‖β' row l0_h‖ ^ 2 = 0 := by linarith
    intro row
    have hsq : ‖β' row l0_h‖ ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hZ row (Finset.mem_univ row)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  -- Pick `k_l : Bus` with `β k_l l0_h ≠ 0`!
  obtain ⟨k_l, _, hβkl_ne⟩ : ∃ k_l ∈ (Finset.univ : Finset Bus), β k_l l0_h ≠ 0 := by
    by_contra h; push_neg at h
    have hZ : ∑ row : Bus, ‖β row l0_h‖ ^ 2 = 0 := Finset.sum_eq_zero fun r _ => by rw [h r (Finset.mem_univ r)]; simp
    linarith
  have hkl_ne_live : k_l ≠ k_live := fun hEq => hβkl_ne (by rw [hEq]; exact (hβ_zero_ld l0_h hk0l0.symm).1)
  have hkl_ne_dead : k_l ≠ k_dead := fun hEq => hβkl_ne (by rw [hEq]; exact (hβ_zero_ld l0_h hk0l0.symm).2)
  -- Show `W'_{k_l, q}` and `W'_{k_l, qB}` ONLY come from `l0_h` (with Alice ray `uY (1-s)` and scalar `β k_l l0_h`)!
  have hkl_no_l1 : ∀ c a, g (c, k_l) (a, l1_h) = 0 := by
    intro c a
    rcases hgDich l0_h with ⟨l_out, U, _, hUR, hCG⟩ |
        ⟨r'', ka, kb, sl, tl, _, _, _, _, _, _, _, _, _, _, _, hG0l, hG'l, hRal, hRbl⟩
    · have hEq : k_l = l_out := by
        by_contra hne; apply hβkl_ne; exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun a' _ => by
          rw [hCG a' c' k_l, if_neg hne, mul_zero, zero_mul]
      subst hEq; exact isMonomialCol_row_zero hgUnitR hUR hCG a c l1_h hl01.symm
    · have hIn : k_l = ka ∨ k_l = kb := by
        by_contra h; push_neg at h; apply hβkl_ne; exact Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun a' _ => by
          rw [hG0l a' c' k_l, if_neg h.1, if_neg h.2, mul_zero, mul_zero, zero_mul]
      have hr''_ne : r'' ≠ l1_h := by
        intro hEq; subst hEq
        -- If `r'' = l1_h`, then `l0_h` has `uY sl` and `l1_h` has `uY (1 - sl)`.
        -- Since `β k_l l0_h ≠ 0`, `sl = 1 - s`, so `l1_h` has `uY s`, making `∑ row, ‖β row l1_h‖² = 0`, contradicting `hβ1_eq1`!
        have hsl : sl = 1 - s := by
          by_contra hne
          have hsl' : sl = s := by have := qubit_eq_one_sub_of_ne hne; rcases qubit_cases s with rfl | rfl <;> simpa using this
          rw [hsl'] at hG0l; apply hβkl_ne; simp only [β]; simp_rw [hG0l]
          have hFac : ∀ f : Qubit → ℂ, ∑ c', ∑ a', star (uY (1 - s) c') * (uY s c' * f a') * wA a' =
              (∑ c', star (uY (1 - s) c') * uY s c') * ∑ a', f a' * wA a' := fun f => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hFac, huYs_01, zero_mul]
        rw [hsl] at hG'l
        have h1s : 1 - (1 - s) = s := by rcases qubit_cases s with rfl | rfl <;> decide
        have hβ1Z : ∀ row, β row r'' = 0 := fun row => by
          simp only [β]; simp_rw [hG'l, h1s]
          have hFac : ∀ f : Qubit → ℂ, ∑ c', ∑ a', star (uY (1 - s) c') * (uY s c' * f a') * wA a' =
              (∑ c', star (uY (1 - s) c') * uY s c') * ∑ a', f a' * wA a' := fun f => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
          rw [hFac, huYs_01, zero_mul]
        have hZ : ∑ row : Bus, ‖β row r''‖ ^ 2 = 0 := Finset.sum_eq_zero fun r _ => by rw [hβ1Z r]; simp
        linarith
      by_contra hne; rcases hIn with rfl | rfl
      · rcases hRal a c l1_h hne with h | h; exact hl01.symm h; exact hr''_ne h.symm
      · rcases hRbl a c l1_h hne with h | h; exact hl01.symm h; exact hr''_ne h.symm
  have hkl_no_k0 : ∀ c a, g (c, k_l) (a, k0_h) = 0 := fun c a => by
    rw [hGl' a c k_l, if_neg hkl_ne_live, if_neg hkl_ne_dead, mul_zero]
  have hg_kl_l0 : ∀ c, ∑ a, g (c, k_l) (a, l0_h) * wA a = β k_l l0_h * uY (1 - s) c := by
    let Us : CMatrix Qubit Qubit := Matrix.of fun c j => if j = 0 then uY (1 - s) c else uY s c
    have hUL : Usᴴ * Us = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Us]
      rcases qubit_cases i with rfl | rfl <;> rcases qubit_cases j with rfl | rfl <;>
        simp only [ite_true, show (1 : Qubit) ≠ 0 by decide, show (0 : Qubit) ≠ 1 by decide, ite_false]
      · exact huYs_00
      · exact huYs_01
      · exact huYs_10
      · exact huYs_11
    have hUR := mul_eq_one_comm.mp hUL
    let v : Qubit → ℂ := fun c => ∑ a, g (c, k_l) (a, l0_h) * wA a
    intro c
    have h := congrFun (show (Us * Usᴴ).mulVec v = v by rw [hUR, Matrix.one_mulVec]) c
    rw [← Matrix.mulVec_mulVec] at h
    have h0 : Usᴴ.mulVec v 0 = β k_l l0_h := by
      simp only [Us, v, β, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two, ite_true]; ring
    have h1 : Usᴴ.mulVec v 1 = 0 := by
      have := hβ'0_zero k_l
      simp only [Us, v, β', Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two,
        show (1 : Qubit) ≠ 0 by decide, ite_false] at this ⊢
      linear_combination this
    have hExp : (Us.mulVec (Usᴴ.mulVec v)) c = β k_l l0_h * uY (1 - s) c := by
      rw [show Usᴴ.mulVec v = ![β k_l l0_h, 0] by
        ext i; rcases qubit_cases i with rfl | rfl <;> [exact h0; exact h1]]
      simp only [Matrix.mulVec, dotProduct, Us, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, show (1 : Qubit) ≠ 0 by decide, ite_false]; ring
    exact h.symm.trans hExp
  have hWkl_q : ∀ c d x y, W' ((c, d), k_l) ((x, y), q) = β k_l l0_h * η0 * uY (1 - s) c * vB d * star (ψ0 (x, y)) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k_l) ((x, y), q) = _; rw [localLiftA_mul_apply, Finset.sum_eq_single l0_h]
    · simp_rw [hWl0q]
      calc ∑ a', g (c, k_l) (a', l0_h) * (η0 * wA a' * vB d * star (ψ0 (x, y)))
          = (∑ a', g (c, k_l) (a', l0_h) * wA a') * (η0 * vB d * star (ψ0 (x, y))) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
        _ = _ := by rw [hg_kl_l0 c]; ring
    · intro r' _ hr0
      by_cases hrk : r' = k0_h
      · subst hrk; apply Finset.sum_eq_zero; intro a' _; rw [hkl_no_k0 c a', zero_mul]
      · by_cases hr1 : r' = l1_h
        · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hkl_no_l1 c a', zero_mul]
        · apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r') ((x, y), q) = 0 := congrFun (congrFun (hSupp r' hrk hr0 hr1).1 (a', d)) (x, y)
          rw [hz, mul_zero]
    · intro h0'; exact (h0' (Finset.mem_univ _)).elim
  have hWkl_qB : ∀ c d x y, W' ((c, d), k_l) ((x, y), qB) = β k_l l0_h * ηB0 * uY (1 - s) c * vBp d * star (ψ0 (x, y)) := by
    intro c d x y; change (localLiftA g * W) ((c, d), k_l) ((x, y), qB) = _; rw [localLiftA_mul_apply, Finset.sum_eq_single l0_h]
    · simp_rw [hWl0B]
      calc ∑ a', g (c, k_l) (a', l0_h) * (ηB0 * wA a' * vBp d * star (ψ0 (x, y)))
          = (∑ a', g (c, k_l) (a', l0_h) * wA a') * (ηB0 * vBp d * star (ψ0 (x, y))) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ => by ring
        _ = _ := by rw [hg_kl_l0 c]; ring
    · intro r' _ hr0
      by_cases hrk : r' = k0_h
      · subst hrk; apply Finset.sum_eq_zero; intro a' _; rw [hkl_no_k0 c a', zero_mul]
      · by_cases hr1 : r' = l1_h
        · subst hr1; apply Finset.sum_eq_zero; intro a' _; rw [hkl_no_l1 c a', zero_mul]
        · apply Finset.sum_eq_zero; intro a' _
          have hz : W ((a', d), r') ((x, y), qB) = 0 := congrFun (congrFun (hSupp r' hrk hr0 hr1).2 (a', d)) (x, y)
          rw [hz, mul_zero]
    · intro h0'; exact (h0' (Finset.mem_univ _)).elim
  -- Step 6: Evaluate `(adj_mat_ann_eq (k_dead, k_l)) *ᵥ ψ0 = 0`!
  -- Notice `r0 ≠ l0_h` AND `r0 ≠ l1_h` (since `β r0` would vanish on `uY(1-s)`!):
  have hr0_ne_l0 : r0 ≠ l0_h := by
    intro hEq; subst hEq
    have hZ : ∀ row, β row r0 = 0 := fun row => by
      simp only [β]; simp_rw [hGl]
      have hFac : ∀ f : Qubit → ℂ, ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * f a) * wA a =
          (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, f a * wA a := fun f => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hFac, huYs_01, zero_mul]
    have h0 : ∑ row : Bus, ‖β row r0‖ ^ 2 = 0 := Finset.sum_eq_zero fun r _ => by rw [hZ r]; simp
    linarith
  have hr0_ne_l1 : r0 ≠ l1_h := by
    intro hEq; subst hEq
    have hZ : ∀ row, β row r0 = 0 := fun row => by
      simp only [β]; simp_rw [hGl]
      have hFac : ∀ f : Qubit → ℂ, ∑ c, ∑ a, star (uY (1 - s) c) * (uY s c * f a) * wA a =
          (∑ c, star (uY (1 - s) c) * uY s c) * ∑ a, f a * wA a := fun f => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hFac, huYs_01, zero_mul]
    have h0 : ∑ row : Bus, ‖β row r0‖ ^ 2 = 0 := Finset.sum_eq_zero fun r _ => by rw [hZ r]; simp
    linarith
  obtain ⟨hWr0q, hWr0B⟩ := hSupp r0 hr0ne.symm hr0_ne_l0 hr0_ne_l1
  obtain ⟨_, hKd⟩ := localLiftA_mul_row_pair g W hk_ld hr0ne hGl hGl' hRl hRd
  have hAdj_dl := adj_mat_ann_eq data hW'mem hkl_ne_dead.symm
  have hVec : (∑ c' : Bus, (mediatorBlock W' k_dead c')ᴴ * ctx.ω.matrix * mediatorBlock W' k_l c').mulVec ψ0 = 0 := by
    rw [hAdj_dl, Matrix.zero_mulVec]
  -- Split `∑ c'` into `q`, `qB`, and `c' ∉ {q, qB}`!
  have hSumVec : ∃ C1 : ℂ,
      (∑ c' : Bus, (mediatorBlock W' k_dead c')ᴴ * ctx.ω.matrix * mediatorBlock W' k_l c').mulVec ψ0 =
        C1 • ψr0 + (star z_d1 * β k_l l0_h * η0 * (a_q + b_q)) • u_ker := by
    have hQ : ((mediatorBlock W' k_dead q)ᴴ * ctx.ω.matrix * mediatorBlock W' k_l q).mulVec ψ0 =
        (star z_d1 * β k_l l0_h * η0 * a_q) • u_ker := by
      have hE0 : ∀ c d x y, W' ((c, d), k_dead) ((x, y), q) =
          uY (1 - s) c * z_d1 * vB d * star (u_ker (x, y)) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k_dead) ((x, y), q) = _; rw [hKd]
        have hz : ∀ a', W ((a', d), r0) ((x, y), q) = 0 := fun a' => congrFun (congrFun hWr0q (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0q]
        simp only [u_ker, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      ext ⟨x1, y1⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock,
        Pi.smul_apply, smul_eq_mul, a_q, omegaBlockB, Matrix.of_apply, Fintype.sum_prod_type]
      simp_rw [hE0, hWkl_q]
      have hFac :
          ∑ x2 : Qubit, ∑ y2 : Qubit,
            (∑ c2 : Qubit, ∑ d2 : Qubit,
              (∑ c1 : Qubit, ∑ d1 : Qubit,
                star (uY (1 - s) c1 * z_d1 * vB d1 * star (u_ker (x1, y1))) * ctx.ω.matrix (c1, d1) (c2, d2)) *
              (β k_l l0_h * η0 * uY (1 - s) c2 * vB d2 * star (ψ0 (x2, y2)))) * ψ0 (x2, y2) =
          (star z_d1 * β k_l l0_h * η0 *
            (∑ d1 : Qubit, ∑ d2 : Qubit, star (vB d1) * (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s) c2) * vB d2)) *
          u_ker (x1, y1) * (∑ p : Path, star (ψ0 p) * ψ0 p) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', star_star]; ring
      rw [hFac, hψ0, mul_one]
    have hQB : ((mediatorBlock W' k_dead qB)ᴴ * ctx.ω.matrix * mediatorBlock W' k_l qB).mulVec ψ0 =
        (star z_d1 * β k_l l0_h * η0 * b_q) • u_ker := by
      have hV0L_dead : ∀ p : Path, ∑ a', star (uY (1 - t_w) a') * (V0 * L0) a' p = (-α) * star (u_ker p) := fun p => by
        have hV0H : ∀ a, V0ᴴ.mulVec (uY (1 - t_w)) a = star (-α) * uY (1 - t_w) a := fun a => by
          have h1 : (V0ᴴ * V0).mulVec (uY (1 - t_w)) a = uY (1 - t_w) a := by rw [hV0L, Matrix.one_mulVec]
          rw [← Matrix.mulVec_mulVec] at h1
          have h2 : V0ᴴ.mulVec (V0.mulVec (uY (1 - t_w))) a = (-α) * V0ᴴ.mulVec (uY (1 - t_w)) a := by
            rw [show V0.mulVec (uY (1 - t_w)) = (-α) • uY (1 - t_w) by ext i; exact hV0_dead i, Matrix.mulVec_smul]; rfl
          rw [h2] at h1
          have h3 := congrArg (fun z => star (-α) * z) h1
          have hgs : star (-α) * (-α) = 1 := by rw [star_neg, neg_mul, mul_neg, neg_neg, mul_comm]; exact norm_one_mul_star hα
          calc V0ᴴ.mulVec (uY (1 - t_w)) a = (star (-α) * (-α)) * V0ᴴ.mulVec (uY (1 - t_w)) a := by rw [hgs, one_mul]
            _ = star (-α) * ((-α) * V0ᴴ.mulVec (uY (1 - t_w)) a) := by ring
            _ = star (-α) * uY (1 - t_w) a := h3
        have hEq : ∑ a', star (uY (1 - t_w) a') * (V0 * L0) a' p = ∑ b', star (V0ᴴ.mulVec (uY (1 - t_w)) b') * L0 b' p := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
        rw [hEq]; simp_rw [hV0H, star_mul', star_star]
        simp only [u_ker, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add, star_mul', star_star]; ring
      have hE0 : ∀ c d x y, W' ((c, d), k_dead) ((x, y), qB) =
          uY (1 - s) c * z_d1 * (-α) * vBp d * star (u_ker (x, y)) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k_dead) ((x, y), qB) = _; rw [hKd]
        have hz : ∀ a', W ((a', d), r0) ((x, y), qB) = 0 := fun a' => congrFun (congrFun hWr0B (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_add]; simp_rw [hWk0B]
        rw [show ∑ a', star (uY (1 - t_w) a') * (vBp d * (V0 * L0) a' (x, y)) = vBp d * ∑ a', star (uY (1 - t_w) a') * (V0 * L0) a' (x, y) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring, hV0L_dead]; ring
      -- Note `star (-α) * ηB0 = -star α * ηB0 = +η0` (from `hη0B : η0 * star ηB0 = -star α`)!
      have hSignB : star (-α) * ηB0 = η0 := by
        have h1 := congrArg (fun z => z * ηB0) hη0B
        dsimp only at h1
        have hB : star ηB0 * ηB0 = 1 := by rw [mul_comm]; exact norm_one_mul_star hηB0
        rw [mul_assoc, hB, mul_one] at h1
        rw [star_neg]; linear_combination -h1
      ext ⟨x1, y1⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock,
        Pi.smul_apply, smul_eq_mul, b_q, omegaBlockB, Matrix.of_apply, Fintype.sum_prod_type]
      simp_rw [hE0, hWkl_qB]
      have hFac :
          ∑ x2 : Qubit, ∑ y2 : Qubit,
            (∑ c2 : Qubit, ∑ d2 : Qubit,
              (∑ c1 : Qubit, ∑ d1 : Qubit,
                star (uY (1 - s) c1 * z_d1 * (-α) * vBp d1 * star (u_ker (x1, y1))) * ctx.ω.matrix (c1, d1) (c2, d2)) *
              (β k_l l0_h * ηB0 * uY (1 - s) c2 * vBp d2 * star (ψ0 (x2, y2)))) * ψ0 (x2, y2) =
          (star z_d1 * β k_l l0_h * (star (-α) * ηB0) *
            (∑ d1 : Qubit, ∑ d2 : Qubit, star (vBp d1) * (∑ c1 : Qubit, ∑ c2 : Qubit, star (uY (1 - s) c1) * ctx.ω.matrix (c1, d1) (c2, d2) * uY (1 - s) c2) * vBp d2)) *
          u_ker (x1, y1) * (∑ p : Path, star (ψ0 p) * ψ0 p) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', star_star]; ring
      rw [hFac, hSignB, hψ0, mul_one]
    -- Every `c' ∉ {q, qB}` has `((W'_{k_dead, c'})ᴴ ω W'_{k_l, c'}) *ᵥ ψ0 = f(c') • ψr0`!
    let fC : Bus → ℂ := fun c' =>
      ∑ x2 : Qubit, ∑ y2 : Qubit,
        (∑ c2 : Qubit, ∑ d2 : Qubit,
          (∑ c1 : Qubit, ∑ d1 : Qubit,
            star (uY s c1 * z_d0 * ∑ a', star (uY (1 - t_w) a') * Fr0 c' (a', d1)) * ctx.ω.matrix (c1, d1) (c2, d2)) *
          W' ((c2, d2), k_l) ((x2, y2), c')) * ψ0 (x2, y2)
    refine ⟨∑ c' ∈ (Finset.univ.erase q).erase qB, fC c', ?_⟩
    have hSplit1 := Finset.add_sum_erase Finset.univ
      (fun c' => (mediatorBlock W' k_dead c')ᴴ * ctx.ω.matrix * mediatorBlock W' k_l c') (Finset.mem_univ q)
    have hSplit2 := Finset.add_sum_erase (Finset.univ.erase q)
      (fun c' => (mediatorBlock W' k_dead c')ᴴ * ctx.ω.matrix * mediatorBlock W' k_l c') (Finset.mem_erase.mpr ⟨hqB, Finset.mem_univ qB⟩)
    rw [← hSplit1, ← hSplit2, Matrix.add_mulVec, Matrix.add_mulVec, hQ, hQB]
    have hRest : (∑ c' ∈ (Finset.univ.erase q).erase qB, (mediatorBlock W' k_dead c')ᴴ * ctx.ω.matrix * mediatorBlock W' k_l c').mulVec ψ0 =
        (∑ c' ∈ (Finset.univ.erase q).erase qB, fC c') • ψr0 := by
      rw [Matrix.sum_mulVec, Finset.sum_smul]
      refine Finset.sum_congr rfl fun c' hc' => ?_
      have hcqB : c' ≠ qB := (Finset.mem_erase.mp hc').1
      have hcq : c' ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
      have hE0 : ∀ c d x y, W' ((c, d), k_dead) ((x, y), c') =
          (uY s c * z_d0 * ∑ a', star (uY (1 - t_w) a') * Fr0 c' (a', d)) * star (ψr0 (x, y)) := fun c d x y => by
        change (localLiftA g * W) ((c, d), k_dead) ((x, y), c') = _; rw [hKd]
        have hz : ∀ a', W ((a', d), k0_h) ((x, y), c') = 0 := fun a' => congrFun (congrFun (hSuppK0 c' hcq hcqB) (a', d)) (x, y)
        simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]; simp_rw [hWr0 c']; simp only [Fin.sum_univ_two]; ring
      ext ⟨x1, y1⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mediatorBlock,
        Pi.smul_apply, smul_eq_mul, fC, Fintype.sum_prod_type]
      simp_rw [hE0]; simp only [Fin.sum_univ_two, star_mul', star_star]; ring
    rw [hRest]; ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨C1, hC1⟩ := hSumVec
  rw [hC1] at hVec
  -- Apply `ctx.ω.matrix.mulVec` to `hVec`: `u_ker ∈ ker(ω)` disappears, forcing `C1 = 0`!
  have hC1_zero : C1 = 0 := by
    have h1 := congrArg ctx.ω.matrix.mulVec hVec
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_ker_zero, smul_zero, add_zero, Matrix.mulVec_zero] at h1
    have hQuad : C1 * (∑ x1 : Path, ∑ x2 : Path, star (ψr0 x1) * ctx.ω.matrix x1 x2 * ψr0 x2) = 0 := by
      have hDot : ∑ x1 : Path, star (ψr0 x1) * (C1 • ctx.ω.matrix.mulVec ψr0) x1 = 0 := by rw [h1]; simp
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hDot
      calc C1 * ∑ x1 : Path, ∑ x2 : Path, star (ψr0 x1) * ctx.ω.matrix x1 x2 * ψr0 x2
          = ∑ x1 : Path, star (ψr0 x1) * (C1 * ∑ x2 : Path, ctx.ω.matrix x1 x2 * ψr0 x2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x2 _ => by ring
        _ = 0 := hDot
    exact (mul_eq_zero.mp hQuad).resolve_right hψr0_om
  rw [hC1_zero, zero_smul, zero_add] at hVec
  have hCoeff : star z_d1 * β k_l l0_h * η0 * (a_q + b_q) = 0 := by
    have hDot : ∑ p : Path, star (u_ker p) * ((star z_d1 * β k_l l0_h * η0 * (a_q + b_q)) • u_ker) p = 0 := by
      rw [hVec]; simp
    have h1 : (star z_d1 * β k_l l0_h * η0 * (a_q + b_q)) * ∑ p : Path, star (u_ker p) * u_ker p = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul] at hDot
      calc _ = ∑ p : Path, star (u_ker p) * (star z_d1 * β k_l l0_h * η0 * (a_q + b_q) * u_ker p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = 0 := hDot
    rw [hu_ker_norm, mul_one] at h1; exact h1
  have hab_zero : a_q + b_q = 0 :=
    (mul_eq_zero.mp hCoeff).resolve_left (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (norm_one_ne_zero hz_d1)) hβkl_ne) (norm_one_ne_zero hη0))
  have hRe := congrArg Complex.re hab_zero
  simp only [Complex.add_re, Complex.zero_re] at hRe
  linarith

end B1TypeIIRankGe3RayAB4Disj3A

end SixBirdsQGGR.Verdict
