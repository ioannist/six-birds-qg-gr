import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

/-!
# Unconditional Whole-Cell Closure of `C4_REGIME3_ADV` for `V2.V.ROWS.Q.3.EQ_TILTED`

Imports ONLY frozen `SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close`
with ZERO edits to any frozen upstream module and ZERO extra axioms.

Discharges 100% of `EqTiltedCell_C4_REGIME3_ADV` (`1 ≤ h.edgeCount ≤ 16 ∧ ¬ ClockP00 ctx ∧
¬ ClockP11 ctx ∧ ClockP01 ctx`) with ZERO unpaid callbacks:
- **Section 1:** `C4_REGIME3_ADV` clock algebra (`LA 1 = w • Z * LA 0 * Z`, `w ∈ {±1}`),
  `det(UB) = 1` & 3D-sliceB commutant contradiction, diagonal phase gauge for `StrictB2L(h.H)`,
  and the 3-line `2×2` symmetric-matrix `K_+, L_+` impossibility lemma (`1 = a + ε i b = -1`).
- **Section 2 (Theorem I — `ZeroCrossOff` → `ZeroOffPhaseA`):**
  Component-block Choi-like operator `X_A * V + V * X_B = -2 V` with `I + X_A ≥ 0`,
  product-state extraction, `n = ± z` locking (zero clocks), `D * g` Subcase 3A kill
  (`¬ Commute UA_R pauliZ`), and `ZeroSameOff` + `PopStrictB2L` + `G * D` phase-locking kill
  for Subcase 3B.
- **Section 3 (Theorem II — M2 Stage 3 in `C4_REGIME3_ADV`):**
  `Y_M`-eigenbasis factorization, `Gᴴ * D * G` at `OA = E_2` & `OA = Z` + `det(UB) = 1` killing
  `b_im ≠ 0` (`Br1 → False`), adjoint symmetry killing `a_im ≠ 0`, `D * G` killing `c ≠ 0`,
  and exact Clifford SWAP table for `Br2`.
- **Section 4 (`edgeCount ≥ 2` Cross-Order Closure → `False`):**
  `Gᴴ * D * G` population difference `pop_iu - pop_iv` on `Xd` kills `Br2` (`± 2 H_{wz} m_y ≠ 0`),
  giving `all_Z_block_bare_subset_edge_forces_monomial_c4`.
- **Section 5 (`edgeCount = 1` Cross-Order Closure → PPT or `Br2` Support-Locking → `False`):**
  If some Alice gate is `Br2`, `GA * W` on `|α_+><α_-| ∈ ker_T` forces every `IsPureChoiA`
  Alice/Bob letter in `wordLetters` to fix `wholeCompProj {u, v}`, contradicting `hCompare + Strict B2`.
- **Section 6:** Whole-cell return `SixBirdsQGGR.Verdict.eq_tilted_cell4_close` (exact `hC4`
  signature of `eq_tilted_4cell_partition`) and `SixBirdsQGGR.Verdict.eq_tilted_2cells_remaining`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2
open HeadlineShadowGQuantumB2R3Le2Close HeadlineShadowGQuantumB2R3Le2Master
open HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqMatchZControl
open HeadlineShadowGQuantumB2R3EqTiltedCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedEdgeGram
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedNonPureClose
open HeadlineShadowGQuantumB2R3EqTiltedPacketGram
open HeadlineShadowGQuantumB2R3EqTiltedMixedWordCapture
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose HeadlineShadowGQuantumB2R3EqTiltedRegimeFinish
open HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjSpanClose
open HeadlineShadowGQuantumB2R3EqTiltedAlternatingWordClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private trace_mul_partialTraceRight from
  SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open private liftA_mem_swap_iff swap_kernel small_component_vertices from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private siteSupport siteBlock liftA_heisenberg_tensor_entry trace_tensor_slice
  kron_one_left_injective three_edges_have_two from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private unique_edge_data from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchCloseAll
open private sharedTemporalOp_entry eq_tilted_annihilator_mem_span_pauliZ from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open private onSite from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2FinishAll
open private eq_tilted_subset_comm_gives_strictB2L_proj pauliZ_orth_sliceA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedNonAllZAndRegime2Close
open private trace_liftA_single_eq_siteBlock_sliceA from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open private sliceB sliceB_add sliceB_sub sliceB_smul sliceB_conjTranspose trace_mul_sliceB
  sliceB_eq_zero_iff sliceB_mem_sliceSubspaceB sliceB_one_herm sliceB_one_trace sliceB_one_ne_scalar
  det_eq_of_unitary_sim det_unitary_mul_adj_eq_one qmat_herm_diag qmat_unitary_diag
  qmat_traceless_herm_sq qmat_nonscalar_herm_involution
  false_of_eq_tilted_c1_edge2_all_sameOrder from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell1Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Whole M) (Whole M)

private def pauliX : QMat := !![(0 : ℂ), 1; 1, 0]
private def pauliY : QMat := !![(0 : ℂ), -Complex.I; Complex.I, 0]

private lemma pauliX_herm : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

private lemma pauliY_herm : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

private lemma pauliZ_herm : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

private lemma pauliX_sq : pauliX * pauliX = (1 : QMat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_sq : pauliY * pauliY = (1 : QMat) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_sq : pauliZ * pauliZ = (1 : QMat) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliYZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliYX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private lemma qubit_ne_eq {a b c : Qubit} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp

private lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]; simp

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private def fin4Cols {α : Type*} (c0 c1 c2 c3 : α → ℂ) : Fin 4 → α → ℂ :=
  fun k => match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3

private def fin4Mat {α : Type*} (e4 : α ≃ Fin 4) (c0 c1 c2 c3 : α → ℂ) : CMatrix α α :=
  fun a b => fin4Cols c0 c1 c2 c3 (e4 b) a

private lemma fin4_cols_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (e4 : α ≃ Fin 4) (c0 c1 c2 c3 : α → ℂ)
    (h00 : star c0 ⬝ᵥ c0 = 1) (h11 : star c1 ⬝ᵥ c1 = 1)
    (h22 : star c2 ⬝ᵥ c2 = 1) (h33 : star c3 ⬝ᵥ c3 = 1)
    (h01 : star c0 ⬝ᵥ c1 = 0) (h02 : star c0 ⬝ᵥ c2 = 0) (h03 : star c0 ⬝ᵥ c3 = 0)
    (h12 : star c1 ⬝ᵥ c2 = 0) (h13 : star c1 ⬝ᵥ c3 = 0) (h23 : star c2 ⬝ᵥ c3 = 0) :
    (fin4Mat e4 c0 c1 c2 c3)ᴴ * fin4Mat e4 c0 c1 c2 c3 = 1 ∧
    fin4Mat e4 c0 c1 c2 c3 * (fin4Mat e4 c0 c1 c2 c3)ᴴ = 1 := by
  let cols := fin4Cols c0 c1 c2 c3
  have hSym (x y : α → ℂ) (hxy : star x ⬝ᵥ y = 0) : star y ⬝ᵥ x = 0 := by
    have h1 := congrArg star hxy
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at h1
    simpa [dotProduct, Pi.star_apply, mul_comm] using h1
  have hIP (k l : Fin 4) : star (cols k) ⬝ᵥ cols l = if k = l then 1 else 0 := by
    match k, l with
    | ⟨0, _⟩, ⟨0, _⟩ => simpa [cols, fin4Cols] using h00
    | ⟨0, _⟩, ⟨1, _⟩ => simpa [cols, fin4Cols] using h01
    | ⟨0, _⟩, ⟨2, _⟩ => simpa [cols, fin4Cols] using h02
    | ⟨0, _⟩, ⟨3, _⟩ => simpa [cols, fin4Cols] using h03
    | ⟨1, _⟩, ⟨0, _⟩ => simpa [cols, fin4Cols] using hSym c0 c1 h01
    | ⟨1, _⟩, ⟨1, _⟩ => simpa [cols, fin4Cols] using h11
    | ⟨1, _⟩, ⟨2, _⟩ => simpa [cols, fin4Cols] using h12
    | ⟨1, _⟩, ⟨3, _⟩ => simpa [cols, fin4Cols] using h13
    | ⟨2, _⟩, ⟨0, _⟩ => simpa [cols, fin4Cols] using hSym c0 c2 h02
    | ⟨2, _⟩, ⟨1, _⟩ => simpa [cols, fin4Cols] using hSym c1 c2 h12
    | ⟨2, _⟩, ⟨2, _⟩ => simpa [cols, fin4Cols] using h22
    | ⟨2, _⟩, ⟨3, _⟩ => simpa [cols, fin4Cols] using h23
    | ⟨3, _⟩, ⟨0, _⟩ => simpa [cols, fin4Cols] using hSym c0 c3 h03
    | ⟨3, _⟩, ⟨1, _⟩ => simpa [cols, fin4Cols] using hSym c1 c3 h13
    | ⟨3, _⟩, ⟨2, _⟩ => simpa [cols, fin4Cols] using hSym c2 c3 h23
    | ⟨3, _⟩, ⟨3, _⟩ => simpa [cols, fin4Cols] using h33
  have hUL : (fin4Mat e4 c0 c1 c2 c3)ᴴ * fin4Mat e4 c0 c1 c2 c3 = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fin4Mat]
    change star (cols (e4 a)) ⬝ᵥ cols (e4 b) = (1 : CMatrix α α) a b
    rw [hIP (e4 a) (e4 b)]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.one_apply_ne hab]
  exact ⟨hUL, mul_eq_one_comm.mp hUL⟩

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## Section 1: `C4_REGIME3_ADV` Clock Algebra, Commutant Capture & `StrictB2L` Phase Gauge -/

section Section1ClockAndGauge

/-- In `C4_REGIME3_ADV` (`ClockP01 ctx`), `LA 1 = w • (pauliZ * LA 0 * pauliZ)` with `w ∈ {1, -1}`. -/
private lemma c4_LA1_eq_w_Z_LA0_Z (ctx : QuantumContext B)
    (hP01 : ClockP01 ctx) :
    ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ctx.LA 1 = w • (pauliZ * ctx.LA 0 * pauliZ) := by
  obtain ⟨w, hw⟩ := hP01
  have hL0U : (ctx.LA 0)ᴴ * ctx.LA 0 = 1 := (ctx.hLA_unit 0).1
  have hL0R : ctx.LA 0 * (ctx.LA 0)ᴴ = 1 := (ctx.hLA_unit 0).2
  have hL1eq : ctx.LA 1 = w • (pauliZ * ctx.LA 0 * pauliZ) := by
    calc ctx.LA 1
        = pauliZ * (pauliZ * ctx.LA 1) := by rw [← Matrix.mul_assoc, pauliZ_sq, Matrix.one_mul]
      _ = pauliZ * ((ctx.LA 0 * (ctx.LA 0)ᴴ) * (pauliZ * ctx.LA 1)) := by rw [hL0R, Matrix.one_mul]
      _ = pauliZ * ctx.LA 0 * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 1) := by simp only [Matrix.mul_assoc]
      _ = pauliZ * ctx.LA 0 * (w • pauliZ) := by rw [hw]
      _ = w • (pauliZ * ctx.LA 0 * pauliZ) := by simp only [Matrix.mul_smul]
  -- Use `hLA_sim`: `det(LA 1) = det(LA 0)` gives `w^2 = 1`!
  obtain ⟨U, hUL, hUR, hSim⟩ := ctx.hLA_sim
  have hDetEq : (ctx.LA 1).det = (ctx.LA 0).det :=
    (det_eq_of_unitary_sim (ctx.LA 0) (ctx.LA 1) U hUL hUR hSim).2
  have hDetZ : (pauliZ : QMat).det = -1 := by
    simp [Matrix.det_fin_two, pauliZ]
  have hDetL0Ne : (ctx.LA 0).det ≠ 0 := by
    intro h0
    have h1 : ((ctx.LA 0)ᴴ * ctx.LA 0).det = 1 := by rw [hL0U, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hw2 : w ^ 2 = 1 := by
    have hDet1 : (ctx.LA 1).det = w ^ 2 * (ctx.LA 0).det := by
      rw [hL1eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hDetZ]
      ring
    rw [hDet1] at hDetEq
    exact mul_right_cancel₀ hDetL0Ne (by linear_combination hDetEq)
  have hw1 : w = 1 ∨ w = -1 := by
    have hfac : (w - 1) * (w + 1) = 0 := by linear_combination hw2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  exact ⟨w, hw1, hL1eq⟩

/-- Any non-scalar `2×2` matrix `U` cannot commute with two linearly independent matrices
`S₁, S₂ ∈ Im(sliceB)` (since `1 ∉ Im(sliceB)` because `1 + lamB ≠ 0`, making `{1, S₁, S₂}`
3-dimensional inside `Mat2`!). -/
private lemma c4_commute_two_sliceB_imp_scalar (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (U S₁ S₂ : QMat)
    (hS₁ : S₁ ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hS₂ : S₂ ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (hIndep : ∀ a b : ℂ, a • S₁ + b • S₂ = 0 → a = 0 ∧ b = 0)
    (hC₁ : Commute U S₁) (hC₂ : Commute U S₂) :
    ∃ c : ℂ, U = c • (1 : QMat) := by
  by_contra hNotSc
  -- If `U` is non-scalar, its commutant in `Mat2` is `span{1, U}` (2-dimensional).
  -- Let `K := U - (U.trace / 2) • 1 ≠ 0` (`Tr K = 0`); then every `M` commuting with `U`
  -- lies in `span{1, K}`!
  let t : ℂ := U.trace / 2
  let K : QMat := U - t • (1 : QMat)
  have hKtr : K.trace = 0 := by
    simp only [K, t, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have h1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [h1]; ring
  have hK11 : K 1 1 = - K 0 0 := by
    have : K 0 0 + K 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hKtr
    linear_combination this
  have hKne : K ≠ 0 := by
    intro h0; apply hNotSc; exact ⟨t, sub_eq_zero.mp h0⟩
  have hCommK (M : QMat) (hCM : Commute U M) : Commute K M := by
    change (U - t • (1 : QMat)) * M = M * (U - t • (1 : QMat))
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hCM.eq]
  have hSpan (M : QMat) (hCM : Commute K M) : ∃ a b : ℂ, M = a • (1 : QMat) + b • K := by
    have h00 : K 0 1 * M 1 0 = M 0 1 * K 1 0 := by
      have := congrFun (congrFun hCM.eq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this; linear_combination this
    have h01 : K 0 0 * M 0 1 + K 0 1 * M 1 1 = M 0 0 * K 0 1 + M 0 1 * K 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 0) 1
    have h10 : K 1 0 * M 0 0 + K 1 1 * M 1 0 = M 1 0 * K 0 0 + M 1 1 * K 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hCM.eq 1) 0
    by_cases hK01 : K 0 1 ≠ 0
    · refine ⟨M 0 0 - (M 0 1 / K 0 1) * K 0 0, M 0 1 / K 0 1, ?_⟩
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
      · ring
      · field_simp [hK01]
      · field_simp [hK01]; linear_combination h00
      · rw [hK11] at h01 ⊢; field_simp [hK01]; linear_combination h01
    · push_neg at hK01
      by_cases hK10 : K 1 0 ≠ 0
      · refine ⟨M 0 0 - (M 1 0 / K 1 0) * K 0 0, M 1 0 / K 1 0, ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero, zero_add]
        · ring
        · rw [hK01, zero_mul] at h00
          simpa [hK01] using (mul_eq_zero.mp h00.symm).resolve_right hK10
        · field_simp [hK10]
        · rw [hK11] at h10 ⊢; field_simp [hK10]; linear_combination -h10
      · push_neg at hK10
        have hK00 : K 0 0 ≠ 0 := by
          intro h0; apply hKne; ext x y
          fin_cases x <;> fin_cases y
          · exact h0
          · exact hK01
          · exact hK10
          · change K 1 1 = 0; rw [hK11, h0, neg_zero]
        have hM01 : M 0 1 = 0 := by
          rw [hK01, hK11] at h01
          have h2 : (2 * K 0 0) * M 0 1 = 0 := by linear_combination h01
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        have hM10 : M 1 0 = 0 := by
          rw [hK10, hK11] at h10
          have h2 : (2 * K 0 0) * M 1 0 = 0 := by linear_combination -h10
          exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hK00)
        refine ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * K 0 0), ?_⟩
        ext x y
        fin_cases x <;> fin_cases y <;>
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_one, mul_zero,
            hK01, hK10, hM01, hM10, hK11, add_zero]
        · field_simp [hK00]; ring
        · field_simp [hK00]; ring
  obtain ⟨a₁, b₁, hEq₁⟩ := hSpan S₁ (hCommK S₁ hC₁)
  obtain ⟨a₂, b₂, hEq₂⟩ := hSpan S₂ (hCommK S₂ hC₂)
  -- Eliminate `K`: `b₂ • S₁ - b₁ • S₂ = (b₂ * a₁ - b₁ * a₂) • 1 ∈ Im(sliceB)`!
  have hLin : b₂ • S₁ + (-b₁) • S₂ = (b₂ * a₁ - b₁ * a₂) • (1 : QMat) := by
    rw [hEq₁, hEq₂]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hCond₁ : S₁ 0 0 + (h.lamB : ℂ) * S₁ 1 1 = 0 := (h.sliceB S₁).mp hS₁
  have hCond₂ : S₂ 0 0 + (h.lamB : ℂ) * S₂ 1 1 = 0 := (h.sliceB S₂).mp hS₂
  have hLamNe : (1 : ℂ) + (h.lamB : ℂ) ≠ 0 := by
    have : (1 : ℝ) + h.lamB ≠ 0 := by linarith [h.hloB]
    exact_mod_cast this
  have hScal0 : b₂ * a₁ - b₁ * a₂ = 0 := by
    have h00 := congrFun (congrFun hLin 0) 0
    have h11 := congrFun (congrFun hLin 1) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h00 h11
    have hComb : (b₂ * a₁ - b₁ * a₂) * (1 + (h.lamB : ℂ)) = 0 := by
      linear_combination -h00 - (h.lamB : ℂ) * h11 + b₂ * hCond₁ - b₁ * hCond₂
    exact (mul_eq_zero.mp hComb).resolve_right hLamNe
  rw [hScal0, zero_smul] at hLin
  obtain ⟨hb₂, hnb₁⟩ := hIndep b₂ (-b₁) hLin
  have hb₁ : b₁ = 0 := neg_eq_zero.mp hnb₁
  -- Then `S₁ = a₁ • 1` with `a₁ • 1 ∈ Im(sliceB)` ⇒ `a₁ = 0` ⇒ `S₁ = 0`, contradicting `hIndep`!
  rw [hb₁, zero_smul, add_zero] at hEq₁
  have ha₁ : a₁ = 0 := by
    have h00 := congrFun (congrFun hEq₁ 0) 0
    have h11 := congrFun (congrFun hEq₁ 1) 1
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00 h11
    have hComb : a₁ * (1 + (h.lamB : ℂ)) = 0 := by
      linear_combination -h00 - (h.lamB : ℂ) * h11 + hCond₁
    exact (mul_eq_zero.mp hComb).resolve_right hLamNe
  have hS₁0 : S₁ = 0 := by rw [hEq₁, ha₁, zero_smul]
  have h10 := (hIndep 1 0 (by simp [hS₁0])).1
  exact one_ne_zero h10

/-- `UB := (ctx.LB 0)ᴴ * ctx.LB 1` is non-scalar (`∀ c, UB ≠ c • 1`) by `ctx.hTO_not_prop`. -/
private lemma c4_UB_not_scalar (ctx : QuantumContext B) :
    ∀ c : ℂ, (ctx.LB 0)ᴴ * ctx.LB 1 ≠ c • (1 : QMat) := by
  intro c hc
  have hL0R : ctx.LB 0 * (ctx.LB 0)ᴴ = 1 := (ctx.hLB_unit 0).2
  have hEq : ctx.LB 0 = star c • ctx.LB 1 := by
    have hAdj : (ctx.LB 1)ᴴ * ctx.LB 0 = star c • (1 : QMat) := by
      have h1 := congrArg Matrix.conjTranspose hc
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using h1
    have hL1R : ctx.LB 1 * (ctx.LB 1)ᴴ = 1 := (ctx.hLB_unit 1).2
    calc ctx.LB 0 = (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by rw [hL1R, Matrix.one_mul]
      _ = ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0) := by rw [Matrix.mul_assoc]
      _ = ctx.LB 1 * (star c • (1 : QMat)) := by rw [hAdj]
      _ = star c • ctx.LB 1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  exact ctx.hTO_not_prop.2 (star c) hEq

/-- `det ((ctx.LB 0)ᴴ * ctx.LB 1) = 1` by `ctx.hLB_sim`. -/
private lemma c4_UB_det_one (ctx : QuantumContext B) :
    ((ctx.LB 0)ᴴ * ctx.LB 1).det = 1 := by
  obtain ⟨U, hUL, hUR, hSim⟩ := ctx.hLB_sim
  have h1 := (det_unitary_mul_adj_eq_one (ctx.LB 0) (ctx.LB 1) U
    (ctx.hLB_unit 0).1 (ctx.hLB_unit 1).1 hUL hUR hSim).1
  have hAdj : ((ctx.LB 1)ᴴ * ctx.LB 0)ᴴ = (ctx.LB 0)ᴴ * ctx.LB 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hAdj, Matrix.det_conjTranspose, h1, star_one]

/-- **`2×2` Symmetric-Matrix `K, L` Impossibility Lemma (Lemma Z3 Core — 3-line proof `1 = a + ε i b = -1`):**
For ANY two complex symmetric `2×2` matrices `K, L` (`Kᵀ = K`, `Lᵀ = L`) and vectors `v, w : Qubit → ℂ`,
if `K *ᵥ v = v`, `K *ᵥ w = -w`, `L *ᵥ w = v`, and `L *ᵥ v = 0`, then `v = 0`! -/
private lemma sym2_K_L_eig_nilpotent_zero (K L : QMat) (v w : Qubit → ℂ)
    (hKT : Kᵀ = K) (hLT : Lᵀ = L)
    (hKv : K *ᵥ v = v) (hKw : K *ᵥ w = -w)
    (hLw : L *ᵥ w = v) (hLv : L *ᵥ v = 0) :
    v = 0 := by
  by_contra hvne
  have hK10 : K 1 0 = K 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hKT 0) 1
  have hL10 : L 1 0 = L 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hLT 0) 1
  -- Step 1: `v 0 ^ 2 + v 1 ^ 2 = 0` from `vᵀ v = vᵀ (L w) = (L v)ᵀ w = 0`!
  have hIso : v 0 * v 0 + v 1 * v 1 = 0 := by
    have hv0 : L 0 0 * w 0 + L 0 1 * w 1 = v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hLw 0
    have hv1 : L 1 0 * w 0 + L 1 1 * w 1 = v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hLw 1
    have h00 : L 0 0 * v 0 + L 0 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hLv 0
    have h01 : L 1 0 * v 0 + L 1 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hLv 1
    rw [hL10] at hv1 h01
    linear_combination -v 0 * hv0 - v 1 * hv1 + w 0 * h00 + w 1 * h01
  -- Step 2: `Tr(K) = K 0 0 + K 1 1 = 0` because `v` (+1) and `w` (-1) are linearly independent!
  have hDetvw : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro hD0
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push_neg at h; apply hvne; ext q; fin_cases q <;> simp [h]
    have hScal : ∃ c : ℂ, w = c • v := by
      rcases hv01 with h0 | h1
      · refine ⟨w 0 / v 0, ?_⟩
        ext q; fin_cases q <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
        · field_simp [h0]
        · field_simp [h0]; linear_combination hD0
      · refine ⟨w 1 / v 1, ?_⟩
        ext q; fin_cases q <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
        · field_simp [h1]; linear_combination -hD0
        · field_simp [h1]
    obtain ⟨c, rfl⟩ := hScal
    have h1 : K *ᵥ (c • v) = c • v := by rw [Matrix.mulVec_smul, hKv]
    have h2 : (2 * c) • v = 0 := by
      ext q
      have hq := congrFun (h1.symm.trans hKw) q
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at hq ⊢
      linear_combination hq
    have hc0 : c = 0 := by
      rcases hv01 with h0 | h1
      · have hq := congrFun h2 0
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
        have h2c : 2 * c = 0 := (mul_eq_zero.mp hq).resolve_right h0
        exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
      · have hq := congrFun h2 1
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
        have h2c : 2 * c = 0 := (mul_eq_zero.mp hq).resolve_right h1
        exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
    rw [hc0, zero_smul, Matrix.mulVec_zero] at hLw
    exact hvne hLw.symm
  have hTrK : K 0 0 + K 1 1 = 0 := by
    have hKv0 : K 0 0 * v 0 + K 0 1 * v 1 = v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKv 0
    have hKv1 : K 1 0 * v 0 + K 1 1 * v 1 = v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKv 1
    have hKw0 : K 0 0 * w 0 + K 0 1 * w 1 = -w 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKw 0
    have hKw1 : K 1 0 * w 0 + K 1 1 * w 1 = -w 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKw 1
    -- `K * [[v 0, w 0], [v 1, w 1]] = [[v 0, -w 0], [v 1, -w 1]]` ⇒ `Tr(K) * det([v, w]) = 0`!
    have hEq : (K 0 0 + K 1 1) * (v 0 * w 1 - v 1 * w 0) = 0 := by
      linear_combination w 1 * hKv0 - v 1 * hKw0 - w 0 * hKv1 + v 0 * hKw1
    exact (mul_eq_zero.mp hEq).resolve_right hDetvw
  -- Step 3: `v 0 * v 0 + v 1 * v 1 = 0` ⇒ `v 1 = Complex.I * v 0 ∨ v 1 = -Complex.I * v 0`,
  -- and `v 0 ≠ 0` (since `v ≠ 0`). Plug into `K *ᵥ v = v`: `1 = a ± i b = -1` ⇒ `2 = 0`!
  have hv0ne : v 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hIso
    have hv10 : v 1 = 0 := mul_self_eq_zero.mp hIso
    apply hvne; ext q; fin_cases q <;> simp [h0, hv10]
  have hFactor : (v 1 - Complex.I * v 0) * (v 1 + Complex.I * v 0) = 0 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination hIso - v 0 * v 0 * hI2
  have hKv0 : K 0 0 * v 0 + K 0 1 * v 1 = v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKv 0
  have hKv1 : K 0 1 * v 0 - K 0 0 * v 1 = v 1 := by
    have h1 : K 1 0 * v 0 + K 1 1 * v 1 = v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hKv 1
    rw [hK10] at h1
    linear_combination h1 - v 1 * hTrK
  rcases mul_eq_zero.mp hFactor with hPlus | hMinus
  · have hv1 : v 1 = Complex.I * v 0 := sub_eq_zero.mp hPlus
    rw [hv1] at hKv0 hKv1
    have hContra : (2 : ℂ) * v 0 = 0 := by
      linear_combination -hKv0 + Complex.I * hKv1 + (K 0 0 * v 0 + v 0) * Complex.I_mul_I
    exact hv0ne ((mul_eq_zero.mp hContra).resolve_left (by norm_num))
  · have hv1 : v 1 = -Complex.I * v 0 := by linear_combination hMinus
    rw [hv1] at hKv0 hKv1
    have hContra : (2 : ℂ) * v 0 = 0 := by
      linear_combination -hKv0 - Complex.I * hKv1 + (K 0 0 * v 0 + v 0) * Complex.I_mul_I
    exact hv0ne ((mul_eq_zero.mp hContra).resolve_left (by norm_num))

/-- Diagonal phase gauge `θ : Bus B → ℂ` (`∀ m, star (θ m) * θ m = 1`) making `H` real symmetric
on every edge (`∀ u v, h.H u v ≠ 0 → star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u`). -/
private lemma exists_strictB2L_phase_gauge {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx) :
    ∃ θ : Bus B → ℂ,
      (∀ m : Bus B, star (θ m) * θ m = 1) ∧
      (∀ u v : Bus B, h.H u v ≠ 0 →
        star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u) ∧
      (∀ u v : Bus B, h.H u v ≠ 0 →
        star (star (θ u) * h.H u v * θ v) = star (θ u) * h.H u v * θ v) := by
  -- For each component `c`, pick a canonical representative `rep c ∈ compSet c` (using Nonempty).
  -- Set `θ m := 1` if `m = rep (compOf m)`, else `h.H (rep c) m / ‖h.H (rep c) m‖` (when `h.H (rep c) m ≠ 0`).
  have hCompNe (c : GraphComp h.H h.hermitian) : (compSet h.H h.hermitian c).Nonempty := by
    rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨u, v, _, _, huv⟩
    · exact ⟨w, by simp [hw]⟩
    · exact ⟨u, by simp [huv]⟩
  let rep : GraphComp h.H h.hermitian → Bus B := fun c => (hCompNe c).choose
  have hRepMem (c : GraphComp h.H h.hermitian) : rep c ∈ compSet h.H h.hermitian c :=
    (hCompNe c).choose_spec
  let θ : Bus B → ℂ := fun m =>
    let r := rep (compOf h.H h.hermitian m)
    if m = r then 1
    else if h.H r m = 0 then 1
    else ((‖h.H r m‖ : ℝ) : ℂ)⁻¹ * h.H m r
  -- Check `star (θ m) * θ m = 1`:
  have hUnit : ∀ m : Bus B, star (θ m) * θ m = 1 := by
    intro m
    dsimp only [θ]
    set r := rep (compOf h.H h.hermitian m)
    split_ifs with h1 h2
    · simp
    · simp
    · have hSym : h.H m r = star (h.H r m) :=
        (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.hermitian.eq m) r :
          star (h.H r m) = h.H m r).symm
      have hNormPos : (0 : ℝ) < ‖h.H r m‖ := norm_pos_iff.mpr h2
      have hNormNe : ((‖h.H r m‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNormPos.ne'
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hMulNorm : star (h.H m r) * h.H m r = ((‖h.H r m‖ : ℝ) : ℂ) * ((‖h.H r m‖ : ℝ) : ℂ) := by
        rw [hSym, star_star, Complex.star_def]
        have h1 := Complex.mul_conj (h.H r m)
        rw [Complex.normSq_eq_norm_sq] at h1
        rw [h1]; push_cast; ring
      calc (((‖h.H r m‖ : ℝ) : ℂ)⁻¹ * star (h.H m r)) * ((((‖h.H r m‖ : ℝ) : ℂ)⁻¹) * h.H m r)
          = (((‖h.H r m‖ : ℝ) : ℂ)⁻¹ * ((‖h.H r m‖ : ℝ) : ℂ)⁻¹) * (star (h.H m r) * h.H m r) := by ring
        _ = (((‖h.H r m‖ : ℝ) : ℂ)⁻¹ * ((‖h.H r m‖ : ℝ) : ℂ)⁻¹) *
            (((‖h.H r m‖ : ℝ) : ℂ) * ((‖h.H r m‖ : ℝ) : ℂ)) := by rw [hMulNorm]
        _ = 1 := by field_simp [hNormNe]
  -- Check that on any edge `h.H u v ≠ 0`, `star (θ u) * h.H u v * θ v = ((‖h.H u v‖ : ℝ) : ℂ)` (real & symmetric!):
  have hRealEdge : ∀ u v : Bus B, h.H u v ≠ 0 →
      star (θ u) * h.H u v * θ v = ((‖h.H u v‖ : ℝ) : ℂ) := by
    intro u v huv
    have huv_ne : u ≠ v := by rintro rfl; exact huv (h.diagonal_zero u)
    have hSameComp : compOf h.H h.hermitian u = compOf h.H h.hermitian v :=
      (compOf_eq_iff h.H h.hermitian u v).mpr (Relation.ReflTransGen.single ⟨huv_ne, huv⟩)
    set c := compOf h.H h.hermitian u
    have hc_v : compOf h.H h.hermitian v = c := hSameComp.symm
    have huC : u ∈ compSet h.H h.hermitian c := by simp [c, compSet]
    have hvC : v ∈ compSet h.H h.hermitian c := by simp [c, compSet, hSameComp]
    have hrC : rep c ∈ compSet h.H h.hermitian c := hRepMem c
    have hCeq : compSet h.H h.hermitian c = {u, v} := by
      rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨w, hw⟩ | ⟨a, b, hab, _, hCab⟩
      · have h1 : u = w := by simpa [hw] using huC
        have h2 : v = w := by simpa [hw] using hvC
        exact (huv_ne (h1.trans h2.symm)).elim
      · have h1 : u = a ∨ u = b := by simpa [hCab] using huC
        have h2 : v = a ∨ v = b := by simpa [hCab] using hvC
        rw [hCab]
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (huv_ne rfl).elim
        · rfl
        · rw [Finset.pair_comm]
        · exact (huv_ne rfl).elim
    have hr_uv : rep c = u ∨ rep c = v := by simpa [hCeq] using hrC
    have hSym : h.H v u = star (h.H u v) :=
      (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.hermitian.eq v) u :
        star (h.H u v) = h.H v u).symm
    have hHvu : h.H v u ≠ 0 := by rw [hSym]; exact star_ne_zero.mpr huv
    have hNormPos : (0 : ℝ) < ‖h.H u v‖ := norm_pos_iff.mpr huv
    have hNormNe : ((‖h.H u v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNormPos.ne'
    rcases hr_uv with hru | hrv
    · -- `rep c = u`: `θ u = 1`, `θ v = ‖h.H u v‖⁻¹ * h.H v u`!
      have hθu : θ u = 1 := by simp [θ, c, hru]
      have hθv : θ v = ((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * h.H v u := by
        simp [θ, hc_v, hru, huv_ne.symm, huv]
      rw [hθu, hθv, star_one, one_mul, hSym]
      have h1 := Complex.mul_conj (h.H u v)
      rw [Complex.normSq_eq_norm_sq] at h1
      calc h.H u v * (((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * star (h.H u v))
          = ((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * (h.H u v * star (h.H u v)) := by ring
        _ = ((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * (((‖h.H u v‖ : ℝ) : ℂ) ^ 2) := by
            rw [Complex.star_def, h1]; push_cast; rfl
        _ = ((‖h.H u v‖ : ℝ) : ℂ) := by field_simp [hNormNe]
    · -- `rep c = v`: `θ v = 1`, `θ u = ‖h.H v u‖⁻¹ * h.H u v`!
      have hθv : θ v = 1 := by simp [θ, hc_v, hrv]
      have hθu : θ u = ((‖h.H v u‖ : ℝ) : ℂ)⁻¹ * h.H u v := by
        simp [θ, c, hrv, huv_ne, hHvu]
      have hNormSym : ‖h.H v u‖ = ‖h.H u v‖ := by rw [hSym, Complex.star_def, Complex.norm_conj]
      rw [hθu, hθv, hNormSym, mul_one, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have h1 := Complex.mul_conj (h.H u v)
      rw [Complex.normSq_eq_norm_sq] at h1
      calc (((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (h.H u v)) * h.H u v
          = ((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * (h.H u v * (starRingEnd ℂ) (h.H u v)) := by ring
        _ = ((‖h.H u v‖ : ℝ) : ℂ)⁻¹ * (((‖h.H u v‖ : ℝ) : ℂ) ^ 2) := by
            rw [h1]; push_cast; rfl
        _ = ((‖h.H u v‖ : ℝ) : ℂ) := by field_simp [hNormNe]
  refine ⟨θ, hUnit, ?_, ?_⟩
  · intro u v huv
    have hSym : h.H v u = star (h.H u v) :=
      (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.hermitian.eq v) u :
        star (h.H u v) = h.H v u).symm
    have hHvu : h.H v u ≠ 0 := by rw [hSym]; exact star_ne_zero.mpr huv
    rw [hRealEdge u v huv, hRealEdge v u hHvu, hSym, Complex.star_def, Complex.norm_conj]
  · intro u v huv
    rw [hRealEdge u v huv, Complex.star_def, Complex.conj_ofReal]

end Section1ClockAndGauge

/-! ## Section 2: Theorem I — Arbitrary-`|B|` `ZeroCrossOff` → `ZeroOffPhaseA` in `C4_REGIME3_ADV` -/

section Section2ZeroCrossOff

/-- Diagonal unitary gauge conjugation on `Bus B` matrices: `(gaugeM θ M) i j = star (θ i) * M i j * θ j`. -/
private def gaugeM (θ : Bus B → ℂ) (M : CMatrix (Bus B) (Bus B)) : CMatrix (Bus B) (Bus B) :=
  fun i j => star (θ i) * M i j * θ j

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gaugeM_add (θ : Bus B → ℂ) (M N : CMatrix (Bus B) (Bus B)) :
    gaugeM θ (M + N) = gaugeM θ M + gaugeM θ N := by
  ext i j; simp [gaugeM]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gaugeM_sub (θ : Bus B → ℂ) (M N : CMatrix (Bus B) (Bus B)) :
    gaugeM θ (M - N) = gaugeM θ M - gaugeM θ N := by
  ext i j; simp [gaugeM]; ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gaugeM_smul (θ : Bus B → ℂ) (c : ℂ) (M : CMatrix (Bus B) (Bus B)) :
    gaugeM θ (c • M) = c • gaugeM θ M := by
  ext i j; simp [gaugeM]; ring

omit [Fintype B] [Nonempty B] in
private lemma gaugeM_one (θ : Bus B → ℂ) (hθ : ∀ m, star (θ m) * θ m = 1) :
    gaugeM θ (1 : CMatrix (Bus B) (Bus B)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simpa [gaugeM] using hθ i
  · simp [gaugeM, Matrix.one_apply_ne hij]

omit [DecidableEq B] [Nonempty B] in
private lemma gaugeM_mul (θ : Bus B → ℂ) (hθ : ∀ m, star (θ m) * θ m = 1)
    (M N : CMatrix (Bus B) (Bus B)) :
    gaugeM θ (M * N) = gaugeM θ M * gaugeM θ N := by
  ext i j
  simp only [gaugeM, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : θ k * star (θ k) = 1 := by rw [mul_comm, hθ k]
  calc star (θ i) * (M i k * N k j) * θ j
      = star (θ i) * M i k * (θ k * star (θ k)) * N k j * θ j := by rw [hk]; ring
    _ = star (θ i) * M i k * θ k * (star (θ k) * N k j * θ j) := by ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gaugeM_conjTranspose (θ : Bus B → ℂ) (M : CMatrix (Bus B) (Bus B)) :
    gaugeM θ Mᴴ = (gaugeM θ M)ᴴ := by
  ext i j
  simp only [gaugeM, Matrix.conjTranspose_apply, star_mul', star_star]
  ring

private lemma inStrictB2L_off_comp_zero {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx) {A : CMatrix (Bus B) (Bus B)}
    (hL : InStrictB2L h.H A) {i j : Bus B}
    (hNeComp : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
    A i j = 0 := by
  rcases hL with ⟨d, c, rfl⟩
  have hij : i ≠ j := fun hEq => hNeComp (congrArg _ hEq)
  have hHij : h.H i j = 0 := by
    by_contra hnz
    exact hNeComp ((compOf_eq_iff h.H h.hermitian i j).mpr (Relation.ReflTransGen.single ⟨hij, hnz⟩))
  simp [Matrix.diagonal_apply_ne _ hij, hHij]

private lemma gaugeM_inStrictB2L_transpose {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx) (θ : Bus B → ℂ)
    (hSymH : ∀ u v : Bus B, h.H u v ≠ 0 →
      star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u)
    {A : CMatrix (Bus B) (Bus B)} (hL : InStrictB2L h.H A) :
    (gaugeM θ A)ᵀ = gaugeM θ A := by
  rcases hL with ⟨d, c, rfl⟩
  ext i j
  simp only [Matrix.transpose_apply, gaugeM, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, zero_add]
    by_cases hH : h.H j i = 0
    · have hH' : h.H i j = 0 := by
        have hS : star (h.H j i) = h.H i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.hermitian.eq i) j
        rw [← hS, hH, star_zero]
      simp [hH, hH']
    · have hEq := hSymH j i hH
      calc star (θ j) * (c * h.H j i) * θ i = c * (star (θ j) * h.H j i * θ i) := by ring
        _ = c * (star (θ i) * h.H i j * θ j) := by rw [hEq]
        _ = star (θ i) * (c * h.H i j) * θ j := by ring

/-- Heisenberg mediator blocks of `M_g(O) := gᴴ * (O ⊗ₖ 1) * g`. -/
private def mgMat (g : SiteGate B) (O : QMat) : SiteGate B :=
  gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g

private def Sg (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  (1 / 2 : ℂ) • (gBlk (mgMat g O) 0 0 + gBlk (mgMat g O) 1 1)

private def Δg (g : SiteGate B) (O : QMat) : CMatrix (Bus B) (Bus B) :=
  (1 / 2 : ℂ) • (gBlk (mgMat g O) 0 0 - gBlk (mgMat g O) 1 1)

omit [Nonempty B] in
private lemma mgMat_one (g : SiteGate B) (hgU : gᴴ * g = 1) :
    mgMat g (1 : QMat) = 1 := by
  simp only [mgMat]
  have h1 : (1 : QMat) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) = 1 := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a1 = a2 <;> by_cases hm : m1 = m2 <;> simp [ha, hm]
  rw [h1, Matrix.mul_one, hgU]

omit [Nonempty B] in
private lemma mgMat_mul (g : SiteGate B) (hgR : g * gᴴ = 1) (O₁ O₂ : QMat) :
    mgMat g (O₁ * O₂) = mgMat g O₁ * mgMat g O₂ := by
  simp only [mgMat]
  have hK : (O₁ * O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
      (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hK]
  calc gᴴ * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * g
      = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (1 : SiteGate B) *
          (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * (g * gᴴ) *
          (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g := by rw [hgR]
    _ = (gᴴ * (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) *
          (gᴴ * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) := by simp only [Matrix.mul_assoc]

omit [Nonempty B] in
private lemma mgMat_add (g : SiteGate B) (O₁ O₂ : QMat) :
    mgMat g (O₁ + O₂) = mgMat g O₁ + mgMat g O₂ := by
  simp only [mgMat]
  have hK : (O₁ + O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
      (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) + (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
  rw [hK, Matrix.mul_add, Matrix.add_mul]

omit [Nonempty B] in
private lemma mgMat_smul (g : SiteGate B) (c : ℂ) (O : QMat) :
    mgMat g (c • O) = c • mgMat g O := by
  simp only [mgMat]
  have hK : (c • O) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
      c • (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩; simp [Matrix.kroneckerMap_apply]; ring
  rw [hK, Matrix.mul_smul, Matrix.smul_mul]

omit [Nonempty B] in
private lemma mgMat_conjTranspose (g : SiteGate B) (O : QMat) :
    (mgMat g O)ᴴ = mgMat g Oᴴ := by
  simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hK : (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))ᴴ = Oᴴ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) := by
    ext ⟨a1, m1⟩ ⟨a2, m2⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    by_cases hm : m1 = m2
    · subst hm; simp
    · simp [Matrix.one_apply_ne hm, Matrix.one_apply_ne (Ne.symm hm)]
  rw [hK]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gBlk_add (M N : SiteGate B) (a b : Qubit) :
    gBlk (M + N) a b = gBlk M a b + gBlk N a b := rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gBlk_smul (c : ℂ) (M : SiteGate B) (a b : Qubit) :
    gBlk (c • M) a b = c • gBlk M a b := rfl

omit [DecidableEq B] [Nonempty B] in
private lemma gBlk_mul (M N : SiteGate B) (a b : Qubit) :
    gBlk (M * N) a b = gBlk M a 0 * gBlk N 0 b + gBlk M a 1 * gBlk N 1 b := by
  ext i j
  simp only [gBlk, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma gBlk_conjTranspose (M : SiteGate B) (a b : Qubit) :
    (gBlk M a b)ᴴ = gBlk Mᴴ b a := by
  ext i j; rfl

omit [Nonempty B] in
private lemma Sg_one (g : SiteGate B) (hgU : gᴴ * g = 1) :
    Sg g (1 : QMat) = 1 := by
  simp only [Sg, mgMat_one g hgU]
  ext i j
  simp only [gBlk, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq,
    true_and]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]

omit [Nonempty B] in
private lemma Δg_one (g : SiteGate B) (hgU : gᴴ * g = 1) :
    Δg g (1 : QMat) = 0 := by
  simp only [Δg, mgMat_one g hgU]
  ext i j
  simp only [gBlk, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, Prod.mk.injEq, true_and, sub_self, mul_zero]

omit [Nonempty B] in
private lemma Sg_add (g : SiteGate B) (O₁ O₂ : QMat) :
    Sg g (O₁ + O₂) = Sg g O₁ + Sg g O₂ := by
  simp only [Sg, mgMat_add, gBlk_add]; ext i j; simp; ring

omit [Nonempty B] in
private lemma Δg_add (g : SiteGate B) (O₁ O₂ : QMat) :
    Δg g (O₁ + O₂) = Δg g O₁ + Δg g O₂ := by
  simp only [Δg, mgMat_add, gBlk_add]; ext i j; simp; ring

omit [Nonempty B] in
private lemma Sg_smul (g : SiteGate B) (c : ℂ) (O : QMat) :
    Sg g (c • O) = c • Sg g O := by
  simp only [Sg, mgMat_smul, gBlk_smul]; ext i j; simp; ring

omit [Nonempty B] in
private lemma Δg_smul (g : SiteGate B) (c : ℂ) (O : QMat) :
    Δg g (c • O) = c • Δg g O := by
  simp only [Δg, mgMat_smul, gBlk_smul]; ext i j; simp; ring

omit [Nonempty B] in
private lemma Sg_conjTranspose (g : SiteGate B) (O : QMat) :
    (Sg g O)ᴴ = Sg g Oᴴ := by
  simp only [Sg, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, gBlk_conjTranspose,
    mgMat_conjTranspose]
  ext i j; simp

omit [Nonempty B] in
private lemma Δg_conjTranspose (g : SiteGate B) (O : QMat) :
    (Δg g O)ᴴ = Δg g Oᴴ := by
  simp only [Δg, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, gBlk_conjTranspose,
    mgMat_conjTranspose]
  ext i j; simp

/-- **Lemma Z1:** For EVERY `localLiftA g ∈ ctx.G` and EVERY `O : QMat`, the mediator matrices
`Sg g O`, `gBlk (mgMat g O) 0 1`, and `gBlk (mgMat g O) 1 0` all lie in `InStrictB2L h.H`. -/
private lemma c4_S_M01_M10_in_strictB2L (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (O : QMat) :
    InStrictB2L h.H (Sg g O) ∧
    InStrictB2L h.H (gBlk (mgMat g O) 0 1) ∧
    InStrictB2L h.H (gBlk (mgMat g O) 1 0) := by
  -- For any `QA` with `QA 0 0 = QA 1 1`, there exists `OB` with `sliceA_r3 ctx.ω.matrix OB = QA`,
  -- so for every `X ∈ ker_T`, `Tr(A_QA * X) = 0` where `(A_QA) i j = Tr(siteBlock(mgMat g O) i j * QA)`!
  have hAnnQA (QA : QMat) (hQA : QA 0 0 = QA 1 1) :
      InStrictB2L h.H (fun i j => (siteBlock (mgMat g O) i j * QA).trace) := by
    obtain ⟨OB, hOB⟩ := (h.sliceA QA).mpr hQA
    apply mem_L_complex_of_ann_kern h.H h.diagonal_zero h.nonzero
    intro X hXdiag hXtr
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hXdiag, hXtr⟩
    have hPtr0 : partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) = 0 :=
      (ctx.hAnn (localLiftA g) hg X hXker).1
    have hTr0 : ((O ⊗ₖ OB) *
        partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)).trace = 0 := by
      rw [hPtr0, Matrix.mul_zero, Matrix.trace_zero]
    -- Expand `X = ∑ j i, X j i • Matrix.single j i 1` and apply `trace_liftA_single_eq_siteBlock_sliceA`:
    have hXdecomp : X = ∑ j : Bus B, ∑ i : Bus B, X j i • Matrix.single j i (1 : ℂ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro i _ his; simp [his]
        · intro h; exact (h (Finset.mem_univ s)).elim
      · intro j _ hjr
        exact Finset.sum_eq_zero fun i _ => by simp [hjr]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hExpand :
        ((O ⊗ₖ OB) *
          partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ)).trace =
        ∑ j : Bus B, ∑ i : Bus B, X j i *
          (siteBlock (mgMat g O) i j * QA).trace := by
      have hKsum : ctx.ω.matrix ⊗ₖ X =
          ∑ j : Bus B, ∑ i : Bus B, X j i • (ctx.ω.matrix ⊗ₖ Matrix.single j i (1 : ℂ)) := by
        conv_lhs => rw [hXdecomp]
        ext ⟨p1, m1⟩ ⟨p2, m2⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hKsum]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hPtrLin : ∀ (f : Bus B → Gate (Bus B)),
          partialTraceRight (∑ k : Bus B, f k) = ∑ k : Bus B, partialTraceRight (f k) := by
        intro f; ext p q
        simp only [partialTraceRight, Matrix.sum_apply]
        rw [Finset.sum_comm]
      have hPtrSmul : ∀ (c : ℂ) (N : Gate (Bus B)),
          partialTraceRight (c • N) = c • partialTraceRight N := by
        intro c N; ext p q
        simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      simp_rw [hPtrLin, hPtrSmul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [trace_liftA_single_eq_siteBlock_sliceA ctx.ω.matrix g O OB j i]
      have hOB' : sliceA_r3 ctx.ω.matrix OB = QA := hOB
      rw [hOB']
      rfl
    rw [hExpand] at hTr0
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simpa only [mul_comm] using hTr0
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hAnnQA (1 : QMat) rfl
    have hEq : Sg g O = (1 / 2 : ℂ) • (fun i j => (siteBlock (mgMat g O) i j * (1 : QMat)).trace) := by
      ext i j
      simp [Sg, gBlk, siteBlock, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    rw [hEq]; exact inStrictB2L_smul (1 / 2 : ℂ) h1
  · have h1 := hAnnQA (Matrix.single 1 0 (1 : ℂ)) (by simp)
    have hEq : gBlk (mgMat g O) 0 1 = (fun i j => (siteBlock (mgMat g O) i j * Matrix.single 1 0 (1 : ℂ)).trace) := by
      ext i j
      simp [gBlk, siteBlock, Matrix.trace_mul_single]
    rw [hEq]; exact h1
  · have h1 := hAnnQA (Matrix.single 0 1 (1 : ℂ)) (by simp)
    have hEq : gBlk (mgMat g O) 1 0 = (fun i j => (siteBlock (mgMat g O) i j * Matrix.single 0 1 (1 : ℂ)).trace) := by
      ext i j
      simp [gBlk, siteBlock, Matrix.trace_mul_single]
    rw [hEq]; exact h1

/-- **Cross-component multiplication identity for `Δg`:** for `C₁ ≠ C₂`, `B` and `C` cross-terms vanish
and `S` is component-block-diagonal, so `Δg g (O₁ * O₂) i j = ∑_{k ∈ C₁} Sg g O₁ i k * Δg g O₂ k j +
∑_{k ∈ C₂} Δg g O₁ i k * Sg g O₂ k j`! -/
private lemma c4_delta_mul_cross_comp (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgR : g * gᴴ = 1)
    (O₁ O₂ : QMat) {i j : Bus B}
    (hNe : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
    Δg g (O₁ * O₂) i j =
      (Sg g O₁ * Δg g O₂ + Δg g O₁ * Sg g O₂) i j := by
  have hL₁ := c4_S_M01_M10_in_strictB2L ctx h g hg O₁
  have hL₂ := c4_S_M01_M10_in_strictB2L ctx h g hg O₂
  have h00 : gBlk (mgMat g (O₁ * O₂)) 0 0 i j =
      (gBlk (mgMat g O₁) 0 0 * gBlk (mgMat g O₂) 0 0) i j +
      (gBlk (mgMat g O₁) 0 1 * gBlk (mgMat g O₂) 1 0) i j := by
    rw [mgMat_mul g hgR, gBlk_mul, Matrix.add_apply]
  have h11 : gBlk (mgMat g (O₁ * O₂)) 1 1 i j =
      (gBlk (mgMat g O₁) 1 0 * gBlk (mgMat g O₂) 0 1) i j +
      (gBlk (mgMat g O₁) 1 1 * gBlk (mgMat g O₂) 1 1) i j := by
    rw [mgMat_mul g hgR, gBlk_mul, Matrix.add_apply]
  -- Off-diagonal blocks `B * C` and `C * B` vanish on `(i, j)` since `compOf i ≠ compOf j`:
  have hBC0 : (gBlk (mgMat g O₁) 0 1 * gBlk (mgMat g O₂) 1 0) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : compOf h.H h.hermitian i = compOf h.H h.hermitian k
    · have hkj : compOf h.H h.hermitian k ≠ compOf h.H h.hermitian j := fun hEq => hNe (hk.trans hEq)
      rw [inStrictB2L_off_comp_zero h hL₂.2.2 hkj, mul_zero]
    · rw [inStrictB2L_off_comp_zero h hL₁.2.1 hk, zero_mul]
  have hCB0 : (gBlk (mgMat g O₁) 1 0 * gBlk (mgMat g O₂) 0 1) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : compOf h.H h.hermitian i = compOf h.H h.hermitian k
    · have hkj : compOf h.H h.hermitian k ≠ compOf h.H h.hermitian j := fun hEq => hNe (hk.trans hEq)
      rw [inStrictB2L_off_comp_zero h hL₂.2.1 hkj, mul_zero]
    · rw [inStrictB2L_off_comp_zero h hL₁.2.2 hk, zero_mul]
  -- Now `(1/2) * (M00_1 * M00_2 - M11_1 * M11_2) = Sg_1 * Δg_2 + Δg_1 * Sg_2` entrywise!
  have hAlg : (1 / 2 : ℂ) * ((gBlk (mgMat g O₁) 0 0 * gBlk (mgMat g O₂) 0 0) i j -
      (gBlk (mgMat g O₁) 1 1 * gBlk (mgMat g O₂) 1 1) i j) =
      (Sg g O₁ * Δg g O₂ + Δg g O₁ * Sg g O₂) i j := by
    simp only [Sg, Δg, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [Δg, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [h00, h11, hBC0, hCB0, add_zero, zero_add]
  exact hAlg

/-- **Lemma Z3 (`n = ± z` Locking, ZERO Clocks):**
If `localLiftA g ∈ ctx.G` maps `|a>_A ⊗ |α> ↦ |v>_A ⊗ |p_a>` for a nonzero bus vector `α` and a
qubit vector `v : Qubit → ℂ`, then `v 0 = 0 ∨ v 1 = 0`!
Uses ONLY `S_{gᴴ}, B_{gᴴ}, C_{gᴴ} ∈ InStrictB2L h.H` + phase gauge `θ` + `sym2_K_L_eig_nilpotent_zero`. -/
private lemma c4_lemma_Z3_n_eq_pm_z (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgR : g * gᴴ = 1)
    (v : Qubit → ℂ) (p0 p1 : Bus B → ℂ)
    (hp0_ne : p0 ≠ 0)
    (hMap0 : ∀ r m, (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * p0 x.2)) (r, m) =
      if r = 0 then (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * p0 x.2)) (0, m) else 0)
    (hMap1 : ∀ r m, (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * p1 x.2)) (r, m) =
      if r = 1 then (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * p0 x.2)) (0, m) else 0) :
    v 0 = 0 ∨ v 1 = 0 := by
  by_contra hBoth
  push_neg at hBoth
  rcases hBoth with ⟨hv0, hv1⟩
  have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
    have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [Matrix.conjTranspose_apply, localLiftA_apply]
      by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    rw [← hAdj]; exact ctx.hG_adj _ hg
  let vp0 : Qubit × Bus B → ℂ := fun x => v x.1 * p0 x.2
  let vp1 : Qubit × Bus B → ℂ := fun x => v x.1 * p1 x.2
  let α : Bus B → ℂ := fun m => (gᴴ *ᵥ vp0) (0, m)
  have hN_apply (O : QMat) (q : Qubit) (x : Qubit × Bus B → ℂ)
      (hx : ∀ r m, (gᴴ *ᵥ x) (r, m) = if r = q then α m else 0) :
      mgMat gᴴ O *ᵥ x = g *ᵥ (fun y => O y.1 q * α y.2) := by
    have hM : mgMat gᴴ O = g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ := by
      simp [mgMat]
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext ⟨r, m⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single m]
      · simp [hx q m, Matrix.kroneckerMap_apply]
      · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm)]
      · intro h; exact (h (Finset.mem_univ m)).elim
    · intro a _ haq
      exact Finset.sum_eq_zero fun k _ => by simp [hx a k, haq]
    · intro h; exact (h (Finset.mem_univ q)).elim
  have hgp0 : g *ᵥ (fun y : Qubit × Bus B => if y.1 = 0 then α y.2 else 0) = vp0 := by
    have hEq : (fun y : Qubit × Bus B => if y.1 = 0 then α y.2 else 0) = gᴴ *ᵥ vp0 := by
      ext ⟨r, m⟩; exact (hMap0 r m).symm
    rw [hEq, Matrix.mulVec_mulVec, hgR, Matrix.one_mulVec]
  have hgp1 : g *ᵥ (fun y : Qubit × Bus B => if y.1 = 1 then α y.2 else 0) = vp1 := by
    have hEq : (fun y : Qubit × Bus B => if y.1 = 1 then α y.2 else 0) = gᴴ *ᵥ vp1 := by
      ext ⟨r, m⟩; exact (hMap1 r m).symm
    rw [hEq, Matrix.mulVec_mulVec, hgR, Matrix.one_mulVec]
  have hNZ0 : mgMat gᴴ pauliZ *ᵥ vp0 = vp0 := by
    rw [hN_apply pauliZ 0 vp0 hMap0]
    convert hgp0 using 2; ext ⟨r, m⟩; fin_cases r <;> simp [pauliZ]
  have hNZ1 : mgMat gᴴ pauliZ *ᵥ vp1 = -vp1 := by
    rw [hN_apply pauliZ 1 vp1 hMap1]
    have hVec : (fun y : Qubit × Bus B => pauliZ y.1 1 * α y.2) =
        -(fun y : Qubit × Bus B => if y.1 = 1 then α y.2 else 0) := by
      ext ⟨r, m⟩; fin_cases r <;> simp [pauliZ]
    rw [hVec, Matrix.mulVec_neg, hgp1]
  let E01 : QMat := Matrix.single 0 1 (1 : ℂ)
  have hNE1 : mgMat gᴴ E01 *ᵥ vp1 = vp0 := by
    rw [hN_apply E01 1 vp1 hMap1]
    convert hgp0 using 2; ext ⟨r, m⟩; fin_cases r <;> simp [E01]
  have hNE0 : mgMat gᴴ E01 *ᵥ vp0 = 0 := by
    rw [hN_apply E01 0 vp0 hMap0]
    have hVec : (fun y : Qubit × Bus B => E01 y.1 0 * α y.2) = 0 := by
      ext ⟨r, m⟩; fin_cases r <;> simp [E01]
    rw [hVec, Matrix.mulVec_zero]
  let elimOp (O : QMat) : CMatrix (Bus B) (Bus B) :=
    Sg gᴴ O + ((1 / 2 : ℂ) * (v 1 / v 0)) • gBlk (mgMat gᴴ O) 0 1 +
      ((1 / 2 : ℂ) * (v 0 / v 1)) • gBlk (mgMat gᴴ O) 1 0
  have hElim_inL (O : QMat) : InStrictB2L h.H (elimOp O) := by
    have hL := c4_S_M01_M10_in_strictB2L ctx h gᴴ hgH_mem O
    exact inStrictB2L_add (inStrictB2L_add hL.1 (inStrictB2L_smul _ hL.2.1))
      (inStrictB2L_smul _ hL.2.2)
  have hElim_apply (O : QMat) (p q : Bus B → ℂ)
      (hEq : mgMat gᴴ O *ᵥ (fun x => v x.1 * p x.2) = fun x => v x.1 * q x.2) :
      elimOp O *ᵥ p = q := by
    ext m
    have h0 := congrFun hEq (0, m)
    have h1 := congrFun hEq (1, m)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h0 h1
    have h0' : (gBlk (mgMat gᴴ O) 0 0 *ᵥ p) m + (v 1 / v 0) * (gBlk (mgMat gᴴ O) 0 1 *ᵥ p) m = q m := by
      simp only [Matrix.mulVec, dotProduct, gBlk]
      have : v 0 * (∑ x : Bus B, mgMat gᴴ O (0, m) (0, x) * p x) +
          v 1 * (∑ x : Bus B, mgMat gᴴ O (0, m) (1, x) * p x) = v 0 * q m := by
        simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h0
      field_simp [hv0]
      linear_combination this
    have h1' : (v 0 / v 1) * (gBlk (mgMat gᴴ O) 1 0 *ᵥ p) m + (gBlk (mgMat gᴴ O) 1 1 *ᵥ p) m = q m := by
      simp only [Matrix.mulVec, dotProduct, gBlk]
      have : v 0 * (∑ x : Bus B, mgMat gᴴ O (1, m) (0, x) * p x) +
          v 1 * (∑ x : Bus B, mgMat gᴴ O (1, m) (1, x) * p x) = v 1 * q m := by
        simpa [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h1
      field_simp [hv1]
      linear_combination this
    simp only [elimOp, Sg, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (h0' + h1') / 2
  have hKp0 : elimOp pauliZ *ᵥ p0 = p0 := hElim_apply pauliZ p0 p0 hNZ0
  have hKp1 : elimOp pauliZ *ᵥ p1 = -p1 := hElim_apply pauliZ p1 (-p1) (by simpa [vp1] using hNZ1)
  have hLp1 : elimOp E01 *ᵥ p1 = p0 := hElim_apply E01 p1 p0 hNE1
  have hLp0 : elimOp E01 *ᵥ p0 = 0 := hElim_apply E01 p0 0 (by simpa [vp0] using hNE0)
  -- Apply diagonal phase gauge `θ` so `K_g := gaugeM θ (elimOp Z)` and `L_g := gaugeM θ (elimOp E01)`
  -- are symmetric and component-block-diagonal!
  obtain ⟨θ, hθUnit, hθSym, _⟩ := exists_strictB2L_phase_gauge h
  let Kg := gaugeM θ (elimOp pauliZ)
  let Lg := gaugeM θ (elimOp E01)
  let p0g : Bus B → ℂ := fun m => star (θ m) * p0 m
  let p1g : Bus B → ℂ := fun m => star (θ m) * p1 m
  have hGaugeVec (M : CMatrix (Bus B) (Bus B)) (x y : Bus B → ℂ) (hxy : M *ᵥ x = y) :
      gaugeM θ M *ᵥ (fun m => star (θ m) * x m) = fun m => star (θ m) * y m := by
    ext i
    simp only [Matrix.mulVec, dotProduct, gaugeM]
    have hRow := congrFun hxy i
    simp only [Matrix.mulVec, dotProduct] at hRow
    calc ∑ j, star (θ i) * M i j * θ j * (star (θ j) * x j)
        = star (θ i) * ∑ j, M i j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : θ j * star (θ j) = 1 := by rw [mul_comm, hθUnit j]
          calc star (θ i) * M i j * θ j * (star (θ j) * x j)
              = star (θ i) * M i j * (θ j * star (θ j)) * x j := by ring
            _ = star (θ i) * (M i j * x j) := by rw [hj, mul_one]; ring
      _ = star (θ i) * y i := by rw [hRow]
  have hKgp0 : Kg *ᵥ p0g = p0g := hGaugeVec _ p0 p0 hKp0
  have hKgp1 : Kg *ᵥ p1g = -p1g := by
    have := hGaugeVec _ p1 (-p1) hKp1
    simpa [p1g, Pi.neg_apply, mul_neg] using this
  have hLgp1 : Lg *ᵥ p1g = p0g := hGaugeVec _ p1 p0 hLp1
  have hLgp0 : Lg *ᵥ p0g = 0 := by
    have := hGaugeVec _ p0 0 hLp0
    simpa [p0g] using this
  have hKgT : Kgᵀ = Kg := gaugeM_inStrictB2L_transpose h θ hθSym (hElim_inL pauliZ)
  have hLgT : Lgᵀ = Lg := gaugeM_inStrictB2L_transpose h θ hθSym (hElim_inL E01)
  have hKgBlock (i j : Bus B) (hne : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
      Kg i j = 0 := by
    simp [Kg, gaugeM, inStrictB2L_off_comp_zero h (hElim_inL pauliZ) hne]
  have hLgBlock (i j : Bus B) (hne : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j) :
      Lg i j = 0 := by
    simp [Lg, gaugeM, inStrictB2L_off_comp_zero h (hElim_inL E01) hne]
  -- Pick `m0` with `p0 m0 ≠ 0` and restrict `Kg, Lg, p0g, p1g` to `c := compOf m0` (`|c| ∈ {1, 2}`)!
  have hm0_ex : ∃ m0 : Bus B, p0g m0 ≠ 0 := by
    by_contra hAll; push_neg at hAll
    apply hp0_ne; ext m
    have h1 := hAll m
    have hθne : star (θ m) ≠ 0 := fun h0 => by
      have := hθUnit m; rw [h0, zero_mul] at this; exact zero_ne_one this
    exact (mul_eq_zero.mp h1).resolve_left hθne
  obtain ⟨m0, hm0⟩ := hm0_ex
  set c := compOf h.H h.hermitian m0
  rcases small_component_vertices h.H h.hermitian c (h.small c) with ⟨u, hu⟩ | ⟨u, w, huw, _, hCuw⟩
  · -- `|c| = 1`: `Kg u u * p0g u = p0g u`, `Lg u u * p0g u = 0`, `Lg u u * p1g u = p0g u` ⇒ `p0g u = 0`!
    have hm0u : m0 = u := by
      have : m0 ∈ compSet h.H h.hermitian c := by simp [c, compSet]
      simpa [hu] using this
    subst hm0u
    have hLg_u (x y : Bus B → ℂ) (hxy : Lg *ᵥ x = y) : Lg m0 m0 * x m0 = y m0 := by
      have hR := congrFun hxy m0
      simp only [Matrix.mulVec, dotProduct] at hR
      rw [Finset.sum_eq_single m0] at hR
      · exact hR
      · intro k _ hkm0
        have hne : compOf h.H h.hermitian m0 ≠ compOf h.H h.hermitian k := by
          intro hEq
          have hkC : k ∈ compSet h.H h.hermitian c := by simp [c, compSet, hEq.symm]
          exact hkm0 (by simpa [hu] using hkC)
        rw [hLgBlock m0 k hne, zero_mul]
      · intro h; exact (h (Finset.mem_univ m0)).elim
    have h0 := hLg_u p0g 0 hLgp0
    have h1 := hLg_u p1g p0g hLgp1
    have hLuu : Lg m0 m0 = 0 := (mul_eq_zero.mp h0).resolve_right hm0
    rw [hLuu, zero_mul] at h1
    exact hm0 h1.symm
  · -- `|c| = 2`: `{u, w}`, apply `sym2_K_L_eig_nilpotent_zero`!
    let idx : Qubit → Bus B := fun q => if q = 0 then u else w
    have hIdxMem (q : Qubit) : compOf h.H h.hermitian (idx q) = c := by
      have : idx q ∈ compSet h.H h.hermitian c := by
        rw [hCuw]; fin_cases q <;> simp [idx]
      exact (Finset.mem_filter.mp this).2
    have hSumComp (M : CMatrix (Bus B) (Bus B))
        (hMB : ∀ i j, compOf h.H h.hermitian i ≠ compOf h.H h.hermitian j → M i j = 0)
        (x y : Bus B → ℂ) (hxy : M *ᵥ x = y) :
        (Matrix.of fun a b : Qubit => M (idx a) (idx b)) *ᵥ (fun b => x (idx b)) =
        (fun a => y (idx a)) := by
      ext a
      have hR := congrFun hxy (idx a)
      simp only [Matrix.mulVec, dotProduct] at hR ⊢
      rw [← hR]
      have hFilt : ∑ k : Bus B, M (idx a) k * x k =
          ∑ k ∈ ({u, w} : Finset (Bus B)), M (idx a) k * x k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hne : compOf h.H h.hermitian (idx a) ≠ compOf h.H h.hermitian k := by
          intro hEq
          have hkC : k ∈ compSet h.H h.hermitian c := by
            simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hEq.symm.trans (hIdxMem a)
          rw [hCuw] at hkC; exact hk hkC
        rw [hMB (idx a) k hne, zero_mul]
      rw [hFilt, Finset.sum_pair huw, Fin.sum_univ_two]
      simp [idx]
    let K2 : QMat := Matrix.of fun a b : Qubit => Kg (idx a) (idx b)
    let L2 : QMat := Matrix.of fun a b : Qubit => Lg (idx a) (idx b)
    have hK2T : K2ᵀ = K2 := by
      ext a b; simpa [K2, Matrix.transpose_apply] using congrFun (congrFun hKgT (idx a)) (idx b)
    have hL2T : L2ᵀ = L2 := by
      ext a b; simpa [L2, Matrix.transpose_apply] using congrFun (congrFun hLgT (idx a)) (idx b)
    have hv0_eq := sym2_K_L_eig_nilpotent_zero K2 L2 (fun b => p0g (idx b)) (fun b => p1g (idx b))
      hK2T hL2T
      (hSumComp Kg hKgBlock p0g p0g hKgp0)
      (hSumComp Kg hKgBlock p1g (-p1g) hKgp1)
      (hSumComp Lg hLgBlock p1g p0g hLgp1)
      (hSumComp Lg hLgBlock p0g 0 hLgp0)
    have hm0_in : m0 = u ∨ m0 = w := by
      have : m0 ∈ compSet h.H h.hermitian c := by simp [c, compSet]
      simpa [hCuw] using this
    rcases hm0_in with rfl | rfl
    · exact hm0 (by simpa [idx] using congrFun hv0_eq 0)
    · exact hm0 (by simpa [idx] using congrFun hv0_eq 1)

/-- Elementary `2×2` simultaneous real-orthogonal diagonalization of three commuting real symmetric
matrices `A₁, A₂, A₃ : QMat`. -/
private lemma mat2_real_symm_comm_diag (A₁ A₂ A₃ : QMat)
    (hH₁ : A₁ᴴ = A₁) (hT₁ : A₁ᵀ = A₁)
    (hH₂ : A₂ᴴ = A₂) (hT₂ : A₂ᵀ = A₂)
    (hH₃ : A₃ᴴ = A₃) (hT₃ : A₃ᵀ = A₃)
    (hC12 : A₁ * A₂ = A₂ * A₁) (hC13 : A₁ * A₃ = A₃ * A₁) (hC23 : A₂ * A₃ = A₃ * A₂) :
    ∃ O : QMat, Oᴴ * O = 1 ∧ O * Oᴴ = 1 ∧
      (∀ i j, star (O i j) = O i j) ∧
      (Oᴴ * A₁ * O) 0 1 = 0 ∧ (Oᴴ * A₁ * O) 1 0 = 0 ∧
      (Oᴴ * A₂ * O) 0 1 = 0 ∧ (Oᴴ * A₂ * O) 1 0 = 0 ∧
      (Oᴴ * A₃ * O) 0 1 = 0 ∧ (Oᴴ * A₃ * O) 1 0 = 0 := by
  -- Helper: any single real symmetric matrix `A` with `A 0 1 ≠ 0` has a real orthogonal eigenbasis `O`
  -- with DISTINCT diagonal entries `(Oᴴ * A * O) 0 0 ≠ (Oᴴ * A * O) 1 1`!
  have hDiagOne (A : QMat) (hHA : Aᴴ = A) (hTA : Aᵀ = A) (hbNe : A 0 1 ≠ 0) :
      ∃ O : QMat, Oᴴ * O = 1 ∧ O * Oᴴ = 1 ∧ (∀ i j, star (O i j) = O i j) ∧
        (Oᴴ * A * O) 0 1 = 0 ∧ (Oᴴ * A * O) 1 0 = 0 ∧
        (Oᴴ * A * O) 0 0 ≠ (Oᴴ * A * O) 1 1 := by
    have hReal (i j : Qubit) : ((A i j).re : ℂ) = A i j := by
      have h1 : star (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHA i) j
      have h2 : A j i = A i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hTA i) j
      rw [h2] at h1
      apply Complex.ext
      · simp
      · have him := congrArg Complex.im h1
        simp only [Complex.star_def, Complex.conj_im] at him
        simp; linarith
    have hSym : A 1 0 = A 0 1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hTA 0) 1
    let a : ℝ := (A 0 0).re
    let b : ℝ := (A 0 1).re
    let d : ℝ := (A 1 1).re
    have haC : (a : ℂ) = A 0 0 := hReal 0 0
    have hbC : (b : ℂ) = A 0 1 := hReal 0 1
    have hdC : (d : ℂ) = A 1 1 := hReal 1 1
    have hbRne : b ≠ 0 := fun h0 => hbNe (by rw [← hbC, h0, Complex.ofReal_zero])
    let r : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    have hrPos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hrSq : r ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
    let x : ℝ := 2 * b
    let y : ℝ := (d - a) + r
    have hxyPos : 0 < x ^ 2 + y ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      linarith
    let n : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
    have hnPos : 0 < n := Real.sqrt_pos.mpr hxyPos
    have hnSq : n ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxyPos.le
    let c : ℝ := x / n
    let s : ℝ := y / n
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]
      have hnNe : n ≠ 0 := hnPos.ne'
      field_simp [hnNe]
      linarith [hnSq]
    let O : QMat := !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]
    have hOReal : ∀ i j, star (O i j) = O i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [O]
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hOL : Oᴴ * O = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [O, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      · linear_combination hcsC
      · ring
      · ring
      · linear_combination hcsC
    have hOR : O * Oᴴ = 1 := mul_eq_one_comm.mp hOL
    have hOffR : b * (c ^ 2 - s ^ 2) + (d - a) * (c * s) = 0 := by
      dsimp only [c, s]
      have hnNe : n ≠ 0 := hnPos.ne'
      field_simp [hnNe]
      dsimp only [x, y]
      have hAlg : b * ((2 * b) ^ 2 - (d - a + r) ^ 2) + 2 * b * (d - a + r) * (d - a) =
          b * ((a - d) ^ 2 + 4 * b ^ 2 - r ^ 2) := by ring
      rw [hAlg, hrSq, sub_self, mul_zero]; ring
    have hOffC : (b : ℂ) * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) + ((d : ℂ) - (a : ℂ)) * ((c : ℂ) * (s : ℂ)) = 0 := by
      exact_mod_cast hOffR
    have h01 : (Oᴴ * A * O) 0 1 = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, O, hSym,
        ← haC, ← hbC, ← hdC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal]
      linear_combination hOffC
    have h10 : (Oᴴ * A * O) 1 0 = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, O, hSym,
        ← haC, ← hbC, ← hdC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal, map_neg]
      linear_combination hOffC
    have hDiffNe : (Oᴴ * A * O) 0 0 ≠ (Oᴴ * A * O) 1 1 := by
      intro hEq
      have hDet : (Oᴴ * A * O) 0 0 - (Oᴴ * A * O) 1 1 = 0 := sub_eq_zero.mpr hEq
      have hExpr : (Oᴴ * A * O) 0 0 - (Oᴴ * A * O) 1 1 =
          ((a - d) * (c ^ 2 - s ^ 2) + 4 * b * c * s : ℝ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, O, hSym,
          ← haC, ← hbC, ← hdC, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.star_def, Complex.conj_ofReal, map_neg]
        push_cast; ring
      rw [hExpr] at hDet
      have hR0 : (a - d) * (c ^ 2 - s ^ 2) + 4 * b * c * s = 0 := by exact_mod_cast hDet
      have hSq : ((a - d) * (c ^ 2 - s ^ 2) + 4 * b * c * s) ^ 2 +
          4 * (b * (c ^ 2 - s ^ 2) + (d - a) * (c * s)) ^ 2 =
          ((a - d) ^ 2 + 4 * b ^ 2) * (c ^ 2 + s ^ 2) ^ 2 := by ring
      rw [hR0, hOffR, hcs] at hSq
      nlinarith [hrPos, hrSq]
    exact ⟨O, hOL, hOR, hOReal, h01, h10, hDiffNe⟩
  -- Helper: if `Oᴴ * A * O` is diagonal with distinct diagonal entries and `A * B = B * A`,
  -- then `Oᴴ * B * O` is also diagonal!
  have hCommDiag (O A B : QMat) (hOL : Oᴴ * O = 1) (hOR : O * Oᴴ = 1)
      (hA01 : (Oᴴ * A * O) 0 1 = 0) (hA10 : (Oᴴ * A * O) 1 0 = 0)
      (hADiff : (Oᴴ * A * O) 0 0 ≠ (Oᴴ * A * O) 1 1) (hAB : A * B = B * A) :
      (Oᴴ * B * O) 0 1 = 0 ∧ (Oᴴ * B * O) 1 0 = 0 := by
    have hComm : (Oᴴ * A * O) * (Oᴴ * B * O) = (Oᴴ * B * O) * (Oᴴ * A * O) := by
      calc (Oᴴ * A * O) * (Oᴴ * B * O) = Oᴴ * A * (O * Oᴴ) * B * O := by simp only [Matrix.mul_assoc]
        _ = Oᴴ * (A * B) * O := by rw [hOR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Oᴴ * (B * A) * O := by rw [hAB]
        _ = Oᴴ * B * (O * Oᴴ) * A * O := by rw [hOR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Oᴴ * B * O) * (Oᴴ * A * O) := by simp only [Matrix.mul_assoc]
    set DA := Oᴴ * A * O
    set DB := Oᴴ * B * O
    have h01 : DA 0 0 * DB 0 1 + DA 0 1 * DB 1 1 = DB 0 0 * DA 0 1 + DB 0 1 * DA 1 1 := by
      have := congrFun (congrFun hComm 0) 1
      change (DA * DB) 0 1 = (DB * DA) 0 1 at this
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : DA 1 0 * DB 0 0 + DA 1 1 * DB 1 0 = DB 1 0 * DA 0 0 + DB 1 1 * DA 1 0 := by
      have := congrFun (congrFun hComm 1) 0
      change (DA * DB) 1 0 = (DB * DA) 1 0 at this
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [hA01] at h01
    rw [hA10] at h10
    have hDne : DA 0 0 - DA 1 1 ≠ 0 := sub_ne_zero.mpr hADiff
    constructor
    · exact (mul_eq_zero.mp (show (DA 0 0 - DA 1 1) * DB 0 1 = 0 by
        linear_combination h01)).resolve_left hDne
    · exact (mul_eq_zero.mp (show (DA 0 0 - DA 1 1) * DB 1 0 = 0 by
        linear_combination -h10)).resolve_left hDne
  by_cases h1 : A₁ 0 1 ≠ 0
  · obtain ⟨O, hOL, hOR, hOReal, h101, h110, h1D⟩ := hDiagOne A₁ hH₁ hT₁ h1
    have h2 := hCommDiag O A₁ A₂ hOL hOR h101 h110 h1D hC12
    have h3 := hCommDiag O A₁ A₃ hOL hOR h101 h110 h1D hC13
    exact ⟨O, hOL, hOR, hOReal, h101, h110, h2.1, h2.2, h3.1, h3.2⟩
  · push_neg at h1
    by_cases h2 : A₂ 0 1 ≠ 0
    · obtain ⟨O, hOL, hOR, hOReal, h201, h210, h2D⟩ := hDiagOne A₂ hH₂ hT₂ h2
      have h1' := hCommDiag O A₂ A₁ hOL hOR h201 h210 h2D hC12.symm
      have h3 := hCommDiag O A₂ A₃ hOL hOR h201 h210 h2D hC23
      exact ⟨O, hOL, hOR, hOReal, h1'.1, h1'.2, h201, h210, h3.1, h3.2⟩
    · push_neg at h2
      by_cases h3 : A₃ 0 1 ≠ 0
      · obtain ⟨O, hOL, hOR, hOReal, h301, h310, h3D⟩ := hDiagOne A₃ hH₃ hT₃ h3
        have h1' := hCommDiag O A₃ A₁ hOL hOR h301 h310 h3D hC13.symm
        have h2' := hCommDiag O A₃ A₂ hOL hOR h301 h310 h3D hC23.symm
        exact ⟨O, hOL, hOR, hOReal, h1'.1, h1'.2, h2'.1, h2'.2, h301, h310⟩
      · push_neg at h3
        refine ⟨1, by simp, by simp, fun i j => by fin_cases i <;> fin_cases j <;> simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using h1
        · simpa [Matrix.transpose_apply] using (congrFun (congrFun hT₁ 0) 1).trans h1
        · simpa using h2
        · simpa [Matrix.transpose_apply] using (congrFun (congrFun hT₂ 0) 1).trans h2
        · simpa using h3
        · simpa [Matrix.transpose_apply] using (congrFun (congrFun hT₃ 0) 1).trans h3

/-- **Unit `+1`-eigenvector of a Bloch operator `a1 • X - a2 • Y + a3 • Z` (`a1^2 + a2^2 + a3^2 = 1`):** -/
private lemma bloch_plus_unit_vec (a1 a2 a3 : ℝ) (hNorm : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) :
    ∃ p : Qubit → ℂ,
      star (p 0) * p 0 + star (p 1) * p 1 = 1 ∧
      ((1 : ℂ) + (a3 : ℂ)) * p 0 + ((a1 : ℂ) + Complex.I * (a2 : ℂ)) * p 1 = 2 * p 0 ∧
      ((a1 : ℂ) - Complex.I * (a2 : ℂ)) * p 0 + ((1 : ℂ) - (a3 : ℂ)) * p 1 = 2 * p 1 := by
  by_cases hPos : 1 + a3 > 0
  · let n : ℝ := Real.sqrt (2 * (1 + a3))
    have hnPos : 0 < n := Real.sqrt_pos.mpr (by linarith)
    have hnSq : n ^ 2 = 2 * (1 + a3) := Real.sq_sqrt (by linarith)
    let p : Qubit → ℂ := fun q =>
      if q = 0 then ((1 + (a3 : ℂ)) / (n : ℂ)) else (((a1 : ℂ) - Complex.I * (a2 : ℂ)) / (n : ℂ))
    have hnNe : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnPos.ne'
    have hNormC : (a1 : ℂ) ^ 2 + (a2 : ℂ) ^ 2 + (a3 : ℂ) ^ 2 = 1 := by exact_mod_cast hNorm
    have hnSqC : (n : ℂ) ^ 2 = 2 * (1 + (a3 : ℂ)) := by exact_mod_cast hnSq
    have hp0 : p 0 = (1 + (a3 : ℂ)) / (n : ℂ) := by simp [p]
    have hp1 : p 1 = ((a1 : ℂ) - Complex.I * (a2 : ℂ)) / (n : ℂ) := by
      have h10 : (1 : Qubit) ≠ 0 := by decide
      simp [p, h10]
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hp0, hp1]
      simp only [star_div₀, map_add, map_sub, map_mul, map_one, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      field_simp [hnNe]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(a2 : ℂ) ^ 2 * hI2 + hNormC - hnSqC
    · rw [hp0, hp1]
      field_simp [hnNe]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(a2 : ℂ) ^ 2 * hI2 + hNormC
    · rw [hp0, hp1]
      field_simp [hnNe]; ring
  · push_neg at hPos
    have ha3 : a3 = -1 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
    have ha1 : a1 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
    have ha2 : a2 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
    refine ⟨fun q => if q = 0 then 0 else 1, ?_, ?_, ?_⟩
    · simp
    · simp [ha1, ha2, ha3]
    · simp [ha1, ha2, ha3]; ring


/-- Symplectic `2×2` real unitary `z2J = [[0, -1], [1, 0]]`. -/
private def z2J : QMat := !![(0 : ℂ), -1; 1, 0]

private abbrev CompVert {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (C : GraphComp h.H h.hermitian) :=
  {w : Bus B // compOf h.H h.hermitian w = C}

private def z2T {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (θ : Bus B → ℂ) (C : GraphComp h.H h.hermitian) :
    CMatrix (Qubit × Bus B) (Qubit × CompVert h C) :=
  fun cm ru => g (ru.1, cm.2) (cm.1, ru.2.1) * θ ru.2.1

private def z2P {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (θ : Bus B → ℂ) (C : GraphComp h.H h.hermitian) :
    CMatrix (Qubit × CompVert h C) (Qubit × CompVert h C) :=
  (z2T h g θ C)ᴴ * z2T h g θ C

private def z2R {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (θ : Bus B → ℂ) (C : GraphComp h.H h.hermitian) :
    CMatrix (Qubit × Bus B) (Qubit × CompVert h C) :=
  fun cm ru => ∑ t : Qubit, star (z2T h g θ C cm (t, ru.2)) * z2Jᴴ t ru.1

private def z2Q {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (θ : Bus B → ℂ) (C : GraphComp h.H h.hermitian) :
    CMatrix (Qubit × CompVert h C) (Qubit × CompVert h C) :=
  (2 : ℂ) • 1 - z2P h g θ C

private def z2W {ctx : QuantumContext B} (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (θ : Bus B → ℂ) (C₁ C₂ : GraphComp h.H h.hermitian) :
    CMatrix (Qubit × CompVert h C₁) (Qubit × CompVert h C₂) :=
  fun ru sv => 2 * gaugeM θ (Δg g (Matrix.single ru.1 sv.1 (1 : ℂ))) ru.2.1 sv.2.1

/-- Modular Z2 Helper 1: Entrywise formula for `z2P` and exact Gram factorization `z2Q = z2Rᴴ * z2R`. -/
private lemma c4_z2_P_entry_and_Q_eq (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1)
    (θ : Bus B → ℂ) (hθUnit : ∀ m, star (θ m) * θ m = 1)
    (hθSym : ∀ u v : Bus B, h.H u v ≠ 0 →
      star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u)
    (C : GraphComp h.H h.hermitian) :
    (∀ (r s : Qubit) (u v : CompVert h C),
      z2P h g θ C (r, u) (s, v) = 2 * gaugeM θ (Sg g (Matrix.single r s (1 : ℂ))) u.1 v.1) ∧
    z2Q h g θ C = (z2R h g θ C)ᴴ * z2R h g θ C := by
  have hP (r s : Qubit) (u v : CompVert h C) :
      z2P h g θ C (r, u) (s, v) = 2 * gaugeM θ (Sg g (Matrix.single r s (1 : ℂ))) u.1 v.1 := by
    have hE (c : Qubit) :
        (gᴴ * (Matrix.single r s (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (c, u.1) (c, v.1) =
        ∑ m : Bus B, star (g (r, m) (c, u.1)) * g (s, m) (c, v.1) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single m]
          · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
          · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkm]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        · intro a _ har
          exact Finset.sum_eq_zero fun k _ => by simp [Matrix.kroneckerMap_apply, Ne.symm har]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      · intro b _ hbs
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : (gᴴ * (Matrix.single r s (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (c, u.1) (b, m) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hbs]
        rw [h0, zero_mul]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    dsimp only [z2P]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [z2T, Matrix.conjTranspose_apply, gaugeM, Sg, gBlk, mgMat, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, star_mul', hE 0, hE 1]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  refine ⟨hP, ?_⟩
  ext ⟨r, u⟩ ⟨s, v⟩
  have hStar (a b : Qubit) (x y : CompVert h C) :
      star (z2P h g θ C (a, x) (b, y)) = z2P h g θ C (b, x) (a, y) := by
    have hHerm : (z2P h g θ C)ᴴ = z2P h g θ C := by simp [z2P, Matrix.conjTranspose_mul]
    have h1 : star (z2P h g θ C (a, x) (b, y)) = z2P h g θ C (b, y) (a, x) := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm (b, y)) (a, x)
    rw [h1, hP b a y x, hP b a x y]
    have hT := gaugeM_inStrictB2L_transpose h θ hθSym (c4_S_M01_M10_in_strictB2L ctx h g hg (Matrix.single b a 1)).1
    have hTxy : gaugeM θ (Sg g (Matrix.single b a 1)) y.1 x.1 =
        gaugeM θ (Sg g (Matrix.single b a 1)) x.1 y.1 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT x.1) y.1
    rw [hTxy]
  have hSum : z2P h g θ C (0, u) (0, v) + z2P h g θ C (1, u) (1, v) =
      2 * (if u = v then (1 : ℂ) else 0) := by
    rw [hP 0 0 u v, hP 1 1 u v]
    have hE01 : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) +
        Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hAdd : gaugeM θ (Sg g (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ))) u.1 v.1 +
        gaugeM θ (Sg g (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ))) u.1 v.1 =
        gaugeM θ (Sg g 1) u.1 v.1 := by
      rw [← hE01, Sg_add, gaugeM_add, Matrix.add_apply]
    rw [← mul_add, hAdd, Sg_one g hgL, gaugeM_one θ hθUnit]
    by_cases huv : u = v
    · subst huv; simp
    · have huv' : u.1 ≠ v.1 := fun hEq => huv (Subtype.ext hEq)
      simp [huv, Matrix.one_apply_ne huv']
  have hRexpand : ((z2R h g θ C)ᴴ * z2R h g θ C) (r, u) (s, v) =
      ∑ t1 : Qubit, ∑ t2 : Qubit, z2J r t1 * star (z2P h g θ C (t1, u) (t2, v)) * z2Jᴴ t2 s := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, z2R, star_sum, star_mul', star_star]
    calc ∑ x : Qubit × Bus B, (∑ t1 : Qubit, z2T h g θ C x (t1, u) * z2J r t1) *
          (∑ t2 : Qubit, star (z2T h g θ C x (t2, v)) * star (z2J s t2))
        = ∑ x : Qubit × Bus B, ∑ t1 : Qubit, ∑ t2 : Qubit,
            z2J r t1 * (z2T h g θ C x (t1, u) * star (z2T h g θ C x (t2, v))) * star (z2J s t2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t2 _ => by ring
      _ = ∑ t1 : Qubit, ∑ t2 : Qubit,
            z2J r t1 * (∑ x : Qubit × Bus B, z2T h g θ C x (t1, u) * star (z2T h g θ C x (t2, v))) * star (z2J s t2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t2 _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
          have hP' : star (z2P h g θ C (t1, u) (t2, v)) =
              ∑ x : Qubit × Bus B, z2T h g θ C x (t1, u) * star (z2T h g θ C x (t2, v)) := by
            simp only [z2P, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
          rw [hP']
  rw [hRexpand]
  have hZ2J (a b : Qubit) : z2Jᴴ a b = star (z2J b a) := rfl
  simp_rw [hZ2J]
  rcases qubit_eq_zero_or_one r with rfl | rfl <;> rcases qubit_eq_zero_or_one s with rfl | rfl
  · simp only [z2Q, Fin.sum_univ_two, z2J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, true_and,
      smul_eq_mul, hStar, zero_mul, mul_zero, zero_add, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, star_zero, star_neg, star_one]
    linear_combination -hSum
  · have h01 : ((0 : Qubit), u) ≠ ((1 : Qubit), v) := by simp
    simp only [z2Q, Fin.sum_univ_two, z2J, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h01, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hStar, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      neg_mul, star_zero, star_one]
    ring
  · have h10 : ((1 : Qubit), u) ≠ ((0 : Qubit), v) := by simp
    simp only [z2Q, Fin.sum_univ_two, z2J, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h10, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, hStar, zero_mul, mul_zero, zero_add, one_mul, mul_one,
      mul_neg, star_zero, star_neg, star_one]
    ring
  · simp only [z2Q, Fin.sum_univ_two, z2J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, true_and,
      smul_eq_mul, hStar, zero_mul, mul_zero, add_zero, one_mul, mul_one,
      star_zero, star_one]
    linear_combination -hSum

/-- Modular Z2 Helper 2: `z2P₁ * z2W + z2W * z2P₂ = 4 • z2W` ⇒ `z2R₁ * z2W = 0` and `z2R₂ * z2Wᴴ = 0`! -/
private lemma c4_z2_RAW_RBW_zero (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (θ : Bus B → ℂ) (hθUnit : ∀ m, star (θ m) * θ m = 1)
    (hθSym : ∀ u v : Bus B, h.H u v ≠ 0 →
      star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u)
    (C₁ C₂ : GraphComp h.H h.hermitian) (hCne : C₁ ≠ C₂) :
    z2R h g θ C₁ * z2W h g θ C₁ C₂ = 0 ∧ z2R h g θ C₂ * (z2W h g θ C₁ C₂)ᴴ = 0 := by
  have h1 := c4_z2_P_entry_and_Q_eq ctx h g hg hgL θ hθUnit hθSym C₁
  have h2 := c4_z2_P_entry_and_Q_eq ctx h g hg hgL θ hθUnit hθSym C₂
  have hPW : z2P h g θ C₁ * z2W h g θ C₁ C₂ + z2W h g θ C₁ C₂ * z2P h g θ C₂ =
      (4 : ℂ) • z2W h g θ C₁ C₂ := by
    ext ⟨r, u⟩ ⟨s, v⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hNeUV : compOf h.H h.hermitian u.1 ≠ compOf h.H h.hermitian v.1 := by
      rw [u.2, v.2]; exact hCne
    have hTerm (t : Qubit) :
        2 * gaugeM θ (Δg g (Matrix.single r s (1 : ℂ))) u.1 v.1 =
        (∑ k : CompVert h C₁, z2P h g θ C₁ (r, u) (t, k) * z2W h g θ C₁ C₂ (t, k) (s, v)) / 2 +
        (∑ l : CompVert h C₂, z2W h g θ C₁ C₂ (r, u) (t, l) * z2P h g θ C₂ (t, l) (s, v)) / 2 := by
      have hMulE : Matrix.single r t (1 : ℂ) * Matrix.single t s (1 : ℂ) = Matrix.single r s (1 : ℂ) := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases r <;> fin_cases t <;> fin_cases s <;> fin_cases a <;> fin_cases b <;> simp
      have hD := c4_delta_mul_cross_comp ctx h g hg hgR (Matrix.single r t (1 : ℂ)) (Matrix.single t s (1 : ℂ)) hNeUV
      rw [hMulE] at hD
      have hGD : gaugeM θ (Δg g (Matrix.single r s (1 : ℂ))) u.1 v.1 =
          (gaugeM θ (Sg g (Matrix.single r t (1 : ℂ))) * gaugeM θ (Δg g (Matrix.single t s (1 : ℂ)))) u.1 v.1 +
          (gaugeM θ (Δg g (Matrix.single r t (1 : ℂ))) * gaugeM θ (Sg g (Matrix.single t s (1 : ℂ)))) u.1 v.1 := by
        rw [← gaugeM_mul θ hθUnit, ← gaugeM_mul θ hθUnit, ← Matrix.add_apply, ← gaugeM_add]
        simp only [gaugeM, hD]
      have hL1 := (c4_S_M01_M10_in_strictB2L ctx h g hg (Matrix.single r t (1 : ℂ))).1
      have hL2 := (c4_S_M01_M10_in_strictB2L ctx h g hg (Matrix.single t s (1 : ℂ))).1
      have hSum1 : (gaugeM θ (Sg g (Matrix.single r t (1 : ℂ))) *
          gaugeM θ (Δg g (Matrix.single t s (1 : ℂ)))) u.1 v.1 =
          ∑ k : CompVert h C₁, gaugeM θ (Sg g (Matrix.single r t (1 : ℂ))) u.1 k.1 *
            gaugeM θ (Δg g (Matrix.single t s (1 : ℂ))) k.1 v.1 := by
        rw [Matrix.mul_apply]
        have hSub : ∑ k : Bus B, gaugeM θ (Sg g (Matrix.single r t (1 : ℂ))) u.1 k *
            gaugeM θ (Δg g (Matrix.single t s (1 : ℂ))) k v.1 =
            ∑ k ∈ Finset.univ.filter (fun k : Bus B => compOf h.H h.hermitian k = C₁),
              gaugeM θ (Sg g (Matrix.single r t (1 : ℂ))) u.1 k *
              gaugeM θ (Δg g (Matrix.single t s (1 : ℂ))) k v.1 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          have hne : compOf h.H h.hermitian u.1 ≠ compOf h.H h.hermitian k := by
            rw [u.2]; intro hEq; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq.symm⟩)
          simp [gaugeM, inStrictB2L_off_comp_zero h hL1 hne]
        rw [hSub, Finset.sum_subtype (p := fun k : Bus B => compOf h.H h.hermitian k = C₁)
          (Finset.univ.filter _) (fun k => by simp)]
      have hSum2 : (gaugeM θ (Δg g (Matrix.single r t (1 : ℂ))) *
          gaugeM θ (Sg g (Matrix.single t s (1 : ℂ)))) u.1 v.1 =
          ∑ l : CompVert h C₂, gaugeM θ (Δg g (Matrix.single r t (1 : ℂ))) u.1 l.1 *
            gaugeM θ (Sg g (Matrix.single t s (1 : ℂ))) l.1 v.1 := by
        rw [Matrix.mul_apply]
        have hSub : ∑ l : Bus B, gaugeM θ (Δg g (Matrix.single r t (1 : ℂ))) u.1 l *
            gaugeM θ (Sg g (Matrix.single t s (1 : ℂ))) l v.1 =
            ∑ l ∈ Finset.univ.filter (fun l : Bus B => compOf h.H h.hermitian l = C₂),
              gaugeM θ (Δg g (Matrix.single r t (1 : ℂ))) u.1 l *
              gaugeM θ (Sg g (Matrix.single t s (1 : ℂ))) l v.1 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
          have hne : compOf h.H h.hermitian l ≠ compOf h.H h.hermitian v.1 := by
            rw [v.2]; intro hEq; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hEq⟩)
          simp [gaugeM, inStrictB2L_off_comp_zero h hL2 hne]
        rw [hSub, Finset.sum_subtype (p := fun l : Bus B => compOf h.H h.hermitian l = C₂)
          (Finset.univ.filter _) (fun l => by simp)]
      rw [hSum1, hSum2] at hGD
      simp_rw [h1.1, h2.1, z2W]
      rw [hGD]
      simp only [Finset.sum_div, Finset.mul_sum, mul_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    have h0 := hTerm 0
    have h1' := hTerm 1
    have hL : (z2P h g θ C₁ * z2W h g θ C₁ C₂) (r, u) (s, v) =
        (∑ k : CompVert h C₁, z2P h g θ C₁ (r, u) (0, k) * z2W h g θ C₁ C₂ (0, k) (s, v)) +
        (∑ k : CompVert h C₁, z2P h g θ C₁ (r, u) (1, k) * z2W h g θ C₁ C₂ (1, k) (s, v)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hR : (z2W h g θ C₁ C₂ * z2P h g θ C₂) (r, u) (s, v) =
        (∑ l : CompVert h C₂, z2W h g θ C₁ C₂ (r, u) (0, l) * z2P h g θ C₂ (0, l) (s, v)) +
        (∑ l : CompVert h C₂, z2W h g θ C₁ C₂ (r, u) (1, l) * z2P h g θ C₂ (1, l) (s, v)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hL, hR]
    change _ = 4 * (2 * gaugeM θ (Δg g (Matrix.single r s (1 : ℂ))) u.1 v.1)
    linear_combination -(2 * h0 + 2 * h1')
  have hQAW : z2Q h g θ C₁ * z2W h g θ C₁ C₂ + z2W h g θ C₁ C₂ * z2Q h g θ C₂ = 0 := by
    simp only [z2Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext a b
    have hEq := congrFun (congrFun hPW a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hEq ⊢
    linear_combination -hEq
  set W := z2W h g θ C₁ C₂
  set RA := z2R h g θ C₁
  set RB := z2R h g θ C₂
  have hTr0 : ((RA * W)ᴴ * (RA * W)).trace + ((RB * Wᴴ)ᴴ * (RB * Wᴴ)).trace = 0 := by
    have h0 : (Wᴴ * (z2Q h g θ C₁ * W + W * z2Q h g θ C₂)).trace = 0 := by
      rw [hQAW, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.trace_add, h1.2, h2.2] at h0
    have hA : (Wᴴ * (RAᴴ * RA * W)).trace = ((RA * W)ᴴ * (RA * W)).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hB : (Wᴴ * (W * (RBᴴ * RB))).trace = ((RB * Wᴴ)ᴴ * (RB * Wᴴ)).trace := by
      calc (Wᴴ * (W * (RBᴴ * RB))).trace
          = ((Wᴴ * W) * (RBᴴ * RB)).trace := by simp only [Matrix.mul_assoc]
        _ = ((RBᴴ * RB) * (Wᴴ * W)).trace := Matrix.trace_mul_comm _ _
        _ = (RBᴴ * ((RB * Wᴴ) * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (((RB * Wᴴ) * W) * RBᴴ).trace := Matrix.trace_mul_comm _ _
        _ = ((RB * Wᴴ) * (RB * Wᴴ)ᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((RB * Wᴴ)ᴴ * (RB * Wᴴ)).trace := Matrix.trace_mul_comm _ _
    rw [hA, hB] at h0; exact h0
  have hRe0 := congrArg Complex.re hTr0
  have hFrob {α β : Type} [Fintype α] [Fintype β] (M : CMatrix α β) :
      (Mᴴ * M).trace.re = ∑ j : β, ∑ i : α, Complex.normSq (M i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => star_mul_self_re (M i j)
  have hF1 : ((RA * W)ᴴ * (RA * W)).trace.re = ∑ j, ∑ i, Complex.normSq ((RA * W) i j) := hFrob (RA * W)
  have hF2 : ((RB * Wᴴ)ᴴ * (RB * Wᴴ)).trace.re = ∑ j, ∑ i, Complex.normSq ((RB * Wᴴ) i j) := hFrob (RB * Wᴴ)
  rw [Complex.add_re, hF1, hF2, Complex.zero_re] at hRe0
  have hNN₁ : 0 ≤ ∑ j, ∑ i, Complex.normSq ((RA * W) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hNN₂ : 0 ≤ ∑ j, ∑ i, Complex.normSq ((RB * Wᴴ) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hZ1 : ∑ j, ∑ i, Complex.normSq ((RA * W) i j) = 0 := by linarith
  have hZ2 : ∑ j, ∑ i, Complex.normSq ((RB * Wᴴ) i j) = 0 := by linarith
  constructor
  · ext i j
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hZ1 j (Finset.mem_univ j)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp ha i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hb
  · ext i j
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp hZ2 j (Finset.mem_univ j)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp ha i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hb

/-- Modular Z2 Helper 3: Product-vector spanning basis of `ker(z2Q C)` whenever a nonzero
trace-0 matrix `M` satisfies `z2R C * M = 0`. -/
private lemma c4_z2_ker_product_span (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1)
    (θ : Bus B → ℂ) (hθUnit : ∀ m, star (θ m) * θ m = 1)
    (hθSym : ∀ u v : Bus B, h.H u v ≠ 0 →
      star (θ u) * h.H u v * θ v = star (θ v) * h.H v u * θ u)
    (C C' : GraphComp h.H h.hermitian)
    (M : CMatrix (Qubit × CompVert h C) (Qubit × CompVert h C'))
    (hMne : M ≠ 0)
    (hMtr : ∀ u v, M (0, u) (0, v) + M (1, u) (1, v) = 0)
    (hMker : z2R h g θ C * M = 0) :
    ∃ (p : Fin 2 → Qubit → ℂ) (α : Fin 2 → CompVert h C → ℂ),
      (∀ i : Fin 2, p i ≠ 0 → α i ≠ 0 →
        z2R h g θ C *ᵥ (fun ru => p i ru.1 * α i ru.2) = 0) ∧
      (∀ j : Qubit × CompVert h C',
        ∃ c0 c1 : ℂ, ∀ ru, M ru j = c0 * (p 0 ru.1 * α 0 ru.2) + c1 * (p 1 ru.1 * α 1 ru.2)) := by
  have hPQ := c4_z2_P_entry_and_Q_eq ctx h g hg hgL θ hθUnit hθSym C
  set TC := z2T h g θ C
  set RC := z2R h g θ C
  set PC := z2P h g θ C
  set QC := z2Q h g θ C
  have hQC_M : QC * M = 0 := by rw [hPQ.2, Matrix.mul_assoc, hMker, Matrix.mul_zero]
  have hRC_of_QC (x : Qubit × CompVert h C → ℂ) (hx : QC *ᵥ x = 0) : RC *ᵥ x = 0 := by
    have h0 : star (RC *ᵥ x) ⬝ᵥ (RC *ᵥ x) = 0 := by
      calc star (RC *ᵥ x) ⬝ᵥ (RC *ᵥ x)
          = star x ⬝ᵥ (RCᴴ *ᵥ (RC *ᵥ x)) := by
            simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
              star_sum, star_mul']
            calc ∑ k, (∑ i, star (RC k i) * star (x i)) * ∑ j, RC k j * x j
                = ∑ k, ∑ i, ∑ j, star (x i) * (star (RC k i) * (RC k j * x j)) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ i, ∑ k, ∑ j, star (x i) * (star (RC k i) * (RC k j * x j)) := Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [Finset.mul_sum]
        _ = star x ⬝ᵥ (QC *ᵥ x) := by rw [Matrix.mulVec_mulVec, ← hPQ.2]
        _ = 0 := by rw [hx, dotProduct_zero]
    have hRe := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re, star_mul_self_re] at hRe
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  let Jmap (z : Qubit × CompVert h C → ℂ) : Qubit × CompVert h C → ℂ :=
    fun ru => ∑ t : Qubit, z2J ru.1 t * star (z (t, ru.2))
  have hJ_ip (z w : Qubit × CompVert h C → ℂ) : star (Jmap z) ⬝ᵥ Jmap w = star w ⬝ᵥ z := by
    simp only [dotProduct, Pi.star_apply, Jmap]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, z2J, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_star, star_neg, zero_mul, one_mul, neg_mul, zero_add, add_zero]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ => by ring) (Finset.sum_congr rfl fun u _ => by ring)
  have hJ_PC0 (z : Qubit × CompVert h C → ℂ) (hz : QC *ᵥ z = 0) : PC *ᵥ Jmap z = 0 := by
    have hRC0 : RC *ᵥ z = 0 := hRC_of_QC z hz
    have hTC0 : TC *ᵥ Jmap z = 0 := by
      ext cm
      have h1 := congrArg star (congrFun hRC0 cm)
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h1 ⊢
      simp only [RC, z2R, Jmap, Pi.zero_apply, star_zero, star_sum, star_mul', star_star,
        Matrix.conjTranspose_apply] at h1 ⊢
      have hTerm (r : Qubit) (u : CompVert h C) (t : Qubit) :
          TC cm (r, u) * (z2J r t * star (z (t, u))) = -(TC cm (r, u) * z2J t r * star (z (t, u))) := by
        have hJanti : z2J r t = -(z2J t r) := by fin_cases r <;> fin_cases t <;> simp [z2J]
        rw [hJanti]; ring
      calc ∑ r : Qubit, ∑ u : CompVert h C, TC cm (r, u) * ∑ t : Qubit, z2J r t * star (z (t, u))
          = ∑ r : Qubit, ∑ u : CompVert h C, ∑ t : Qubit, -(TC cm (r, u) * z2J t r * star (z (t, u))) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => hTerm r u t
        _ = -(∑ t : Qubit, ∑ u : CompVert h C, (∑ r : Qubit, TC cm (r, u) * z2J t r) * star (z (t, u))) := by
            simp_rw [Finset.sum_neg_distrib, Finset.sum_mul]
            congr 1
            rw [Finset.sum_comm]
            have hSwap1 : ∑ u : CompVert h C, ∑ r : Qubit, ∑ t : Qubit,
                TC cm (r, u) * z2J t r * star (z (t, u)) =
                ∑ u : CompVert h C, ∑ t : Qubit, ∑ r : Qubit,
                  TC cm (r, u) * z2J t r * star (z (t, u)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_comm
            rw [hSwap1, Finset.sum_comm]
        _ = 0 := by
            have h1' : ∑ t : Qubit, ∑ u : CompVert h C, (∑ r : Qubit, TC cm (r, u) * z2J t r) * star (z (t, u)) = 0 := by
              have hSwap : ∑ t : Qubit, ∑ u : CompVert h C,
                  (∑ r : Qubit, TC cm (r, u) * z2J t r) * star (z (t, u)) =
                  ∑ t : Qubit, ∑ u : CompVert h C,
                    (∑ r : Qubit, z2T h g θ C cm (r, u) * z2J t r) * star (z (t, u)) :=
                Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => rfl
              rw [hSwap]
              simpa only [Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc] using h1
            rw [h1', neg_zero]
    change (TCᴴ * TC) *ᵥ Jmap z = 0
    rw [← Matrix.mulVec_mulVec, hTC0, Matrix.mulVec_zero]
  have hOrthQP (z w : Qubit × CompVert h C → ℂ) (hz : PC *ᵥ z = 0) (hw : QC *ᵥ w = 0) : star z ⬝ᵥ w = 0 := by
    have hPCw : PC *ᵥ w = (2 : ℂ) • w := by
      ext ru; have := congrFun hw ru
      simp only [QC, z2Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this ⊢
      linear_combination -this
    have h2 : (2 : ℂ) * (star z ⬝ᵥ w) = 0 := by
      calc (2 : ℂ) * (star z ⬝ᵥ w)
          = star z ⬝ᵥ (PC *ᵥ w) := by rw [hPCw]; simp [dotProduct, Finset.mul_sum, mul_left_comm]
        _ = star (PCᴴ *ᵥ z) ⬝ᵥ w := by
            simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
              star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by
            have hH : PCᴴ = PC := by simp [PC, z2P, Matrix.conjTranspose_mul]
            rw [hH, hz, star_zero, zero_dotProduct]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hColEx : ∃ j0, (fun ru => M ru j0) ≠ 0 := by
    by_contra hAll; push_neg at hAll
    apply hMne; ext ru j; exact congrFun (hAll j) ru
  obtain ⟨j0, hj0⟩ := hColEx
  let x0 : Qubit × CompVert h C → ℂ := fun ru => M ru j0
  have hx0_ker : QC *ᵥ x0 = 0 := by
    ext ru; simpa [x0, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hQC_M ru) j0
  by_cases hRank1 : ∀ j, ∃ c : ℂ, (fun ru => M ru j) = c • x0
  · let y : Qubit × CompVert h C' → ℂ := fun j => (hRank1 j).choose
    have hMy (ru : Qubit × CompVert h C) (j) : M ru j = x0 ru * y j := by
      have := congrFun (hRank1 j).choose_spec ru
      simpa [y, Pi.smul_apply, smul_eq_mul, mul_comm] using this
    have hyNe : y ≠ 0 := fun h0 => hj0 (by ext ru; simpa [x0, h0] using hMy ru j0)
    have hRel : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ u : CompVert h C, a * x0 (0, u) + b * x0 (1, u) = 0 := by
      have hj1 : ∃ j, y j ≠ 0 := by by_contra h0; push_neg at h0; exact hyNe (funext h0)
      obtain ⟨⟨s, v⟩, hsv⟩ := hj1
      refine ⟨y (0, v), y (1, v), ?_, fun u => ?_⟩
      · fin_cases s; exact Or.inl hsv; exact Or.inr hsv
      · have h1 := hMtr u v; rw [hMy (0, u) (0, v), hMy (1, u) (1, v)] at h1; linear_combination h1
    obtain ⟨a, b, hab, hLin⟩ := hRel
    have hx0_prod : ∃ (p : Qubit → ℂ) (α : CompVert h C → ℂ), ∀ r u, x0 (r, u) = p r * α u := by
      rcases hab with ha | hb
      · refine ⟨fun r => if r = 0 then -b / a else 1, fun u => x0 (1, u), fun r u => ?_⟩
        rcases qubit_eq_zero_or_one r with rfl | rfl
        · simp only [↓reduceIte]; field_simp [ha]; linear_combination hLin u
        · simp
      · refine ⟨fun r => if r = 0 then 1 else -a / b, fun u => x0 (0, u), fun r u => ?_⟩
        rcases qubit_eq_zero_or_one r with rfl | rfl
        · simp
        · have h10 : (1 : Qubit) ≠ 0 := by decide
          simp only [h10, ↓reduceIte]; field_simp [hb]; linear_combination hLin u
    obtain ⟨p0, α0, hx0_eq⟩ := hx0_prod
    refine ⟨fun i => if i = 0 then p0 else 0, fun i => if i = 0 then α0 else 0, ?_, ?_⟩
    · intro i hpi _
      fin_cases i
      · have hEq : (fun ru : Qubit × CompVert h C => p0 ru.1 * α0 ru.2) = x0 := by
          ext ⟨r, u⟩; exact (hx0_eq r u).symm
        simpa [hEq] using hRC_of_QC x0 hx0_ker
      · exact (hpi rfl).elim
    · intro j
      refine ⟨y j, 0, fun ⟨r, u⟩ => ?_⟩
      simp only [↓reduceIte, zero_mul, add_zero, hMy (r, u) j, hx0_eq r u]; ring
  · push_neg at hRank1
    obtain ⟨j1, hj1⟩ := hRank1
    let x1 : Qubit × CompVert h C → ℂ := fun ru => M ru j1
    have hx1_ker : QC *ᵥ x1 = 0 := by
      ext ru; simpa [x1, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hQC_M ru) j1
    rcases small_component_vertices h.H h.hermitian C (h.small C) with ⟨u0, hu0⟩ | ⟨u0, u1, hu01, _, hCu01⟩
    · exfalso
      have hSubEq (u : CompVert h C) : u.1 = u0 := by
        have : u.1 ∈ compSet h.H h.hermitian C := by simp [compSet, u.2]
        simpa [hu0] using this
      have hu0C : compOf h.H h.hermitian u0 = C := by
        have : u0 ∈ compSet h.H h.hermitian C := by simp [hu0]
        exact (Finset.mem_filter.mp this).2
      let su0 : CompVert h C := ⟨u0, hu0C⟩
      have hSC_eq (u : CompVert h C) : u = su0 := Subtype.ext (hSubEq u)
      have hO1 := hOrthQP (Jmap x0) x1 (hJ_PC0 x0 hx0_ker) hx1_ker
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hO1
      have hSumSing (f : CompVert h C → ℂ) : ∑ u : CompVert h C, f u = f su0 := by
        rw [Finset.sum_eq_single su0]
        · intro u _ hu; exact (hu (hSC_eq u)).elim
        · intro hm; exact (hm (Finset.mem_univ su0)).elim
      rw [hSumSing, hSumSing] at hO1
      simp only [Pi.star_apply, Jmap, Fin.sum_univ_two, z2J, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_star, star_neg, zero_mul, one_mul, neg_mul, zero_add, add_zero] at hO1
      have hx0_nz : x0 (0, su0) ≠ 0 ∨ x0 (1, su0) ≠ 0 := by
        by_contra h0; push_neg at h0; apply hj0; ext ⟨r, u⟩; rw [hSC_eq u]; fin_cases r <;> simp [x0, h0]
      rcases hx0_nz with h0 | h1
      · apply hj1 (x1 (0, su0) / x0 (0, su0))
        ext ⟨r, u⟩; rw [hSC_eq u]
        rcases qubit_eq_zero_or_one r with rfl | rfl
        · change x1 (0, su0) = (x1 (0, su0) / x0 (0, su0)) * x0 (0, su0); field_simp [h0]
        · change x1 (1, su0) = (x1 (0, su0) / x0 (0, su0)) * x0 (1, su0); field_simp [h0]; linear_combination hO1
      · apply hj1 (x1 (1, su0) / x0 (1, su0))
        ext ⟨r, u⟩; rw [hSC_eq u]
        rcases qubit_eq_zero_or_one r with rfl | rfl
        · change x1 (0, su0) = (x1 (1, su0) / x0 (1, su0)) * x0 (0, su0); field_simp [h1]; linear_combination -hO1
        · change x1 (1, su0) = (x1 (1, su0) / x0 (1, su0)) * x0 (1, su0); field_simp [h1]
    · have hu0C : compOf h.H h.hermitian u0 = C := by
        have : u0 ∈ compSet h.H h.hermitian C := by simp [hCu01]
        exact (Finset.mem_filter.mp this).2
      have hu1C : compOf h.H h.hermitian u1 = C := by
        have : u1 ∈ compSet h.H h.hermitian C := by simp [hCu01]
        exact (Finset.mem_filter.mp this).2
      let eC : Qubit ≃ CompVert h C :=
        { toFun := fun q => if q = 0 then ⟨u0, hu0C⟩ else ⟨u1, hu1C⟩
          invFun := fun s => if s.1 = u0 then 0 else 1
          left_inv := fun q => by rcases qubit_eq_zero_or_one q with rfl | rfl <;> simp [hu01.symm]
          right_inv := fun s => by
            have hs : s.1 = u0 ∨ s.1 = u1 := by
              have : s.1 ∈ compSet h.H h.hermitian C := by simp [compSet, s.2]
              simpa [hCu01] using this
            rcases hs with h0 | h1
            · apply Subtype.ext; simp [h0]
            · apply Subtype.ext; simp [h1, hu01.symm] }
      have hNormPos (z : Qubit × CompVert h C → ℂ) (hz : z ≠ 0) : 0 < (star z ⬝ᵥ z).re := by
        have hEx : ∃ i, z i ≠ 0 := by by_contra h0; push_neg at h0; exact hz (funext h0)
        obtain ⟨i0, hi0⟩ := hEx
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, star_mul_self_re]
        have hPos : 0 < Complex.normSq (z i0) := Complex.normSq_pos.mpr hi0
        have hLe := Finset.single_le_sum (f := fun k => Complex.normSq (z k))
          (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i0)
        linarith
      have hNormEq (z : Qubit × CompVert h C → ℂ) : star z ⬝ᵥ z = ((star z ⬝ᵥ z).re : ℂ) := by
        apply Complex.ext; rfl
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im, star_mul_self_im,
          Finset.sum_const_zero]
      let n0 : ℝ := Real.sqrt (star x0 ⬝ᵥ x0).re
      have hn0Pos : 0 < n0 := Real.sqrt_pos.mpr (hNormPos x0 hj0)
      let e0 : Qubit × CompVert h C → ℂ := ((n0 : ℂ)⁻¹) • x0
      have he0_norm : star e0 ⬝ᵥ e0 = 1 := by
        have hn0Sq : (n0 : ℂ) ^ 2 = star x0 ⬝ᵥ x0 := by
          rw [hNormEq x0]; exact_mod_cast Real.sq_sqrt (hNormPos x0 hj0).le
        have hn0Ne : (n0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0Pos.ne'
        simp only [e0, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        calc ∑ i, (n0 : ℂ)⁻¹ * (starRingEnd ℂ) (x0 i) * ((n0 : ℂ)⁻¹ * x0 i)
            = ((n0 : ℂ)⁻¹ * (n0 : ℂ)⁻¹) * (star x0 ⬝ᵥ x0) := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := by rw [← hn0Sq]; field_simp [hn0Ne]
      let x1' : Qubit × CompVert h C → ℂ := x1 - (star e0 ⬝ᵥ x1) • e0
      have hx1'_ne : x1' ≠ 0 := by
        intro h0; apply hj1 ((star e0 ⬝ᵥ x1) * (n0 : ℂ)⁻¹)
        have h1 := sub_eq_zero.mp h0
        ext i; have := congrFun h1 i; simp only [e0, Pi.smul_apply, smul_eq_mul] at this ⊢; linear_combination this
      let n1 : ℝ := Real.sqrt (star x1' ⬝ᵥ x1').re
      have hn1Pos : 0 < n1 := Real.sqrt_pos.mpr (hNormPos x1' hx1'_ne)
      let e1 : Qubit × CompVert h C → ℂ := ((n1 : ℂ)⁻¹) • x1'
      have he1_norm : star e1 ⬝ᵥ e1 = 1 := by
        have hn1Sq : (n1 : ℂ) ^ 2 = star x1' ⬝ᵥ x1' := by
          rw [hNormEq x1']; exact_mod_cast Real.sq_sqrt (hNormPos x1' hx1'_ne).le
        have hn1Ne : (n1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1Pos.ne'
        simp only [e1, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        calc ∑ i, (n1 : ℂ)⁻¹ * (starRingEnd ℂ) (x1' i) * ((n1 : ℂ)⁻¹ * x1' i)
            = ((n1 : ℂ)⁻¹ * (n1 : ℂ)⁻¹) * (star x1' ⬝ᵥ x1') := by
              simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 1 := by rw [← hn1Sq]; field_simp [hn1Ne]
      have he01_orth : star e0 ⬝ᵥ e1 = 0 := by
        simp only [e1, x1', dotProduct, Pi.star_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        calc ∑ i, star (e0 i) * ((n1 : ℂ)⁻¹ * (x1 i - (star e0 ⬝ᵥ x1) * e0 i))
            = (n1 : ℂ)⁻¹ * ((star e0 ⬝ᵥ x1) - (star e0 ⬝ᵥ x1) * (star e0 ⬝ᵥ e0)) := by
              have hS : ∀ i, star (e0 i) * ((n1 : ℂ)⁻¹ * (x1 i - (star e0 ⬝ᵥ x1) * e0 i)) =
                  (n1 : ℂ)⁻¹ * (star (e0 i) * x1 i) - (n1 : ℂ)⁻¹ * ((star e0 ⬝ᵥ x1) * (star (e0 i) * e0 i)) :=
                fun i => by ring
              simp_rw [hS, Finset.sum_sub_distrib, ← Finset.mul_sum]
              change (n1 : ℂ)⁻¹ * (star e0 ⬝ᵥ x1) - (n1 : ℂ)⁻¹ * ((star e0 ⬝ᵥ x1) * (star e0 ⬝ᵥ e0)) = _
              ring
          _ = 0 := by rw [he0_norm, mul_one, sub_self, mul_zero]
      have he0_ker : QC *ᵥ e0 = 0 := by simp [e0, Matrix.mulVec_smul, hx0_ker]
      have he1_ker : QC *ᵥ e1 = 0 := by simp [e1, x1', Matrix.mulVec_smul, Matrix.mulVec_sub, hx1_ker, he0_ker]
      let e4 : Qubit × CompVert h C ≃ Fin 4 :=
        { toFun := fun ru => ⟨2 * ru.1.val + (eC.symm ru.2).val, by omega⟩
          invFun := fun k => (⟨k.val / 2, by omega⟩, eC ⟨k.val % 2, by omega⟩)
          left_inv := fun ⟨r, u⟩ => by
            apply Prod.ext
            · apply Fin.ext; dsimp; omega
            · apply Subtype.ext
              have h1 : (2 * r.val + (eC.symm u).val) % 2 = (eC.symm u).val := by omega
              have h2 : (⟨(2 * r.val + (eC.symm u).val) % 2, by omega⟩ : Qubit) = eC.symm u := Fin.ext h1
              dsimp only; rw [h2]; exact congrArg Subtype.val (eC.apply_symm_apply u)
          right_inv := fun k => by
            apply Fin.ext; dsimp only
            have h1 : eC.symm (eC ⟨k.val % 2, by omega⟩) = ⟨k.val % 2, by omega⟩ := eC.symm_apply_apply _
            rw [h1]; dsimp; omega }
      have hO_QP (z w : Qubit × CompVert h C → ℂ) (hz : QC *ᵥ z = 0) (hw : PC *ᵥ w = 0) : star z ⬝ᵥ w = 0 := by
        have := congrArg star (hOrthQP w z hw hz)
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at this
        simpa [dotProduct, Pi.star_apply, mul_comm] using this
      have h10_e : star e1 ⬝ᵥ e0 = 0 := by
        have := congrArg star he01_orth
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at this
        change ∑ x, star (e1 x) * e0 x = 0
        rw [← this]; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      let cols := fin4Cols e0 e1 (Jmap e0) (Jmap e1)
      let U := fin4Mat e4 e0 e1 (Jmap e0) (Jmap e1)
      have hUR : U * Uᴴ = 1 := (fin4_cols_unitary e4 e0 e1 (Jmap e0) (Jmap e1)
        he0_norm he1_norm (by rw [hJ_ip]; exact he0_norm) (by rw [hJ_ip]; exact he1_norm)
        he01_orth (hO_QP e0 (Jmap e0) he0_ker (hJ_PC0 e0 he0_ker))
        (hO_QP e0 (Jmap e1) he0_ker (hJ_PC0 e1 he1_ker))
        (hO_QP e1 (Jmap e0) he1_ker (hJ_PC0 e0 he0_ker))
        (hO_QP e1 (Jmap e1) he1_ker (hJ_PC0 e1 he1_ker))
        (by rw [hJ_ip]; exact h10_e)).2
      have hPCQC : PC * QC = 0 := by
        have hOnU : (PC * QC) * U = 0 := by
          ext ru sv
          have hCol : (PC * QC) *ᵥ cols (e4 sv) = 0 := by
            have hQ : QC *ᵥ cols (e4 sv) = 0 ∨ PC *ᵥ cols (e4 sv) = 0 := by
              match e4 sv with
              | ⟨0, _⟩ => exact Or.inl he0_ker
              | ⟨1, _⟩ => exact Or.inl he1_ker
              | ⟨2, _⟩ => exact Or.inr (hJ_PC0 e0 he0_ker)
              | ⟨3, _⟩ => exact Or.inr (hJ_PC0 e1 he1_ker)
            rcases hQ with hQ | hP
            · rw [← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_zero]
            · have hComm : PC * QC = QC * PC := by
                simp only [QC, z2Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                  Matrix.mul_one, Matrix.one_mul]; rfl
              rw [hComm, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_zero]
          simpa [U, fin4Mat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hCol ru
        calc PC * QC = (PC * QC) * (U * Uᴴ) := by rw [hUR, Matrix.mul_one]
          _ = ((PC * QC) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hOnU, Matrix.zero_mul]
      let A1 : QMat := Matrix.of fun a b => gaugeM θ (Sg g pauliX) (eC a).1 (eC b).1
      let A2 : QMat := Matrix.of fun a b => gaugeM θ (Sg g pauliY) (eC a).1 (eC b).1
      let A3 : QMat := Matrix.of fun a b => gaugeM θ (Sg g pauliZ) (eC a).1 (eC b).1
      have hA_HT (O : QMat) (hOH : Oᴴ = O) :
          let Ak : QMat := Matrix.of fun a b => gaugeM θ (Sg g O) (eC a).1 (eC b).1
          Akᴴ = Ak ∧ Akᵀ = Ak := by
        intro Ak
        have hT := gaugeM_inStrictB2L_transpose h θ hθSym (c4_S_M01_M10_in_strictB2L ctx h g hg O).1
        have hH : (gaugeM θ (Sg g O))ᴴ = gaugeM θ (Sg g O) := by
          rw [← gaugeM_conjTranspose, Sg_conjTranspose, hOH]
        constructor
        · ext a b; simpa [Ak, Matrix.conjTranspose_apply] using congrFun (congrFun hH (eC a).1) (eC b).1
        · ext a b; simpa [Ak, Matrix.transpose_apply] using congrFun (congrFun hT (eC a).1) (eC b).1
      have hA1 := hA_HT pauliX pauliX_herm
      have hA2 := hA_HT pauliY pauliY_herm
      have hA3 := hA_HT pauliZ pauliZ_herm
      have hPC_blk (a b : Qubit) :
          (PC (0, eC a) (0, eC b) - (if a = b then 1 else 0) = A3 a b) ∧
          (PC (1, eC a) (1, eC b) - (if a = b then 1 else 0) = -A3 a b) ∧
          (PC (0, eC a) (1, eC b) = A1 a b + Complex.I * A2 a b) ∧
          (PC (1, eC a) (0, eC b) = A1 a b - Complex.I * A2 a b) := by
        have hE00 : (2 : ℂ) • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) = 1 + pauliZ := by
          ext x y; fin_cases x <;> fin_cases y <;> (simp [pauliZ]; try norm_num)
        have hE11 : (2 : ℂ) • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) = 1 + (-1 : ℂ) • pauliZ := by
          ext x y; fin_cases x <;> fin_cases y <;> (simp [pauliZ]; try norm_num)
        have hE01 : (2 : ℂ) • Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) = pauliX + Complex.I • pauliY := by
          ext x y; fin_cases x <;> fin_cases y <;> (simp [pauliX, pauliY]; try norm_num)
        have hE10 : (2 : ℂ) • Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) = pauliX + (-Complex.I) • pauliY := by
          ext x y; fin_cases x <;> fin_cases y <;> (simp [pauliX, pauliY]; try norm_num)
        have hOneab : gaugeM θ (Sg g 1) (eC a).1 (eC b).1 = if a = b then 1 else 0 := by
          rw [Sg_one g hgL, gaugeM_one θ hθUnit]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (eC a).1 ≠ (eC b).1 := fun hEq => hab (eC.injective (Subtype.ext hEq))
            simp [hab, Matrix.one_apply_ne hne]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hPQ.1 0 0 (eC a) (eC b)]
          have h1 := congrFun (congrFun (congrArg (fun N => gaugeM θ (Sg g N)) hE00) (eC a).1) (eC b).1
          simp only [Sg_smul, gaugeM_smul, Sg_add, gaugeM_add, Matrix.smul_apply, Matrix.add_apply,
            smul_eq_mul, hOneab] at h1
          dsimp only [A3, Matrix.of_apply]; linear_combination h1
        · rw [hPQ.1 1 1 (eC a) (eC b)]
          have h1 := congrFun (congrFun (congrArg (fun N => gaugeM θ (Sg g N)) hE11) (eC a).1) (eC b).1
          simp only [Sg_smul, gaugeM_smul, Sg_add, gaugeM_add, Matrix.smul_apply, Matrix.add_apply,
            smul_eq_mul, hOneab] at h1
          dsimp only [A3, Matrix.of_apply]; linear_combination h1
        · rw [hPQ.1 0 1 (eC a) (eC b)]
          have h1 := congrFun (congrFun (congrArg (fun N => gaugeM θ (Sg g N)) hE01) (eC a).1) (eC b).1
          simp only [Sg_smul, gaugeM_smul, Sg_add, gaugeM_add, Matrix.smul_apply, Matrix.add_apply,
            smul_eq_mul] at h1
          simpa [A1, A2] using h1
        · rw [hPQ.1 1 0 (eC a) (eC b)]
          have h1 := congrFun (congrFun (congrArg (fun N => gaugeM θ (Sg g N)) hE10) (eC a).1) (eC b).1
          simp only [Sg_smul, gaugeM_smul, Sg_add, gaugeM_add, Matrix.smul_apply, Matrix.add_apply,
            smul_eq_mul] at h1
          dsimp only [A1, A2, Matrix.of_apply]; linear_combination h1
      have hSq1 : (PC - 1) * (PC - 1) = 1 := by
        have h1 : PC * PC = (2 : ℂ) • PC := by
          have := hPCQC; simp only [QC, z2Q, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
          exact (sub_eq_zero.mp this).symm
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h1]
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hBlkEq (r s a b : Qubit) :
          ∑ t : Qubit, ∑ k : Qubit,
            (PC - 1) (r, eC a) (t, eC k) * (PC - 1) (t, eC k) (s, eC b) =
          if r = s ∧ a = b then 1 else 0 := by
        have h1 := congrFun (congrFun hSq1 (r, eC a)) (s, eC b)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
        have hRe : ∑ t : Qubit, ∑ u : CompVert h C, (PC - 1) (r, eC a) (t, u) * (PC - 1) (t, u) (s, eC b) =
            ∑ t : Qubit, ∑ k : Qubit, (PC - 1) (r, eC a) (t, eC k) * (PC - 1) (t, eC k) (s, eC b) :=
          Finset.sum_congr rfl fun t _ => (Fintype.sum_equiv eC _ _ (fun _ => rfl)).symm
        rw [hRe] at h1
        simpa [Matrix.one_apply, Prod.mk.injEq, eC.injective.eq_iff] using h1
      have hA_rel : A1 * A1 + A2 * A2 + A3 * A3 = 1 ∧ A1 * A2 = A2 * A1 ∧ A1 * A3 = A3 * A1 ∧ A2 * A3 = A3 * A2 := by
        have hE (r s a b : Qubit) :
            (PC - 1) (r, eC a) (s, eC b) =
            match r, s with
            | 0, 0 => A3 a b
            | 1, 1 => -A3 a b
            | 0, 1 => A1 a b + Complex.I * A2 a b
            | 1, 0 => A1 a b - Complex.I * A2 a b := by
          have hB := hPC_blk a b
          rcases qubit_eq_zero_or_one r with rfl | rfl <;> rcases qubit_eq_zero_or_one s with rfl | rfl
          · simpa [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, eC.injective.eq_iff] using hB.1
          · simpa [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq] using hB.2.2.1
          · simpa [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq] using hB.2.2.2
          · simpa [Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq, eC.injective.eq_iff] using hB.2.1
        have h00 (a b : Qubit) : (A3 * A3 + (A1 + Complex.I • A2) * (A1 - Complex.I • A2)) a b = (1 : QMat) a b := by
          have h1 := hBlkEq 0 0 a b
          simp only [Fin.sum_univ_two, hE] at h1
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply] at h1 ⊢
          simpa using h1
        have h11 (a b : Qubit) : ((A1 - Complex.I • A2) * (A1 + Complex.I • A2) + A3 * A3) a b = (1 : QMat) a b := by
          have h1 := hBlkEq 1 1 a b
          simp only [Fin.sum_univ_two, hE, true_and] at h1
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply] at h1 ⊢
          linear_combination h1
        have h01 (a b : Qubit) : (A3 * (A1 + Complex.I • A2) - (A1 + Complex.I • A2) * A3) a b = 0 := by
          have h1 := hBlkEq 0 1 a b
          simp only [Fin.sum_univ_two, hE] at h1
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.sum_univ_two, Fin.reduceEq, false_and, ↓reduceIte] at h1 ⊢
          linear_combination h1
        have h10 (a b : Qubit) : ((A1 - Complex.I • A2) * A3 - A3 * (A1 - Complex.I • A2)) a b = 0 := by
          have h1 := hBlkEq 1 0 a b
          simp only [Fin.sum_univ_two, hE] at h1
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
            smul_eq_mul, Fin.sum_univ_two, Fin.reduceEq, false_and, ↓reduceIte] at h1 ⊢
          linear_combination h1
        refine ⟨?_, ?_, ?_, ?_⟩
        · ext a b
          have e1' := h00 a b; have e2' := h11 a b
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
            Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1' e2' ⊢
          linear_combination (e1' + e2') / 2 + (A2 * A2) a b * Complex.I_sq
        · ext a b
          have e1' := h00 a b; have e2' := h11 a b
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
            Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1' e2'
          have hI : Complex.I * ((A2 * A1) a b - (A1 * A2) a b) = 0 := by
            linear_combination (e1' - e2') / 2
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)).symm
        · ext a b
          have e1' := h01 a b; have e2' := h10 a b
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul] at e1' e2'
          linear_combination (e2' - e1') / 2
        · ext a b
          have e1' := h01 a b; have e2' := h10 a b
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul] at e1' e2'
          have hI : Complex.I * ((A3 * A2) a b - (A2 * A3) a b) = 0 := by
            linear_combination (e1' + e2') / 2
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero)).symm
      obtain ⟨O, hOL, hOR, _, h101, h110, h201, h210, h301, h310⟩ :=
        mat2_real_symm_comm_diag A1 A2 A3 hA1.1 hA1.2 hA2.1 hA2.2 hA3.1 hA3.2
          hA_rel.2.1 hA_rel.2.2.1 hA_rel.2.2.2
      have hRealDiag (Ak : QMat) (hHk : Akᴴ = Ak) (i : Qubit) : (((Oᴴ * Ak * O) i i).re : ℂ) = (Oᴴ * Ak * O) i i := by
        have hHerm : (Oᴴ * Ak * O)ᴴ = Oᴴ * Ak * O := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHk, Matrix.mul_assoc]
        have h1 : star ((Oᴴ * Ak * O) i i) = (Oᴴ * Ak * O) i i := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHerm i) i
        apply Complex.ext; rfl
        have him := congrArg Complex.im h1; simp only [Complex.star_def, Complex.conj_im] at him; simp; linarith
      have hEigNorm (i : Qubit) :
          ((Oᴴ * A1 * O) i i).re ^ 2 + ((Oᴴ * A2 * O) i i).re ^ 2 + ((Oᴴ * A3 * O) i i).re ^ 2 = 1 := by
        have hSqO : (Oᴴ * A1 * O) * (Oᴴ * A1 * O) + (Oᴴ * A2 * O) * (Oᴴ * A2 * O) +
            (Oᴴ * A3 * O) * (Oᴴ * A3 * O) = 1 := by
          have hTerm (Ak : QMat) : (Oᴴ * Ak * O) * (Oᴴ * Ak * O) = Oᴴ * (Ak * Ak) * O := by
            calc _ = Oᴴ * Ak * (O * Oᴴ) * Ak * O := by simp only [Matrix.mul_assoc]
              _ = Oᴴ * (Ak * Ak) * O := by rw [hOR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hTerm, hTerm, hTerm, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
            ← Matrix.mul_add, hA_rel.1, Matrix.mul_one, hOL]
        set D1 := Oᴴ * A1 * O
        set D2 := Oᴴ * A2 * O
        set D3 := Oᴴ * A3 * O
        have hii := congrFun (congrFun hSqO i) i
        have hC : (D1 i i) ^ 2 + (D2 i i) ^ 2 + (D3 i i) ^ 2 = 1 := by
          rcases qubit_eq_zero_or_one i with rfl | rfl
          · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
              h101, h201, h301, zero_mul, add_zero] at hii
            linear_combination hii
          · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
              h110, h210, h310, zero_mul, zero_add] at hii
            linear_combination hii
        dsimp only [D1, D2, D3] at hC
        rw [← hRealDiag A1 hA1.1 i, ← hRealDiag A2 hA2.1 i, ← hRealDiag A3 hA3.1 i] at hC
        exact_mod_cast hC
      obtain ⟨p0, hp0N, hp0_0, hp0_1⟩ := bloch_plus_unit_vec _ _ _ (hEigNorm 0)
      obtain ⟨p1, hp1N, hp1_0, hp1_1⟩ := bloch_plus_unit_vec _ _ _ (hEigNorm 1)
      let αvec (i : Qubit) : CompVert h C → ℂ := fun u => O (eC.symm u) i
      let fvec (i : Qubit) : Qubit × CompVert h C → ℂ := fun ru => (if i = 0 then p0 ru.1 else p1 ru.1) * αvec i ru.2
      have hEigAct (Ak : QMat) (h01 : (Oᴴ * Ak * O) 0 1 = 0) (h10 : (Oᴴ * Ak * O) 1 0 = 0) (i a : Qubit) :
          ∑ k : Qubit, Ak a k * O k i = (Oᴴ * Ak * O) i i * O a i := by
        set Dk := Oᴴ * Ak * O
        have h1 := congrFun (congrFun (show Ak * O = O * Dk by
          calc Ak * O = (O * Oᴴ) * Ak * O := by rw [hOR, Matrix.one_mul]
            _ = O * Dk := by simp only [Dk, Matrix.mul_assoc]) a) i
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1 ⊢
        rcases qubit_eq_zero_or_one i with rfl | rfl
        · rw [h10, mul_zero, add_zero] at h1; linear_combination h1
        · rw [h01, mul_zero, zero_add] at h1; linear_combination h1
      have hfKer (i : Qubit) : QC *ᵥ fvec i = 0 := by
        ext ⟨r, u⟩
        have hPCf : (PC *ᵥ fvec i) (r, u) = 2 * fvec i (r, u) := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hRe (t : Qubit) :
              ∑ v : CompVert h C, PC (r, u) (t, v) * fvec i (t, v) =
              ∑ k : Qubit, PC (r, eC (eC.symm u)) (t, eC k) *
                ((if i = 0 then p0 t else p1 t) * O k i) := by
            rw [eC.apply_symm_apply u]
            exact (Fintype.sum_equiv eC _ _ (fun k => by simp [fvec, αvec])).symm
          rw [hRe 0, hRe 1]
          set a := eC.symm u
          have hIdSum : ∑ k : Qubit, (if a = k then (1 : ℂ) else 0) * O k i = O a i := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hka; simp [Ne.symm hka]
            · intro hm; exact (hm (Finset.mem_univ a)).elim
          rcases qubit_eq_zero_or_one r with rfl | rfl
          · have h0 : ∑ k : Qubit, PC (0, eC a) (0, eC k) * ((if i = 0 then p0 0 else p1 0) * O k i) =
                (if i = 0 then p0 0 else p1 0) * (1 + (Oᴴ * A3 * O) i i) * O a i := by
              have hEq : ∀ k, PC (0, eC a) (0, eC k) = (if a = k then 1 else 0) + A3 a k := fun k => by
                linear_combination (hPC_blk a k).1
              simp_rw [hEq, add_mul, mul_left_comm _ (if i = 0 then p0 0 else p1 0), Finset.sum_add_distrib,
                ← Finset.mul_sum, hIdSum, hEigAct A3 h301 h310 i a]; ring
            have h1 : ∑ k : Qubit, PC (0, eC a) (1, eC k) * ((if i = 0 then p0 1 else p1 1) * O k i) =
                (if i = 0 then p0 1 else p1 1) * ((Oᴴ * A1 * O) i i + Complex.I * (Oᴴ * A2 * O) i i) * O a i := by
              have hEq : ∀ k, PC (0, eC a) (1, eC k) = A1 a k + Complex.I * A2 a k := fun k => (hPC_blk a k).2.2.1
              simp_rw [hEq, add_mul, Finset.sum_add_distrib]
              have s1 : ∑ k : Qubit, A1 a k * ((if i = 0 then p0 1 else p1 1) * O k i) =
                  (if i = 0 then p0 1 else p1 1) * ((Oᴴ * A1 * O) i i * O a i) := by
                rw [← hEigAct A1 h101 h110 i a, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              have s2 : ∑ k : Qubit, Complex.I * A2 a k * ((if i = 0 then p0 1 else p1 1) * O k i) =
                  Complex.I * (if i = 0 then p0 1 else p1 1) * ((Oᴴ * A2 * O) i i * O a i) := by
                rw [← hEigAct A2 h201 h210 i a, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              rw [s1, s2]; ring
            rw [h0, h1]
            rcases qubit_eq_zero_or_one i with rfl | rfl
            · simp only [↓reduceIte, fvec, αvec]
              rw [hRealDiag A1 hA1.1 0, hRealDiag A2 hA2.1 0, hRealDiag A3 hA3.1 0] at hp0_0
              linear_combination O a 0 * hp0_0
            · have h10' : (1 : Qubit) ≠ 0 := by decide
              simp only [h10', ↓reduceIte, fvec, αvec]
              rw [hRealDiag A1 hA1.1 1, hRealDiag A2 hA2.1 1, hRealDiag A3 hA3.1 1] at hp1_0
              linear_combination O a 1 * hp1_0
          · have h0 : ∑ k : Qubit, PC (1, eC a) (0, eC k) * ((if i = 0 then p0 0 else p1 0) * O k i) =
                (if i = 0 then p0 0 else p1 0) * ((Oᴴ * A1 * O) i i - Complex.I * (Oᴴ * A2 * O) i i) * O a i := by
              have hEq : ∀ k, PC (1, eC a) (0, eC k) = A1 a k - Complex.I * A2 a k := fun k => (hPC_blk a k).2.2.2
              simp_rw [hEq, sub_mul, Finset.sum_sub_distrib]
              have s1 : ∑ k : Qubit, A1 a k * ((if i = 0 then p0 0 else p1 0) * O k i) =
                  (if i = 0 then p0 0 else p1 0) * ((Oᴴ * A1 * O) i i * O a i) := by
                rw [← hEigAct A1 h101 h110 i a, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              have s2 : ∑ k : Qubit, Complex.I * A2 a k * ((if i = 0 then p0 0 else p1 0) * O k i) =
                  Complex.I * (if i = 0 then p0 0 else p1 0) * ((Oᴴ * A2 * O) i i * O a i) := by
                rw [← hEigAct A2 h201 h210 i a, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              rw [s1, s2]; ring
            have h1 : ∑ k : Qubit, PC (1, eC a) (1, eC k) * ((if i = 0 then p0 1 else p1 1) * O k i) =
                (if i = 0 then p0 1 else p1 1) * (1 - (Oᴴ * A3 * O) i i) * O a i := by
              have hEq : ∀ k, PC (1, eC a) (1, eC k) = (if a = k then 1 else 0) - A3 a k := fun k => by
                linear_combination (hPC_blk a k).2.1
              simp_rw [hEq, sub_mul, mul_left_comm _ (if i = 0 then p0 1 else p1 1), Finset.sum_sub_distrib,
                ← Finset.mul_sum, hIdSum, hEigAct A3 h301 h310 i a]; ring
            rw [h0, h1]
            rcases qubit_eq_zero_or_one i with rfl | rfl
            · simp only [↓reduceIte, fvec, αvec]
              rw [hRealDiag A1 hA1.1 0, hRealDiag A2 hA2.1 0, hRealDiag A3 hA3.1 0] at hp0_1
              linear_combination O a 0 * hp0_1
            · have h10' : (1 : Qubit) ≠ 0 := by decide
              simp only [h10', ↓reduceIte, fvec, αvec]
              rw [hRealDiag A1 hA1.1 1, hRealDiag A2 hA2.1 1, hRealDiag A3 hA3.1 1] at hp1_1
              linear_combination O a 1 * hp1_1
        simp only [QC, z2Q, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        change 2 * fvec i (r, u) - (PC *ᵥ fvec i) (r, u) = 0
        rw [hPCf, sub_self]
      have hfIP (i j : Qubit) : star (fvec i) ⬝ᵥ fvec j = if i = j then 1 else 0 := by
        simp only [dotProduct, Pi.star_apply, fvec, αvec, star_mul']
        rw [Fintype.sum_prod_type]
        have hOip : ∑ u : CompVert h C, star (O (eC.symm u) i) * O (eC.symm u) j = if i = j then 1 else 0 := by
          have h1 := congrFun (congrFun hOL i) j
          rw [Matrix.mul_apply] at h1
          have hRe : ∑ u : CompVert h C, star (O (eC.symm u) i) * O (eC.symm u) j =
              ∑ k : Qubit, Oᴴ i k * O k j :=
            (Fintype.sum_equiv eC (fun k => Oᴴ i k * O k j)
              (fun u => star (O (eC.symm u) i) * O (eC.symm u) j)
              (fun k => by simp [Matrix.conjTranspose_apply])).symm
          rw [hRe, h1]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Matrix.one_apply_ne hij]
        have hFac : ∑ r : Qubit, ∑ u : CompVert h C,
            star (if i = 0 then p0 r else p1 r) * star (O (eC.symm u) i) *
            ((if j = 0 then p0 r else p1 r) * O (eC.symm u) j) =
            (∑ r : Qubit, star (if i = 0 then p0 r else p1 r) * (if j = 0 then p0 r else p1 r)) *
            (∑ u : CompVert h C, star (O (eC.symm u) i) * O (eC.symm u) j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hFac, hOip]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one, Fin.sum_univ_two]
          fin_cases i; exact hp0N; exact hp1N
        · simp [hij]
      let fcols := fin4Cols (fvec 0) (fvec 1) (Jmap (fvec 0)) (Jmap (fvec 1))
      let Uf := fin4Mat e4 (fvec 0) (fvec 1) (Jmap (fvec 0)) (Jmap (fvec 1))
      have hUfR : Uf * Ufᴴ = 1 := (fin4_cols_unitary e4 (fvec 0) (fvec 1) (Jmap (fvec 0)) (Jmap (fvec 1))
        (by simpa using hfIP 0 0) (by simpa using hfIP 1 1)
        (by rw [hJ_ip]; simpa using hfIP 0 0) (by rw [hJ_ip]; simpa using hfIP 1 1)
        (by simpa using hfIP 0 1)
        (hO_QP (fvec 0) (Jmap (fvec 0)) (hfKer 0) (hJ_PC0 (fvec 0) (hfKer 0)))
        (hO_QP (fvec 0) (Jmap (fvec 1)) (hfKer 0) (hJ_PC0 (fvec 1) (hfKer 1)))
        (hO_QP (fvec 1) (Jmap (fvec 0)) (hfKer 1) (hJ_PC0 (fvec 0) (hfKer 0)))
        (hO_QP (fvec 1) (Jmap (fvec 1)) (hfKer 1) (hJ_PC0 (fvec 1) (hfKer 1)))
        (by rw [hJ_ip]; simpa using hfIP 1 0)).2
      refine ⟨fun i => if i = 0 then p0 else p1, fun i => αvec i, ?_, ?_⟩
      · intro i _ _
        rcases qubit_eq_zero_or_one i with rfl | rfl
        · simpa [fvec] using hRC_of_QC (fvec 0) (hfKer 0)
        · have h10' : (1 : Qubit) ≠ 0 := by decide
          simpa [fvec, h10'] using hRC_of_QC (fvec 1) (hfKer 1)
      · intro j
        let colj : Qubit × CompVert h C → ℂ := fun ru => M ru j
        have hcolj_ker : QC *ᵥ colj = 0 := by
          ext ru; simpa [colj, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hQC_M ru) j
        refine ⟨star (fvec 0) ⬝ᵥ colj, star (fvec 1) ⬝ᵥ colj, fun ru => ?_⟩
        change colj ru = _
        have hId : colj ru = ((Uf * Ufᴴ) *ᵥ colj) ru := by rw [hUfR, Matrix.one_mulVec]
        rw [hId, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Uf, fin4Mat, Matrix.conjTranspose_apply]
        have hSum4 : ∑ sv : Qubit × CompVert h C, fcols (e4 sv) ru *
            ∑ x : Qubit × CompVert h C, star (fcols (e4 sv) x) * colj x =
            ∑ k : Fin 4, fcols k ru * (star (fcols k) ⬝ᵥ colj) :=
          Fintype.sum_equiv e4 _ _ (fun _ => rfl)
        rw [hSum4, Fin.sum_univ_four]
        have h2 : star (fcols 2) ⬝ᵥ colj = 0 :=
          hOrthQP (Jmap (fvec 0)) colj (hJ_PC0 (fvec 0) (hfKer 0)) hcolj_ker
        have h3 : star (fcols 3) ⬝ᵥ colj = 0 :=
          hOrthQP (Jmap (fvec 1)) colj (hJ_PC0 (fvec 1) (hfKer 1)) hcolj_ker
        have h10' : (1 : Qubit) ≠ 0 := by decide
        change fvec 0 ru * (star (fvec 0) ⬝ᵥ colj) + fvec 1 ru * (star (fvec 1) ⬝ᵥ colj) +
          fcols 2 ru * (star (fcols 2) ⬝ᵥ colj) + fcols 3 ru * (star (fcols 3) ⬝ᵥ colj) = _
        rw [h2, h3]
        simp only [mul_zero, add_zero, fvec, dotProduct, ↓reduceIte, h10']
        ring

/-- **Lemma Z2 + Z3 Combined (`c4_lemma_Z2_Z3_component_pair`):**
For ANY `localLiftA g ∈ ctx.G` (`gᴴ * g = 1, g * gᴴ = 1`) and ANY two distinct components `C₁ ≠ C₂`:
1. `Δg g pauliZ i j = 0` for all `i ∈ C₁, j ∈ C₂`, AND
2. If `∃ O i j, compOf i = C₁ ∧ compOf j = C₂ ∧ Δg g O i j ≠ 0`, then there exist `sA ≠ sB` and unit
   vectors `α` (on `C₁`) and `β` (on `C₂`) with `g (|c> ⊗ α) = |sA> ⊗ p_c`, `g (|c> ⊗ β) = |sB> ⊗ q_c`,
   and `⟨p_0 | q_0⟩ ≠ 0`! -/
private lemma c4_lemma_Z2_Z3_component_pair (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (C₁ C₂ : GraphComp h.H h.hermitian) (hCne : C₁ ≠ C₂) :
    (∀ i j : Bus B, compOf h.H h.hermitian i = C₁ → compOf h.H h.hermitian j = C₂ →
      Δg g pauliZ i j = 0) ∧
    ((∃ (O : QMat) (i j : Bus B), compOf h.H h.hermitian i = C₁ ∧ compOf h.H h.hermitian j = C₂ ∧
        Δg g O i j ≠ 0) →
      ∃ (sA sB oA oB : Qubit) (α β : Bus B → ℂ),
        sA ≠ sB ∧ oA ≠ oB ∧
        (∀ m, compOf h.H h.hermitian m ≠ C₁ → α m = 0) ∧
        (∀ m, compOf h.H h.hermitian m ≠ C₂ → β m = 0) ∧
        (∀ m, m.1 ≠ oA → α m = 0) ∧
        (∀ m, m.1 ≠ oB → β m = 0) ∧
        (∑ m, star (α m) * α m = 1) ∧
        (∑ m, star (β m) * β m = 1) ∧
        (∀ (c r : Qubit) (m : Bus B), r ≠ sA →
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0) ∧
        (∀ (c r : Qubit) (m : Bus B), r ≠ sB →
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then β x.2 else 0)) (r, m) = 0) ∧
        (∑ m : Bus B, star ((gBlk g sA 0 *ᵥ α) m) * (gBlk g sB 0 *ᵥ β) m ≠ 0)) := by
  obtain ⟨θ, hθUnit, hθSym, _⟩ := exists_strictB2L_phase_gauge h
  set W := z2W h g θ C₁ C₂
  have hRAW_RBW := c4_z2_RAW_RBW_zero ctx h g hg hgL hgR θ hθUnit hθSym C₁ C₂ hCne
  -- Product-vector `n = ±z` lock via Lemma Z3:
  have hProdLock {C : GraphComp h.H h.hermitian}
      (p : Qubit → ℂ) (α : CompVert h C → ℂ) (hp : p ≠ 0) (hα : α ≠ 0)
      (hKer : z2R h g θ C *ᵥ (fun ru => p ru.1 * α ru.2) = 0) :
      ∃ s : Qubit, (∀ r, r ≠ s → p r = 0) ∧
        let αg : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C then θ m * star (α ⟨m, hm⟩) else 0
        (∀ m, compOf h.H h.hermitian m ≠ C → αg m = 0) ∧
        (αg ≠ 0) ∧
        (∀ (c r : Qubit) (m : Bus B), r ≠ s →
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (r, m) = 0) := by
    let αg : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C then θ m * star (α ⟨m, hm⟩) else 0
    have hαgSupp : ∀ m, compOf h.H h.hermitian m ≠ C → αg m = 0 := fun m hm => dif_neg hm
    have hαgNe : αg ≠ 0 := by
      intro h0; apply hα; ext ⟨m, hm⟩
      have h1 := congrFun h0 m; simp only [αg, hm, ↓reduceDIte, Pi.zero_apply] at h1
      have hθne : θ m ≠ 0 := fun hθ0 => by have := hθUnit m; rw [hθ0, mul_zero] at this; exact zero_ne_one this
      exact star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hθne)
    let v : Qubit → ℂ := fun r => star (p r)
    have hvNe : v ≠ 0 := fun h0 => hp (by ext r; exact star_eq_zero.mp (congrFun h0 r))
    have hOrth (c : Qubit) (m : Bus B) :
        v 1 * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (0, m) -
        v 0 * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (1, m) = 0 := by
      have h1 := congrArg star (congrFun hKer (c, m))
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h1
      simp only [z2R, z2T, Pi.zero_apply, star_zero, Fin.sum_univ_two, star_add, star_sum, star_mul',
        star_star, z2J, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, star_neg, mul_zero, add_zero, zero_add,
        mul_one, mul_neg, neg_mul] at h1
      have hSumEq (r : Qubit) :
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (r, m) =
          ∑ u : CompVert h C, g (r, m) (c, u.1) * (θ u.1 * star (α u)) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
        · simp only [↓reduceIte]
          have hSub : ∑ k : Bus B, g (r, m) (c, k) * αg k =
              ∑ k ∈ Finset.univ.filter (fun k : Bus B => compOf h.H h.hermitian k = C),
                g (r, m) (c, k) * αg k := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            rw [hαgSupp k (fun hEq => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq⟩)), mul_zero]
          rw [hSub, Finset.sum_subtype (p := fun k : Bus B => compOf h.H h.hermitian k = C)
            (Finset.univ.filter _) (fun _ => by simp)]
          refine Finset.sum_congr rfl fun u _ => by simp [αg, u.2]
        · intro a _ hac; exact Finset.sum_eq_zero fun k _ => by simp [hac]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      rw [hSumEq 0, hSumEq 1]
      simp only [v, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at h1 ⊢
      have hEq : ∑ u : CompVert h C,
          (star (p 1) * (g (0, m) (c, u.1) * (θ u.1 * star (α u))) -
           star (p 0) * (g (1, m) (c, u.1) * (θ u.1 * star (α u)))) =
          ∑ u : CompVert h C,
            (star (p 0) * star (α u) * -(g (1, m) (c, u.1) * θ u.1) +
             star (p 1) * star (α u) * (g (0, m) (c, u.1) * θ u.1)) :=
        Finset.sum_congr rfl fun u _ => by ring
      rw [hEq]
      simpa only [mul_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm] using h1
    have hvNormPos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
      have h1 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0; push_neg at h0; apply hvNe; ext q; fin_cases q <;> simp [h0]
      rcases h1 with h0 | h1
      · linarith [Complex.normSq_pos.mpr h0, Complex.normSq_nonneg (v 1)]
      · linarith [Complex.normSq_nonneg (v 0), Complex.normSq_pos.mpr h1]
    let nv : ℂ := star (v 0) * v 0 + star (v 1) * v 1
    have hnvNe : nv ≠ 0 := by
      have hEq : nv = ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [nv, Complex.add_re, Complex.ofReal_re, star_mul_self_re]
        · simp only [nv, Complex.add_im, Complex.ofReal_im, star_mul_self_im, add_zero]
      rw [hEq]; exact Complex.ofReal_ne_zero.mpr hvNormPos.ne'
    let pc (c : Qubit) (m : Bus B) : ℂ :=
      (star (v 0) * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (0, m) +
       star (v 1) * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0)) (1, m)) / nv
    have hFactor (c : Qubit) :
        g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αg x.2 else 0) =
        fun x : Qubit × Bus B => v x.1 * pc c x.2 := by
      ext ⟨r, m⟩
      have hO := hOrth c m
      fin_cases r
      · simp only [pc, Fin.zero_eta]; field_simp [hnvNe]
        change _ * (star (v 0) * v 0 + star (v 1) * v 1) = _
        linear_combination star (v 1) * hO
      · simp only [pc, Fin.mk_one]; field_simp [hnvNe]
        change _ * (star (v 0) * v 0 + star (v 1) * v 1) = _
        linear_combination -star (v 0) * hO
    have hp0Ne : pc 0 ≠ 0 := by
      intro h0
      have hG0 : g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then αg x.2 else 0) = 0 := by
        rw [hFactor 0]; ext ⟨r, m⟩; simp [h0]
      have h1 : (fun x : Qubit × Bus B => if x.1 = 0 then αg x.2 else 0) = 0 := by
        have := congrArg (gᴴ *ᵥ ·) hG0
        dsimp only at this
        rw [Matrix.mulVec_mulVec, hgL, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      apply hαgNe; ext m; simpa using congrFun h1 (0, m)
    have hMap0 (r : Qubit) (m : Bus B) :
        (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * pc 0 x.2)) (r, m) =
        if r = 0 then (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * pc 0 x.2)) (0, m) else 0 := by
      rw [← hFactor 0, Matrix.mulVec_mulVec, hgL, Matrix.one_mulVec]; simp
    have hMap1 (r : Qubit) (m : Bus B) :
        (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * pc 1 x.2)) (r, m) =
        if r = 1 then (gᴴ *ᵥ (fun x : Qubit × Bus B => v x.1 * pc 0 x.2)) (0, m) else 0 := by
      rw [← hFactor 1, ← hFactor 0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgL, Matrix.one_mulVec,
        Matrix.one_mulVec]; simp
    rcases c4_lemma_Z3_n_eq_pm_z ctx h g hg hgR v (pc 0) (pc 1) hp0Ne hMap0 hMap1 with hv0 | hv1
    · refine ⟨1, fun r hr => by fin_cases r; exact star_eq_zero.mp hv0; exact (hr rfl).elim,
        hαgSupp, hαgNe, fun c r m hr => by rw [hFactor c]; fin_cases r; simp [hv0]; exact (hr rfl).elim⟩
    · refine ⟨0, fun r hr => by fin_cases r; exact (hr rfl).elim; exact star_eq_zero.mp hv1,
        hαgSupp, hαgNe, fun c r m hr => by rw [hFactor c]; fin_cases r; exact (hr rfl).elim; simp [hv1]⟩
  -- `W = 0` case:
  by_cases hW0 : W = 0
  · refine ⟨?_, ?_⟩
    · intro i j hi hj
      have hDss (s : Qubit) : Δg g (Matrix.single s s (1 : ℂ)) i j = 0 := by
        have hs : W (s, ⟨i, hi⟩) (s, ⟨j, hj⟩) = 0 := by rw [hW0]; rfl
        dsimp only [W, z2W, gaugeM] at hs
        have hθi : star (θ i) ≠ 0 := fun h0 => by have := hθUnit i; rw [h0, zero_mul] at this; exact zero_ne_one this
        have hθj : θ j ≠ 0 := fun h0 => by have := hθUnit j; rw [h0, mul_zero] at this; exact zero_ne_one this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by norm_num))).resolve_right hθj)).resolve_left hθi
      have hZ : pauliZ = Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + (-1 : ℂ) • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
      rw [hZ, Δg_add, Δg_smul, Matrix.add_apply, Matrix.smul_apply, hDss 0, hDss 1]; simp
    · rintro ⟨O, i, j, hi, hj, hNe⟩
      have hO : O = O 0 0 • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + O 0 1 • Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) +
          O 1 0 • Matrix.single (1 : Qubit) (0 : Qubit) (1 : ℂ) + O 1 1 • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp
      have hDrs (r s : Qubit) : Δg g (Matrix.single r s (1 : ℂ)) i j = 0 := by
        have hrs : W (r, ⟨i, hi⟩) (s, ⟨j, hj⟩) = 0 := by rw [hW0]; rfl
        dsimp only [W, z2W, gaugeM] at hrs
        have hθi : star (θ i) ≠ 0 := fun h0 => by have := hθUnit i; rw [h0, zero_mul] at this; exact zero_ne_one this
        have hθj : θ j ≠ 0 := fun h0 => by have := hθUnit j; rw [h0, mul_zero] at this; exact zero_ne_one this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hrs).resolve_left (by norm_num))).resolve_right hθj)).resolve_left hθi
      rw [hO] at hNe
      simp only [Δg_add, Δg_smul, Matrix.add_apply, Matrix.smul_apply, hDrs, smul_zero, add_zero] at hNe
      exact (hNe rfl).elim
  -- `W ≠ 0` case:
  have hWtr (u : CompVert h C₁) (v : CompVert h C₂) : W (0, u) (0, v) + W (1, u) (1, v) = 0 := by
    have hE01 : Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    dsimp only [W, z2W]
    rw [← mul_add, ← Matrix.add_apply, ← gaugeM_add, ← Δg_add, hE01, Δg_one g hgL]
    simp [gaugeM]
  have hWHtr (v : CompVert h C₂) (u : CompVert h C₁) : Wᴴ (0, v) (0, u) + Wᴴ (1, v) (1, u) = 0 := by
    simp only [Matrix.conjTranspose_apply, ← star_add, hWtr u v, star_zero]
  have hWHne : Wᴴ ≠ 0 := fun h0 => hW0 (by rw [← Matrix.conjTranspose_conjTranspose W, h0, Matrix.conjTranspose_zero])
  obtain ⟨pA, αA, hAker, hAspan⟩ := c4_z2_ker_product_span ctx h g hg hgL θ hθUnit hθSym C₁ C₂ W hW0 hWtr hRAW_RBW.1
  obtain ⟨pB, αB, hBker, hBspan⟩ := c4_z2_ker_product_span ctx h g hg hgL θ hθUnit hθSym C₂ C₁ Wᴴ hWHne hWHtr hRAW_RBW.2
  have hSgZ_iff (s : Qubit) (x : Bus B → ℂ) :
      (∀ (c r : Qubit) (m : Bus B), r ≠ s →
        (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (r, m) = 0) ↔
      Sg g pauliZ *ᵥ x = (if s = 0 then (1 : ℂ) else -1) • x := by
    have hE00 : (1 : QMat) + pauliZ = (2 : ℂ) • Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> (simp [pauliZ]; try norm_num)
    have hE11 : (1 : QMat) + (-1 : ℂ) • pauliZ = (2 : ℂ) • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> (simp [pauliZ]; try norm_num)
    have hKerEqq (q : Qubit) :
        Sg g (Matrix.single q q (1 : ℂ)) *ᵥ x = 0 ↔
        ∀ (c : Qubit) (m : Bus B), (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (q, m) = 0 := by
      constructor
      · intro h0 c m
        have hTerm (a : Qubit) :
            star x ⬝ᵥ (gBlk (mgMat g (Matrix.single q q 1)) a a *ᵥ x) =
            ∑ k : Bus B,
              star ((g *ᵥ (fun y : Qubit × Bus B => if y.1 = a then x y.2 else 0)) (q, k)) *
              (g *ᵥ (fun y : Qubit × Bus B => if y.1 = a then x y.2 else 0)) (q, k) := by
          have hVec (k : Bus B) :
              (g *ᵥ (fun y : Qubit × Bus B => if y.1 = a then x y.2 else 0)) (q, k) =
              ∑ j : Bus B, g (q, k) (a, j) * x j := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp
            · intro b _ hba; exact Finset.sum_eq_zero fun j _ => by simp [hba]
            · intro ha; exact (ha (Finset.mem_univ a)).elim
          simp_rw [hVec, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, gBlk, mgMat, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hEntry : (gᴴ * (Matrix.single q q (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (a, i) (a, j) =
              ∑ k : Bus B, star (g (q, k) (a, i)) * g (q, k) (a, j) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
              · rw [Finset.sum_eq_single k]
                · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
                · intro l _ hlk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hlk]
                · intro hk; exact (hk (Finset.mem_univ k)).elim
              · intro b _ hbq; exact Finset.sum_eq_zero fun l _ => by simp [Matrix.kroneckerMap_apply, Ne.symm hbq]
              · intro hq; exact (hq (Finset.mem_univ q)).elim
            · intro b _ hbq
              refine Finset.sum_eq_zero fun k _ => ?_
              have hz : (gᴴ * (Matrix.single q q (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, i) (b, k) = 0 := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type]
                exact Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun l _ => by
                  simp [Matrix.kroneckerMap_apply, Ne.symm hbq]
              rw [hz, zero_mul]
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          rw [hEntry, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        have hIp : star x ⬝ᵥ (Sg g (Matrix.single q q 1) *ᵥ x) = 0 := by rw [h0, dotProduct_zero]
        simp only [Sg, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul, hTerm 0, hTerm 1] at hIp
        have hSum0 : (∑ k : Bus B, star ((g *ᵥ (fun y : Qubit × Bus B => if y.1 = 0 then x y.2 else 0)) (q, k)) *
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = 0 then x y.2 else 0)) (q, k)) +
          (∑ k : Bus B, star ((g *ᵥ (fun y : Qubit × Bus B => if y.1 = 1 then x y.2 else 0)) (q, k)) *
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = 1 then x y.2 else 0)) (q, k)) = 0 :=
          (mul_eq_zero.mp hIp).resolve_left (by norm_num)
        have hRe := congrArg Complex.re hSum0
        simp only [Complex.add_re, Complex.re_sum, Complex.zero_re] at hRe
        have hNN (a : Qubit) : 0 ≤ ∑ k : Bus B,
            (star ((g *ᵥ (fun y : Qubit × Bus B => if y.1 = a then x y.2 else 0)) (q, k)) *
             (g *ᵥ (fun y : Qubit × Bus B => if y.1 = a then x y.2 else 0)) (q, k)).re :=
          Finset.sum_nonneg fun k _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _
        have hc0 : ∑ k : Bus B,
            (star ((g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (q, k)) *
             (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (q, k)).re = 0 := by
          rcases qubit_eq_zero_or_one c with rfl | rfl <;> linarith [hNN 0, hNN 1]
        have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
          rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hc0 m (Finset.mem_univ m)
        rw [star_mul_self_re] at hm0
        exact Complex.normSq_eq_zero.mp hm0
      · intro hAll
        ext i
        simp only [Sg, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
          Pi.zero_apply, smul_eq_mul]
        have hBlk0 (c : Qubit) : (gBlk (mgMat g (Matrix.single q q 1)) c c *ᵥ x) i = 0 := by
          have h1 : (mgMat g (Matrix.single q q 1) *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (c, i) = 0 := by
            simp only [mgMat]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            have hMid : (Matrix.single q q (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *ᵥ
                (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) = 0 := by
              ext ⟨r, m⟩
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
              by_cases ha : a = q
              · subst ha; rw [hAll c k, mul_zero]
              · simp [Matrix.kroneckerMap_apply, Ne.symm ha]
            rw [hMid, Matrix.mulVec_zero]; rfl
          have h1' : (mgMat g (Matrix.single q q 1) *ᵥ (fun y : Qubit × Bus B => if y.1 = c then x y.2 else 0)) (c, i) =
              (gBlk (mgMat g (Matrix.single q q 1)) c c *ᵥ x) i := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
            · simp [Matrix.mulVec, dotProduct, gBlk]
            · intro a _ hac; exact Finset.sum_eq_zero fun k _ => by simp [hac]
            · intro hc; exact (hc (Finset.mem_univ c)).elim
          rw [← h1', h1]
        rw [hBlk0 0, hBlk0 1]; ring
    rcases qubit_eq_zero_or_one s with rfl | rfl
    · simp only [↓reduceIte, one_smul]
      have hRel : (1 : CMatrix (Bus B) (Bus B)) - Sg g pauliZ = (2 : ℂ) • Sg g (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ)) := by
        have h1 := congrArg (Sg g) hE11
        rw [Sg_add, Sg_smul, Sg_smul, Sg_one g hgL] at h1
        ext a b; have := congrFun (congrFun h1 a) b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
        linear_combination this
      constructor
      · intro hAll
        have h0 : Sg g (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ)) *ᵥ x = 0 :=
          (hKerEqq 1).mpr (fun c m => hAll c 1 m (by decide))
        have hSub : ((1 : CMatrix (Bus B) (Bus B)) - Sg g pauliZ) *ᵥ x = 0 := by
          rw [hRel, Matrix.smul_mulVec, h0, smul_zero]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hSub
        exact (sub_eq_zero.mp hSub).symm
      · intro hEig c r m hr
        have hr1 : r = 1 := by fin_cases r; exact (hr rfl).elim; rfl
        subst hr1
        have h0 : Sg g (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ)) *ᵥ x = 0 := by
          have h2 : (2 : ℂ) • (Sg g (Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ)) *ᵥ x) = 0 := by
            rw [← Matrix.smul_mulVec, ← hRel, Matrix.sub_mulVec, Matrix.one_mulVec, hEig, sub_self]
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact (hKerEqq 1).mp h0 c m
    · have h10 : (1 : Qubit) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, neg_smul, one_smul]
      have hRel : (1 : CMatrix (Bus B) (Bus B)) + Sg g pauliZ = (2 : ℂ) • Sg g (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)) := by
        have h1 := congrArg (Sg g) hE00
        rw [Sg_add, Sg_smul, Sg_one g hgL] at h1
        exact h1
      constructor
      · intro hAll
        have h0 : Sg g (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)) *ᵥ x = 0 :=
          (hKerEqq 0).mpr (fun c m => hAll c 0 m (by decide))
        have hAdd : ((1 : CMatrix (Bus B) (Bus B)) + Sg g pauliZ) *ᵥ x = 0 := by
          rw [hRel, Matrix.smul_mulVec, h0, smul_zero]
        rw [Matrix.add_mulVec, Matrix.one_mulVec] at hAdd
        ext m; have := congrFun hAdd m; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢; linear_combination this
      · intro hEig c r m hr
        have hr0 : r = 0 := by fin_cases r; rfl; exact (hr rfl).elim
        subst hr0
        have h0 : Sg g (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)) *ᵥ x = 0 := by
          have h2 : (2 : ℂ) • (Sg g (Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ)) *ᵥ x) = 0 := by
            rw [← Matrix.smul_mulVec, ← hRel, Matrix.add_mulVec, Matrix.one_mulVec, hEig, add_neg_cancel]
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        exact (hKerEqq 0).mp h0 c m
  have hGaugeReal (i j : Bus B) : star (gaugeM θ (Sg g pauliZ) i j) = gaugeM θ (Sg g pauliZ) i j := by
    have hH : (gaugeM θ (Sg g pauliZ))ᴴ = gaugeM θ (Sg g pauliZ) := by
      rw [← gaugeM_conjTranspose, Sg_conjTranspose, pauliZ_herm]
    have hT := gaugeM_inStrictB2L_transpose h θ hθSym (c4_S_M01_M10_in_strictB2L ctx h g hg pauliZ).1
    have h1 : star (gaugeM θ (Sg g pauliZ) j i) = gaugeM θ (Sg g pauliZ) i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH i) j
    have h2 : gaugeM θ (Sg g pauliZ) j i = gaugeM θ (Sg g pauliZ) i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    rw [h2] at h1; exact h1
  have hProdEig {C : GraphComp h.H h.hermitian} (s : Qubit)
      (p : Qubit → ℂ) (α : CompVert h C → ℂ) (hp : p s ≠ 0) (hα : α ≠ 0)
      (hKer : z2R h g θ C *ᵥ (fun ru => p ru.1 * α ru.2) = 0) :
      let x : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C then θ m * α ⟨m, hm⟩ else 0
      Sg g pauliZ *ᵥ x = (if s = 0 then (1 : ℂ) else -1) • x := by
    have hpNe : p ≠ 0 := fun h0 => hp (by rw [h0]; rfl)
    obtain ⟨s', hs', _, _, hMap⟩ := hProdLock p α hpNe hα hKer
    have hsEq : s' = s := by by_contra hne; exact hp (hs' s (Ne.symm hne))
    rw [hsEq] at hMap
    let xbar : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C then θ m * star (α ⟨m, hm⟩) else 0
    have hEigBar : Sg g pauliZ *ᵥ xbar = (if s = 0 then (1 : ℂ) else -1) • xbar := (hSgZ_iff s xbar).mp hMap
    let x : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C then θ m * α ⟨m, hm⟩ else 0
    ext i
    have hGbar : (gaugeM θ (Sg g pauliZ) *ᵥ (fun m => star (θ m) * xbar m)) i =
        (if s = 0 then (1 : ℂ) else -1) * (star (θ i) * xbar i) := by
      have h1 := congrFun hEigBar i
      simp only [Matrix.mulVec, dotProduct, gaugeM, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      calc ∑ j, star (θ i) * Sg g pauliZ i j * θ j * (star (θ j) * xbar j)
          = star (θ i) * ∑ j, Sg g pauliZ i j * xbar j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hj : θ j * star (θ j) = 1 := by rw [mul_comm, hθUnit j]
            calc star (θ i) * Sg g pauliZ i j * θ j * (star (θ j) * xbar j)
                = star (θ i) * Sg g pauliZ i j * (θ j * star (θ j)) * xbar j := by ring
              _ = star (θ i) * (Sg g pauliZ i j * xbar j) := by rw [hj, mul_one]; ring
        _ = star (θ i) * ((if s = 0 then (1 : ℂ) else -1) * xbar i) := by rw [h1]
        _ = _ := by ring
    have hConj := congrArg star hGbar
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', star_star, hGaugeReal] at hConj
    have hStarEq (m : Bus B) : θ m * star (xbar m) = star (θ m) * x m := by
      dsimp only [xbar, x]
      by_cases hm : compOf h.H h.hermitian m = C
      · simp only [hm, ↓reduceDIte, star_mul', star_star]
        have h1 : θ m * star (θ m) = 1 := by rw [mul_comm, hθUnit m]
        calc θ m * (star (θ m) * α ⟨m, hm⟩) = (θ m * star (θ m)) * α ⟨m, hm⟩ := by ring
          _ = (star (θ m) * θ m) * α ⟨m, hm⟩ := by rw [h1, hθUnit m]
          _ = star (θ m) * (θ m * α ⟨m, hm⟩) := by ring
      · simp [hm]
    simp_rw [hStarEq] at hConj
    have hSignReal : star (if s = 0 then (1 : ℂ) else (-1 : ℂ)) = if s = 0 then (1 : ℂ) else -1 := by
      rcases qubit_eq_zero_or_one s with rfl | rfl <;> simp
    rw [hSignReal] at hConj
    have hMul := congrArg (θ i * ·) hConj
    have hθi : θ i * star (θ i) = 1 := by rw [mul_comm, hθUnit i]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, gaugeM, Finset.mul_sum] at hMul ⊢
    have hLHS : ∑ j, θ i * (star (θ i) * Sg g pauliZ i j * θ j * (star (θ j) * x j)) =
        ∑ j, Sg g pauliZ i j * x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : θ j * star (θ j) = 1 := by rw [mul_comm, hθUnit j]
      calc θ i * (star (θ i) * Sg g pauliZ i j * θ j * (star (θ j) * x j))
          = (θ i * star (θ i)) * Sg g pauliZ i j * (θ j * star (θ j)) * x j := by ring
        _ = Sg g pauliZ i j * x j := by rw [hθi, hj, one_mul, mul_one]
    rw [hLHS] at hMul
    calc ∑ j, Sg g pauliZ i j * x j
        = θ i * ((if s = 0 then (1 : ℂ) else -1) * (star (θ i) * x i)) := hMul
      _ = (if s = 0 then (1 : ℂ) else -1) * ((θ i * star (θ i)) * x i) := by ring
      _ = (if s = 0 then (1 : ℂ) else -1) * x i := by rw [hθi, one_mul]
  have hSameEigDeltaZero (s : Qubit) (αg βg : Bus B → ℂ)
      (hαS : ∀ m, compOf h.H h.hermitian m ≠ C₁ → αg m = 0)
      (hβS : ∀ m, compOf h.H h.hermitian m ≠ C₂ → βg m = 0)
      (hαE : Sg g pauliZ *ᵥ αg = (if s = 0 then (1 : ℂ) else -1) • αg)
      (hβE : Sg g pauliZ *ᵥ βg = (if s = 0 then (1 : ℂ) else -1) • βg) :
      star αg ⬝ᵥ (Δg g (Matrix.single s s 1) *ᵥ βg) = 0 := by
    have hMapB := (hSgZ_iff s βg).mpr hβE
    have hIPc (c : Qubit) : star αg ⬝ᵥ (gBlk (mgMat g (Matrix.single s s 1)) c c *ᵥ βg) = 0 := by
      have hLift : (Matrix.single s s (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *ᵥ
          (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then βg y.2 else 0)) =
          g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then βg y.2 else 0) := by
        ext ⟨r, m⟩
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        by_cases hrs : r = s
        · subst hrs
          rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single m]
            · simp [Matrix.kroneckerMap_apply]
            · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hkm)]
            · intro hm; exact (hm (Finset.mem_univ m)).elim
          · intro a _ har; exact Finset.sum_eq_zero fun k _ => by simp [Matrix.kroneckerMap_apply, Ne.symm har]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        · rw [hMapB c r m hrs]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hrs]
      have hFull : star (fun y : Qubit × Bus B => if y.1 = c then αg y.2 else 0) ⬝ᵥ
          (mgMat g (Matrix.single s s 1) *ᵥ (fun y : Qubit × Bus B => if y.1 = c then βg y.2 else 0)) = 0 := by
        simp only [mgMat]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLift, Matrix.mulVec_mulVec, hgL, Matrix.one_mulVec]
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
        · simp only [Pi.star_apply, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : compOf h.H h.hermitian m = C₁
          · rw [hβS m (by rw [hm]; exact hCne), mul_zero]
          · rw [hαS m hm, star_zero, zero_mul]
        · intro a _ hac; exact Finset.sum_eq_zero fun m _ => by simp [hac]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      have hEqFull : star (fun y : Qubit × Bus B => if y.1 = c then αg y.2 else 0) ⬝ᵥ
          (mgMat g (Matrix.single s s 1) *ᵥ (fun y : Qubit × Bus B => if y.1 = c then βg y.2 else 0)) =
          star αg ⬝ᵥ (gBlk (mgMat g (Matrix.single s s 1)) c c *ᵥ βg) := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
        · simp only [dotProduct, Pi.star_apply, ↓reduceIte]
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp [Matrix.mulVec, dotProduct, gBlk]
          · intro a _ hac; exact Finset.sum_eq_zero fun k _ => by simp [hac]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        · intro a _ hac; exact Finset.sum_eq_zero fun m _ => by simp [hac]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      rw [← hEqFull, hFull]
    simp only [Δg, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
      hIPc 0, hIPc 1, sub_self, smul_zero]
  have hColEig (r : Qubit) (sv : Qubit × CompVert h C₂) :
      let x : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * W (r, ⟨m, hm⟩) sv else 0
      Sg g pauliZ *ᵥ x = (if r = 0 then (1 : ℂ) else -1) • x := by
    obtain ⟨c0, c1, hSp⟩ := hAspan sv
    let x0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * αA 0 ⟨m, hm⟩ else 0
    let x1 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * αA 1 ⟨m, hm⟩ else 0
    have hXeq : (fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * W (r, ⟨m, hm⟩) sv else 0) =
        (c0 * pA 0 r) • x0 + (c1 * pA 1 r) • x1 := by
      ext m
      by_cases hm : compOf h.H h.hermitian m = C₁
      · simp only [hm, ↓reduceDIte, x0, x1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSp (r, ⟨m, hm⟩)]; ring
      · simp [hm, x0, x1]
    have hTerm (i : Fin 2) (ci : ℂ) :
        let xi : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * αA i ⟨m, hm⟩ else 0
        Sg g pauliZ *ᵥ ((ci * pA i r) • xi) = (if r = 0 then (1 : ℂ) else -1) • ((ci * pA i r) • xi) := by
      intro xi
      by_cases hp : pA i r = 0
      · simp [hp]
      · by_cases hα : αA i = 0
        · have hxi : xi = 0 := by ext m; by_cases hm : compOf h.H h.hermitian m = C₁ <;> simp [xi, hα]
          simp [hxi]
        · have hpNe : pA i ≠ 0 := fun h0 => hp (by rw [h0]; rfl)
          rw [Matrix.mulVec_smul, hProdEig r (pA i) (αA i) hp hα (hAker i hpNe hα), smul_comm]
    dsimp only; rw [hXeq, Matrix.mulVec_add, hTerm 0 c0, hTerm 1 c1, smul_add]
  have hRowEig (s : Qubit) (ru : Qubit × CompVert h C₁) :
      let y : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * star (W ru (s, ⟨m, hm⟩)) else 0
      Sg g pauliZ *ᵥ y = (if s = 0 then (1 : ℂ) else -1) • y := by
    obtain ⟨d0, d1, hSp⟩ := hBspan ru
    let y0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * αB 0 ⟨m, hm⟩ else 0
    let y1 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * αB 1 ⟨m, hm⟩ else 0
    have hYeq : (fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * star (W ru (s, ⟨m, hm⟩)) else 0) =
        (d0 * pB 0 s) • y0 + (d1 * pB 1 s) • y1 := by
      ext m
      by_cases hm : compOf h.H h.hermitian m = C₂
      · have hEq := hSp (s, ⟨m, hm⟩)
        simp only [Matrix.conjTranspose_apply] at hEq
        simp only [hm, ↓reduceDIte, y0, y1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEq]; ring
      · simp [hm, y0, y1]
    have hTerm (j : Fin 2) (dj : ℂ) :
        let yj : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * αB j ⟨m, hm⟩ else 0
        Sg g pauliZ *ᵥ ((dj * pB j s) • yj) = (if s = 0 then (1 : ℂ) else -1) • ((dj * pB j s) • yj) := by
      intro yj
      by_cases hp : pB j s = 0
      · simp [hp]
      · by_cases hβ : αB j = 0
        · have hyj : yj = 0 := by ext m; by_cases hm : compOf h.H h.hermitian m = C₂ <;> simp [yj, hβ]
          simp [hyj]
        · have hpNe : pB j ≠ 0 := fun h0 => hp (by rw [h0]; rfl)
          rw [Matrix.mulVec_smul, hProdEig s (pB j) (αB j) hp hβ (hBker j hpNe hβ), smul_comm]
    dsimp only; rw [hYeq, Matrix.mulVec_add, hTerm 0 d0, hTerm 1 d1, smul_add]
  have hEvalForm (r s : Qubit) (v0 : CompVert h C₂) :
      let α0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * W (r, ⟨m, hm⟩) (s, v0) else 0
      let β0 : Bus B → ℂ := fun m =>
        if hm : compOf h.H h.hermitian m = C₂ then
          θ m * ∑ u : CompVert h C₁, W (r, u) (s, v0) * star (W (r, u) (s, ⟨m, hm⟩))
        else 0
      (2 : ℂ) * (star α0 ⬝ᵥ (Δg g (Matrix.single r s 1) *ᵥ β0)) =
        ∑ v : CompVert h C₂, star (∑ u : CompVert h C₁, star (W (r, u) (s, v0)) * W (r, u) (s, v)) *
          (∑ u : CompVert h C₁, star (W (r, u) (s, v0)) * W (r, u) (s, v)) := by
    intro α0 β0
    have hExpand : star α0 ⬝ᵥ (Δg g (Matrix.single r s 1) *ᵥ β0) =
        ∑ u : CompVert h C₁, ∑ v : CompVert h C₂, star (W (r, u) (s, v0)) *
          gaugeM θ (Δg g (Matrix.single r s 1)) u.1 v.1 *
          (∑ u' : CompVert h C₁, W (r, u') (s, v0) * star (W (r, u') (s, v))) := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      have hSub1 : ∑ i : Bus B, star (α0 i) * ∑ j : Bus B, Δg g (Matrix.single r s 1) i j * β0 j =
          ∑ i ∈ Finset.univ.filter (fun m : Bus B => compOf h.H h.hermitian m = C₁),
            star (α0 i) * ∑ j ∈ Finset.univ.filter (fun m : Bus B => compOf h.H h.hermitian m = C₂),
              Δg g (Matrix.single r s 1) i j * β0 j := by
        symm
        calc _ = ∑ i ∈ Finset.univ.filter (fun m : Bus B => compOf h.H h.hermitian m = C₁),
                star (α0 i) * ∑ j : Bus B, Δg g (Matrix.single r s 1) i j * β0 j := by
              refine Finset.sum_congr rfl fun i _ => congrArg (star (α0 i) * ·) ?_
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hne : compOf h.H h.hermitian j ≠ C₂ := fun hEq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩)
              simp [β0, hne]
          _ = _ := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
              have hne : compOf h.H h.hermitian i ≠ C₁ := fun hEq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩)
              simp [α0, hne]
      rw [hSub1, Finset.sum_subtype (p := fun m : Bus B => compOf h.H h.hermitian m = C₁)
        (Finset.univ.filter _) (fun _ => by simp)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_subtype (p := fun m : Bus B => compOf h.H h.hermitian m = C₂)
        (Finset.univ.filter _) (fun _ => by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [α0, β0, u.2, v.2, ↓reduceDIte, gaugeM, star_mul']; ring
    rw [hExpand, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    have hAssoc : ∑ u : CompVert h C₁, 2 * (star (W (r, u) (s, v0)) *
          gaugeM θ (Δg g (Matrix.single r s 1)) u.1 v.1 *
          ∑ u' : CompVert h C₁, W (r, u') (s, v0) * star (W (r, u') (s, v))) =
        (∑ u : CompVert h C₁, 2 * (star (W (r, u) (s, v0)) *
          gaugeM θ (Δg g (Matrix.single r s 1)) u.1 v.1)) *
        ∑ u' : CompVert h C₁, W (r, u') (s, v0) * star (W (r, u') (s, v)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hAssoc]
    have hStarSum : star (∑ u : CompVert h C₁, star (W (r, u) (s, v0)) * W (r, u) (s, v)) =
        ∑ u' : CompVert h C₁, W (r, u') (s, v0) * star (W (r, u') (s, v)) := by
      simp only [star_sum, star_mul', star_star]
    rw [hStarSum, mul_comm]; congr 1
    refine Finset.sum_congr rfl fun u _ => by dsimp only [W, z2W]; ring
  have hDiagWZero (s : Qubit) (u0 : CompVert h C₁) (v0 : CompVert h C₂) : W (s, u0) (s, v0) = 0 := by
    let α0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * W (s, ⟨m, hm⟩) (s, v0) else 0
    let β0 : Bus B → ℂ := fun m =>
      if hm : compOf h.H h.hermitian m = C₂ then
        θ m * ∑ u : CompVert h C₁, W (s, u) (s, v0) * star (W (s, u) (s, ⟨m, hm⟩))
      else 0
    have hβE : Sg g pauliZ *ᵥ β0 = (if s = 0 then (1 : ℂ) else -1) • β0 := by
      have hSum : β0 = ∑ u : CompVert h C₁, W (s, u) (s, v0) •
          (fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * star (W (s, u) (s, ⟨m, hm⟩)) else 0) := by
        ext m; by_cases hm : compOf h.H h.hermitian m = C₂
        · simp [β0, hm, Finset.mul_sum, mul_left_comm]
        · simp [β0, hm]
      rw [hSum, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [Matrix.mulVec_smul, hRowEig s (s, u), smul_comm]
    have h0 := hSameEigDeltaZero s α0 β0 (fun m hm => dif_neg hm) (fun m hm => dif_neg hm) (hColEig s (s, v0)) hβE
    have hEv := hEvalForm s s v0
    dsimp only at hEv
    change 2 * (star α0 ⬝ᵥ (Δg g (Matrix.single s s 1) *ᵥ β0)) = _ at hEv
    rw [h0, mul_zero] at hEv
    have hRe := congrArg Complex.re hEv.symm
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    have hv0_0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by
      rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hRe v0 (Finset.mem_univ v0)
    rw [star_mul_self_re] at hv0_0
    have hNorm0 : ∑ u : CompVert h C₁, star (W (s, u) (s, v0)) * W (s, u) (s, v0) = 0 :=
      Complex.normSq_eq_zero.mp hv0_0
    have hRe2 := congrArg Complex.re hNorm0
    simp only [Complex.re_sum, Complex.zero_re] at hRe2
    have hu0_0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
      rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hRe2 u0 (Finset.mem_univ u0)
    rw [star_mul_self_re] at hu0_0
    exact Complex.normSq_eq_zero.mp hu0_0
  refine ⟨fun i j hi hj => ?_, fun _ => ?_⟩
  · have hZ : pauliZ = Matrix.single (0 : Qubit) (0 : Qubit) (1 : ℂ) + (-1 : ℂ) • Matrix.single (1 : Qubit) (1 : Qubit) (1 : ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
    have hDss (s : Qubit) : Δg g (Matrix.single s s 1) i j = 0 := by
      have h0 := hDiagWZero s ⟨i, hi⟩ ⟨j, hj⟩
      dsimp only [W, z2W, gaugeM] at h0
      have hθi : star (θ i) ≠ 0 := fun h0 => by have := hθUnit i; rw [h0, zero_mul] at this; exact zero_ne_one this
      have hθj : θ j ≠ 0 := fun h0 => by have := hθUnit j; rw [h0, mul_zero] at this; exact zero_ne_one this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))).resolve_right hθj)).resolve_left hθi
    rw [hZ, Δg_add, Δg_smul, Matrix.add_apply, Matrix.smul_apply, hDss 0, hDss 1]; simp
  · have hOffEx : ∃ (sA sB : Qubit) (u0 : CompVert h C₁) (v0 : CompVert h C₂), sA ≠ sB ∧ W (sA, u0) (sB, v0) ≠ 0 := by
      by_contra hAll; push_neg at hAll
      apply hW0; ext ⟨r, u⟩ ⟨s, v⟩
      by_cases hrs : r = s
      · subst hrs; exact hDiagWZero r u v
      · exact hAll r s u v hrs
    obtain ⟨sA, sB, u0, v0, hsNe, hWne⟩ := hOffEx
    let α0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = C₁ then θ m * W (sA, ⟨m, hm⟩) (sB, v0) else 0
    let β0 : Bus B → ℂ := fun m =>
      if hm : compOf h.H h.hermitian m = C₂ then
        θ m * ∑ u : CompVert h C₁, W (sA, u) (sB, v0) * star (W (sA, u) (sB, ⟨m, hm⟩))
      else 0
    have hβ0_E : Sg g pauliZ *ᵥ β0 = (if sB = 0 then (1 : ℂ) else -1) • β0 := by
      have hSum : β0 = ∑ u : CompVert h C₁, W (sA, u) (sB, v0) •
          (fun m => if hm : compOf h.H h.hermitian m = C₂ then θ m * star (W (sA, u) (sB, ⟨m, hm⟩)) else 0) := by
        ext m; by_cases hm : compOf h.H h.hermitian m = C₂
        · simp [β0, hm, Finset.mul_sum, mul_left_comm]
        · simp [β0, hm]
      rw [hSum, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [Matrix.mulVec_smul, hRowEig sB (sA, u), smul_comm]
    have hEvalPos : 0 < (2 * (star α0 ⬝ᵥ (Δg g (Matrix.single sA sB 1) *ᵥ β0))).re := by
      rw [hEvalForm sA sB v0, Complex.re_sum]
      have hV0Pos : 0 < (star (∑ u : CompVert h C₁, star (W (sA, u) (sB, v0)) * W (sA, u) (sB, v0)) *
          (∑ u : CompVert h C₁, star (W (sA, u) (sB, v0)) * W (sA, u) (sB, v0))).re := by
        have hNe : ∑ u : CompVert h C₁, star (W (sA, u) (sB, v0)) * W (sA, u) (sB, v0) ≠ 0 := by
          intro h0; have hRe := congrArg Complex.re h0; simp only [Complex.re_sum, Complex.zero_re] at hRe
          have hu := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
            rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hRe u0 (Finset.mem_univ u0)
          rw [star_mul_self_re] at hu
          exact hWne (Complex.normSq_eq_zero.mp hu)
        rw [star_mul_self_re]; exact Complex.normSq_pos.mpr hNe
      have hLe := Finset.single_le_sum (f := fun v : CompVert h C₂ =>
        (star (∑ u : CompVert h C₁, star (W (sA, u) (sB, v0)) * W (sA, u) (sB, v)) *
         (∑ u : CompVert h C₁, star (W (sA, u) (sB, v0)) * W (sA, u) (sB, v))).re)
        (fun v _ => by dsimp only; rw [star_mul_self_re]; exact Complex.normSq_nonneg _)
        (Finset.mem_univ v0)
      linarith
    have hDeltaNe : star α0 ⬝ᵥ (Δg g (Matrix.single sA sB 1) *ᵥ β0) ≠ 0 := fun h0 => by
      rw [h0, mul_zero, Complex.zero_re] at hEvalPos; exact lt_irrefl 0 hEvalPos
    have hα0Ne : α0 ≠ 0 := fun h0 => hDeltaNe (by simp [h0])
    have hβ0Ne : β0 ≠ 0 := fun h0 => hDeltaNe (by simp [h0])
    have hNormReal (z : Bus B → ℂ) (hz : z ≠ 0) :
        0 < (star z ⬝ᵥ z).re ∧ star z ⬝ᵥ z = ((star z ⬝ᵥ z).re : ℂ) := by
      constructor
      · have hEx : ∃ m, z m ≠ 0 := by by_contra h0; push_neg at h0; exact hz (funext h0)
        obtain ⟨m0, hm0⟩ := hEx
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        have hP : 0 < (star (z m0) * z m0).re := by
          rw [star_mul_self_re]; exact Complex.normSq_pos.mpr hm0
        have hLe := Finset.single_le_sum (f := fun m => (star (z m) * z m).re)
          (fun m _ => by dsimp only; rw [star_mul_self_re]; exact Complex.normSq_nonneg _)
          (Finset.mem_univ m0)
        linarith
      · apply Complex.ext; rfl
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun m _ => star_mul_self_im _
    let nA : ℝ := Real.sqrt (star α0 ⬝ᵥ α0).re
    let nB : ℝ := Real.sqrt (star β0 ⬝ᵥ β0).re
    have hnA : 0 < nA := Real.sqrt_pos.mpr (hNormReal α0 hα0Ne).1
    have hnB : 0 < nB := Real.sqrt_pos.mpr (hNormReal β0 hβ0Ne).1
    let α : Bus B → ℂ := ((nA : ℂ)⁻¹) • α0
    let β : Bus B → ℂ := ((nB : ℂ)⁻¹) • β0
    have hαNorm : ∑ m, star (α m) * α m = 1 := by
      have hSq : (nA : ℂ) ^ 2 = star α0 ⬝ᵥ α0 := by
        rw [(hNormReal α0 hα0Ne).2]; exact_mod_cast Real.sq_sqrt (hNormReal α0 hα0Ne).1.le
      have hNe : (nA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnA.ne'
      simp only [α, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      calc ∑ m, (nA : ℂ)⁻¹ * (starRingEnd ℂ) (α0 m) * ((nA : ℂ)⁻¹ * α0 m)
          = ((nA : ℂ)⁻¹ * (nA : ℂ)⁻¹) * (star α0 ⬝ᵥ α0) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = 1 := by rw [← hSq]; field_simp [hNe]
    have hβNorm : ∑ m, star (β m) * β m = 1 := by
      have hSq : (nB : ℂ) ^ 2 = star β0 ⬝ᵥ β0 := by
        rw [(hNormReal β0 hβ0Ne).2]; exact_mod_cast Real.sq_sqrt (hNormReal β0 hβ0Ne).1.le
      have hNe : (nB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnB.ne'
      simp only [β, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      calc ∑ m, (nB : ℂ)⁻¹ * (starRingEnd ℂ) (β0 m) * ((nB : ℂ)⁻¹ * β0 m)
          = ((nB : ℂ)⁻¹ * (nB : ℂ)⁻¹) * (star β0 ⬝ᵥ β0) := by
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = 1 := by rw [← hSq]; field_simp [hNe]
    have hαE : Sg g pauliZ *ᵥ α = (if sA = 0 then (1 : ℂ) else -1) • α := by
      rw [Matrix.mulVec_smul, hColEig sA (sB, v0), smul_comm]
    have hβE : Sg g pauliZ *ᵥ β = (if sB = 0 then (1 : ℂ) else -1) • β := by
      rw [Matrix.mulVec_smul, hβ0_E, smul_comm]
    have hR00' : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hR00 ⟨w, hw⟩
    have hR11' : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hR11 ⟨w, hw⟩
    have hSameZero (u : CompVert h C₁) (v : CompVert h C₂) (hEqOrd : u.1.1 = v.1.1) :
        W (sA, u) (sB, v) = 0 := by
      have hNeUV : u.1 ≠ v.1 := fun hEq => hCne (by rw [← u.2, ← v.2, hEq])
      have hH0 : h.H u.1 v.1 = 0 := by
        by_contra hnz
        exact hCne (by
          rw [← u.2, ← v.2]
          exact (compOf_eq_iff h.H h.hermitian u.1 v.1).mpr (Relation.ReflTransGen.single ⟨hNeUV, hnz⟩))
      have hSB := regime3_same_order_off_edge_zero ctx h hR00' hR11' g hg
        (Matrix.single sA sB 1) u.1 v.1 hNeUV hEqOrd hH0
      have hD0 : Δg g (Matrix.single sA sB 1) u.1 v.1 = 0 := by
        have h00 : gBlk (mgMat g (Matrix.single sA sB 1)) 0 0 u.1 v.1 = 0 := by
          simpa [siteBlock, gBlk, mgMat] using congrFun (congrFun hSB 0) 0
        have h11 : gBlk (mgMat g (Matrix.single sA sB 1)) 1 1 u.1 v.1 = 0 := by
          simpa [siteBlock, gBlk, mgMat] using congrFun (congrFun hSB 1) 1
        simp [Δg, h00, h11]
      simp [W, z2W, gaugeM, hD0]
    let oA : Qubit := u0.1.1
    let oB : Qubit := v0.1.1
    have hoNe : oA ≠ oB := fun hEq => hWne (hSameZero u0 v0 hEq)
    have hαOrd (m : Bus B) (hm : m.1 ≠ oA) : α m = 0 := by
      have hOrdB : m.1 = oB := qubit_ne_eq hoNe hm
      by_cases hC : compOf h.H h.hermitian m = C₁
      · simp only [α, α0, Pi.smul_apply, smul_eq_mul, hC, ↓reduceDIte]
        rw [hSameZero ⟨m, hC⟩ v0 hOrdB, mul_zero, mul_zero]
      · simp [α, α0, hC]
    have hβOrd (m : Bus B) (hm : m.1 ≠ oB) : β m = 0 := by
      have hOrdA : m.1 = oA := qubit_ne_eq hoNe.symm hm
      by_cases hC : compOf h.H h.hermitian m = C₂
      · simp only [β, β0, Pi.smul_apply, smul_eq_mul, hC, ↓reduceDIte]
        have hSum0 : ∑ u : CompVert h C₁, W (sA, u) (sB, v0) * star (W (sA, u) (sB, ⟨m, hC⟩)) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hu : u.1.1 = oB
          · rw [hSameZero u v0 hu, zero_mul]
          · have huA : u.1.1 = oA := qubit_ne_eq hoNe.symm hu
            rw [hSameZero u ⟨m, hC⟩ (huA.trans hOrdA.symm), star_zero, mul_zero]
        rw [hSum0, mul_zero, mul_zero]
      · simp [β, β0, hC]
    refine ⟨sA, sB, oA, oB, α, β, hsNe, hoNe, fun m hm => by simp [α, α0, hm],
      fun m hm => by simp [β, β0, hm], hαOrd, hβOrd,
      hαNorm, hβNorm, (hSgZ_iff sA α).mpr hαE, (hSgZ_iff sB β).mpr hβE, ?_⟩
    have hSg0 : star α ⬝ᵥ (Sg g (Matrix.single sA sB 1) *ᵥ β) = 0 := by
      have hL := (c4_S_M01_M10_in_strictB2L ctx h g hg (Matrix.single sA sB 1)).1
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : compOf h.H h.hermitian i = C₁
      · rw [Finset.sum_eq_zero (fun j _ => by
          by_cases hj : compOf h.H h.hermitian j = C₂
          · rw [inStrictB2L_off_comp_zero h hL (by rw [hi, hj]; exact hCne), zero_mul]
          · simp [β, β0, hj]), mul_zero]
      · simp [α, α0, hi]
    have hM00_eq : star α ⬝ᵥ (gBlk (mgMat g (Matrix.single sA sB 1)) 0 0 *ᵥ β) =
        star α ⬝ᵥ (Δg g (Matrix.single sA sB 1) *ᵥ β) := by
      have hSum : gBlk (mgMat g (Matrix.single sA sB 1)) 0 0 =
          Sg g (Matrix.single sA sB 1) + Δg g (Matrix.single sA sB 1) := by
        ext i j; simp only [Sg, Δg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hSum, Matrix.add_mulVec, dotProduct_add, hSg0, zero_add]
    have hInner : ∑ m : Bus B, star ((gBlk g sA 0 *ᵥ α) m) * (gBlk g sB 0 *ᵥ β) m =
        star α ⬝ᵥ (gBlk (mgMat g (Matrix.single sA sB 1)) 0 0 *ᵥ β) := by
      have hEntry (i j : Bus B) : mgMat g (Matrix.single sA sB 1) (0, i) (0, j) =
          ∑ m : Bus B, star (g (sA, m) (0, i)) * g (sB, m) (0, j) := by
        simp only [mgMat]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sB]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA]
          · rw [Finset.sum_eq_single m]
            · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
            · intro k _ hkm; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hkm]
            · intro hm; exact (hm (Finset.mem_univ m)).elim
          · intro a _ ha; exact Finset.sum_eq_zero fun k _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
          · intro hs; exact (hs (Finset.mem_univ sA)).elim
        · intro b _ hb
          refine Finset.sum_eq_zero fun m _ => ?_
          have hz : (gᴴ * (Matrix.single sA sB (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (0, i) (b, m) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => by
              simp [Matrix.kroneckerMap_apply, Ne.symm hb]
          rw [hz, zero_mul]
        · intro hs; exact (hs (Finset.mem_univ sB)).elim
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, gBlk, star_sum, star_mul']
      calc ∑ m, (∑ i, star (g (sA, m) (0, i)) * star (α i)) * ∑ j, g (sB, m) (0, j) * β j
          = ∑ m, ∑ i, ∑ j, star (α i) * (star (g (sA, m) (0, i)) * g (sB, m) (0, j) * β j) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, ∑ m, ∑ j, star (α i) * (star (g (sA, m) (0, i)) * g (sB, m) (0, j) * β j) := Finset.sum_comm
        _ = ∑ i, star (α i) * ∑ j, mgMat g (Matrix.single sA sB 1) (0, i) (0, j) * β j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hEntry i j, Finset.sum_mul, Finset.mul_sum]
    rw [hInner, hM00_eq]
    intro h0; apply hDeltaNe
    have hScale : star α ⬝ᵥ (Δg g (Matrix.single sA sB 1) *ᵥ β) =
        ((nA : ℂ)⁻¹ * (nB : ℂ)⁻¹) * (star α0 ⬝ᵥ (Δg g (Matrix.single sA sB 1) *ᵥ β0)) := by
      simp only [α, β, Matrix.mulVec_smul, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hScale] at h0
    have hInvNe : ((nA : ℂ)⁻¹ * (nB : ℂ)⁻¹) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnA.ne'))
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnB.ne'))
    exact (mul_eq_zero.mp h0).resolve_left hInvNe

/-- Under `¬ ClockP00 ctx`, all four entries of `ctx.LA 0` are nonzero. -/
private lemma c4_LA0_entries_ne_zero (ctx : QuantumContext B)
    (hR00 : ¬ ClockP00 ctx) (a b : Qubit) : ctx.LA 0 a b ≠ 0 := by
  have hUL : (ctx.LA 0)ᴴ * ctx.LA 0 = 1 := (ctx.hLA_unit 0).1
  have hCol0 : star (ctx.LA 0 0 0) * ctx.LA 0 0 0 + star (ctx.LA 0 1 0) * ctx.LA 0 1 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUL 0) 0
  have hCol1 : star (ctx.LA 0 0 1) * ctx.LA 0 0 1 + star (ctx.LA 0 1 1) * ctx.LA 0 1 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUL 1) 1
  have hOrth : star (ctx.LA 0 0 0) * ctx.LA 0 0 1 + star (ctx.LA 0 1 0) * ctx.LA 0 1 1 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUL 0) 1
  have hDiagContra (h01 : ctx.LA 0 0 1 = 0) (h10 : ctx.LA 0 1 0 = 0) : False := by
    apply hR00; refine ⟨1, ?_⟩
    rw [one_smul]; ext x y
    fin_cases x <;> fin_cases y
    · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h10, star_zero,
        mul_zero, add_zero, mul_one]
      have : star (ctx.LA 0 0 0) * ctx.LA 0 0 0 = 1 := by
        rw [h10, star_zero, mul_zero, add_zero] at hCol0; exact hCol0
      exact this
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01, h10]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h01, h10]
    · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, star_zero,
        mul_zero, zero_add, mul_neg, mul_one, neg_mul]
      have : star (ctx.LA 0 1 1) * ctx.LA 0 1 1 = 1 := by
        rw [h01, star_zero, mul_zero, zero_add] at hCol1; exact hCol1
      linear_combination -this
  have hAntiContra (h00 : ctx.LA 0 0 0 = 0) (h11 : ctx.LA 0 1 1 = 0) : False := by
    apply hR00; refine ⟨-1, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y
    · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, star_zero, mul_zero, zero_add, mul_neg, mul_one, neg_mul]
      have : star (ctx.LA 0 1 0) * ctx.LA 0 1 0 = 1 := by
        rw [h00, star_zero, mul_zero, zero_add] at hCol0; exact hCol0
      linear_combination -this
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00, h11]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliZ, h00, h11]
    · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_two, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h11, star_zero, mul_zero, add_zero, mul_one, mul_neg, neg_neg]
      have : star (ctx.LA 0 0 1) * ctx.LA 0 0 1 = 1 := by
        rw [h11, star_zero, mul_zero, add_zero] at hCol1; exact hCol1
      exact this
  intro h0
  fin_cases a <;> fin_cases b
  · have h0' : ctx.LA 0 0 0 = 0 := h0
    have h10ne : ctx.LA 0 1 0 ≠ 0 := fun h10 => by
      rw [h0', h10, star_zero, mul_zero, add_zero] at hCol0; exact zero_ne_one hCol0
    have h11 : ctx.LA 0 1 1 = 0 := by
      rw [h0', star_zero, zero_mul, zero_add] at hOrth
      exact (mul_eq_zero.mp hOrth).resolve_left (star_ne_zero.mpr h10ne)
    exact hAntiContra h0' h11
  · have h0' : ctx.LA 0 0 1 = 0 := h0
    have h11ne : ctx.LA 0 1 1 ≠ 0 := fun h11 => by
      rw [h0', h11, star_zero, mul_zero, add_zero] at hCol1; exact zero_ne_one hCol1
    have h10 : ctx.LA 0 1 0 = 0 := by
      rw [h0', mul_zero, zero_add] at hOrth
      exact star_eq_zero.mp ((mul_eq_zero.mp hOrth).resolve_right h11ne)
    exact hDiagContra h0' h10
  · have h0' : ctx.LA 0 1 0 = 0 := h0
    have h00ne : ctx.LA 0 0 0 ≠ 0 := fun h00 => by
      rw [h00, h0', star_zero, mul_zero, add_zero] at hCol0; exact zero_ne_one hCol0
    have h01 : ctx.LA 0 0 1 = 0 := by
      rw [h0', star_zero, zero_mul, add_zero] at hOrth
      exact (mul_eq_zero.mp hOrth).resolve_left (star_ne_zero.mpr h00ne)
    exact hDiagContra h01 h0'
  · have h0' : ctx.LA 0 1 1 = 0 := h0
    have h01ne : ctx.LA 0 0 1 ≠ 0 := fun h01 => by
      rw [h01, h0', star_zero, mul_zero, add_zero] at hCol1; exact zero_ne_one hCol1
    have h00 : ctx.LA 0 0 0 = 0 := by
      rw [h0', mul_zero, add_zero] at hOrth
      exact star_eq_zero.mp ((mul_eq_zero.mp hOrth).resolve_right h01ne)
    exact hAntiContra h00 h0'

/-- **Step 2A (`c4_D_mul_g_order0_Z`):**
Given `g(|c, α⟩) = |sA, p_c⟩` (supported on `C₁`) and ANY `v` supported outside `C₁`,
applying `D * localLiftA g ∈ ctx.G` to `X = |α⟩⟨v| ∈ ker_T` forces BOTH order-0 overlap matrices
`K₀ d c := ∑_{m.1 = 0} star (qA d m) * p c m` AND `N₀ d c := ∑_{m.1 = 0} star (qB d m) * p c m`
to lie in `ℂ • pauliZ`! -/
private lemma c4_D_mul_g_order0_Z (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (sA sB : Qubit) (hsNe : sA ≠ sB)
    (C₁ : GraphComp h.H h.hermitian)
    (α v : Bus B → ℂ)
    (hαSupp : ∀ m, compOf h.H h.hermitian m ≠ C₁ → α m = 0)
    (hvSupp : ∀ m, compOf h.H h.hermitian m = C₁ → v m = 0)
    (hαMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA →
      (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0) :
    let p : Qubit → Bus B → ℂ := fun c => gBlk g sA c *ᵥ α
    let qA : Qubit → Bus B → ℂ := fun c => gBlk g sA c *ᵥ v
    let qB : Qubit → Bus B → ℂ := fun c => gBlk g sB c *ᵥ v
    let K₀ : QMat := fun d c => ∑ m : Bus B, if m.1 = 0 then star (qA d m) * p c m else 0
    let N₀ : QMat := fun d c => ∑ m : Bus B, if m.1 = 0 then star (qB d m) * p c m else 0
    (∃ cK : ℂ, K₀ = cK • pauliZ) ∧ (∃ cN : ℂ, N₀ = cN • pauliZ) := by
  intro p qA qB K₀ N₀
  let K₁ : QMat := fun d c => ∑ m : Bus B, if m.1 = 1 then star (qA d m) * p c m else 0
  let N₁ : QMat := fun d c => ∑ m : Bus B, if m.1 = 1 then star (qB d m) * p c m else 0
  let X : CMatrix (Bus B) (Bus B) := fun i j => α i * star (v j)
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
    refine (h.kernel X).mpr ⟨fun i => ?_, ?_⟩
    · by_cases hi : compOf h.H h.hermitian i = C₁
      · simp [X, hvSupp i hi]
      · simp [X, hαSupp i hi]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hH : h.H i j = 0
      · simp [hH]
      · have hij : i ≠ j := fun hEq => hH (by rw [hEq]; exact h.diagonal_zero j)
        have hEqC : compOf h.H h.hermitian i = compOf h.H h.hermitian j :=
          (compOf_eq_iff h.H h.hermitian i j).mpr (Relation.ReflTransGen.single ⟨hij, hH⟩)
        by_cases hj : compOf h.H h.hermitian j = C₁
        · rw [hvSupp i (hEqC.trans hj), star_zero, mul_zero, mul_zero]
        · rw [hαSupp j hj, zero_mul, mul_zero]
  -- Helper: `g` applied to `|c, α⟩` vanishes on `r ≠ sA` and equals `p c m` on `r = sA`:
  have hgp (r c : Qubit) (m : Bus B) :
      ∑ i : Bus B, g (r, m) (c, i) * α i = if r = sA then p c m else 0 := by
    have hVec : ∑ i : Bus B, g (r, m) (c, i) * α i =
        (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) := by
      symm
      calc (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m)
          = ∑ a : Qubit, ∑ i : Bus B, g (r, m) (a, i) * (if a = c then α i else 0) := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        _ = ∑ i : Bus B, g (r, m) (c, i) * α i := by
            rw [Finset.sum_eq_single c]
            · simp
            · intro a _ hac; exact Finset.sum_eq_zero fun i _ => by simp [hac]
            · intro hc; exact (hc (Finset.mem_univ c)).elim
    by_cases hr : r = sA
    · subst hr; simp [p, Matrix.mulVec, dotProduct, gBlk]
    · rw [hVec, hαMap c r m hr, if_neg hr]
  have hgv (r d : Qubit) (m : Bus B) :
      ∑ j : Bus B, star (v j) * star (g (r, m) (d, j)) =
      if r = sA then star (qA d m) else star (qB d m) := by
    have h1 : ∑ j : Bus B, star (v j) * star (g (r, m) (d, j)) =
        star (∑ j : Bus B, g (r, m) (d, j) * v j) := by
      simp only [star_sum, star_mul', mul_comm]
    rw [h1]
    by_cases hr : r = sA
    · subst hr; simp [qA, Matrix.mulVec, dotProduct, gBlk]
    · have hrB : r = sB := by
        rcases qubit_eq_zero_or_one r with h1 | h1 <;>
        rcases qubit_eq_zero_or_one sA with h2 | h2 <;>
        rcases qubit_eq_zero_or_one sB with h3 | h3 <;> simp_all
      subst hrB; simp [qB, hr, Matrix.mulVec, dotProduct, gBlk]
  -- Step 1: `hAnn (localLiftA g)` on `X` gives `sliceB ctx (K₀ + K₁) = 0` and `sliceB ctx (N₀ + N₁) = 0`!
  have hPtrG := (ctx.hAnn (localLiftA g) hg X hXker).1
  have hPtrG_entry (a₁ a₂ b₁ b₂ : Qubit) :
      partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) (a₁, b₁) (a₂, b₂) =
      if a₁ = sA then
        if a₂ = sA then sliceB ctx (K₀ + K₁) b₁ b₂ else sliceB ctx (N₀ + N₁) b₁ b₂
      else 0 := by
    have hLift (x y : Path) (m₁ m₂ : Bus B) :
        localLiftA g (x, m₁) (y, m₂) = if x.2 = y.2 then g (x.1, m₁) (y.1, m₂) else 0 := by
      simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [partialTraceRight]
    have hInner (m : Bus B) :
        (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, b₁), m) ((a₂, b₂), m) =
        (if a₁ = sA then
          ∑ c' : Qubit, ∑ c : Qubit,
            ctx.ω.matrix (c', b₁) (c, b₂) *
            (p c' m * (if a₂ = sA then star (qA c m) else star (qB c m)))
         else 0) := by
      have hMul3 :
          (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) ((a₁, b₁), m) ((a₂, b₂), m) =
          ∑ c : Qubit, ∑ b : Qubit, ∑ j : Bus B,
            (∑ c' : Qubit, ∑ b' : Qubit, ∑ i : Bus B,
              localLiftA g ((a₁, b₁), m) ((c', b'), i) *
                (ctx.ω.matrix ⊗ₖ X) ((c', b'), i) ((c, b), j)) *
            star (localLiftA g ((a₂, b₂), m) ((c, b), j)) := by
        have hSplitW {f : Path × Bus B → ℂ} :
            ∑ x : Path × Bus B, f x = ∑ a : Qubit, ∑ b : Qubit, ∑ k : Bus B, f ((a, b), k) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Matrix.mul_apply, hSplitW]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hSplitW]
      rw [hMul3]
      have hLeft (c b : Qubit) (j : Bus B) :
          ∑ c' : Qubit, ∑ b' : Qubit, ∑ i : Bus B,
            localLiftA g ((a₁, b₁), m) ((c', b'), i) *
              (ctx.ω.matrix ⊗ₖ X) ((c', b'), i) ((c, b), j) =
          ∑ c' : Qubit, ctx.ω.matrix (c', b₁) (c, b) *
            ((if a₁ = sA then p c' m else 0) * star (v j)) := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp only [hLift, ↓reduceIte, Matrix.kroneckerMap_apply, X]
          rw [← hgp a₁ c' m, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        · intro b' _ hb'; exact Finset.sum_eq_zero fun i _ => by simp [hLift, Ne.symm hb']
        · intro hb; exact (hb (Finset.mem_univ b₁)).elim
      simp_rw [hLeft]
      have hB2 : ∑ c : Qubit, ∑ b : Qubit, ∑ j : Bus B,
          (∑ c' : Qubit, ctx.ω.matrix (c', b₁) (c, b) *
            ((if a₁ = sA then p c' m else 0) * star (v j))) *
          star (localLiftA g ((a₂, b₂), m) ((c, b), j)) =
          ∑ c : Qubit, ∑ j : Bus B,
            (∑ c' : Qubit, ctx.ω.matrix (c', b₁) (c, b₂) *
              ((if a₁ = sA then p c' m else 0) * star (v j))) *
            star (g (a₂, m) (c, j)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single b₂]
        · simp [hLift]
        · intro b _ hb; exact Finset.sum_eq_zero fun j _ => by simp [hLift, Ne.symm hb]
        · intro hb; exact (hb (Finset.mem_univ b₂)).elim
      rw [hB2]
      by_cases ha₁ : a₁ = sA
      · simp only [ha₁, ↓reduceIte]
        calc ∑ c : Qubit, ∑ j : Bus B,
              (∑ c' : Qubit, ctx.ω.matrix (c', b₁) (c, b₂) * (p c' m * star (v j))) *
              star (g (a₂, m) (c, j))
            = ∑ c : Qubit, ∑ c' : Qubit,
                ctx.ω.matrix (c', b₁) (c, b₂) * (p c' m *
                  ∑ j : Bus B, star (v j) * star (g (a₂, m) (c, j))) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ c' : Qubit, ∑ c : Qubit,
                ctx.ω.matrix (c', b₁) (c, b₂) * (p c' m *
                  (if a₂ = sA then star (qA c m) else star (qB c m))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by rw [hgv a₂ c m]
      · simp only [ha₁, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    simp_rw [hInner]
    by_cases ha₁ : a₁ = sA
    · simp only [ha₁, ↓reduceIte]
      rw [Finset.sum_comm]
      have hSwap : ∑ c' : Qubit, ∑ m : Bus B, ∑ c : Qubit,
          ctx.ω.matrix (c', b₁) (c, b₂) *
            (p c' m * (if a₂ = sA then star (qA c m) else star (qB c m))) =
          ∑ c' : Qubit, ∑ c : Qubit, ctx.ω.matrix (c', b₁) (c, b₂) *
            ∑ m : Bus B, (if a₂ = sA then star (qA c m) else star (qB c m)) * p c' m := by
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hSwap]
      have hSplit (f : Bus B → ℂ) :
          ∑ m : Bus B, f m = (∑ m : Bus B, if m.1 = 0 then f m else 0) +
            (∑ m : Bus B, if m.1 = 1 then f m else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases qubit_eq_zero_or_one m.1 with hm | hm <;> simp [hm]
      by_cases ha₂ : a₂ = sA
      · simp only [ha₂, ↓reduceIte, sliceB, sliceA_r3, QuantumContext.swap, Density.reindex,
          Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Matrix.add_apply]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hSplit (fun m => star (qA c m) * p c' m)]
      · simp only [ha₂, ↓reduceIte, sliceB, sliceA_r3, QuantumContext.swap, Density.reindex,
          Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
          Matrix.add_apply]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hSplit (fun m => star (qB c m) * p c' m)]
    · simp [ha₁]
  have hSK_sum : sliceB ctx K₁ = - sliceB ctx K₀ := by
    have h0 : sliceB ctx (K₀ + K₁) = 0 := by
      ext b₁ b₂
      have hE := congrFun (congrFun hPtrG (sA, b₁)) (sA, b₂)
      rw [hPtrG_entry sA sA b₁ b₂] at hE; simpa using hE
    rw [sliceB_add] at h0
    ext b₁ b₂; exact eq_neg_of_add_eq_zero_right (congrFun (congrFun h0 b₁) b₂)
  have hSN_sum : sliceB ctx N₁ = - sliceB ctx N₀ := by
    have h0 : sliceB ctx (N₀ + N₁) = 0 := by
      ext b₁ b₂
      have hE := congrFun (congrFun hPtrG (sA, b₁)) (sB, b₂)
      rw [hPtrG_entry sA sB b₁ b₂] at hE; simpa [hsNe.symm] using hE
    rw [sliceB_add] at h0
    ext b₁ b₂; exact eq_neg_of_add_eq_zero_right (congrFun (congrFun h0 b₁) b₂)
  -- Step 2: Apply `hAnn (D * localLiftA g)` to `X`!
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  have hDG : D * localLiftA g ∈ ctx.G := ctx.hG_mul D ctx.hD_mem (localLiftA g) hg
  have hPtrDG := (ctx.hAnn (D * localLiftA g) hDG X hXker).1
  obtain ⟨w, hw1, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hwMul : w * star w = 1 := by rcases hw1 with rfl | rfl <;> simp
  let U₀ : QMat := fun a₁ a₂ => ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sA)
  let V₀ : QMat := fun a₁ a₂ => ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sB)
  let X₁ : QMat := ctx.LB 0 * sliceB ctx K₀ * (ctx.LB 0)ᴴ
  let X₂ : QMat := -(ctx.LB 1 * sliceB ctx K₀ * (ctx.LB 1)ᴴ)
  let Y₁ : QMat := ctx.LB 0 * sliceB ctx N₀ * (ctx.LB 0)ᴴ
  let Y₂ : QMat := ctx.LB 1 * sliceB ctx N₀ * (ctx.LB 1)ᴴ
  have hZsign (q : Qubit) : (pauliZ q q : ℂ) = if q = 0 then 1 else -1 := by
    rcases qubit_eq_zero_or_one q with rfl | rfl <;> simp [pauliZ]
  have hLA1_entry (a s : Qubit) : ctx.LA 1 a s = w * pauliZ a a * ctx.LA 0 a s * pauliZ s s := by
    have h1 := congrFun (congrFun hLA1 a) s
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two] at h1
    rcases qubit_eq_zero_or_one a with rfl | rfl <;>
    rcases qubit_eq_zero_or_one s with rfl | rfl <;>
      (simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg] at h1 ⊢;
       linear_combination h1)
  have hLA1_U (a₁ a₂ : Qubit) :
      ctx.LA 1 a₁ sA * star (ctx.LA 1 a₂ sA) = pauliZ a₁ a₁ * pauliZ a₂ a₂ * U₀ a₁ a₂ := by
    rw [hLA1_entry a₁ sA, hLA1_entry a₂ sA]
    have hZreal (q : Qubit) : star (pauliZ q q : ℂ) = pauliZ q q := by
      rcases qubit_eq_zero_or_one q with rfl | rfl <;> simp [pauliZ]
    have hZsq (q : Qubit) : (pauliZ q q : ℂ) * pauliZ q q = 1 := by
      rcases qubit_eq_zero_or_one q with rfl | rfl <;> simp [pauliZ]
    simp only [star_mul', hZreal, U₀]
    calc w * pauliZ a₁ a₁ * ctx.LA 0 a₁ sA * pauliZ sA sA *
          (star w * pauliZ a₂ a₂ * star (ctx.LA 0 a₂ sA) * pauliZ sA sA)
        = (w * star w) * (pauliZ sA sA * pauliZ sA sA) *
            (pauliZ a₁ a₁ * pauliZ a₂ a₂ * (ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sA))) := by ring
      _ = pauliZ a₁ a₁ * pauliZ a₂ a₂ * (ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sA)) := by
            rw [hwMul, hZsq sA, one_mul, one_mul]
  have hLA1_V (a₁ a₂ : Qubit) :
      ctx.LA 1 a₁ sA * star (ctx.LA 1 a₂ sB) = -(pauliZ a₁ a₁ * pauliZ a₂ a₂ * V₀ a₁ a₂) := by
    rw [hLA1_entry a₁ sA, hLA1_entry a₂ sB]
    have hZreal (q : Qubit) : star (pauliZ q q : ℂ) = pauliZ q q := by
      rcases qubit_eq_zero_or_one q with rfl | rfl <;> simp [pauliZ]
    have hZopp : (pauliZ sA sA : ℂ) * pauliZ sB sB = -1 := by
      rcases qubit_eq_zero_or_one sA with rfl | rfl <;>
      rcases qubit_eq_zero_or_one sB with rfl | rfl
      · exact (hsNe rfl).elim
      · simp [pauliZ]
      · simp [pauliZ]
      · exact (hsNe rfl).elim
    simp only [star_mul', hZreal, V₀]
    calc w * pauliZ a₁ a₁ * ctx.LA 0 a₁ sA * pauliZ sA sA *
          (star w * pauliZ a₂ a₂ * star (ctx.LA 0 a₂ sB) * pauliZ sB sB)
        = (w * star w) * (pauliZ sA sA * pauliZ sB sB) *
            (pauliZ a₁ a₁ * pauliZ a₂ a₂ * (ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sB))) := by ring
      _ = -(pauliZ a₁ a₁ * pauliZ a₂ a₂ * (ctx.LA 0 a₁ sA * star (ctx.LA 0 a₂ sB))) := by
            rw [hwMul, hZopp]; ring
  -- Expand `partialTraceRight ((D * localLiftA g) * (ω ⊗ₖ X) * (D * localLiftA g)ᴴ) (a₁, b₁) (a₂, b₂) = 0`:
  have hEqMain (a₁ a₂ : Qubit) :
      U₀ a₁ a₂ • X₁ + (pauliZ a₁ a₁ * pauliZ a₂ a₂ * U₀ a₁ a₂) • X₂ +
      V₀ a₁ a₂ • Y₁ + (pauliZ a₁ a₁ * pauliZ a₂ a₂ * V₀ a₁ a₂) • Y₂ = 0 := by
    ext b₁ b₂
    have hZero := congrFun (congrFun hPtrDG (a₁, b₁)) (a₂, b₂)
    have hDentry (p q : Path) (m₁ m₂ : Bus B) :
        D (p, m₁) (q, m₂) = if m₁ = m₂ then ctx.LA m₁.1 p.1 q.1 * ctx.LB m₁.1 p.2 q.2 else 0 := by
      simpa [D, Matrix.kroneckerMap_apply] using sharedTemporalOp_entry ctx.LA ctx.LB p q m₁ m₂
    have hMentry (a b c d : Qubit) (m i : Bus B) :
        (D * localLiftA g) ((a, b), m) ((c, d), i) =
        (∑ r : Qubit, ctx.LA m.1 a r * g (r, m) (c, i)) * ctx.LB m.1 b d := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single m]
      · rw [Fintype.sum_prod_type]
        have hLift (x y : Path) (m₁ m₂ : Bus B) :
            localLiftA g (x, m₁) (y, m₂) = if x.2 = y.2 then g (x.1, m₁) (y.1, m₂) else 0 := by
          simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
        have hB : ∑ r : Qubit, ∑ s : Qubit,
            D ((a, b), m) ((r, s), m) * localLiftA g ((r, s), m) ((c, d), i) =
            ∑ r : Qubit, ctx.LA m.1 a r * ctx.LB m.1 b d * g (r, m) (c, i) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single d]
          · simp [hDentry, hLift]
          · intro s _ hsd; simp [hLift, hsd]
          · intro hd; exact (hd (Finset.mem_univ d)).elim
        rw [hB, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      · intro k _ hkm
        exact Finset.sum_eq_zero fun x _ => by simp [hDentry, Ne.symm hkm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have hMket (c b : Qubit) (m : Bus B) :
        ∑ i : Bus B, (D * localLiftA g) ((a₁, b₁), m) ((c, b), i) * α i =
        ctx.LA m.1 a₁ sA * p c m * ctx.LB m.1 b₁ b := by
      simp_rw [hMentry]
      calc ∑ i : Bus B, (∑ r : Qubit, ctx.LA m.1 a₁ r * g (r, m) (c, i)) * ctx.LB m.1 b₁ b * α i
          = (∑ r : Qubit, ctx.LA m.1 a₁ r * ∑ i : Bus B, g (r, m) (c, i) * α i) * ctx.LB m.1 b₁ b := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ r : Qubit, ctx.LA m.1 a₁ r * (if r = sA then p c m else 0)) * ctx.LB m.1 b₁ b := by
            congr 1; refine Finset.sum_congr rfl fun r _ => by rw [hgp r c m]
        _ = ctx.LA m.1 a₁ sA * p c m * ctx.LB m.1 b₁ b := by
            congr 1; rw [Finset.sum_eq_single sA]
            · simp
            · intro r _ hr; simp [hr]
            · intro hs; exact (hs (Finset.mem_univ sA)).elim
    have hMbra (d b' : Qubit) (m : Bus B) :
        ∑ j : Bus B, star (v j) * star ((D * localLiftA g) ((a₂, b₂), m) ((d, b'), j)) =
        (star (ctx.LA m.1 a₂ sA) * star (qA d m) + star (ctx.LA m.1 a₂ sB) * star (qB d m)) *
          star (ctx.LB m.1 b₂ b') := by
      simp_rw [hMentry, star_mul', star_sum, star_mul']
      calc ∑ j : Bus B, star (v j) *
            ((∑ r : Qubit, star (ctx.LA m.1 a₂ r) * star (g (r, m) (d, j))) * star (ctx.LB m.1 b₂ b'))
          = (∑ r : Qubit, star (ctx.LA m.1 a₂ r) * ∑ j : Bus B, star (v j) * star (g (r, m) (d, j))) *
              star (ctx.LB m.1 b₂ b') := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ r : Qubit, star (ctx.LA m.1 a₂ r) * (if r = sA then star (qA d m) else star (qB d m))) *
              star (ctx.LB m.1 b₂ b') := by
            congr 1; refine Finset.sum_congr rfl fun r _ => by rw [hgv r d m]
        _ = (star (ctx.LA m.1 a₂ sA) * star (qA d m) + star (ctx.LA m.1 a₂ sB) * star (qB d m)) *
              star (ctx.LB m.1 b₂ b') := by
            congr 1; rw [Fin.sum_univ_two]
            rcases qubit_eq_zero_or_one sA with rfl | rfl <;>
            rcases qubit_eq_zero_or_one sB with rfl | rfl
            · exact (hsNe rfl).elim
            · simp
            · simp [add_comm]
            · exact (hsNe rfl).elim
    -- Now expand `partialTraceRight ((D * localLiftA g) * (ω ⊗ₖ X) * (D * localLiftA g)ᴴ) (a₁, b₁) (a₂, b₂)`:
    have hExpand :
        partialTraceRight ((D * localLiftA g) * (ctx.ω.matrix ⊗ₖ X) * (D * localLiftA g)ᴴ) (a₁, b₁) (a₂, b₂) =
        ∑ m : Bus B,
          ((ctx.LA m.1 a₁ sA * star (ctx.LA m.1 a₂ sA) *
            ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
              ctx.LB m.1 b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qA d m) * p c m)) * star (ctx.LB m.1 b₂ b')) +
          (ctx.LA m.1 a₁ sA * star (ctx.LA m.1 a₂ sB) *
            ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
              ctx.LB m.1 b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qB d m) * p c m)) * star (ctx.LB m.1 b₂ b'))) := by
      rw [partialTraceRight]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hMul3 :
          ((D * localLiftA g) * (ctx.ω.matrix ⊗ₖ X) * (D * localLiftA g)ᴴ) ((a₁, b₁), m) ((a₂, b₂), m) =
          ∑ d : Qubit, ∑ b' : Qubit, ∑ j : Bus B,
            (∑ c : Qubit, ∑ b : Qubit, ∑ i : Bus B,
              (D * localLiftA g) ((a₁, b₁), m) ((c, b), i) *
                (ctx.ω.matrix ⊗ₖ X) ((c, b), i) ((d, b'), j)) *
            star ((D * localLiftA g) ((a₂, b₂), m) ((d, b'), j)) := by
        have hSplitP {f : Path × Bus B → ℂ} :
            ∑ x : Path × Bus B, f x = ∑ a : Qubit, ∑ b : Qubit, ∑ k : Bus B, f ((a, b), k) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Matrix.mul_apply, hSplitP]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b' _ =>
          Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Matrix.conjTranspose_apply, hSplitP]
      rw [hMul3]
      have hL (d b' : Qubit) (j : Bus B) :
          ∑ c : Qubit, ∑ b : Qubit, ∑ i : Bus B,
            (D * localLiftA g) ((a₁, b₁), m) ((c, b), i) *
              (ctx.ω.matrix ⊗ₖ X) ((c, b), i) ((d, b'), j) =
          ∑ c : Qubit, ∑ b : Qubit,
            ctx.ω.matrix (c, b) (d, b') *
              (ctx.LA m.1 a₁ sA * p c m * ctx.LB m.1 b₁ b) * star (v j) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.kroneckerMap_apply, X]
        rw [← hMket c b m, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hL]
      calc ∑ d : Qubit, ∑ b' : Qubit, ∑ j : Bus B,
            (∑ c : Qubit, ∑ b : Qubit,
              ctx.ω.matrix (c, b) (d, b') * (ctx.LA m.1 a₁ sA * p c m * ctx.LB m.1 b₁ b) * star (v j)) *
            star ((D * localLiftA g) ((a₂, b₂), m) ((d, b'), j))
          = ∑ d : Qubit, ∑ b' : Qubit, ∑ c : Qubit, ∑ b : Qubit,
              ctx.ω.matrix (c, b) (d, b') * (ctx.LA m.1 a₁ sA * p c m * ctx.LB m.1 b₁ b) *
                (∑ j : Bus B, star (v j) * star ((D * localLiftA g) ((a₂, b₂), m) ((d, b'), j))) := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b' _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
              (ctx.LA m.1 a₁ sA * star (ctx.LA m.1 a₂ sA) *
                (ctx.LB m.1 b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qA d m) * p c m)) * star (ctx.LB m.1 b₂ b')) +
               ctx.LA m.1 a₁ sA * star (ctx.LA m.1 a₂ sB) *
                (ctx.LB m.1 b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qB d m) * p c m)) * star (ctx.LB m.1 b₂ b'))) := by
            simp_rw [hMbra]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hExpand] at hZero
    -- Split `∑ m` into `m.1 = 0` and `m.1 = 1`!
    have hSplitOrd (f : Qubit → Bus B → ℂ) :
        ∑ m : Bus B, f m.1 m =
        (∑ m : Bus B, if m.1 = 0 then f 0 m else 0) +
        (∑ m : Bus B, if m.1 = 1 then f 1 m else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases qubit_eq_zero_or_one m.1 with hm | hm <;> simp [hm]
    have hLBconj (o : Qubit) (M : QMat) :
        (ctx.LB o * sliceB ctx M * (ctx.LB o)ᴴ) b₁ b₂ =
        ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
          ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * M d c) * star (ctx.LB o b₂ b') := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sliceB, sliceA_r3,
        QuantumContext.swap, Density.reindex, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two]
      ring
    have hSumK (o : Qubit) (Mo : QMat) (hMo : ∀ d c, Mo d c = ∑ m : Bus B, if m.1 = o then star (qA d m) * p c m else 0) :
        (∑ m : Bus B, if m.1 = o then
          ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
            ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qA d m) * p c m)) * star (ctx.LB o b₂ b')
         else 0) = (ctx.LB o * sliceB ctx Mo * (ctx.LB o)ᴴ) b₁ b₂ := by
      rw [hLBconj o Mo]
      simp_rw [hMo, Finset.mul_sum, Finset.sum_mul]
      calc ∑ m : Bus B, (if m.1 = o then
              ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
                ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qA d m) * p c m)) * star (ctx.LB o b₂ b')
            else 0)
          = ∑ m : Bus B, ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
              ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (if m.1 = o then star (qA d m) * p c m else 0)) * star (ctx.LB o b₂ b') := by
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m.1 = o <;> simp [hm]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
    have hSumN (o : Qubit) (Mo : QMat) (hMo : ∀ d c, Mo d c = ∑ m : Bus B, if m.1 = o then star (qB d m) * p c m else 0) :
        (∑ m : Bus B, if m.1 = o then
          ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
            ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qB d m) * p c m)) * star (ctx.LB o b₂ b')
         else 0) = (ctx.LB o * sliceB ctx Mo * (ctx.LB o)ᴴ) b₁ b₂ := by
      rw [hLBconj o Mo]
      simp_rw [hMo, Finset.mul_sum, Finset.sum_mul]
      calc ∑ m : Bus B, (if m.1 = o then
              ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
                ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qB d m) * p c m)) * star (ctx.LB o b₂ b')
            else 0)
          = ∑ m : Bus B, ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, ∑ b' : Qubit,
              ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (if m.1 = o then star (qB d m) * p c m else 0)) * star (ctx.LB o b₂ b') := by
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : m.1 = o <;> simp [hm]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
    rw [Finset.sum_add_distrib] at hZero
    rw [hSplitOrd (fun o m => ctx.LA o a₁ sA * star (ctx.LA o a₂ sA) *
      ∑ c, ∑ d, ∑ b, ∑ b', ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qA d m) * p c m)) * star (ctx.LB o b₂ b')),
      hSplitOrd (fun o m => ctx.LA o a₁ sA * star (ctx.LA o a₂ sB) *
      ∑ c, ∑ d, ∑ b, ∑ b', ctx.LB o b₁ b * (ctx.ω.matrix (c, b) (d, b') * (star (qB d m) * p c m)) * star (ctx.LB o b₂ b'))] at hZero
    have hFactor (c : ℂ) (P : Bus B → Prop) [DecidablePred P] (f : Bus B → ℂ) :
        (∑ m : Bus B, if P m then c * f m else 0) = c * ∑ m : Bus B, if P m then f m else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    simp_rw [hFactor, hSumK 0 K₀ (fun _ _ => rfl), hSumK 1 K₁ (fun _ _ => rfl),
      hSumN 0 N₀ (fun _ _ => rfl), hSumN 1 N₁ (fun _ _ => rfl),
      hSK_sum, hSN_sum, Matrix.mul_neg, Matrix.neg_mul, hLA1_U, hLA1_V] at hZero
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul, X₁, X₂, Y₁, Y₂, U₀, V₀] at hZero ⊢
    linear_combination hZero
  -- Step 3: 10-line explicit elimination of `{U₀, Z U₀ Z, V₀, Z V₀ Z}`!
  have hE00 := hEqMain 0 0
  have hE11 := hEqMain 1 1
  have hE01 := hEqMain 0 1
  have hE10 := hEqMain 1 0
  have hZ00 : (pauliZ 0 0 : ℂ) * pauliZ 0 0 = 1 := by simp [pauliZ]
  have hZ11 : (pauliZ 1 1 : ℂ) * pauliZ 1 1 = 1 := by simp [pauliZ]
  have hZ01 : (pauliZ 0 0 : ℂ) * pauliZ 1 1 = -1 := by simp [pauliZ]
  have hZ10 : (pauliZ 1 1 : ℂ) * pauliZ 0 0 = -1 := by simp [pauliZ]
  rw [hZ00, one_mul] at hE00
  rw [hZ11, one_mul] at hE11
  rw [hZ01] at hE01
  rw [hZ10] at hE10
  have hTrU : U₀ 0 0 + U₀ 1 1 = 1 := by
    have hUL := congrFun (congrFun (ctx.hLA_unit 0).1 sA) sA
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two] at hUL
    simp only [U₀]; linear_combination hUL
  have hTrV : V₀ 0 0 + V₀ 1 1 = 0 := by
    have hUL := congrFun (congrFun (ctx.hLA_unit 0).1 sB) sA
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hsNe.symm,
      Fin.sum_univ_two] at hUL
    simp only [V₀]; linear_combination hUL
  -- `(0,0) + (1,1)` ⇒ `X₁ + X₂ = 0`!
  have hX12 : X₁ + X₂ = 0 := by
    ext i j
    have h0 := congrFun (congrFun hE00 i) j
    have h1 := congrFun (congrFun hE11 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0 h1 ⊢
    linear_combination h0 + h1 - (X₁ i j + X₂ i j) * hTrU - (Y₁ i j + Y₂ i j) * hTrV
  -- `(0,0)` with `V₀ 0 0 ≠ 0` ⇒ `Y₁ + Y₂ = 0`!
  have hV00ne : V₀ 0 0 ≠ 0 :=
    mul_ne_zero (c4_LA0_entries_ne_zero ctx hR00 0 sA)
      (star_ne_zero.mpr (c4_LA0_entries_ne_zero ctx hR00 0 sB))
  have hY12 : Y₁ + Y₂ = 0 := by
    ext i j
    have h0 := congrFun (congrFun hE00 i) j
    have hX := congrFun (congrFun hX12 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h0 hX ⊢
    have hMul : V₀ 0 0 * (Y₁ i j + Y₂ i j) = 0 := by linear_combination h0 - U₀ 0 0 * hX
    exact (mul_eq_zero.mp hMul).resolve_left hV00ne
  -- Determinant of `[[U₀ 0 1, V₀ 0 1], [U₀ 1 0, V₀ 1 0]]` is nonzero!
  have hDetNe : U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1 ≠ 0 := by
    have hDetL : (ctx.LA 0).det ≠ 0 := by
      intro h0
      have h1 : ((ctx.LA 0)ᴴ * ctx.LA 0).det = 1 := by rw [(ctx.hLA_unit 0).1, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1; exact zero_ne_one h1
    have hFac : U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1 =
        ctx.LA 0 0 sA * ctx.LA 0 1 sA *
          star (ctx.LA 0 1 sA * ctx.LA 0 0 sB - ctx.LA 0 0 sA * ctx.LA 0 1 sB) := by
      simp only [U₀, V₀, star_sub, star_mul']; ring
    rw [hFac]
    refine mul_ne_zero (mul_ne_zero (c4_LA0_entries_ne_zero ctx hR00 0 sA)
      (c4_LA0_entries_ne_zero ctx hR00 1 sA)) (star_ne_zero.mpr ?_)
    rcases qubit_eq_zero_or_one sA with rfl | rfl <;>
    rcases qubit_eq_zero_or_one sB with rfl | rfl
    · exact (hsNe rfl).elim
    · intro h0; apply hDetL; rw [Matrix.det_fin_two]; linear_combination -h0
    · intro h0; apply hDetL; rw [Matrix.det_fin_two]; linear_combination h0
    · exact (hsNe rfl).elim
  have hX1_0 : X₁ = 0 := by
    ext i j
    have h01 := congrFun (congrFun hE01 i) j
    have h10 := congrFun (congrFun hE10 i) j
    have hX := congrFun (congrFun hX12 i) j
    have hY := congrFun (congrFun hY12 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, neg_one_mul] at h01 h10 hX hY ⊢
    have hMul : 2 * (U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1) * X₁ i j = 0 := by
      linear_combination V₀ 1 0 * h01 - V₀ 0 1 * h10 +
        (U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1) * hX
    exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num) hDetNe)
  have hY1_0 : Y₁ = 0 := by
    ext i j
    have h01 := congrFun (congrFun hE01 i) j
    have h10 := congrFun (congrFun hE10 i) j
    have hX := congrFun (congrFun hX12 i) j
    have hY := congrFun (congrFun hY12 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, neg_one_mul] at h01 h10 hX hY ⊢
    have hMul : 2 * (U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1) * Y₁ i j = 0 := by
      linear_combination U₀ 0 1 * h10 - U₀ 1 0 * h01 +
        (U₀ 0 1 * V₀ 1 0 - U₀ 1 0 * V₀ 0 1) * hY
    exact (mul_eq_zero.mp hMul).resolve_left (mul_ne_zero (by norm_num) hDetNe)
  have hSK0 : sliceB ctx K₀ = 0 := by
    calc sliceB ctx K₀
        = (ctx.LB 0)ᴴ * X₁ * ctx.LB 0 := by
          simp only [X₁, ← Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.one_mul]
          rw [Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.mul_one]
      _ = 0 := by rw [hX1_0, Matrix.mul_zero, Matrix.zero_mul]
  have hSN0 : sliceB ctx N₀ = 0 := by
    calc sliceB ctx N₀
        = (ctx.LB 0)ᴴ * Y₁ * ctx.LB 0 := by
          simp only [Y₁, ← Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.one_mul]
          rw [Matrix.mul_assoc, (ctx.hLB_unit 0).1, Matrix.mul_one]
      _ = 0 := by rw [hY1_0, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨(sliceB_eq_zero_iff ctx h K₀).mp hSK0, (sliceB_eq_zero_iff ctx h N₀).mp hSN0⟩

/-- **Step 2A Corollary (`c4_D_mul_g_order_Z`):**
Under the same hypotheses as `c4_D_mul_g_order0_Z` (plus `gᴴ * g = 1`), BOTH `k = 0` AND `k = 1`
order-projected overlap matrices `K_k` and `N_k` lie in `ℂ • pauliZ`. -/
private lemma c4_D_mul_g_order_Z (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1)
    (sA sB : Qubit) (hsNe : sA ≠ sB)
    (C₁ : GraphComp h.H h.hermitian)
    (α v : Bus B → ℂ)
    (hαSupp : ∀ m, compOf h.H h.hermitian m ≠ C₁ → α m = 0)
    (hvSupp : ∀ m, compOf h.H h.hermitian m = C₁ → v m = 0)
    (hαMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA →
      (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0)
    (k : Qubit) :
    let p : Qubit → Bus B → ℂ := fun c => gBlk g sA c *ᵥ α
    let qA : Qubit → Bus B → ℂ := fun c => gBlk g sA c *ᵥ v
    let qB : Qubit → Bus B → ℂ := fun c => gBlk g sB c *ᵥ v
    let Kk : QMat := fun d c => ∑ m : Bus B, if m.1 = k then star (qA d m) * p c m else 0
    let Nk : QMat := fun d c => ∑ m : Bus B, if m.1 = k then star (qB d m) * p c m else 0
    (∃ cK : ℂ, Kk = cK • pauliZ) ∧ (∃ cN : ℂ, Nk = cN • pauliZ) := by
  intro p qA qB Kk Nk
  obtain ⟨⟨cK0, hK0⟩, ⟨cN0, hN0⟩⟩ :=
    c4_D_mul_g_order0_Z ctx h hR00 hP01 g hg sA sB hsNe C₁ α v hαSupp hvSupp hαMap
  rcases qubit_eq_zero_or_one k with rfl | rfl
  · exact ⟨⟨cK0, hK0⟩, ⟨cN0, hN0⟩⟩
  · -- For `k = 1`, `K₁ = -K₀` (by `gᴴ * g = 1` and `α ⊥ v`) and `N₀ + N₁ ∈ ℂ • pauliZ` (by `hAnn g`)!
    have hKsum (d c : Qubit) :
        (∑ m : Bus B, if m.1 = 0 then star (qA d m) * p c m else 0) +
        (∑ m : Bus B, if m.1 = 1 then star (qA d m) * p c m else 0) = 0 := by
      have hSplit :
          (∑ m : Bus B, if m.1 = 0 then star (qA d m) * p c m else 0) +
          (∑ m : Bus B, if m.1 = 1 then star (qA d m) * p c m else 0) =
          ∑ m : Bus B, star (qA d m) * p c m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases qubit_eq_zero_or_one m.1 with hm | hm <;> simp [hm]
      rw [hSplit]
      have hUnit : ∑ m : Bus B, star (qA d m) * p c m =
          star (fun x : Qubit × Bus B => if x.1 = d then v x.2 else 0) ⬝ᵥ
          ((gᴴ * g) *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) := by
        rw [← Matrix.mulVec_mulVec]
        have hAdj (x y : Qubit × Bus B → ℂ) :
            star x ⬝ᵥ (gᴴ *ᵥ y) = star (g *ᵥ x) ⬝ᵥ y := by
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
            star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hAdj]; symm
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single sA]
        · refine Finset.sum_congr rfl fun m _ => ?_
          have h1 : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = d then v x.2 else 0)) (sA, m) = qA d m := by
            calc (g *ᵥ (fun x : Qubit × Bus B => if x.1 = d then v x.2 else 0)) (sA, m)
                = ∑ a : Qubit, ∑ j : Bus B, g (sA, m) (a, j) * (if a = d then v j else 0) := by
                  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              _ = ∑ j : Bus B, g (sA, m) (d, j) * v j := by
                  rw [Finset.sum_eq_single d]
                  · simp
                  · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [ha]
                  · intro hd; exact (hd (Finset.mem_univ d)).elim
              _ = qA d m := rfl
          have h2 : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (sA, m) = p c m := by
            calc (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (sA, m)
                = ∑ a : Qubit, ∑ j : Bus B, g (sA, m) (a, j) * (if a = c then α j else 0) := by
                  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              _ = ∑ j : Bus B, g (sA, m) (c, j) * α j := by
                  rw [Finset.sum_eq_single c]
                  · simp
                  · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [ha]
                  · intro hc; exact (hc (Finset.mem_univ c)).elim
              _ = p c m := rfl
          simp [h1, h2]
        · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by rw [hαMap c r m hr, mul_zero]
        · intro hs; exact (hs (Finset.mem_univ sA)).elim
      rw [hUnit, hgL, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : compOf h.H h.hermitian m = C₁
      · simp [hvSupp m hm]
      · simp [hαSupp m hm]
    have hK1 : Kk = (-cK0) • pauliZ := by
      ext d c
      have h0 := congrFun (congrFun hK0 d) c
      have hS := hKsum d c
      simp only [Kk, Matrix.smul_apply, smul_eq_mul, neg_mul] at h0 ⊢
      linear_combination hS - h0
    -- For `N₁`: `N₀ + N₁` equals `(d, c) ↦ ∑ m, star (qB d m) * p c m = star v ⬝ᵥ (gBlk (mgMat g (single sB sA 1)) d c *ᵥ α)`!
    have hNsum_Z : ∃ cT : ℂ, (fun d c : Qubit =>
        (∑ m : Bus B, if m.1 = 0 then star (qB d m) * p c m else 0) +
        (∑ m : Bus B, if m.1 = 1 then star (qB d m) * p c m else 0)) = cT • pauliZ := by
      have hEntry (d c : Qubit) :
          (∑ m : Bus B, if m.1 = 0 then star (qB d m) * p c m else 0) +
          (∑ m : Bus B, if m.1 = 1 then star (qB d m) * p c m else 0) =
          star v ⬝ᵥ (gBlk (mgMat g (Matrix.single sB sA 1)) d c *ᵥ α) := by
        have hSplit :
            (∑ m : Bus B, if m.1 = 0 then star (qB d m) * p c m else 0) +
            (∑ m : Bus B, if m.1 = 1 then star (qB d m) * p c m else 0) =
            ∑ m : Bus B, star (qB d m) * p c m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rcases qubit_eq_zero_or_one m.1 with hm | hm <;> simp [hm]
        rw [hSplit]
        have hM (i j : Bus B) : mgMat g (Matrix.single sB sA 1) (d, i) (c, j) =
            ∑ m : Bus B, star (g (sB, m) (d, i)) * g (sA, m) (c, j) := by
          simp only [mgMat]
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sB]
            · rw [Finset.sum_eq_single m]
              · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
              · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
              · intro hm; exact (hm (Finset.mem_univ m)).elim
            · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [Matrix.kroneckerMap_apply, Ne.symm ha]
            · intro hs; exact (hs (Finset.mem_univ sB)).elim
          · intro b _ hb
            refine Finset.sum_eq_zero fun m _ => ?_
            have hz : (gᴴ * (Matrix.single sB sA (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (d, i) (b, m) = 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ => by
                simp [Matrix.kroneckerMap_apply, Ne.symm hb]
            rw [hz, zero_mul]
          · intro hs; exact (hs (Finset.mem_univ sA)).elim
        simp only [qB, p, Matrix.mulVec, dotProduct, Pi.star_apply, gBlk, star_sum, star_mul']
        calc ∑ m, (∑ i, star (g (sB, m) (d, i)) * star (v i)) * ∑ j, g (sA, m) (c, j) * α j
            = ∑ m, ∑ i, ∑ j, star (v i) * (star (g (sB, m) (d, i)) * g (sA, m) (c, j) * α j) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ i, ∑ m, ∑ j, star (v i) * (star (g (sB, m) (d, i)) * g (sA, m) (c, j) * α j) := Finset.sum_comm
          _ = ∑ i, star (v i) * ∑ j, mgMat g (Matrix.single sB sA 1) (d, i) (c, j) * α j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hM i j, Finset.sum_mul, Finset.mul_sum]
      have hL := c4_S_M01_M10_in_strictB2L ctx h g hg (Matrix.single sB sA 1)
      have hAnnL {A : CMatrix (Bus B) (Bus B)} (hA : InStrictB2L h.H A) : star v ⬝ᵥ (A *ᵥ α) = 0 := by
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : compOf h.H h.hermitian i = C₁
        · simp [hvSupp i hi]
        · rw [Finset.sum_eq_zero (fun j _ => by
            by_cases hj : compOf h.H h.hermitian j = C₁
            · rw [inStrictB2L_off_comp_zero h hA (by rw [hj]; exact hi), zero_mul]
            · simp [hαSupp j hj]), mul_zero]
      refine ⟨star v ⬝ᵥ (gBlk (mgMat g (Matrix.single sB sA 1)) 0 0 *ᵥ α), ?_⟩
      ext d c
      rw [hEntry d c]
      rcases qubit_eq_zero_or_one d with rfl | rfl <;> rcases qubit_eq_zero_or_one c with rfl | rfl
      · simp [pauliZ]
      · simp [pauliZ, hAnnL hL.2.1]
      · simp [pauliZ, hAnnL hL.2.2]
      · simp only [Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, mul_neg, mul_one]
        have hS0 := hAnnL hL.1
        simp only [Sg, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul] at hS0
        have hAdd0 := (mul_eq_zero.mp hS0).resolve_left (by norm_num)
        linear_combination hAdd0
    obtain ⟨cT, hcT⟩ := hNsum_Z
    refine ⟨⟨-cK0, hK1⟩, ⟨cT - cN0, ?_⟩⟩
    ext d c
    have h0 := congrFun (congrFun hN0 d) c
    have hT := congrFun (congrFun hcT d) c
    simp only [Nk, Matrix.smul_apply, smul_eq_mul] at h0 hT ⊢
    linear_combination hT - h0

/-- **Pop-Projector Lemma for Basis Vertex `u₁`:**
If `g (|c, u₁⟩) = |sA, p_c⟩` (zero on `r ≠ sA`), then `P_u j i := p 0 j * star (p 0 i) + p 1 j * star (p 1 i)`
lies in `InStrictB2L h.H`. -/
private lemma c4_basis_vertex_proj_in_strictB2L (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (sA : Qubit) (u₁ : Bus B)
    (hMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA → g (r, m) (c, u₁) = 0) :
    InStrictB2L h.H (fun i j => g (sA, i) (0, u₁) * star (g (sA, j) (0, u₁)) +
      g (sA, i) (1, u₁) * star (g (sA, j) (1, u₁))) := by
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  -- `∑ b, ctx.ω.matrix (sA, b) (sA, b) = 1 / 2` from `h.sliceA` + `ctx.ω.trace_one`:
  have hRhoDiag : ∑ b : Qubit, ctx.ω.matrix (sA, b) (sA, b) = (1 / 2 : ℂ) := by
    have hEq : sliceA_r3 ctx.ω.matrix (1 : QMat) 0 0 = sliceA_r3 ctx.ω.matrix (1 : QMat) 1 1 :=
      (h.sliceA (sliceA_r3 ctx.ω.matrix (1 : QMat))).mp ⟨1, rfl⟩
    have hTr : sliceA_r3 ctx.ω.matrix (1 : QMat) 0 0 + sliceA_r3 ctx.ω.matrix (1 : QMat) 1 1 = 1 := by
      have h1 := ctx.ω.trace_one
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h1
      simp only [sliceA_r3, Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one,
        Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, zero_add]
      linear_combination h1
    have hVal (a : Qubit) : sliceA_r3 ctx.ω.matrix (1 : QMat) a a = ∑ b : Qubit, ctx.ω.matrix (a, b) (a, b) := by
      simp [sliceA_r3, Matrix.one_apply, Fin.sum_univ_two]
    rw [← hVal sA]
    rcases qubit_eq_zero_or_one sA with rfl | rfl
    · linear_combination (1 / 2 : ℂ) * hTr + (1 / 2 : ℂ) * hEq
    · linear_combination (1 / 2 : ℂ) * hTr - (1 / 2 : ℂ) * hEq
  apply mem_L_complex_of_ann_kern h.H h.diagonal_zero h.nonzero
  intro X hXdiag hXtr
  have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (h.kernel X).mpr ⟨hXdiag, hXtr⟩
  have hPop0 : Matrix.trace (compressedEffect ctx.ω.matrix (localLiftA gᴴ) u₁ * X) = 0 :=
    (ctx.hAnn (localLiftA gᴴ) hgH X hXker).2 u₁
  rw [compressedEffect_trace_eq_diag_sum] at hPop0
  have hLift (U : SiteGate B) (x y : Path) (m₁ m₂ : Bus B) :
      localLiftA U (x, m₁) (y, m₂) = if x.2 = y.2 then U (x.1, m₁) (y.1, m₂) else 0 := by
    simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
  let P_u : CMatrix (Bus B) (Bus B) := fun i j =>
    g (sA, i) (0, u₁) * star (g (sA, j) (0, u₁)) + g (sA, i) (1, u₁) * star (g (sA, j) (1, u₁))
  have hExpand :
      (∑ p : Path, (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (p, u₁) (p, u₁)) =
      (1 / 2 : ℂ) * (P_u * X).trace := by
    rw [Fintype.sum_prod_type]
    have hTerm (c b : Qubit) :
        (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) ((c, b), u₁) ((c, b), u₁) =
        ctx.ω.matrix (sA, b) (sA, b) *
          ∑ i : Bus B, ∑ j : Bus B, g (sA, i) (c, u₁) * star (g (sA, j) (c, u₁)) * X j i := by
      have hSplitW {f : Path × Bus B → ℂ} :
          ∑ x : Path × Bus B, f x = ∑ a : Qubit, ∑ d : Qubit, ∑ k : Bus B, f ((a, d), k) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Matrix.mul_apply, hSplitW]
      have hA2 : ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ i : Bus B,
          (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c, b), u₁) ((a₂, b₂), i) *
            (localLiftA gᴴ)ᴴ ((a₂, b₂), i) ((c, b), u₁) =
          ∑ i : Bus B,
            (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c, b), u₁) ((sA, b), i) * g (sA, i) (c, u₁) := by
        rw [Finset.sum_eq_single sA]
        · rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.conjTranspose_apply, hLift]
          · intro b₂ _ hb₂; exact Finset.sum_eq_zero fun i _ => by
              simp [Matrix.conjTranspose_apply, hLift, Ne.symm hb₂]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro a₂ _ ha₂
          refine Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun i _ => ?_
          simp [Matrix.conjTranspose_apply, hLift, hMap c a₂ i ha₂]
        · intro hs; exact (hs (Finset.mem_univ sA)).elim
      rw [hA2]
      have hA1 (i : Bus B) :
          (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X)) ((c, b), u₁) ((sA, b), i) =
          ctx.ω.matrix (sA, b) (sA, b) * ∑ j : Bus B, star (g (sA, j) (c, u₁)) * X j i := by
        rw [Matrix.mul_apply, hSplitW, Finset.sum_eq_single sA]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hLift, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]; ring
          · intro b₁ _ hb₁; exact Finset.sum_eq_zero fun j _ => by simp [hLift, Ne.symm hb₁]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro a₁ _ ha₁
          refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun j _ => ?_
          simp [hLift, Matrix.conjTranspose_apply, hMap c a₁ j ha₁]
        · intro hs; exact (hs (Finset.mem_univ sA)).elim
      simp_rw [hA1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hTerm, ← Finset.sum_mul, hRhoDiag, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hExpand] at hPop0
  exact (mul_eq_zero.mp hPop0).resolve_left (by norm_num)

/-- **Step 2B Possibility 1 (`c4_basis_vertex_same_comp_false`):**
If `p c := fun m => g (sA, m) (c, u₁)` (`c = 0, 1`) are orthonormal vectors supported entirely inside
a single 2-vertex component `D = {r, s}`, and `⟨q_d | P_{k₀} | p_c⟩ = c_k • pauliZ d c` (`c_k ≠ 0`),
then `False` (both when `D` is cross-order and when `D` is same-order!). -/
private lemma c4_basis_vertex_same_comp_false (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (sA : Qubit) (u₁ : Bus B)
    (hMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA → g (r, m) (c, u₁) = 0)
    (r s : Bus B) (hrs : r ≠ s) (hHrs : h.H r s ≠ 0)
    (hSupp : ∀ (c : Qubit) (m : Bus B), m ≠ r → m ≠ s → g (sA, m) (c, u₁) = 0)
    (q : Qubit → Bus B → ℂ) (k₀ : Qubit) (c_k : ℂ) (hck : c_k ≠ 0)
    (hOverlap : ∀ d c : Qubit,
      (∑ m : Bus B, if m.1 = k₀ then star (q d m) * g (sA, m) (c, u₁) else 0) =
      c_k * pauliZ d c) :
    False := by
  let p : Qubit → Bus B → ℂ := fun c m => g (sA, m) (c, u₁)
  -- Helper: sums over `Bus B` of `p c m` reduce to `{r, s}`:
  have hSum2 (f : Bus B → ℂ) (hf : ∀ m, m ≠ r → m ≠ s → f m = 0) :
      ∑ m : Bus B, f m = f r + f s := by
    rw [← Finset.sum_subset (Finset.subset_univ ({r, s} : Finset (Bus B)))]
    · exact Finset.sum_pair hrs
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hf m hm.1 hm.2
  -- Orthonormality of `p 0, p 1` on `{r, s}`:
  have hIP (c₁ c₂ : Qubit) : star (p c₁ r) * p c₂ r + star (p c₁ s) * p c₂ s =
      if c₁ = c₂ then 1 else 0 := by
    have h1 := congrFun (congrFun hgL (c₁, u₁)) (c₂, u₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA] at h1
    · rw [hSum2 (fun m => gᴴ (c₁, u₁) (sA, m) * g (sA, m) (c₂, u₁))
        (fun m hmr hms => by simp [Matrix.conjTranspose_apply, hSupp c₂ m hmr hms])] at h1
      simpa [p, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    · intro a _ ha
      exact Finset.sum_eq_zero fun m _ => by rw [hMap c₂ a m ha, mul_zero]
    · intro hs'; exact (hs' (Finset.mem_univ sA)).elim
  have hp00 : star (p 0 r) * p 0 r + star (p 0 s) * p 0 s = 1 := by simpa using hIP 0 0
  have hp11 : star (p 1 r) * p 1 r + star (p 1 s) * p 1 s = 1 := by simpa using hIP 1 1
  have hp01 : star (p 0 r) * p 1 r + star (p 0 s) * p 1 s = 0 := by simpa using hIP 0 1
  by_cases hSameOrd : r.1 = s.1
  · -- Subcase 1b: `D = {r, s}` is a SAME-ORDER edge!
    have hG_only (m : Bus B) (hm : m = r ∨ m = s) (c : Qubit) (k : Bus B) (hk : k ≠ u₁) :
        g (sA, m) (c, k) = 0 := by
      -- Since `|p 0 r|² + |p 1 r|² + |p 0 s|² + |p 1 s|² = 2` and each row norm is `1`,
      -- BOTH rows `(sA, r)` and `(sA, s)` have norm `1` ALREADY on `{ (0, u₁), (1, u₁) }`!
      have hRowNorm (x : Bus B) :
          (∑ a : Qubit, ∑ w : Bus B, star (g (sA, x) (a, w)) * g (sA, x) (a, w)) = 1 := by
        have h1 := congrFun (congrFun hgR (sA, x)) (sA, x)
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
        simpa [Matrix.conjTranspose_apply, mul_comm] using h1
      have hSub (x : Bus B) :
          (star (p 0 x) * p 0 x + star (p 1 x) * p 1 x).re +
          (∑ a : Qubit, ∑ w ∈ Finset.univ.filter (fun w : Bus B => w ≠ u₁),
            (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re) = 1 := by
        have hRe := congrArg Complex.re (hRowNorm x)
        simp only [Complex.re_sum, Complex.one_re] at hRe
        have hSplitW (a : Qubit) :
            ∑ w : Bus B, (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re =
            (star (g (sA, x) (a, u₁)) * g (sA, x) (a, u₁)).re +
            ∑ w ∈ Finset.univ.filter (fun w : Bus B => w ≠ u₁),
              (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re := by
          have h1 := Finset.add_sum_erase Finset.univ
            (fun w : Bus B => (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re) (Finset.mem_univ u₁)
          rw [← h1]; congr 1
          have hFE : Finset.univ.erase u₁ = Finset.univ.filter (fun w : Bus B => w ≠ u₁) := by
            ext w; simp
          rw [hFE]
        simp_rw [hSplitW, Finset.sum_add_distrib] at hRe
        rw [Fin.sum_univ_two] at hRe
        simpa [p, Complex.add_re] using hRe
      have hNN (x : Bus B) : 0 ≤ ∑ a : Qubit, ∑ w ∈ Finset.univ.filter (fun w : Bus B => w ≠ u₁),
          (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          rw [star_mul_self_re]; exact Complex.normSq_nonneg _
      have hSum2Re : (star (p 0 r) * p 0 r + star (p 1 r) * p 1 r).re +
          (star (p 0 s) * p 0 s + star (p 1 s) * p 1 s).re = 2 := by
        have h0 := congrArg Complex.re hp00
        have h1 := congrArg Complex.re hp11
        simp only [Complex.add_re, Complex.one_re] at h0 h1 ⊢
        linarith
      have hRem0 (x : Bus B) (hx : x = r ∨ x = s) :
          ∑ a : Qubit, ∑ w ∈ Finset.univ.filter (fun w : Bus B => w ≠ u₁),
            (star (g (sA, x) (a, w)) * g (sA, x) (a, w)).re = 0 := by
        have hr1 := hSub r; have hs1 := hSub s
        have hnr := hNN r; have hns := hNN s
        rcases hx with rfl | rfl <;> linarith
      have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun _ _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp
        (hRem0 m hm) c (Finset.mem_univ c)
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by
        rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hTerm0 k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      rw [star_mul_self_re] at hk0
      exact Complex.normSq_eq_zero.mp hk0
    -- Apply `eq_tilted_same_order_edge_symmetric_of_clock_not_Z` to `gᴴ` on the same-order edge `(r, s)`!
    have hgH : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
    have hClockR : ∀ w : ℂ, (ctx.LA r.1)ᴴ * pauliZ * ctx.LA r.1 ≠ w • pauliZ := by
      rcases qubit_eq_zero_or_one r.1 with hr | hr
      · rw [hr]; exact fun w hw => hR00 ⟨w, hw⟩
      · rw [hr]; exact fun w hw => hR11 ⟨w, hw⟩
    obtain ⟨θ, hθUnit, hθSym, _⟩ := exists_strictB2L_phase_gauge h
    -- For every `O : QMat`, `(g (O ⊗ 1) gᴴ) (sA, r) (sA, s)` in gauge `θ` is SYMMETRIC in `(r, s)`!
    have hBlkG (O : QMat) (x y : Bus B) (hx : x = r ∨ x = s) (hy : y = r ∨ y = s) :
        mgMat gᴴ O (sA, x) (sA, y) =
        ∑ a : Qubit, ∑ b : Qubit, p a x * O a b * star (p b y) := by
      simp only [mgMat, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hS1 (b : Qubit) :
          ∑ k : Bus B, (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (sA, x) (b, k) * gᴴ (b, k) (sA, y) =
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (sA, x) (b, u₁) * star (p b y) := by
        rw [Finset.sum_eq_single u₁]
        · simp [p, Matrix.conjTranspose_apply]
        · intro k _ hk; simp [Matrix.conjTranspose_apply, hG_only y hy b k hk]
        · intro hu; exact (hu (Finset.mem_univ u₁)).elim
      simp_rw [hS1]
      have hS2 (b : Qubit) :
          (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (sA, x) (b, u₁) =
          ∑ a : Qubit, p a x * O a b := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single u₁]
        · simp [p, Matrix.kroneckerMap_apply]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
        · intro hu; exact (hu (Finset.mem_univ u₁)).elim
      simp_rw [hS2, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hSymO (O : QMat) :
        star (θ r) * (∑ a : Qubit, ∑ b : Qubit, p a r * O a b * star (p b s)) * θ s =
        star (θ s) * (∑ a : Qubit, ∑ b : Qubit, p a s * O a b * star (p b r)) * θ r := by
      have hEdgeSym := eq_tilted_same_order_edge_symmetric_of_clock_not_Z ctx h gᴴ hgH O r s hHrs hSameOrd hClockR
      -- `h.H r s • siteBlock (mgMat gᴴ O) s r = h.H s r • siteBlock (mgMat gᴴ O) r s`:
      have hS := congrFun (congrFun hEdgeSym sA) sA
      simp only [Matrix.smul_apply, smul_eq_mul, siteBlock] at hS
      change h.H r s * mgMat gᴴ O (sA, s) (sA, r) = h.H s r * mgMat gᴴ O (sA, r) (sA, s) at hS
      rw [hBlkG O s r (Or.inr rfl) (Or.inl rfl), hBlkG O r s (Or.inl rfl) (Or.inr rfl)] at hS
      have hHθ := hθSym r s hHrs
      have hHθne : star (θ r) * h.H r s * θ s ≠ 0 := by
        have hθr : star (θ r) ≠ 0 := fun h0 => by have := hθUnit r; rw [h0, zero_mul] at this; exact zero_ne_one this
        have hθs : θ s ≠ 0 := fun h0 => by have := hθUnit s; rw [h0, mul_zero] at this; exact zero_ne_one this
        exact mul_ne_zero (mul_ne_zero hθr hHrs) hθs
      have hθr' : θ r * star (θ r) = 1 := by rw [mul_comm, hθUnit r]
      have hθs' : θ s * star (θ s) = 1 := by rw [mul_comm, hθUnit s]
      have hMul : (star (θ r) * h.H r s * θ s) *
          (star (θ r) * (∑ a : Qubit, ∑ b : Qubit, p a r * O a b * star (p b s)) * θ s -
           star (θ s) * (∑ a : Qubit, ∑ b : Qubit, p a s * O a b * star (p b r)) * θ r) = 0 := by
        calc _ = (star (θ s) * h.H s r * θ r) *
              (star (θ r) * (∑ a : Qubit, ∑ b : Qubit, p a r * O a b * star (p b s)) * θ s) -
              (star (θ r) * h.H r s * θ s) *
              (star (θ s) * (∑ a : Qubit, ∑ b : Qubit, p a s * O a b * star (p b r)) * θ r) := by
              rw [hHθ]; ring
          _ = star (θ s) * θ s * (θ r * star (θ r)) *
              (h.H s r * (∑ a : Qubit, ∑ b : Qubit, p a r * O a b * star (p b s))) -
              star (θ r) * θ r * (θ s * star (θ s)) *
              (h.H r s * (∑ a : Qubit, ∑ b : Qubit, p a s * O a b * star (p b r))) := by ring
          _ = 0 := by rw [hθUnit s, hθr', hθUnit r, hθs', hS]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hHθne)
    -- Let `pt c m := star (θ m) * p c m`; then `pt 0, pt 1` are orthonormal on `{r, s}` AND satisfy
    -- `pt 0 r * star (pt 0 s) = pt 0 s * star (pt 0 r)` and `pt 0 r * star (pt 1 s) = pt 0 s * star (pt 1 r)`!
    let pt : Qubit → Bus B → ℂ := fun c m => star (θ m) * p c m
    have hE00 : pt 0 r * star (pt 0 s) = pt 0 s * star (pt 0 r) := by
      have h1 := hSymO (Matrix.single 0 0 1)
      simp [Fin.sum_univ_two, Matrix.single_apply] at h1
      simpa only [pt, star_mul', star_star, mul_assoc, mul_left_comm, mul_comm] using h1
    have hE01 : pt 0 r * star (pt 1 s) = pt 0 s * star (pt 1 r) := by
      have h1 := hSymO (Matrix.single 0 1 1)
      simp [Fin.sum_univ_two, Matrix.single_apply] at h1
      simpa only [pt, star_mul', star_star, mul_assoc, mul_left_comm, mul_comm] using h1
    have hpt00 : star (pt 0 r) * pt 0 r + star (pt 0 s) * pt 0 s = 1 := by
      simp only [pt, star_mul', star_star]
      calc θ r * star (p 0 r) * (star (θ r) * p 0 r) + θ s * star (p 0 s) * (star (θ s) * p 0 s)
          = (star (θ r) * θ r) * (star (p 0 r) * p 0 r) + (star (θ s) * θ s) * (star (p 0 s) * p 0 s) := by ring
        _ = 1 := by rw [hθUnit r, hθUnit s, one_mul, one_mul, hp00]
    have hpt11 : star (pt 1 r) * pt 1 r + star (pt 1 s) * pt 1 s = 1 := by
      simp only [pt, star_mul', star_star]
      calc θ r * star (p 1 r) * (star (θ r) * p 1 r) + θ s * star (p 1 s) * (star (θ s) * p 1 s)
          = (star (θ r) * θ r) * (star (p 1 r) * p 1 r) + (star (θ s) * θ s) * (star (p 1 s) * p 1 s) := by ring
        _ = 1 := by rw [hθUnit r, hθUnit s, one_mul, one_mul, hp11]
    have hpt01 : star (pt 0 r) * pt 1 r + star (pt 0 s) * pt 1 s = 0 := by
      simp only [pt, star_mul', star_star]
      calc θ r * star (p 0 r) * (star (θ r) * p 1 r) + θ s * star (p 0 s) * (star (θ s) * p 1 s)
          = (star (θ r) * θ r) * (star (p 0 r) * p 1 r) + (star (θ s) * θ s) * (star (p 0 s) * p 1 s) := by ring
        _ = 0 := by rw [hθUnit r, hθUnit s, one_mul, one_mul, hp01]
    -- 3-line determinant contradiction!
    let detP : ℂ := pt 0 r * pt 1 s - pt 0 s * pt 1 r
    have hDetNorm : star detP * detP = 1 := by
      have h01' : pt 0 r * star (pt 1 r) + pt 0 s * star (pt 1 s) = 0 := by
        have := congrArg star hpt01; simpa [star_add, star_mul', mul_comm] using this
      calc star detP * detP
          = (star (pt 0 r) * pt 0 r + star (pt 0 s) * pt 0 s) *
            (star (pt 1 r) * pt 1 r + star (pt 1 s) * pt 1 s) -
            (star (pt 0 r) * pt 1 r + star (pt 0 s) * pt 1 s) *
            (pt 0 r * star (pt 1 r) + pt 0 s * star (pt 1 s)) := by
              simp only [detP, star_sub, star_mul']; ring
        _ = 1 := by rw [hpt00, hpt11, hpt01, h01']; ring
    have hDet0_r : pt 0 r * star detP = 0 := by
      simp only [detP, star_sub, star_mul']
      linear_combination star (pt 0 r) * hE01 - star (pt 1 r) * hE00
    have hDet0_s : pt 0 s * star detP = 0 := by
      simp only [detP, star_sub, star_mul']
      linear_combination star (pt 0 s) * hE01 - star (pt 1 s) * hE00
    have hStarDet0 : star detP = 0 := by
      linear_combination star (pt 0 r) * hDet0_r + star (pt 0 s) * hDet0_s - star detP * hpt00
    rw [hStarDet0, zero_mul] at hDetNorm
    exact zero_ne_one hDetNorm
  · -- Subcase 1a: `D = {r, s}` is a CROSS-ORDER edge (`r.1 ≠ s.1`): only ONE of `r, s` has order `k₀`!
    have hSingle (x y : Bus B) (hx : x.1 = k₀) (hy : y.1 ≠ k₀)
        (hxy : ∀ c m, m ≠ x → m ≠ y → p c m = 0) : False := by
      have hEval (d c : Qubit) : star (q d x) * p c x = c_k * pauliZ d c := by
        have hOv := hOverlap d c
        have hS : (∑ m : Bus B, if m.1 = k₀ then star (q d m) * p c m else 0) = star (q d x) * p c x := by
          rw [Finset.sum_eq_single x]
          · simp [hx]
          · intro m _ hmx
            by_cases hmy : m = y
            · subst hmy; simp [hy]
            · simp [hxy c m hmx hmy]
          · intro hx'; exact (hx' (Finset.mem_univ x)).elim
        rw [← hS]; exact hOv
      have h00 : star (q 0 x) * p 0 x = c_k := by simpa [pauliZ] using hEval 0 0
      have h11 : star (q 1 x) * p 1 x = -c_k := by simpa [pauliZ] using hEval 1 1
      have h10 : star (q 1 x) * p 0 x = 0 := by simpa [pauliZ] using hEval 1 0
      have hp0ne : p 0 x ≠ 0 := fun h0 => hck (by rw [h0, mul_zero] at h00; exact h00.symm)
      have hq1ne : star (q 1 x) ≠ 0 := fun h0 => hck (by rw [h0, zero_mul] at h11; linear_combination h11)
      exact mul_ne_zero hq1ne hp0ne h10
    by_cases hr : r.1 = k₀
    · exact hSingle r s hr (fun hs => hSameOrd (hr.trans hs.symm)) hSupp
    · have hs : s.1 = k₀ := qubit_ne_eq hr (Ne.symm hSameOrd)
      exact hSingle s r hs hr (fun c m hms hmr => hSupp c m hmr hms)

/-- Helper: any rank-2 orthogonal projection `P i j = p 0 i * star (p 0 j) + p 1 i * star (p 1 j)`
lying in `StrictB2L(h.H)` is EITHER supported on a single 2-vertex edge `{r, s}`, OR splits across
two distinct components `D₁ ≠ D₂` as `P = |v₁⟩⟨v₁| + |v₂⟩⟨v₂|` with `p 0 = a₁ v₁ + a₂ v₂`,
`p 1 = b₁ v₁ + b₂ v₂`. -/
private lemma c4_rank2_proj_inStrictB2L_decomp {ctx : QuantumContext B}
    (h : EquatorialTiltedMatchingContext ctx)
    (p : Qubit → Bus B → ℂ)
    (hp : ∀ c₁ c₂ : Qubit, ∑ m : Bus B, star (p c₁ m) * p c₂ m = if c₁ = c₂ then 1 else 0)
    (hPinL : InStrictB2L h.H (fun i j => p 0 i * star (p 0 j) + p 1 i * star (p 1 j))) :
    (∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ ∀ (c : Qubit) (m : Bus B), m ≠ r → m ≠ s → p c m = 0) ∨
    (∃ (D₁ D₂ : GraphComp h.H h.hermitian) (v₁ v₂ : Bus B → ℂ) (a₁ a₂ b₁ b₂ : ℂ),
      D₁ ≠ D₂ ∧
      (∀ m, compOf h.H h.hermitian m ≠ D₁ → v₁ m = 0) ∧
      (∀ m, compOf h.H h.hermitian m ≠ D₂ → v₂ m = 0) ∧
      (∑ m, star (v₁ m) * v₁ m = 1) ∧
      (∑ m, star (v₂ m) * v₂ m = 1) ∧
      (∀ m, p 0 m = a₁ * v₁ m + a₂ * v₂ m) ∧
      (∀ m, p 1 m = b₁ * v₁ m + b₂ * v₂ m)) := by
  let P : CMatrix (Bus B) (Bus B) := fun i j => p 0 i * star (p 0 j) + p 1 i * star (p 1 j)
  have hP00 : ∑ m : Bus B, star (p 0 m) * p 0 m = 1 := by simpa using hp 0 0
  have hP11 : ∑ m : Bus B, star (p 1 m) * p 1 m = 1 := by simpa using hp 1 1
  have hP01 : ∑ m : Bus B, star (p 0 m) * p 1 m = 0 := by simpa using hp 0 1
  have hP10 : ∑ m : Bus B, star (p 1 m) * p 0 m = 0 := by simpa using hp 1 0
  have hP_herm (i j : Bus B) : star (P i j) = P j i := by
    simp only [P, star_add, star_mul', star_star]; ring
  have hP_sq (i j : Bus B) : ∑ k : Bus B, P i k * P k j = P i j := by
    simp only [P]
    calc ∑ k : Bus B, (p 0 i * star (p 0 k) + p 1 i * star (p 1 k)) *
            (p 0 k * star (p 0 j) + p 1 k * star (p 1 j))
        = p 0 i * star (p 0 j) * (∑ k, star (p 0 k) * p 0 k) +
          p 0 i * star (p 1 j) * (∑ k, star (p 0 k) * p 1 k) +
          p 1 i * star (p 0 j) * (∑ k, star (p 1 k) * p 0 k) +
          p 1 i * star (p 1 j) * (∑ k, star (p 1 k) * p 1 k) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = p 0 i * star (p 0 j) + p 1 i * star (p 1 j) := by
            rw [hP00, hP01, hP10, hP11]; ring
  have hP_diag_real (m : Bus B) : 0 ≤ (P m m).re ∧ P m m = ((P m m).re : ℂ) := by
    have hre : (P m m).re = Complex.normSq (p 0 m) + Complex.normSq (p 1 m) := by
      simp only [P, Complex.add_re]
      rw [mul_comm (p 0 m), mul_comm (p 1 m), star_mul_self_re, star_mul_self_re]
    have him : (P m m).im = 0 := by
      simp only [P, Complex.add_im]
      rw [mul_comm (p 0 m), mul_comm (p 1 m), star_mul_self_im, star_mul_self_im, add_zero]
    exact ⟨by rw [hre]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
      Complex.ext rfl him⟩
  have hP_diag_zero_iff (m : Bus B) : (P m m).re = 0 ↔ p 0 m = 0 ∧ p 1 m = 0 := by
    have hre : (P m m).re = Complex.normSq (p 0 m) + Complex.normSq (p 1 m) := by
      simp only [P, Complex.add_re]
      rw [mul_comm (p 0 m), mul_comm (p 1 m), star_mul_self_re, star_mul_self_re]
    rw [hre]
    constructor
    · intro h0
      have h0' : Complex.normSq (p 0 m) = 0 := by nlinarith [Complex.normSq_nonneg (p 0 m), Complex.normSq_nonneg (p 1 m)]
      have h1' : Complex.normSq (p 1 m) = 0 := by nlinarith [Complex.normSq_nonneg (p 0 m), Complex.normSq_nonneg (p 1 m)]
      exact ⟨Complex.normSq_eq_zero.mp h0', Complex.normSq_eq_zero.mp h1'⟩
    · rintro ⟨h0, h1⟩; simp [h0, h1]
  have hP_tr : ∑ m : Bus B, (P m m).re = 2 := by
    have hC : ∑ m : Bus B, P m m = 2 := by
      simp only [P, Finset.sum_add_distrib]
      have h0 : ∑ m : Bus B, p 0 m * star (p 0 m) = 1 := by simpa [mul_comm] using hP00
      have h1 : ∑ m : Bus B, p 1 m * star (p 1 m) = 1 := by simpa [mul_comm] using hP11
      rw [h0, h1]; norm_num
    have := congrArg Complex.re hC
    simpa [Complex.re_sum] using this
  -- On every component `C`, `tC := ∑_{m ∈ C} (P m m).re` is `0`, `1` (rank-1 `|v⟩⟨v|`), or `2` (full 2-edge):
  have hCompClassify (C : GraphComp h.H h.hermitian) :
      let tC := ∑ m ∈ compSet h.H h.hermitian C, (P m m).re
      tC = 0 ∨
      (tC = 1 ∧ ∃ v : Bus B → ℂ, (∀ m, compOf h.H h.hermitian m ≠ C → v m = 0) ∧
        (∑ m, star (v m) * v m = 1) ∧
        (∀ i j, compOf h.H h.hermitian i = C → compOf h.H h.hermitian j = C → P i j = v i * star (v j))) ∨
      (tC = 2 ∧ ∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ compSet h.H h.hermitian C = {r, s}) := by
    intro tC
    rcases small_component_vertices h.H h.hermitian C (h.small C) with ⟨w, hw⟩ | ⟨r, s, hrs, hHrs, hCrs⟩
    · -- Singleton component `{w}`:
      have hSqW : P w w * P w w = P w w := by
        calc P w w * P w w = ∑ k : Bus B, P w k * P k w := by
              rw [Finset.sum_eq_single w]
              · intro k _ hkw
                have hne : compOf h.H h.hermitian w ≠ compOf h.H h.hermitian k := by
                  intro hEq
                  have hwC : compOf h.H h.hermitian w = C := by
                    have : w ∈ compSet h.H h.hermitian C := by rw [hw]; simp
                    simpa [compSet] using this
                  have hkC : k ∈ compSet h.H h.hermitian C := by simpa [compSet] using hEq.symm.trans hwC
                  rw [hw] at hkC; exact hkw (Finset.mem_singleton.mp hkC)
                have h0 : P w k = 0 := inStrictB2L_off_comp_zero h hPinL hne
                rw [h0, zero_mul]
              · intro hw'; exact (hw' (Finset.mem_univ w)).elim
          _ = P w w := hP_sq w w
      have htEq : tC = (P w w).re := by simp [tC, hw]
      have hSqRe : (P w w).re * (P w w).re = (P w w).re := by
        have h1 := congrArg Complex.re hSqW
        rw [(hP_diag_real w).2] at h1
        simpa [Complex.mul_re] using h1
      have h01 : (P w w).re = 0 ∨ (P w w).re = 1 := by
        have : (P w w).re * ((P w w).re - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases h01 with h0 | h1
      · exact Or.inl (htEq.trans h0)
      · refine Or.inr (Or.inl ⟨htEq.trans h1, fun m => if m = w then 1 else 0, ?_, ?_, ?_⟩)
        · intro m hm
          have hmw : m ≠ w := by
            intro hEq; apply hm; rw [hEq]
            have : w ∈ compSet h.H h.hermitian C := by rw [hw]; simp
            simpa [compSet] using this
          simp [hmw]
        · simp
        · intro i j hi hj
          have hiw : i = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hi)
          have hjw : j = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hj)
          rw [hiw, hjw]
          simp only [↓reduceIte, star_one, mul_one]
          rw [(hP_diag_real w).2, h1]; norm_num
    · -- 2-vertex edge component `{r, s}` (`r ≠ s`, `h.H r s ≠ 0`):
      have hrC : compOf h.H h.hermitian r = C := by
        have : r ∈ compSet h.H h.hermitian C := by rw [hCrs]; simp
        simpa [compSet] using this
      have hsC : compOf h.H h.hermitian s = C := by
        have : s ∈ compSet h.H h.hermitian C := by rw [hCrs]; simp
        simpa [compSet] using this
      have hSum2 (i j : Bus B) (hi : compOf h.H h.hermitian i = C) :
          P i r * P r j + P i s * P s j = P i j := by
        calc P i r * P r j + P i s * P s j
            = ∑ k ∈ ({r, s} : Finset (Bus B)), P i k * P k j :=
              (Finset.sum_pair hrs (f := fun k => P i k * P k j)).symm
          _ = ∑ k : Bus B, P i k * P k j := by
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              have hkNe : compOf h.H h.hermitian i ≠ compOf h.H h.hermitian k := by
                rw [hi]; intro hEq
                have : k ∈ compSet h.H h.hermitian C := by simpa [compSet] using hEq.symm
                rw [hCrs] at this; exact hk this
              have h0 : P i k = 0 := inStrictB2L_off_comp_zero h hPinL hkNe
              rw [h0, zero_mul]
          _ = P i j := hP_sq i j
      let a : ℝ := (P r r).re
      let d : ℝ := (P s s).re
      let b : ℂ := P r s
      have ha_nn : 0 ≤ a := (hP_diag_real r).1
      have hd_nn : 0 ≤ d := (hP_diag_real s).1
      have hPrr : P r r = (a : ℂ) := (hP_diag_real r).2
      have hPss : P s s = (d : ℂ) := (hP_diag_real s).2
      have hPsr : P s r = star b := (hP_herm r s).symm
      have htEq : tC = a + d := by simp [tC, hCrs, Finset.sum_pair hrs, a, d]
      have hSq_rr : a * a + Complex.normSq b = a := by
        have h1 := congrArg Complex.re (hSum2 r r hrC)
        rw [hPrr, hPsr] at h1
        change ((a : ℂ) * (a : ℂ) + b * star b).re = ((a : ℂ)).re at h1
        rw [Complex.add_re, mul_comm b (star b), star_mul_self_re] at h1
        simpa using h1
      have hSq_ss : d * d + Complex.normSq b = d := by
        have h1 := congrArg Complex.re (hSum2 s s hsC)
        rw [hPss, hPsr] at h1
        change (star b * b + (d : ℂ) * (d : ℂ)).re = ((d : ℂ)).re at h1
        rw [Complex.add_re, star_mul_self_re] at h1
        simpa [add_comm] using h1
      have hSq_rs : b * ((a + d - 1 : ℝ) : ℂ) = 0 := by
        have h1 := hSum2 r s hrC
        rw [hPrr, hPss] at h1
        change (a : ℂ) * b + b * (d : ℂ) = b at h1
        push_cast; linear_combination h1
      by_cases hSum1 : a + d = 1
      · -- Rank-1 on `{r, s}`!
        refine Or.inr (Or.inl ⟨htEq.trans hSum1, ?_⟩)
        by_cases ha0 : a = 0
        · have hd1 : d = 1 := by linarith
          have hb0 : b = 0 := Complex.normSq_eq_zero.mp (by nlinarith [hSq_rr, ha0])
          refine ⟨fun m => if m = s then 1 else 0, ?_, by simp, ?_⟩
          · intro m hm; have hms : m ≠ s := by rintro rfl; exact hm hsC
            simp [hms]
          · intro i j hi hj
            have hi' : i = r ∨ i = s := by
              have : i ∈ compSet h.H h.hermitian C := by simpa [compSet] using hi
              rw [hCrs] at this; simpa using this
            have hj' : j = r ∨ j = s := by
              have : j ∈ compSet h.H h.hermitian C := by simpa [compSet] using hj
              rw [hCrs] at this; simpa using this
            rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
            · simp [hPrr, ha0, hrs]
            · change b = _; simp [hb0, hrs]
            · simp [hPsr, hb0, hrs]
            · simp [hPss, hd1]
        · have haPos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
          let sa : ℝ := Real.sqrt a
          have hsaPos : 0 < sa := Real.sqrt_pos.mpr haPos
          have hsaNe : (sa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsaPos.ne'
          have hsaSq : (sa : ℂ) * (sa : ℂ) = (a : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt ha_nn
          let v : Bus B → ℂ := fun m =>
            if m = r then (sa : ℂ) else if m = s then star b / (sa : ℂ) else 0
          have hbNorm : star b * b = ((a * d : ℝ) : ℂ) := by
            have h1 : Complex.normSq b = a * d := by nlinarith [hSq_rr, hSum1]
            have h2 : star b * b = ((Complex.normSq b : ℝ) : ℂ) :=
              Complex.ext (by rw [star_mul_self_re]; rfl) (by rw [star_mul_self_im]; rfl)
            rw [h2, h1]
          refine ⟨v, ?_, ?_, ?_⟩
          · intro m hm
            have hmr : m ≠ r := by rintro rfl; exact hm hrC
            have hms : m ≠ s := by rintro rfl; exact hm hsC
            simp [v, hmr, hms]
          · rw [← Finset.sum_subset (Finset.subset_univ ({r, s} : Finset (Bus B)))]
            · rw [Finset.sum_pair hrs]
              simp only [v, ↓reduceIte, hrs.symm, star_div₀, star_star]
              have hstar_sa : star (sa : ℂ) = (sa : ℂ) := Complex.conj_ofReal sa
              rw [hstar_sa]
              have hEq : (sa : ℂ) * (sa : ℂ) + b / (sa : ℂ) * (star b / (sa : ℂ)) =
                  ((a + d : ℝ) : ℂ) := by
                have hcb : b * star b = ((a * d : ℝ) : ℂ) := by rw [mul_comm]; exact hbNorm
                have hSq2 : (sa : ℂ) ^ 2 = (a : ℂ) := by rw [sq, hsaSq]
                have hSq4 : (sa : ℂ) ^ 4 = (a : ℂ) * (a : ℂ) := by
                  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hSq2]
                field_simp [hsaNe]
                calc (sa : ℂ) ^ 4 + b * star b
                    = (a : ℂ) * (a : ℂ) + ((a * d : ℝ) : ℂ) := by rw [hSq4, hcb]
                  _ = (sa : ℂ) ^ 2 * ((a + d : ℝ) : ℂ) := by rw [hSq2]; push_cast; ring
              rw [hEq, hSum1]; norm_num
            · intro m _ hm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
              simp [v, hm.1, hm.2]
          · intro i j hi hj
            have hi' : i = r ∨ i = s := by
              have : i ∈ compSet h.H h.hermitian C := by simpa [compSet] using hi
              rw [hCrs] at this; simpa using this
            have hj' : j = r ∨ j = s := by
              have : j ∈ compSet h.H h.hermitian C := by simpa [compSet] using hj
              rw [hCrs] at this; simpa using this
            have hstar_sa : star (sa : ℂ) = (sa : ℂ) := Complex.conj_ofReal sa
            rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
            · simp only [v, ↓reduceIte, hstar_sa]
              rw [hPrr, hsaSq]
            · simp only [v, ↓reduceIte, hrs.symm, star_div₀, star_star, hstar_sa]
              show b = (sa : ℂ) * (b / (sa : ℂ))
              field_simp [hsaNe]
            · simp only [v, ↓reduceIte, hrs.symm, hstar_sa]
              rw [hPsr]; field_simp [hsaNe]
            · simp only [v, ↓reduceIte, hrs.symm, star_div₀, star_star, hstar_sa]
              rw [hPss]
              have hSq2 : (sa : ℂ) ^ 2 = (a : ℂ) := by rw [sq, hsaSq]
              field_simp [hsaNe]
              rw [hSq2, hbNorm]; push_cast; ring
      · -- `a + d ≠ 1` ⇒ `b = 0`, `a ∈ {0, 1}`, `d ∈ {0, 1}`, so `a + d ∈ {0, 2}`:
        have hb0 : b = 0 := (mul_eq_zero.mp hSq_rs).resolve_right
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hSum1))
        have hnb0 : Complex.normSq b = 0 := by simp [hb0]
        have ha01 : a = 0 ∨ a = 1 := by
          have : a * (a - 1) = 0 := by nlinarith [hSq_rr, hnb0]
          rcases mul_eq_zero.mp this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        have hd01 : d = 0 ∨ d = 1 := by
          have : d * (d - 1) = 0 := by nlinarith [hSq_ss, hnb0]
          rcases mul_eq_zero.mp this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (sub_eq_zero.mp h1)
        rcases ha01 with ha0 | ha1 <;> rcases hd01 with hd0 | hd1
        · exact Or.inl (by linarith [htEq, ha0, hd0])
        · exact (hSum1 (by linarith [ha0, hd1])).elim
        · exact (hSum1 (by linarith [ha1, hd0])).elim
        · exact Or.inr (Or.inr ⟨by linarith [htEq, ha1, hd1], r, s, hrs, hHrs, hCrs⟩)
  -- Partition `∑ m, (P m m).re = 2` by components `C : GraphComp`:
  have hSumComps : ∑ C : GraphComp h.H h.hermitian, ∑ m ∈ compSet h.H h.hermitian C, (P m m).re = 2 := by
    rw [← hP_tr]
    have hFib : ∑ C : GraphComp h.H h.hermitian,
        ∑ m ∈ Finset.univ.filter (fun m : Bus B => compOf h.H h.hermitian m = C), (P m m).re =
        ∑ m : Bus B, (P m m).re :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    simpa only [compSet] using hFib
  by_cases hEx2 : ∃ C : GraphComp h.H h.hermitian, ∑ m ∈ compSet h.H h.hermitian C, (P m m).re = 2
  · obtain ⟨C, hC2⟩ := hEx2
    have hClass := hCompClassify C
    rcases hClass with h0 | ⟨h1, _⟩ | ⟨_, r, s, hrs, hHrs, hCrs⟩
    · linarith
    · linarith
    · refine Or.inl ⟨r, s, hrs, hHrs, fun c m hmr hms => ?_⟩
      -- Every vertex outside `C` has `(P m m).re = 0`:
      have hmNotC : m ∉ compSet h.H h.hermitian C := by rw [hCrs]; simp [hmr, hms]
      have hRest0 : ∑ m ∈ Finset.univ.filter (fun x => x ∉ compSet h.H h.hermitian C), (P m m).re = 0 := by
        have hSplit : ∑ m ∈ compSet h.H h.hermitian C, (P m m).re +
            ∑ m ∈ Finset.univ.filter (fun x => x ∉ compSet h.H h.hermitian C), (P m m).re =
            ∑ m : Bus B, (P m m).re := by
          have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : Bus B => compOf h.H h.hermitian x = C) (fun m => (P m m).re)
          simpa [compSet] using h1
        linarith
      have hPm0 : (P m m).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => (hP_diag_real x).1).mp hRest0 m
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmNotC⟩)
      have ⟨hp0, hp1⟩ := (hP_diag_zero_iff m).mp hPm0
      rcases qubit_eq_zero_or_one c with rfl | rfl
      · exact hp0
      · exact hp1
  · -- Every component has trace `0` or `1`; since the sum is `2`, there exist two distinct rank-1 components `D₁ ≠ D₂`:
    push_neg at hEx2
    have hOneOrZero (C : GraphComp h.H h.hermitian) :
        (∑ m ∈ compSet h.H h.hermitian C, (P m m).re) = 0 ∨
        ((∑ m ∈ compSet h.H h.hermitian C, (P m m).re) = 1 ∧
          ∃ v : Bus B → ℂ, (∀ m, compOf h.H h.hermitian m ≠ C → v m = 0) ∧
            (∑ m, star (v m) * v m = 1) ∧
            (∀ i j, compOf h.H h.hermitian i = C → compOf h.H h.hermitian j = C → P i j = v i * star (v j))) := by
      rcases hCompClassify C with h0 | h1 | ⟨h2, _⟩
      · exact Or.inl h0
      · exact Or.inr h1
      · exact (hEx2 C h2).elim
    have hEx1 : ∃ D₁ : GraphComp h.H h.hermitian, ∑ m ∈ compSet h.H h.hermitian D₁, (P m m).re = 1 := by
      by_contra hAll0; push_neg at hAll0
      have hZ : ∀ C : GraphComp h.H h.hermitian, ∑ m ∈ compSet h.H h.hermitian C, (P m m).re = 0 := fun C =>
        (hOneOrZero C).resolve_right fun h1 => hAll0 C h1.1
      rw [Finset.sum_eq_zero fun C _ => hZ C] at hSumComps
      norm_num at hSumComps
    obtain ⟨D₁, hD₁⟩ := hEx1
    have hEx2' : ∃ D₂ : GraphComp h.H h.hermitian, D₂ ≠ D₁ ∧
        ∑ m ∈ compSet h.H h.hermitian D₂, (P m m).re = 1 := by
      by_contra hNone; push_neg at hNone
      have hZ : ∀ C : GraphComp h.H h.hermitian, C ≠ D₁ →
          ∑ m ∈ compSet h.H h.hermitian C, (P m m).re = 0 := fun C hCD =>
        (hOneOrZero C).resolve_right fun h1 => hNone C hCD h1.1
      rw [Finset.sum_eq_single D₁ (fun C _ hCD => hZ C hCD)
        (fun hD => (hD (Finset.mem_univ D₁)).elim)] at hSumComps
      linarith
    obtain ⟨D₂, hD₂ne, hD₂⟩ := hEx2'
    obtain ⟨_, v₁, hv₁Supp, hv₁Norm, hv₁P⟩ := (hOneOrZero D₁).resolve_left (by linarith)
    obtain ⟨_, v₂, hv₂Supp, hv₂Norm, hv₂P⟩ := (hOneOrZero D₂).resolve_left (by linarith)
    -- Every other component `C ∉ {D₁, D₂}` has trace `0`, hence `P m m = 0`:
    have hOtherZero (C : GraphComp h.H h.hermitian) (h1 : C ≠ D₁) (h2 : C ≠ D₂) :
        ∑ m ∈ compSet h.H h.hermitian C, (P m m).re = 0 := by
      have hNN (C' : GraphComp h.H h.hermitian) :
          0 ≤ ∑ m ∈ compSet h.H h.hermitian C', (P m m).re :=
        Finset.sum_nonneg fun m _ => (hP_diag_real m).1
      have hRem : ∑ C' ∈ Finset.univ.filter (fun C' => C' ≠ D₁ ∧ C' ≠ D₂),
          ∑ m ∈ compSet h.H h.hermitian C', (P m m).re = 0 := by
        have hSub : ({D₁, D₂} : Finset (GraphComp h.H h.hermitian)) ⊆ Finset.univ := Finset.subset_univ _
        have hSplit := Finset.sum_sdiff hSub (f := fun C' => ∑ m ∈ compSet h.H h.hermitian C', (P m m).re)
        have hPair : ∑ C' ∈ ({D₁, D₂} : Finset (GraphComp h.H h.hermitian)),
            ∑ m ∈ compSet h.H h.hermitian C', (P m m).re = 2 := by
          rw [Finset.sum_pair hD₂ne.symm]; linarith
        have hSdiffEq : Finset.univ \ ({D₁, D₂} : Finset (GraphComp h.H h.hermitian)) =
            Finset.univ.filter (fun C' => C' ≠ D₁ ∧ C' ≠ D₂) := by
          ext C'; simp
        rw [hSdiffEq, hPair, hSumComps] at hSplit; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun C' _ => hNN C').mp hRem C
        (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h1, h2⟩)
    -- Hence `P i j = v₁ i * star (v₁ j) + v₂ i * star (v₂ j)` for ALL `i, j : Bus B`!
    have hPeq (i j : Bus B) : P i j = v₁ i * star (v₁ j) + v₂ i * star (v₂ j) := by
      by_cases hi1 : compOf h.H h.hermitian i = D₁
      · by_cases hj1 : compOf h.H h.hermitian j = D₁
        · rw [hv₁P i j hi1 hj1, hv₂Supp i (by rw [hi1]; exact hD₂ne.symm), zero_mul, add_zero]
        · have h0 : P i j = 0 := inStrictB2L_off_comp_zero h hPinL (by rw [hi1]; exact Ne.symm hj1)
          rw [h0, hv₁Supp j hj1, hv₂Supp i (by rw [hi1]; exact hD₂ne.symm), star_zero, mul_zero, zero_mul, add_zero]
      · by_cases hi2 : compOf h.H h.hermitian i = D₂
        · by_cases hj2 : compOf h.H h.hermitian j = D₂
          · rw [hv₂P i j hi2 hj2, hv₁Supp i hi1, zero_mul, zero_add]
          · have h0 : P i j = 0 := inStrictB2L_off_comp_zero h hPinL (by rw [hi2]; exact Ne.symm hj2)
            rw [h0, hv₁Supp i hi1, hv₂Supp j hj2, star_zero, mul_zero, zero_mul, add_zero]
        · have hTr0 := hOtherZero (compOf h.H h.hermitian i) hi1 hi2
          have hPii0 : (P i i).re = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun m _ => (hP_diag_real m).1).mp hTr0 i (by simp [compSet])
          obtain ⟨hp0, hp1⟩ := (hP_diag_zero_iff i).mp hPii0
          simp [P, hp0, hp1, hv₁Supp i hi1, hv₂Supp i hi2]
    -- Since `P *ᵥ (p c) = p c`, set `a₁ := ⟨v₁ | p 0⟩`, `a₂ := ⟨v₂ | p 0⟩`, `b₁ := ⟨v₁ | p 1⟩`, `b₂ := ⟨v₂ | p 1⟩`!
    let a₁ : ℂ := ∑ k : Bus B, star (v₁ k) * p 0 k
    let a₂ : ℂ := ∑ k : Bus B, star (v₂ k) * p 0 k
    let b₁ : ℂ := ∑ k : Bus B, star (v₁ k) * p 1 k
    let b₂ : ℂ := ∑ k : Bus B, star (v₂ k) * p 1 k
    have hPmul (c : Qubit) (m : Bus B) : ∑ k : Bus B, P m k * p c k = p c m := by
      simp only [P]
      calc ∑ k : Bus B, (p 0 m * star (p 0 k) + p 1 m * star (p 1 k)) * p c k
          = p 0 m * (∑ k, star (p 0 k) * p c k) + p 1 m * (∑ k, star (p 1 k) * p c k) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = p c m := by
              rcases qubit_eq_zero_or_one c with rfl | rfl
              · rw [hP00, hP10]; ring
              · rw [hP01, hP11]; ring
    refine Or.inr ⟨D₁, D₂, v₁, v₂, a₁, a₂, b₁, b₂, hD₂ne.symm, hv₁Supp, hv₂Supp, hv₁Norm, hv₂Norm, ?_, ?_⟩
    · intro m
      rw [← hPmul 0 m]; simp_rw [hPeq m]
      simp only [a₁, a₂, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro m
      rw [← hPmul 1 m]; simp_rw [hPeq m]
      simp only [b₁, b₂, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Helper for Subcase B2 (`a₁ = 0 ∨ b₁ = 0`) of `c4_basis_vertex_two_comps_false`,
extracted into its own declaration for crisp elaboration speed and zero heartbeat pressure. -/
private lemma c4_basis_vertex_two_comps_split_kill (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgR : g * gᴴ = 1)
    (sA sB : Qubit) (hsNe : sA ≠ sB)
    (u₁ v₁_c : Bus B) (hv1Ne : v₁_c ≠ u₁)
    (hMap : ∀ (c a : Qubit) (m : Bus B), a ≠ sA → g (a, m) (c, u₁) = 0)
    (hCv1 : compSet h.H h.hermitian (compOf h.H h.hermitian u₁) = {u₁, v₁_c})
    (D₁ D₂ : GraphComp h.H h.hermitian) (hDne : D₁ ≠ D₂)
    (r1v s1v r2v s2v : Bus B)
    (hD1eq : compSet h.H h.hermitian D₁ = {r1v, s1v})
    (hD2eq : compSet h.H h.hermitian D₂ = {r2v, s2v})
    (v₁ v₂ : Bus B → ℂ)
    (hv₁Supp : ∀ m, compOf h.H h.hermitian m ≠ D₁ → v₁ m = 0)
    (hv₂Supp : ∀ m, compOf h.H h.hermitian m ≠ D₂ → v₂ m = 0)
    (_k₀ : Qubit) (r1k0 r2k0 : ℝ)
    (hr1_k0_pos : 0 < r1k0) (hr2_k0_pos : 0 < r2k0)
    (hv1r1_ns : Complex.normSq (v₁ r1v) = r1k0)
    (hv2r2_ns : Complex.normSq (v₂ r2v) = r2k0)
    (w₀ : Bus B) (hw₀Out : compOf h.H h.hermitian w₀ ≠ compOf h.H h.hermitian u₁)
    (hw₀Ord : w₀.1 ≠ u₁.1) (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (dw cw : Bus B → ℂ) (hcw0 : cw w₀ = c₀)
    (Sk0 : ℝ) (hSk0_def : Sk0 = ∑ w ∈ Finset.univ.filter (fun w : Bus B => compOf h.H h.hermitian w ≠ compOf h.H h.hermitian u₁), Complex.normSq (cw w))
    (hBB_S : Sk0 = r1k0 * r2k0)
    (hSameOrdOrth : ∀ s₁ s₂ c d : Qubit,
      ∑ w : Bus B,
        (star (v₁ r1v) * g (s₁, r1v) (c, w)) *
        star (star (v₂ r2v) * g (s₂, r2v) (d, w)) = 0)
    (cA cB : Qubit) (hcNe : cA ≠ cB) (αA βB : ℂ)
    (hαA_u : star αA * αA = 1) (hβB_u : star βB * βB = 1)
    (hpA : ∀ m, g (sA, m) (cA, u₁) = αA * v₁ m) (hpB : ∀ m, g (sA, m) (cB, u₁) = βB * v₂ m)
    (hαA_out_c : ∀ w, compOf h.H h.hermitian w ≠ compOf h.H h.hermitian u₁ →
      star (v₁ r1v) * g (sA, r1v) (cA, w) = pauliZ cA cA * αA * star (dw w) ∧
      star (v₁ r1v) * g (sA, r1v) (cB, w) = 0 ∧
      star (v₂ r2v) * g (sA, r2v) (cA, w) = 0 ∧
      star (v₂ r2v) * g (sA, r2v) (cB, w) = pauliZ cB cB * βB * star (dw w))
    (hαB_out_c : ∀ w, compOf h.H h.hermitian w ≠ compOf h.H h.hermitian u₁ →
      star (v₁ r1v) * g (sB, r1v) (cA, w) = pauliZ cA cA * αA * star (cw w) ∧
      star (v₁ r1v) * g (sB, r1v) (cB, w) = 0 ∧
      star (v₂ r2v) * g (sB, r2v) (cA, w) = 0 ∧
      star (v₂ r2v) * g (sB, r2v) (cB, w) = pauliZ cB cB * βB * star (cw w)) :
    False := by
  let C₁ : GraphComp h.H h.hermitian := compOf h.H h.hermitian u₁
  let outSet : Finset (Bus B) := Finset.univ.filter (fun w : Bus B => compOf h.H h.hermitian w ≠ C₁)
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  have hStarSelf (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) :=
    Complex.ext (by rw [star_mul_self_re]; rfl) (by rw [star_mul_self_im]; rfl)
  have hS_pos : 0 < Sk0 := by
    rw [hSk0_def]
    have hMem : w₀ ∈ outSet := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀Out⟩
    have hP : 0 < Complex.normSq (cw w₀) := by rw [hcw0]; exact Complex.normSq_pos.mpr hc₀
    have hLe := Finset.single_le_sum (f := fun w => Complex.normSq (cw w))
      (fun _ _ => Complex.normSq_nonneg _) hMem
    linarith
  have hS_complex : ∑ w ∈ outSet, star (cw w) * cw w = (Sk0 : ℂ) := by
    rw [hSk0_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w _ => hStarSelf (cw w)
  have hSplitOut (f : Bus B → ℂ) : ∑ w : Bus B, f w = f u₁ + f v₁_c + ∑ w ∈ outSet, f w := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun w : Bus B => compOf h.H h.hermitian w = C₁) f
    have hCeq : Finset.univ.filter (fun w : Bus B => compOf h.H h.hermitian w = C₁) = {u₁, v₁_c} := by
      simpa [compSet] using hCv1
    rw [hCeq, Finset.sum_pair hv1Ne.symm] at h1
    simpa [outSet] using h1.symm
  have hαAne : αA ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαA_u; exact zero_ne_one hαA_u
  have hβBne : βB ≠ 0 := fun h0 => by rw [h0, mul_zero] at hβB_u; exact zero_ne_one hβB_u
  have hv1r1_ne : v₁ r1v ≠ 0 := fun h0 => hr1_k0_pos.ne' (by rw [← hv1r1_ns, h0, map_zero])
  have hv2r2_ne : v₂ r2v ≠ 0 := fun h0 => hr2_k0_pos.ne' (by rw [← hv2r2_ns, h0, map_zero])
  have hZ_opp : pauliZ cA cA * pauliZ cB cB = -1 := by
    rcases qubit_eq_zero_or_one cA with rfl | rfl <;> rcases qubit_eq_zero_or_one cB with rfl | rfl
    · exact (hcNe rfl).elim
    · simp [pauliZ]
    · simp [pauliZ]
    · exact (hcNe rfl).elim
  let αA1 (c : Qubit) (w : Bus B) : ℂ := star (v₁ r1v) * g (sA, r1v) (c, w)
  let αA2 (c : Qubit) (w : Bus B) : ℂ := star (v₂ r2v) * g (sA, r2v) (c, w)
  let αB1 (c : Qubit) (w : Bus B) : ℂ := star (v₁ r1v) * g (sB, r1v) (c, w)
  let αB2 (c : Qubit) (w : Bus B) : ℂ := star (v₂ r2v) * g (sB, r2v) (c, w)
  have hαB_u1 (c : Qubit) : αB1 c u₁ = 0 ∧ αB2 c u₁ = 0 :=
    ⟨by simp [αB1, hMap c sB r1v hsNe.symm], by simp [αB2, hMap c sB r2v hsNe.symm]⟩
  have hBB_cAcB : αB1 cA v₁_c * star (αB2 cB v₁_c) = (Sk0 : ℂ) * αA * star βB := by
    have h0 := hSameOrdOrth sB sB cA cB
    change ∑ w : Bus B, αB1 cA w * star (αB2 cB w) = 0 at h0
    rw [hSplitOut, (hαB_u1 cA).1, zero_mul, zero_add] at h0
    have hout : ∑ w ∈ outSet, αB1 cA w * star (αB2 cB w) = -((Sk0 : ℂ) * αA * star βB) := by
      rw [← hS_complex, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hOut := (Finset.mem_filter.mp hw).2
      have h1 := (hαB_out_c w hOut).1
      have h2 := (hαB_out_c w hOut).2.2.2
      change αB1 cA w = _ at h1; change αB2 cB w = _ at h2
      rw [h1, h2, star_mul', star_mul', star_star]
      have hZreal : star (pauliZ cB cB) = pauliZ cB cB := by
        rcases qubit_eq_zero_or_one cB with rfl | rfl <;> simp [pauliZ]
      rw [hZreal]
      calc _ = (pauliZ cA cA * pauliZ cB cB) * (star (cw w) * cw w * αA * star βB) := by ring
        _ = -(star (cw w) * cw w * αA * star βB) := by rw [hZ_opp]; ring
    rw [hout] at h0; linear_combination h0
  have hxA_ne : αB1 cA v₁_c ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hBB_cAcB
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hS_pos.ne') hαAne)
      (star_ne_zero.mpr hβBne) hBB_cAcB.symm
  have hyB_ne : αB2 cB v₁_c ≠ 0 := fun h0 => by
    rw [h0, star_zero, mul_zero] at hBB_cAcB
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hS_pos.ne') hαAne)
      (star_ne_zero.mpr hβBne) hBB_cAcB.symm
  have hxB_zero : αB1 cB v₁_c = 0 := by
    have h0 := hSameOrdOrth sB sB cB cB
    change ∑ w : Bus B, αB1 cB w * star (αB2 cB w) = 0 at h0
    rw [hSplitOut, (hαB_u1 cB).1, zero_mul, zero_add] at h0
    have hout : ∑ w ∈ outSet, αB1 cB w * star (αB2 cB w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have h1 : αB1 cB w = 0 := (hαB_out_c w (Finset.mem_filter.mp hw).2).2.1
        rw [h1, zero_mul]
    rw [hout, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hyB_ne)
  have hyA_zero : αB2 cA v₁_c = 0 := by
    have h0 := hSameOrdOrth sB sB cA cA
    change ∑ w : Bus B, αB1 cA w * star (αB2 cA w) = 0 at h0
    rw [hSplitOut, (hαB_u1 cA).1, zero_mul, zero_add] at h0
    have hout : ∑ w ∈ outSet, αB1 cA w * star (αB2 cA w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have h1 : αB2 cA w = 0 := (hαB_out_c w (Finset.mem_filter.mp hw).2).2.2.1
        rw [h1, star_zero, mul_zero]
    rw [hout, add_zero] at h0
    exact star_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hxA_ne)
  have hzB_zero : αA1 cB v₁_c = 0 := by
    have h0 := hSameOrdOrth sA sB cB cB
    change ∑ w : Bus B, αA1 cB w * star (αB2 cB w) = 0 at h0
    rw [hSplitOut, (hαB_u1 cB).2, star_zero, mul_zero, zero_add] at h0
    have hout : ∑ w ∈ outSet, αA1 cB w * star (αB2 cB w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have h1 : αA1 cB w = 0 := (hαA_out_c w (Finset.mem_filter.mp hw).2).2.1
        rw [h1, zero_mul]
    rw [hout, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (star_ne_zero.mpr hyB_ne)
  have hwA_zero : αA2 cA v₁_c = 0 := by
    have h0 := hSameOrdOrth sB sA cA cA
    change ∑ w : Bus B, αB1 cA w * star (αA2 cA w) = 0 at h0
    rw [hSplitOut, (hαB_u1 cA).1, zero_mul, zero_add] at h0
    have hout : ∑ w ∈ outSet, αB1 cA w * star (αA2 cA w) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have h1 : αA2 cA w = 0 := (hαA_out_c w (Finset.mem_filter.mp hw).2).2.2.1
        rw [h1, star_zero, mul_zero]
    rw [hout, add_zero] at h0
    exact star_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hxA_ne)
  have hr1_cB_zero (r : Qubit) (w : Bus B) : g (r, r1v) (cB, w) = 0 := by
    have hSplitR : r = sA ∨ r = sB := by
      by_cases h1 : r = sA; exact Or.inl h1; exact Or.inr (qubit_ne_eq hsNe h1)
    by_cases hwu : w = u₁
    · subst hwu
      rcases hSplitR with rfl | rfl
      · rw [hpB, hv₂Supp r1v (by
          have : r1v ∈ compSet h.H h.hermitian D₁ := by rw [hD1eq]; simp
          have hD : compOf h.H h.hermitian r1v = D₁ := by simpa [compSet] using this
          rw [hD]; exact hDne), mul_zero]
      · exact hMap cB r r1v hsNe.symm
    · by_cases hwv : w = v₁_c
      · subst hwv
        rcases hSplitR with rfl | rfl
        · exact (mul_eq_zero.mp hzB_zero).resolve_left (star_ne_zero.mpr hv1r1_ne)
        · exact (mul_eq_zero.mp hxB_zero).resolve_left (star_ne_zero.mpr hv1r1_ne)
      · have hOut : compOf h.H h.hermitian w ≠ C₁ := fun hC => by
          have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
          rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
          · exact hwu rfl
          · exact hwv (Finset.mem_singleton.mp h2)
        rcases hSplitR with rfl | rfl
        · exact (mul_eq_zero.mp (hαA_out_c w hOut).2.1).resolve_left (star_ne_zero.mpr hv1r1_ne)
        · exact (mul_eq_zero.mp (hαB_out_c w hOut).2.1).resolve_left (star_ne_zero.mpr hv1r1_ne)
  have hr2_cA_zero (r : Qubit) (w : Bus B) : g (r, r2v) (cA, w) = 0 := by
    have hSplitR : r = sA ∨ r = sB := by
      by_cases h1 : r = sA; exact Or.inl h1; exact Or.inr (qubit_ne_eq hsNe h1)
    by_cases hwu : w = u₁
    · subst hwu
      rcases hSplitR with rfl | rfl
      · rw [hpA, hv₁Supp r2v (by
          have : r2v ∈ compSet h.H h.hermitian D₂ := by rw [hD2eq]; simp
          have hD : compOf h.H h.hermitian r2v = D₂ := by simpa [compSet] using this
          rw [hD]; exact hDne.symm), mul_zero]
      · exact hMap cA r r2v hsNe.symm
    · by_cases hwv : w = v₁_c
      · subst hwv
        rcases hSplitR with rfl | rfl
        · exact (mul_eq_zero.mp hwA_zero).resolve_left (star_ne_zero.mpr hv2r2_ne)
        · exact (mul_eq_zero.mp hyA_zero).resolve_left (star_ne_zero.mpr hv2r2_ne)
      · have hOut : compOf h.H h.hermitian w ≠ C₁ := fun hC => by
          have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
          rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
          · exact hwu rfl
          · exact hwv (Finset.mem_singleton.mp h2)
        rcases hSplitR with rfl | rfl
        · exact (mul_eq_zero.mp (hαA_out_c w hOut).2.2.1).resolve_left (star_ne_zero.mpr hv2r2_ne)
        · exact (mul_eq_zero.mp (hαB_out_c w hOut).2.2.1).resolve_left (star_ne_zero.mpr hv2r2_ne)
  have hdw_zero (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) : dw w = 0 := by
    let Xw : CMatrix (Bus B) (Bus B) := Matrix.single w u₁ 1
    have hXw_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xw := by
      refine (h.kernel Xw).mpr ⟨fun i => ?_, ?_⟩
      · have hwu : w ≠ u₁ := fun hEq => hw (by rw [hEq])
        simp [Xw, Matrix.single_apply]
        intro h1 h2; exact hwu (h1.trans h2.symm)
      · have hHuw : h.H u₁ w = 0 := by
          by_contra hnz
          have huw : u₁ ≠ w := fun hEq => hw (by rw [← hEq])
          have hSym : h.H w u₁ = star (h.H u₁ w) := by
            have h1 := congrFun (congrFun h.hermitian.eq w) u₁
            simpa [Matrix.conjTranspose_apply] using h1.symm
          exact hw ((compOf_eq_iff h.H h.hermitian w u₁).mpr
            (Relation.ReflTransGen.single ⟨huw.symm, by rw [hSym]; exact star_ne_zero.mpr hnz⟩))
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Xw, Matrix.single_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : w = j ∧ u₁ = i
        · rcases hj with ⟨rfl, rfl⟩; simp [hHuw]
        · simp [hj]
    have hPop (j : Bus B) :
        ∑ r : Qubit, ∑ a : Qubit, ∑ b : Qubit,
          (∑ q : Qubit, ctx.ω.matrix (a, q) (b, q)) *
            g (r, j) (a, w) * star (g (r, j) (b, u₁)) = 0 := by
      have hAnn := (ctx.hAnn (localLiftA g) hg Xw hXw_ker).2 j
      rw [compressedEffect_trace_eq_diag_sum] at hAnn
      have hStep : ∑ p' : Path,
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw) * (localLiftA g)ᴴ) (p', j) (p', j) =
          ∑ r : Qubit, ∑ a : Qubit, ∑ b : Qubit,
            (∑ q : Qubit, ctx.ω.matrix (a, q) (b, q)) *
              g (r, j) (a, w) * star (g (r, j) (b, u₁)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hFixQ (q : Qubit) :
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw) * (localLiftA g)ᴴ) ((r, q), j) ((r, q), j) =
            ∑ a : Qubit, ∑ b : Qubit,
              ctx.ω.matrix (a, q) (b, q) * g (r, j) (a, w) * star (g (r, j) (b, u₁)) := by
          have hLift (x y : Path) (m₁ m₂ : Bus B) :
              localLiftA g (x, m₁) (y, m₂) = if x.2 = y.2 then g (x.1, m₁) (y.1, m₂) else 0 := by
            simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply]
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Matrix.conjTranspose_apply, hLift]
          have hInner (b : Qubit) :
              ∑ b2 : Qubit, ∑ m2 : Bus B,
                (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw)) ((r, q), j) ((b, b2), m2) *
                  star (if q = b2 then g (r, j) (b, m2) else 0) =
              (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw)) ((r, q), j) ((b, q), u₁) *
                star (g (r, j) (b, u₁)) := by
            rw [Finset.sum_eq_single q]
            · simp only [↓reduceIte]
              rw [Finset.sum_eq_single u₁]
              · intro m2 _ hm2
                have hz : (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw)) ((r, q), j) ((b, q), m2) = 0 := by
                  rw [Matrix.mul_apply, Fintype.sum_prod_type]
                  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m1 _ => by
                    simp [Matrix.kroneckerMap_apply, Xw, hm2.symm]
                rw [hz, zero_mul]
              · intro hu; exact (hu (Finset.mem_univ u₁)).elim
            · intro b2 _ hb2; exact Finset.sum_eq_zero fun m2 _ => by simp [Ne.symm hb2]
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          simp_rw [hInner]
          have hLeft (b : Qubit) :
              (localLiftA g * (ctx.ω.matrix ⊗ₖ Xw)) ((r, q), j) ((b, q), u₁) =
              ∑ a : Qubit, ctx.ω.matrix (a, q) (b, q) * g (r, j) (a, w) := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
            simp_rw [hLift, Matrix.kroneckerMap_apply, Xw, Matrix.single_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single w]
              · simp; ring
              · intro m1 _ hm1; simp [hm1.symm]
              · intro hw'; exact (hw' (Finset.mem_univ w)).elim
            · intro a2 _ ha2; exact Finset.sum_eq_zero fun m1 _ => by simp [Ne.symm ha2]
            · intro hq; exact (hq (Finset.mem_univ q)).elim
          simp_rw [hLeft, Finset.sum_mul]
          rw [Finset.sum_comm]
        simp_rw [hFixQ]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [Finset.sum_mul]
      rw [← hStep]; exact hAnn
    let ρA : Qubit → ℂ := fun c => ∑ q : Qubit, ctx.ω.matrix (c, q) (c, q)
    have hTrρA : ρA cA + ρA cB = 1 := by
      have h1 : ctx.ω.matrix.trace = 1 := ctx.ω.trace_one
      rw [Matrix.trace, Fintype.sum_prod_type] at h1
      have hSplit (f : Qubit → ℂ) : ∑ c : Qubit, f c = f cA + f cB := by
        rw [Fin.sum_univ_two]
        rcases qubit_eq_zero_or_one cA with rfl | rfl <;> rcases qubit_eq_zero_or_one cB with rfl | rfl
        · exact (hcNe rfl).elim
        · rfl
        · exact add_comm _ _
        · exact (hcNe rfl).elim
      simpa [ρA, Matrix.diag_apply, hSplit] using h1
    by_cases hρA : ρA cA ≠ 0
    · have h1 := hPop r1v
      rw [Finset.sum_eq_single sA] at h1
      · rw [Finset.sum_eq_single cA] at h1
        · rw [Finset.sum_eq_single cA] at h1
          · have hne_u1 : star (g (sA, r1v) (cA, u₁)) ≠ 0 := by
              rw [hpA]; exact star_ne_zero.mpr (mul_ne_zero hαAne hv1r1_ne)
            have hg0 : g (sA, r1v) (cA, w) = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne_u1)).resolve_left hρA
            have hEq := (hαA_out_c w hw).1
            rw [hg0, mul_zero] at hEq
            have hZne : pauliZ cA cA ≠ 0 := by rcases qubit_eq_zero_or_one cA with rfl | rfl <;> simp [pauliZ]
            exact star_eq_zero.mp ((mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hZne hαAne))
          · intro b _ hb
            have hbcB : b = cB := qubit_ne_eq hcNe hb
            rw [hbcB, hr1_cB_zero, star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ cA)).elim
        · intro a _ ha
          have hacB : a = cB := qubit_ne_eq hcNe ha
          exact Finset.sum_eq_zero fun b _ => by rw [hacB, hr1_cB_zero, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ cA)).elim
      · intro r _ hr; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [hMap b r r1v hr, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
    · push_neg at hρA
      have hρB : ρA cB ≠ 0 := by rw [hρA, zero_add] at hTrρA; rw [hTrρA]; exact one_ne_zero
      have h1 := hPop r2v
      rw [Finset.sum_eq_single sA] at h1
      · rw [Finset.sum_eq_single cB] at h1
        · rw [Finset.sum_eq_single cB] at h1
          · have hne_u1 : star (g (sA, r2v) (cB, u₁)) ≠ 0 := by
              rw [hpB]; exact star_ne_zero.mpr (mul_ne_zero hβBne hv2r2_ne)
            have hg0 : g (sA, r2v) (cB, w) = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne_u1)).resolve_left hρB
            have hEq := (hαA_out_c w hw).2.2.2
            rw [hg0, mul_zero] at hEq
            have hZne : pauliZ cB cB ≠ 0 := by rcases qubit_eq_zero_or_one cB with rfl | rfl <;> simp [pauliZ]
            exact star_eq_zero.mp ((mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hZne hβBne))
          · intro b _ hb
            have hbcA : b = cA := qubit_ne_eq hcNe.symm hb
            rw [hbcA, hr2_cA_zero, star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ cB)).elim
        · intro a _ ha
          have hacA : a = cA := qubit_ne_eq hcNe.symm ha
          exact Finset.sum_eq_zero fun b _ => by rw [hacA, hr2_cA_zero, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ cB)).elim
      · intro r _ hr; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [hMap b r r2v hr, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ sA)).elim
  let e1v : Bus B → ℂ := fun m => if m = r1v then 1 else 0
  let e2v : Bus B → ℂ := fun m => if m = r2v then 1 else 0
  have he1Supp : ∀ m, compOf h.H h.hermitian m ≠ D₁ → e1v m = 0 := fun m hm => by
    have : m ≠ r1v := by
      intro hEq; apply hm; rw [hEq]
      have : r1v ∈ compSet h.H h.hermitian D₁ := by rw [hD1eq]; simp
      simpa [compSet] using this
    simp [e1v, this]
  have he2Supp : ∀ m, compOf h.H h.hermitian m = D₁ → e2v m = 0 := fun m hm => by
    have : m ≠ r2v := by
      intro hEq; apply hDne
      have : r2v ∈ compSet h.H h.hermitian D₂ := by rw [hD2eq]; simp
      have hD2' : compOf h.H h.hermitian r2v = D₂ := by simpa [compSet] using this
      rw [← hEq] at hD2'; exact hm.symm.trans hD2'
    simp [e2v, this]
  have he1Map : ∀ (c r : Qubit) (m : Bus B), r ≠ cA →
      (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = c then e1v x.2 else 0)) (r, m) = 0 := by
    intro c r m hr
    have hrcB : r = cB := qubit_ne_eq hcNe hr
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single r1v]
      · simp [e1v, Matrix.conjTranspose_apply, hrcB, hr1_cB_zero]
      · intro j _ hj; simp [e1v, hj]
      · intro h; exact (h (Finset.mem_univ r1v)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [ha]
    · intro h; exact (h (Finset.mem_univ c)).elim
  have hNo_sum0 (o : Qubit) :
      (∑ w : Bus B, if w.1 = o then g (sA, r2v) (cB, w) * star (g (sA, r1v) (cA, w)) else 0) +
      (∑ w : Bus B, if w.1 = o then g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w)) else 0) = 0 := by
    have hgHL : gᴴᴴ * gᴴ = 1 := by simpa [Matrix.conjTranspose_conjTranspose] using hgR
    have hZ := (c4_D_mul_g_order_Z ctx h hR00 hP01 gᴴ hgH hgHL cA cB hcNe D₁ e1v e2v he1Supp he2Supp he1Map o).2
    obtain ⟨lamO, hlamO⟩ := hZ
    have hEval (s : Qubit) :
        (∑ w : Bus B, if w.1 = o then g (s, r2v) (cB, w) * star (g (s, r1v) (cA, w)) else 0) =
        lamO * pauliZ s s := by
      have h1 := congrFun (congrFun hlamO s) s
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hwo
      · have hp : (gBlk gᴴ cA s *ᵥ e1v) w = star (g (s, r1v) (cA, w)) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r1v]
          · simp [gBlk, e1v, Matrix.conjTranspose_apply]
          · intro j _ hj; simp [e1v, hj]
          · intro h; exact (h (Finset.mem_univ r1v)).elim
        have hq : (gBlk gᴴ cB s *ᵥ e2v) w = star (g (s, r2v) (cB, w)) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r2v]
          · simp [gBlk, e2v, Matrix.conjTranspose_apply]
          · intro j _ hj; simp [e2v, hj]
          · intro h; exact (h (Finset.mem_univ r2v)).elim
        rw [hp, hq, star_star]
      · rfl
    rw [hEval sA, hEval sB]
    rcases qubit_eq_zero_or_one sA with rfl | rfl <;> rcases qubit_eq_zero_or_one sB with rfl | rfl
    · exact (hsNe rfl).elim
    · simp [pauliZ]
    · simp [pauliZ]
    · exact (hsNe rfl).elim
  have hgA_out0 (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) : g (sA, r1v) (cA, w) = 0 := by
    have h1 := (hαA_out_c w hw).1
    rw [hdw_zero w hw, star_zero, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr hv1r1_ne)
  let K_fac : ℂ := βB * star αA * v₂ r2v * star (v₁ r1v)
  have hK_ne : K_fac ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hβBne (star_ne_zero.mpr hαAne)) hv2r2_ne) (star_ne_zero.mpr hv1r1_ne)
  have hgB_out_prod (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) :
      g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w)) =
      -(K_fac / ((r1k0 * r2k0 : ℝ) : ℂ)) * ((Complex.normSq (cw w) : ℝ) : ℂ) := by
    have h1 : star (v₁ r1v) * g (sB, r1v) (cA, w) = pauliZ cA cA * αA * star (cw w) := (hαB_out_c w hw).1
    have h2 : star (v₂ r2v) * g (sB, r2v) (cB, w) = pauliZ cB cB * βB * star (cw w) := (hαB_out_c w hw).2.2.2
    have hZreal : star (pauliZ cA cA) = pauliZ cA cA := by
      rcases qubit_eq_zero_or_one cA with rfl | rfl <;> simp [pauliZ]
    have hr1C : star (v₁ r1v) * v₁ r1v = (r1k0 : ℂ) := by rw [hStarSelf, hv1r1_ns]
    have hr2C : star (v₂ r2v) * v₂ r2v = (r2k0 : ℂ) := by rw [hStarSelf, hv2r2_ns]
    have hcwC : star (cw w) * cw w = ((Complex.normSq (cw w) : ℝ) : ℂ) := hStarSelf (cw w)
    have hProdNe : ((r1k0 * r2k0 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hr1_k0_pos hr2_k0_pos).ne'
    have hMul : ((r1k0 * r2k0 : ℝ) : ℂ) * (g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w))) =
        -K_fac * ((Complex.normSq (cw w) : ℝ) : ℂ) := by
      have h1s : v₁ r1v * star (g (sB, r1v) (cA, w)) = cw w * star αA * pauliZ cA cA := by
        have := congrArg star h1
        simp only [star_mul', star_star, hZreal] at this
        linear_combination this
      calc ((r1k0 * r2k0 : ℝ) : ℂ) * (g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w)))
          = (star (v₁ r1v) * v₁ r1v) * (star (v₂ r2v) * v₂ r2v) *
            (g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w))) := by rw [Complex.ofReal_mul, ← hr1C, ← hr2C]
        _ = star (v₁ r1v) * v₂ r2v * (star (v₂ r2v) * g (sB, r2v) (cB, w)) *
            (v₁ r1v * star (g (sB, r1v) (cA, w))) := by ring
        _ = star (v₁ r1v) * v₂ r2v * (pauliZ cB cB * βB * star (cw w)) *
            (cw w * star αA * pauliZ cA cA) := by rw [h2, h1s]
        _ = (pauliZ cA cA * pauliZ cB cB) * (K_fac * (star (cw w) * cw w)) := by
            dsimp only [K_fac]; ring
        _ = -K_fac * ((Complex.normSq (cw w) : ℝ) : ℂ) := by rw [hZ_opp, hcwC]; ring
    calc g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w))
        = (-K_fac * ((Complex.normSq (cw w) : ℝ) : ℂ)) / ((r1k0 * r2k0 : ℝ) : ℂ) :=
          eq_div_of_mul_eq hProdNe (by rw [mul_comm]; exact hMul)
      _ = -(K_fac / ((r1k0 * r2k0 : ℝ) : ℂ)) * ((Complex.normSq (cw w) : ℝ) : ℂ) := by ring
  by_cases hC1ord : v₁_c.1 = u₁.1
  · have h0 := hNo_sum0 w₀.1
    have hA0 : ∑ w : Bus B, (if w.1 = w₀.1 then g (sA, r2v) (cB, w) * star (g (sA, r1v) (cA, w)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hwo
      · have hOut : compOf h.H h.hermitian w ≠ C₁ := fun hC => by
          have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
          rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
          · exact hw₀Ord hwo.symm
          · have hwv := Finset.mem_singleton.mp h2; subst hwv; exact hw₀Ord (hwo.symm.trans hC1ord)
        rw [hgA_out0 w hOut, star_zero, mul_zero]
      · rfl
    rw [hA0, zero_add] at h0
    have hB_eq : (∑ w : Bus B, if w.1 = w₀.1 then g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w)) else 0) =
        -(K_fac / ((r1k0 * r2k0 : ℝ) : ℂ)) *
        ((∑ w ∈ outSet.filter (fun w => w.1 = w₀.1), Complex.normSq (cw w) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (outSet.filter (fun w => w.1 = w₀.1)))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have h1 := Finset.mem_filter.mp hw
        simp only [h1.2, ↓reduceIte]; exact hgB_out_prod w (Finset.mem_filter.mp h1.1).2
      · intro w _ hw
        split_ifs with hwo
        · exfalso; apply hw; refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, hwo⟩
          intro hC
          have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
          rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
          · exact hw₀Ord hwo.symm
          · have hwv := Finset.mem_singleton.mp h2; subst hwv; exact hw₀Ord (hwo.symm.trans hC1ord)
        · rfl
    rw [hB_eq] at h0
    have hFacNe : -(K_fac / ((r1k0 * r2k0 : ℝ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero hK_ne (Complex.ofReal_ne_zero.mpr (mul_pos hr1_k0_pos hr2_k0_pos).ne'))
    have hSum0 : ∑ w ∈ outSet.filter (fun w => w.1 = w₀.1), Complex.normSq (cw w) = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hFacNe)
    have hMem : w₀ ∈ outSet.filter (fun w => w.1 = w₀.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀Out⟩, rfl⟩
    have hcw0_zero : Complex.normSq (cw w₀) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hSum0 w₀ hMem
    rw [hcw0] at hcw0_zero; exact hc₀ (Complex.normSq_eq_zero.mp hcw0_zero)
  · have h0 := hNo_sum0 u₁.1
    have hA_eq : (∑ w : Bus B, if w.1 = u₁.1 then g (sA, r2v) (cB, w) * star (g (sA, r1v) (cA, w)) else 0) =
        K_fac := by
      rw [Finset.sum_eq_single u₁]
      · simp only [↓reduceIte]; rw [hpB, hpA, star_mul']; dsimp only [K_fac]; ring
      · intro w _ hwu
        split_ifs with hwo
        · have hOut : compOf h.H h.hermitian w ≠ C₁ := fun hC => by
            have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
            rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
            · exact hwu rfl
            · have hwv := Finset.mem_singleton.mp h2; subst hwv; exact hC1ord hwo
          rw [hgA_out0 w hOut, star_zero, mul_zero]
        · rfl
      · intro h; exact (h (Finset.mem_univ u₁)).elim
    have hB_eq : (∑ w : Bus B, if w.1 = u₁.1 then g (sB, r2v) (cB, w) * star (g (sB, r1v) (cA, w)) else 0) =
        -(K_fac / ((r1k0 * r2k0 : ℝ) : ℂ)) *
        ((∑ w ∈ outSet.filter (fun w => w.1 = u₁.1), Complex.normSq (cw w) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (outSet.filter (fun w => w.1 = u₁.1)))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        have h1 := Finset.mem_filter.mp hw
        simp only [h1.2, ↓reduceIte]; exact hgB_out_prod w (Finset.mem_filter.mp h1.1).2
      · intro w _ hw
        split_ifs with hwo
        · by_cases hwu : w = u₁
          · subst hwu; rw [hMap cB sB r2v hsNe.symm, zero_mul]
          · exfalso; apply hw; refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, hwo⟩
            intro hC
            have : w ∈ compSet h.H h.hermitian C₁ := by simpa [compSet] using hC
            rw [hCv1] at this; rcases Finset.mem_insert.mp this with rfl | h2
            · exact hwu rfl
            · have hwv := Finset.mem_singleton.mp h2; subst hwv; exact hC1ord hwo
        · rfl
    rw [hA_eq, hB_eq] at h0
    let SoA : ℝ := ∑ w ∈ outSet.filter (fun w => w.1 = u₁.1), Complex.normSq (cw w)
    have hSoA_eq : SoA = r1k0 * r2k0 := by
      have h1 : K_fac * (1 - ((SoA : ℂ) / ((r1k0 * r2k0 : ℝ) : ℂ))) = 0 := by linear_combination h0
      have h2 := (mul_eq_zero.mp h1).resolve_left hK_ne
      have h3 : (SoA : ℂ) / ((r1k0 * r2k0 : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h2).symm
      have h4 : (SoA : ℂ) = ((r1k0 * r2k0 : ℝ) : ℂ) :=
        (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (mul_pos hr1_k0_pos hr2_k0_pos).ne')).mp h3
      exact Complex.ofReal_injective h4
    have hSoB_pos : 0 < ∑ w ∈ outSet.filter (fun w => w.1 ≠ u₁.1), Complex.normSq (cw w) := by
      have hMem : w₀ ∈ outSet.filter (fun w => w.1 ≠ u₁.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀Out⟩, hw₀Ord⟩
      have hP : 0 < Complex.normSq (cw w₀) := by rw [hcw0]; exact Complex.normSq_pos.mpr hc₀
      have hLe := Finset.single_le_sum (f := fun w => Complex.normSq (cw w))
        (fun _ _ => Complex.normSq_nonneg _) hMem
      linarith
    have hSplitS : SoA + ∑ w ∈ outSet.filter (fun w => w.1 ≠ u₁.1), Complex.normSq (cw w) = Sk0 := by
      rw [hSk0_def]
      exact Finset.sum_filter_add_sum_filter_not outSet (fun w : Bus B => w.1 = u₁.1)
        (fun w => Complex.normSq (cw w))
    linarith [hSplitS, hSoA_eq, hBB_S, hSoB_pos]

/-- **Step 2B Possibility 2 (`c4_basis_vertex_two_comps_false`):**
If `g(|c, u₁⟩) = |sA, p_c⟩` splits across TWO distinct components `D₁ ≠ D₂` as
`p 0 = a₁ v₁ + a₂ v₂`, `p 1 = b₁ v₁ + b₂ v₂`, and there exists `w₀ ∉ compOf u₁` with `w₀.1 ≠ u₁.1`
having nonzero Step-2A overlap `c₀ ≠ 0` on order `k₀`, we reach `False`! -/
private lemma c4_basis_vertex_two_comps_false (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (sA sB : Qubit) (hsNe : sA ≠ sB)
    (u₁ : Bus B)
    (hMap : ∀ (c a : Qubit) (m : Bus B), a ≠ sA → g (a, m) (c, u₁) = 0)
    (D₁ D₂ : GraphComp h.H h.hermitian) (hDne : D₁ ≠ D₂)
    (v₁ v₂ : Bus B → ℂ)
    (hv₁Supp : ∀ m, compOf h.H h.hermitian m ≠ D₁ → v₁ m = 0)
    (hv₂Supp : ∀ m, compOf h.H h.hermitian m ≠ D₂ → v₂ m = 0)
    (hv₁Norm : ∑ m, star (v₁ m) * v₁ m = 1)
    (hv₂Norm : ∑ m, star (v₂ m) * v₂ m = 1)
    (a₁ a₂ b₁ b₂ : ℂ)
    (hp0 : ∀ m, g (sA, m) (0, u₁) = a₁ * v₁ m + a₂ * v₂ m)
    (hp1 : ∀ m, g (sA, m) (1, u₁) = b₁ * v₁ m + b₂ * v₂ m)
    (w₀ : Bus B) (hw₀Out : compOf h.H h.hermitian w₀ ≠ compOf h.H h.hermitian u₁)
    (hw₀Ord : w₀.1 ≠ u₁.1)
    (k₀ : Qubit) (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (hOverlap₀ : ∀ d c : Qubit,
      (∑ m : Bus B, if m.1 = k₀ then star (g (sB, m) (d, w₀)) * g (sA, m) (c, u₁) else 0) =
      c₀ * pauliZ d c) :
    False := by
  let C₁ : GraphComp h.H h.hermitian := compOf h.H h.hermitian u₁
  let p : Qubit → Bus B → ℂ := fun c m => g (sA, m) (c, u₁)
  -- 1. Unitarity of `[[a₁, b₁], [a₂, b₂]]`:
  have hv12Orth : ∑ m : Bus B, star (v₁ m) * v₂ m = 0 :=
    Finset.sum_eq_zero fun m _ => by
      by_cases hm : compOf h.H h.hermitian m = D₁
      · rw [hv₂Supp m (by rw [hm]; exact hDne), mul_zero]
      · rw [hv₁Supp m hm, star_zero, zero_mul]
  have hv21Orth : ∑ m : Bus B, star (v₂ m) * v₁ m = 0 :=
    Finset.sum_eq_zero fun m _ => by
      by_cases hm : compOf h.H h.hermitian m = D₁
      · rw [hv₂Supp m (by rw [hm]; exact hDne), star_zero, zero_mul]
      · rw [hv₁Supp m hm, mul_zero]
  have hpIP (c₁ c₂ : Qubit) : ∑ m : Bus B, star (p c₁ m) * p c₂ m = if c₁ = c₂ then 1 else 0 := by
    have h1 := congrFun (congrFun hgL (c₁, u₁)) (c₂, u₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA] at h1
    · simpa [p, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    · intro a _ ha; exact Finset.sum_eq_zero fun m _ => by rw [hMap c₂ a m ha, mul_zero]
    · intro hs; exact (hs (Finset.mem_univ sA)).elim
  have hU_00 : star a₁ * a₁ + star a₂ * a₂ = 1 := by
    have h1 := hpIP 0 0; simp only [p, hp0, ↓reduceIte] at h1
    calc star a₁ * a₁ + star a₂ * a₂
        = star a₁ * a₁ * (∑ m, star (v₁ m) * v₁ m) + star a₁ * a₂ * (∑ m, star (v₁ m) * v₂ m) +
          star a₂ * a₁ * (∑ m, star (v₂ m) * v₁ m) + star a₂ * a₂ * (∑ m, star (v₂ m) * v₂ m) := by
            rw [hv₁Norm, hv₂Norm, hv12Orth, hv21Orth]; ring
      _ = ∑ m, star (a₁ * v₁ m + a₂ * v₂ m) * (a₁ * v₁ m + a₂ * v₂ m) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, star_add, star_mul']
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = 1 := h1
  have hU_11 : star b₁ * b₁ + star b₂ * b₂ = 1 := by
    have h1 := hpIP 1 1; simp only [p, hp1, ↓reduceIte] at h1
    calc star b₁ * b₁ + star b₂ * b₂
        = star b₁ * b₁ * (∑ m, star (v₁ m) * v₁ m) + star b₁ * b₂ * (∑ m, star (v₁ m) * v₂ m) +
          star b₂ * b₁ * (∑ m, star (v₂ m) * v₁ m) + star b₂ * b₂ * (∑ m, star (v₂ m) * v₂ m) := by
            rw [hv₁Norm, hv₂Norm, hv12Orth, hv21Orth]; ring
      _ = ∑ m, star (b₁ * v₁ m + b₂ * v₂ m) * (b₁ * v₁ m + b₂ * v₂ m) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, star_add, star_mul']
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = 1 := h1
  have hU_01 : star a₁ * b₁ + star a₂ * b₂ = 0 := by
    have h1 := hpIP 0 1; simp only [p, hp0, hp1, Fin.zero_ne_one, ↓reduceIte] at h1
    calc star a₁ * b₁ + star a₂ * b₂
        = star a₁ * b₁ * (∑ m, star (v₁ m) * v₁ m) + star a₁ * b₂ * (∑ m, star (v₁ m) * v₂ m) +
          star a₂ * b₁ * (∑ m, star (v₂ m) * v₁ m) + star a₂ * b₂ * (∑ m, star (v₂ m) * v₂ m) := by
            rw [hv₁Norm, hv₂Norm, hv12Orth, hv21Orth]; ring
      _ = ∑ m, star (a₁ * v₁ m + a₂ * v₂ m) * (b₁ * v₁ m + b₂ * v₂ m) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, star_add, star_mul']
            refine Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := h1
  have hU_10 : star b₁ * a₁ + star b₂ * a₂ = 0 := by
    have := congrArg star hU_01; simpa [star_add, star_mul', mul_comm] using this
  -- Row unitarity of `[[a₁, b₁], [a₂, b₂]]`:
  have hNormEq : star a₁ * a₁ = star b₂ * b₂ ∧ star a₂ * a₂ = star b₁ * b₁ := by
    have h1 : (star a₁ * a₁) * (star b₁ * b₁) = (star a₂ * a₂) * (star b₂ * b₂) := by
      have hA : star a₁ * b₁ = -(star a₂ * b₂) := eq_neg_of_add_eq_zero_left hU_01
      have hB : a₁ * star b₁ = -(a₂ * star b₂) := by
        have := congrArg star hA; simpa [star_mul', mul_comm] using this
      calc (star a₁ * a₁) * (star b₁ * b₁) = (star a₁ * b₁) * (a₁ * star b₁) := by ring
        _ = (-(star a₂ * b₂)) * (-(a₂ * star b₂)) := by rw [hA, hB]
        _ = (star a₂ * a₂) * (star b₂ * b₂) := by ring
    have h2 : (star a₁ * a₁) * (1 - star b₂ * b₂) = (1 - star a₁ * a₁) * (star b₂ * b₂) := by
      have hb1 : star b₁ * b₁ = 1 - star b₂ * b₂ := eq_sub_of_add_eq hU_11
      have ha2 : star a₂ * a₂ = 1 - star a₁ * a₁ := eq_sub_of_add_eq' hU_00
      rw [← hb1, ← ha2]; exact h1
    have ha1b2 : star a₁ * a₁ = star b₂ * b₂ := by linear_combination h2
    exact ⟨ha1b2, by linear_combination hU_00 - hU_11 - ha1b2⟩
  have hRow1 : star a₁ * a₁ + star b₁ * b₁ = 1 := by rw [← hNormEq.2]; exact hU_00
  have hRow2 : star a₂ * a₂ + star b₂ * b₂ = 1 := by rw [← hNormEq.1, add_comm]; exact hU_00
  have hRow12 : a₁ * star a₂ + b₁ * star b₂ = 0 := by
    by_cases ha1 : a₁ = 0
    · have hb2 : b₂ = 0 := by
        have := hNormEq.1; rw [ha1, star_zero, zero_mul] at this
        exact Complex.normSq_eq_zero.mp (by rw [← star_mul_self_re]; simpa using congrArg Complex.re this.symm)
      simp [ha1, hb2]
    · have hMul : star a₁ * (a₁ * star a₂ + b₁ * star b₂) = 0 := by
        have h1 : star a₁ * a₁ * star a₂ + star a₁ * b₁ * star b₂ =
            (1 - star a₂ * a₂) * star a₂ + (-(star a₂ * b₂)) * star b₂ := by
          rw [eq_sub_of_add_eq hU_00, eq_neg_of_add_eq_zero_left hU_01]
        calc star a₁ * (a₁ * star a₂ + b₁ * star b₂)
            = star a₁ * a₁ * star a₂ + star a₁ * b₁ * star b₂ := by ring
          _ = (1 - star a₂ * a₂) * star a₂ + (-(star a₂ * b₂)) * star b₂ := h1
          _ = star a₂ * (1 - (star a₂ * a₂ + star b₂ * b₂)) := by ring
          _ = 0 := by rw [hRow2]; ring
      exact (mul_eq_zero.mp hMul).resolve_left (star_ne_zero.mpr ha1)
  -- 2. For ANY order `k : Qubit`, define `m1 k, m2 k`, norms `r1 k, r2 k`, Step-2A coeffs `d_w k, c_w k`,
  --    and prove the universal Cauchy-Schwarz bound `r1 k + r2 k ≤ 1` when `C₁` has 2 vertices!
  let hR00' : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hR00 ⟨w, hw⟩
  let hR11' : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hR11 ⟨w, hw⟩
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]; exact ctx.hG_adj _ hg
  -- Off-edge same-order orthogonality for `gᴴ`:
  have hSameOrdOrth (k : Qubit) (s₁ s₂ c d : Qubit) :
      let m1 : Bus B → ℂ := fun x => if x.1 = k then v₁ x else 0
      let m2 : Bus B → ℂ := fun x => if x.1 = k then v₂ x else 0
      ∑ w : Bus B,
        (∑ x : Bus B, star (m1 x) * g (s₁, x) (c, w)) *
        star (∑ y : Bus B, star (m2 y) * g (s₂, y) (d, w)) = 0 := by
    intro m1 m2
    have hEntry (x y : Bus B) (hx : x.1 = k) (hy : y.1 = k)
        (hx1 : compOf h.H h.hermitian x = D₁) (hy2 : compOf h.H h.hermitian y = D₂) :
        ∑ w : Bus B, g (s₁, x) (c, w) * star (g (s₂, y) (d, w)) = 0 := by
      have hxy : x ≠ y := fun hEq => hDne (by rw [← hx1, ← hy2, hEq])
      have hH0 : h.H x y = 0 := by
        by_contra hnz
        apply hDne
        rw [← hx1, ← hy2]
        exact (compOf_eq_iff h.H h.hermitian x y).mpr (Relation.ReflTransGen.single ⟨hxy, hnz⟩)
      have hSB := regime3_same_order_off_edge_zero ctx h hR00' hR11' gᴴ hgH
        (Matrix.single c d 1) x y hxy (hx.trans hy.symm) hH0
      have h0 := congrFun (congrFun hSB s₁) s₂
      simp only [siteBlock, Matrix.conjTranspose_conjTranspose, Matrix.zero_apply] at h0
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at h0
      have hS (b : Qubit) (w : Bus B) :
          (g * (Matrix.single c d (1 : ℂ) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (s₁, x) (b, w) =
          if b = d then g (s₁, x) (c, w) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        by_cases hbd : b = d
        · subst hbd
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single w]
            · simp [Matrix.kroneckerMap_apply]
            · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
            · intro hw; exact (hw (Finset.mem_univ w)).elim
          · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by
              simp [Matrix.kroneckerMap_apply, ha.symm]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        · simp only [hbd, ↓reduceIte]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ => by
            simp [Matrix.kroneckerMap_apply, Ne.symm hbd]
      simp_rw [hS] at h0
      rw [Finset.sum_eq_single d] at h0
      · simpa [Matrix.conjTranspose_apply] using h0
      · intro b _ hb; exact Finset.sum_eq_zero fun w _ => by simp [hb]
      · intro hd; exact (hd (Finset.mem_univ d)).elim
    calc ∑ w : Bus B,
          (∑ x : Bus B, star (m1 x) * g (s₁, x) (c, w)) *
          star (∑ y : Bus B, star (m2 y) * g (s₂, y) (d, w))
        = ∑ x : Bus B, ∑ y : Bus B, star (m1 x) * m2 y *
            (∑ w : Bus B, g (s₁, x) (c, w) * star (g (s₂, y) (d, w))) := by
          simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun w _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hx : x.1 = k ∧ compOf h.H h.hermitian x = D₁
          · by_cases hy : y.1 = k ∧ compOf h.H h.hermitian y = D₂
            · rw [hEntry x y hx.1 hy.1 hx.2 hy.2, mul_zero]
            · have hm20 : m2 y = 0 := by
                by_cases h1 : y.1 = k
                · have h2 : compOf h.H h.hermitian y ≠ D₂ := fun hD => hy ⟨h1, hD⟩
                  simp [m2, h1, hv₂Supp y h2]
                · simp [m2, h1]
              simp [hm20]
          · have hm10 : m1 x = 0 := by
              by_cases h1 : x.1 = k
              · have h2 : compOf h.H h.hermitian x ≠ D₁ := fun hD => hx ⟨h1, hD⟩
                simp [m1, h1, hv₁Supp x h2]
              · simp [m1, h1]
            simp [hm10]
  -- Step 2A applied to `e_{u₁}` and `e_w` (`w ∉ C₁`) at ANY order `k : Qubit`:
  have hStep2A (k : Qubit) (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) :
      (∃ d_w : ℂ, ∀ d c : Qubit,
        (∑ m : Bus B, if m.1 = k then star (g (sA, m) (d, w)) * p c m else 0) = d_w * pauliZ d c) ∧
      (∃ c_w : ℂ, ∀ d c : Qubit,
        (∑ m : Bus B, if m.1 = k then star (g (sB, m) (d, w)) * p c m else 0) = c_w * pauliZ d c) := by
    let α : Bus B → ℂ := fun m => if m = u₁ then 1 else 0
    let v : Bus B → ℂ := fun m => if m = w then 1 else 0
    have hαSupp : ∀ m, compOf h.H h.hermitian m ≠ C₁ → α m = 0 := fun m hm => by
      have : m ≠ u₁ := by rintro rfl; exact hm rfl
      simp [α, this]
    have hvSupp : ∀ m, compOf h.H h.hermitian m = C₁ → v m = 0 := fun m hm => by
      have : m ≠ w := by rintro rfl; exact hw hm
      simp [v, this]
    have hαMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA →
        (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0 := by
      intro c r m hr
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single u₁]
        · simp [α, hMap c r m hr]
        · intro j _ hj; simp [α, hj]
        · intro hu; exact (hu (Finset.mem_univ u₁)).elim
      · intro a _ ha; exact Finset.sum_eq_zero fun j _ => by simp [ha]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    have hZ := c4_D_mul_g_order_Z ctx h hR00 hP01 g hg hgL sA sB hsNe C₁ α v hαSupp hvSupp hαMap k
    have hpEq (c : Qubit) (m : Bus B) : (gBlk g sA c *ᵥ α) m = p c m := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₁]
      · simp [gBlk, α, p]
      · intro j _ hj; simp [α, hj]
      · intro hu; exact (hu (Finset.mem_univ u₁)).elim
    have hqAEq (d : Qubit) (m : Bus B) : (gBlk g sA d *ᵥ v) m = g (sA, m) (d, w) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
      · simp [gBlk, v]
      · intro j _ hj; simp [v, hj]
      · intro hw'; exact (hw' (Finset.mem_univ w)).elim
    have hqBEq (d : Qubit) (m : Bus B) : (gBlk g sB d *ᵥ v) m = g (sB, m) (d, w) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w]
      · simp [gBlk, v]
      · intro j _ hj; simp [v, hj]
      · intro hw'; exact (hw' (Finset.mem_univ w)).elim
    obtain ⟨⟨d_w, hd_w⟩, ⟨c_w, hc_w⟩⟩ := hZ
    refine ⟨⟨d_w, fun d c => ?_⟩, ⟨c_w, fun d c => ?_⟩⟩
    · have := congrFun (congrFun hd_w d) c
      simpa [hpEq, hqAEq, Matrix.smul_apply, smul_eq_mul] using this
    · have := congrFun (congrFun hc_w d) c
      simpa [hpEq, hqBEq, Matrix.smul_apply, smul_eq_mul] using this
  -- Choose `d_w, c_w` for every `(k, w)`:
  let dw : Qubit → Bus B → ℂ := fun k w =>
    if hw : compOf h.H h.hermitian w ≠ C₁ then (hStep2A k w hw).1.choose else 0
  let cw : Qubit → Bus B → ℂ := fun k w =>
    if hw : compOf h.H h.hermitian w ≠ C₁ then (hStep2A k w hw).2.choose else 0
  have hdw_spec (k : Qubit) (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) (d c : Qubit) :
      (∑ m : Bus B, if m.1 = k then star (g (sA, m) (d, w)) * p c m else 0) = dw k w * pauliZ d c := by
    dsimp only [dw]; rw [dif_pos hw]; exact (hStep2A k w hw).1.choose_spec d c
  have hcw_spec (k : Qubit) (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) (d c : Qubit) :
      (∑ m : Bus B, if m.1 = k then star (g (sB, m) (d, w)) * p c m else 0) = cw k w * pauliZ d c := by
    dsimp only [cw]; rw [dif_pos hw]; exact (hStep2A k w hw).2.choose_spec d c
  have hcw0 : cw k₀ w₀ = c₀ := by
    have h1 := hcw_spec k₀ w₀ hw₀Out 0 0
    have h2 := hOverlap₀ 0 0
    simp only [p, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, mul_one] at h1 h2
    exact h1.symm.trans h2
  -- Inversion formula: for `w ∉ C₁` and any `k : Qubit`, compute `⟨m1 k | g(s, ·)(d, w)⟩` and `⟨m2 k | g(s, ·)(d, w)⟩`:
  let m1 : Qubit → Bus B → ℂ := fun k x => if x.1 = k then v₁ x else 0
  let m2 : Qubit → Bus B → ℂ := fun k x => if x.1 = k then v₂ x else 0
  let r1 : Qubit → ℝ := fun k => ∑ x : Bus B, (star (m1 k x) * m1 k x).re
  let r2 : Qubit → ℝ := fun k => ∑ x : Bus B, (star (m2 k x) * m2 k x).re
  have hr1_eq (k : Qubit) : ∑ x : Bus B, star (m1 k x) * m1 k x = (r1 k : ℂ) := by
    apply Complex.ext
    · simp [r1, Complex.re_sum]
    · simp only [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero fun x _ => star_mul_self_im _
  have hr2_eq (k : Qubit) : ∑ x : Bus B, star (m2 k x) * m2 k x = (r2 k : ℂ) := by
    apply Complex.ext
    · simp [r2, Complex.re_sum]
    · simp only [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero fun x _ => star_mul_self_im _
  have hr1_sum : r1 0 + r1 1 = 1 := by
    have hC : (r1 0 : ℂ) + (r1 1 : ℂ) = 1 := by
      rw [← hr1_eq 0, ← hr1_eq 1, ← Finset.sum_add_distrib, ← hv₁Norm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases qubit_eq_zero_or_one x.1 with hx | hx <;> simp [m1, hx]
    exact_mod_cast congrArg Complex.re hC
  have hr2_sum : r2 0 + r2 1 = 1 := by
    have hC : (r2 0 : ℂ) + (r2 1 : ℂ) = 1 := by
      rw [← hr2_eq 0, ← hr2_eq 1, ← Finset.sum_add_distrib, ← hv₂Norm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases qubit_eq_zero_or_one x.1 with hx | hx <;> simp [m2, hx]
    exact_mod_cast congrArg Complex.re hC
  have hr1_nn (k : Qubit) : 0 ≤ r1 k :=
    Finset.sum_nonneg fun x _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _
  have hr2_nn (k : Qubit) : 0 ≤ r2 k :=
    Finset.sum_nonneg fun x _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _
  -- Both `r1 k₀ > 0` and `r2 k₀ > 0`:
  have hr1_k0_pos : 0 < r1 k₀ := by
    by_contra hle
    have hr0 : r1 k₀ = 0 := le_antisymm (not_lt.mp hle) (hr1_nn k₀)
    have hm10 (x : Bus B) : m1 k₀ x = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
        rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hr0 x (Finset.mem_univ x)
      rw [star_mul_self_re] at h0; exact Complex.normSq_eq_zero.mp h0
    let z : Qubit → ℂ := fun d => ∑ x : Bus B, star (g (sB, x) (d, w₀)) * m2 k₀ x
    have hOv (d c : Qubit) : c₀ * pauliZ d c = (if c = 0 then a₂ else b₂) * z d := by
      rw [← hOverlap₀ d c]
      simp only [z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k₀
      · rcases qubit_eq_zero_or_one c with rfl | rfl
        · have hm := hm10 x; simp only [m1, hx, ↓reduceIte] at hm
          simp [hx, hp0, hm, m2]; ring
        · have hm := hm10 x; simp only [m1, hx, ↓reduceIte] at hm
          simp [hx, hp1, hm, m2]; ring
      · simp [hx, m2]
    have h00 := hOv 0 0; have h01 := hOv 0 1; have h10 := hOv 1 0; have h11 := hOv 1 1
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_ne_one.symm, mul_one, mul_zero, mul_neg] at h00 h01 h10 h11
    have hDet : c₀ * (-c₀) = 0 := by
      calc c₀ * (-c₀) = (a₂ * z 0) * (b₂ * z 1) - (b₂ * z 0) * (a₂ * z 1) := by
              rw [← h00, ← h11, ← h01, ← h10]; ring
        _ = 0 := by ring
    exact hc₀ (by rcases mul_eq_zero.mp hDet with h0 | h0; exact h0; exact neg_eq_zero.mp h0)
  have hr2_k0_pos : 0 < r2 k₀ := by
    by_contra hle
    have hr0 : r2 k₀ = 0 := le_antisymm (not_lt.mp hle) (hr2_nn k₀)
    have hm20 (x : Bus B) : m2 k₀ x = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => by
        rw [star_mul_self_re]; exact Complex.normSq_nonneg _).mp hr0 x (Finset.mem_univ x)
      rw [star_mul_self_re] at h0; exact Complex.normSq_eq_zero.mp h0
    let z : Qubit → ℂ := fun d => ∑ x : Bus B, star (g (sB, x) (d, w₀)) * m1 k₀ x
    have hOv (d c : Qubit) : c₀ * pauliZ d c = (if c = 0 then a₁ else b₁) * z d := by
      rw [← hOverlap₀ d c]
      simp only [z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k₀
      · rcases qubit_eq_zero_or_one c with rfl | rfl
        · have hm := hm20 x; simp only [m2, hx, ↓reduceIte] at hm
          simp [hx, hp0, hm, m1]; ring
        · have hm := hm20 x; simp only [m2, hx, ↓reduceIte] at hm
          simp [hx, hp1, hm, m1]; ring
      · simp [hx, m1]
    have h00 := hOv 0 0; have h01 := hOv 0 1; have h10 := hOv 1 0; have h11 := hOv 1 1
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_ne_one.symm, mul_one, mul_zero, mul_neg] at h00 h01 h10 h11
    have hDet : c₀ * (-c₀) = 0 := by
      calc c₀ * (-c₀) = (a₁ * z 0) * (b₁ * z 1) - (b₁ * z 0) * (a₁ * z 1) := by
              rw [← h00, ← h11, ← h01, ← h10]; ring
        _ = 0 := by ring
    exact hc₀ (by rcases mul_eq_zero.mp hDet with h0 | h0; exact h0; exact neg_eq_zero.mp h0)
  -- Amplitudes `αA1, αA2, αB1, αB2`:
  let αA1 (k : Qubit) (c : Qubit) (w : Bus B) : ℂ := ∑ x : Bus B, star (m1 k x) * g (sA, x) (c, w)
  let αA2 (k : Qubit) (c : Qubit) (w : Bus B) : ℂ := ∑ x : Bus B, star (m2 k x) * g (sA, x) (c, w)
  let αB1 (k : Qubit) (c : Qubit) (w : Bus B) : ℂ := ∑ x : Bus B, star (m1 k x) * g (sB, x) (c, w)
  let αB2 (k : Qubit) (c : Qubit) (w : Bus B) : ℂ := ∑ x : Bus B, star (m2 k x) * g (sB, x) (c, w)
  -- Unitary inversion of Step 2A for `w ∉ C₁`:
  have hInvert (k : Qubit) (s : Qubit) (w : Bus B) (lamW : ℂ)
      (hlam : ∀ d c : Qubit,
        (∑ x : Bus B, if x.1 = k then star (g (s, x) (d, w)) * p c x else 0) = lamW * pauliZ d c) :
      (∑ x, star (m1 k x) * g (s, x) (0, w)) = a₁ * star lamW ∧
      (∑ x, star (m2 k x) * g (s, x) (0, w)) = a₂ * star lamW ∧
      (∑ x, star (m1 k x) * g (s, x) (1, w)) = -(b₁ * star lamW) ∧
      (∑ x, star (m2 k x) * g (s, x) (1, w)) = -(b₂ * star lamW) := by
    have hLin (d : Qubit) :
        let x1 := ∑ x, star (m1 k x) * g (s, x) (d, w)
        let x2 := ∑ x, star (m2 k x) * g (s, x) (d, w)
        star a₁ * x1 + star a₂ * x2 = star lamW * pauliZ d 0 ∧
        star b₁ * x1 + star b₂ * x2 = star lamW * pauliZ d 1 := by
      intro x1 x2
      have hC (c : Qubit) (c1 c2 : ℂ) (hpc : ∀ x, p c x = c1 * v₁ x + c2 * v₂ x) :
          star c1 * x1 + star c2 * x2 = star lamW * pauliZ d c := by
        have h1 := congrArg star (hlam d c)
        have hZreal : star (pauliZ d c) = pauliZ d c := by
          rcases qubit_eq_zero_or_one d with rfl | rfl <;> rcases qubit_eq_zero_or_one c with rfl | rfl <;>
            simp [pauliZ]
        rw [star_mul', hZreal] at h1
        rw [← h1, star_sum]
        simp only [x1, x2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 = k
        · simp only [hx, ↓reduceIte, m1, m2, hpc x, star_mul', star_add, star_star]; ring
        · simp [hx, m1, m2]
      exact ⟨hC 0 a₁ a₂ hp0, hC 1 b₁ b₂ hp1⟩
    obtain ⟨h0a, h0b⟩ := hLin 0
    obtain ⟨h1a, h1b⟩ := hLin 1
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, mul_neg] at h0a h0b h1a h1b
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc _ = (star a₁ * a₁ + star b₁ * b₁) * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
               (a₁ * star a₂ + b₁ * star b₂) * (∑ x, star (m2 k x) * g (s, x) (0, w)) := by
                 rw [hRow1, hRow12]; ring
        _ = a₁ * (star a₁ * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
                  star a₂ * (∑ x, star (m2 k x) * g (s, x) (0, w))) +
            b₁ * (star b₁ * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
                  star b₂ * (∑ x, star (m2 k x) * g (s, x) (0, w))) := by ring
        _ = a₁ * star lamW := by rw [h0a, h0b]; ring
    · have hRow21 : a₂ * star a₁ + b₂ * star b₁ = 0 := by
        have := congrArg star hRow12; simpa [star_add, star_mul', mul_comm] using this
      calc _ = (a₂ * star a₁ + b₂ * star b₁) * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
               (star a₂ * a₂ + star b₂ * b₂) * (∑ x, star (m2 k x) * g (s, x) (0, w)) := by
                 rw [hRow21, hRow2]; ring
        _ = a₂ * (star a₁ * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
                  star a₂ * (∑ x, star (m2 k x) * g (s, x) (0, w))) +
            b₂ * (star b₁ * (∑ x, star (m1 k x) * g (s, x) (0, w)) +
                  star b₂ * (∑ x, star (m2 k x) * g (s, x) (0, w))) := by ring
        _ = a₂ * star lamW := by rw [h0a, h0b]; ring
    · calc _ = (star a₁ * a₁ + star b₁ * b₁) * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
               (a₁ * star a₂ + b₁ * star b₂) * (∑ x, star (m2 k x) * g (s, x) (1, w)) := by
                 rw [hRow1, hRow12]; ring
        _ = a₁ * (star a₁ * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
                  star a₂ * (∑ x, star (m2 k x) * g (s, x) (1, w))) +
            b₁ * (star b₁ * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
                  star b₂ * (∑ x, star (m2 k x) * g (s, x) (1, w))) := by ring
        _ = -(b₁ * star lamW) := by rw [h1a, h1b]; ring
    · have hRow21 : a₂ * star a₁ + b₂ * star b₁ = 0 := by
        have := congrArg star hRow12; simpa [star_add, star_mul', mul_comm] using this
      calc _ = (a₂ * star a₁ + b₂ * star b₁) * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
               (star a₂ * a₂ + star b₂ * b₂) * (∑ x, star (m2 k x) * g (s, x) (1, w)) := by
                 rw [hRow21, hRow2]; ring
        _ = a₂ * (star a₁ * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
                  star a₂ * (∑ x, star (m2 k x) * g (s, x) (1, w))) +
            b₂ * (star b₁ * (∑ x, star (m1 k x) * g (s, x) (1, w)) +
                  star b₂ * (∑ x, star (m2 k x) * g (s, x) (1, w))) := by ring
        _ = -(b₂ * star lamW) := by rw [h1a, h1b]; ring
  have hαA_out (k : Qubit) (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) :
      αA1 k 0 w = a₁ * star (dw k w) ∧ αA2 k 0 w = a₂ * star (dw k w) ∧
      αA1 k 1 w = -(b₁ * star (dw k w)) ∧ αA2 k 1 w = -(b₂ * star (dw k w)) :=
    hInvert k sA w (dw k w) (hdw_spec k w hw)
  have hαB_out (k : Qubit) (w : Bus B) (hw : compOf h.H h.hermitian w ≠ C₁) :
      αB1 k 0 w = a₁ * star (cw k w) ∧ αB2 k 0 w = a₂ * star (cw k w) ∧
      αB1 k 1 w = -(b₁ * star (cw k w)) ∧ αB2 k 1 w = -(b₂ * star (cw k w)) :=
    hInvert k sB w (cw k w) (hcw_spec k w hw)
  -- Values at `w = u₁`:
  have hαB_u1 (k c : Qubit) : αB1 k c u₁ = 0 ∧ αB2 k c u₁ = 0 := by
    exact ⟨Finset.sum_eq_zero fun x _ => by rw [hMap c sB x hsNe.symm, mul_zero],
           Finset.sum_eq_zero fun x _ => by rw [hMap c sB x hsNe.symm, mul_zero]⟩
  have hαA_u1 (k : Qubit) :
      αA1 k 0 u₁ = a₁ * (r1 k : ℂ) ∧ αA2 k 0 u₁ = a₂ * (r2 k : ℂ) ∧
      αA1 k 1 u₁ = b₁ * (r1 k : ℂ) ∧ αA2 k 1 u₁ = b₂ * (r2 k : ℂ) := by
    have hm12 (x : Bus B) : star (m1 k x) * m2 k x = 0 := by
      by_cases h1 : compOf h.H h.hermitian x = D₁
      · simp [m2, hv₂Supp x (by rw [h1]; exact hDne)]
      · simp [m1, hv₁Supp x h1]
    have hm21 (x : Bus B) : star (m2 k x) * m1 k x = 0 := by
      by_cases h1 : compOf h.H h.hermitian x = D₁
      · simp [m2, hv₂Supp x (by rw [h1]; exact hDne)]
      · simp [m1, hv₁Supp x h1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [αA1, hp0]; rw [← hr1_eq k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k
      · have h0 := hm12 x; simp only [m1, m2, hx, ↓reduceIte] at h0 ⊢
        calc star (v₁ x) * (a₁ * v₁ x + a₂ * v₂ x)
            = a₁ * (star (v₁ x) * v₁ x) + a₂ * (star (v₁ x) * v₂ x) := by ring
          _ = a₁ * (star (v₁ x) * v₁ x) := by rw [h0]; ring
      · simp [m1, hx]
    · simp only [αA2, hp0]; rw [← hr2_eq k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k
      · have h0 := hm21 x; simp only [m1, m2, hx, ↓reduceIte] at h0 ⊢
        calc star (v₂ x) * (a₁ * v₁ x + a₂ * v₂ x)
            = a₁ * (star (v₂ x) * v₁ x) + a₂ * (star (v₂ x) * v₂ x) := by ring
          _ = a₂ * (star (v₂ x) * v₂ x) := by rw [h0]; ring
      · simp [m2, hx]
    · simp only [αA1, hp1]; rw [← hr1_eq k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k
      · have h0 := hm12 x; simp only [m1, m2, hx, ↓reduceIte] at h0 ⊢
        calc star (v₁ x) * (b₁ * v₁ x + b₂ * v₂ x)
            = b₁ * (star (v₁ x) * v₁ x) + b₂ * (star (v₁ x) * v₂ x) := by ring
          _ = b₁ * (star (v₁ x) * v₁ x) := by rw [h0]; ring
      · simp [m1, hx]
    · simp only [αA2, hp1]; rw [← hr2_eq k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1 = k
      · have h0 := hm21 x; simp only [m1, m2, hx, ↓reduceIte] at h0 ⊢
        calc star (v₂ x) * (b₁ * v₁ x + b₂ * v₂ x)
            = b₁ * (star (v₂ x) * v₁ x) + b₂ * (star (v₂ x) * v₂ x) := by ring
          _ = b₂ * (star (v₂ x) * v₂ x) := by rw [h0]; ring
      · simp [m2, hx]
  -- Sums `S k := ∑_{w ∉ C₁} |cw k w|²` and `T k := ∑_{w ∉ C₁} |dw k w|²`:
  let outSet : Finset (Bus B) := Finset.univ.filter (fun w : Bus B => compOf h.H h.hermitian w ≠ C₁)
  let S (k : Qubit) : ℝ := ∑ w ∈ outSet, Complex.normSq (cw k w)
  let T (k : Qubit) : ℝ := ∑ w ∈ outSet, Complex.normSq (dw k w)
  have hS_pos : 0 < S k₀ := by
    have hMem : w₀ ∈ outSet := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀Out⟩
    have hP : 0 < Complex.normSq (cw k₀ w₀) := by rw [hcw0]; exact Complex.normSq_pos.mpr hc₀
    have hLe := Finset.single_le_sum (f := fun w => Complex.normSq (cw k₀ w))
      (fun w _ => Complex.normSq_nonneg _) hMem
    linarith
  have hT_nn (k : Qubit) : 0 ≤ T k := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hS_nn (k : Qubit) : 0 ≤ S k := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hStarSelf (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) :=
    Complex.ext (by rw [star_mul_self_re]; rfl) (by rw [star_mul_self_im]; rfl)
  have hS_complex (k : Qubit) : ∑ w ∈ outSet, star (cw k w) * cw k w = (S k : ℂ) := by
    simp only [S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => hStarSelf (cw k w)
  have hT_complex (k : Qubit) : ∑ w ∈ outSet, star (dw k w) * dw k w = (T k : ℂ) := by
    simp only [T, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ => hStarSelf (dw k w)
  -- Split on `|C₁| = 1` vs `|C₁| = 2`:
  rcases small_component_vertices h.H h.hermitian C₁ (h.small C₁) with ⟨w', hw'⟩ | ⟨e1, e2, heNe, hHe12, hCe⟩
  · -- Subcase A: `C₁ = {u₁}` (singleton component)!
    have hu1Eq : u₁ = w' := Finset.mem_singleton.mp (by rw [← hw']; simp [C₁, compSet])
    subst hu1Eq
    have hBB (c d : Qubit) : ∑ w ∈ outSet, αB1 k₀ c w * star (αB2 k₀ d w) = 0 := by
      have h0 := hSameOrdOrth k₀ sB sB c d
      change ∑ w : Bus B, αB1 k₀ c w * star (αB2 k₀ d w) = 0 at h0
      rw [← h0, ← Finset.sum_subset (Finset.subset_univ outSet)]
      intro w _ hw
      have hwC : compOf h.H h.hermitian w = C₁ := by simpa [outSet] using hw
      have hwu : w = u₁ := Finset.mem_singleton.mp (by rw [← hw']; simpa [compSet] using hwC)
      subst hwu; simp [(hαB_u1 k₀ c).1]
    have h00 : (S k₀ : ℂ) * (a₁ * star a₂) = 0 := by
      have h1 := hBB 0 0
      have hEq : ∑ w ∈ outSet, αB1 k₀ 0 w * star (αB2 k₀ 0 w) = (S k₀ : ℂ) * (a₁ * star a₂) := by
        rw [← hS_complex k₀, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
        rw [(hαB_out k₀ w hOut).1, (hαB_out k₀ w hOut).2.1, star_mul', star_star]; ring
      rw [← hEq]; exact h1
    have h01 : (S k₀ : ℂ) * (a₁ * star b₂) = 0 := by
      have h1 := hBB 0 1
      have hEq : ∑ w ∈ outSet, αB1 k₀ 0 w * star (αB2 k₀ 1 w) = -((S k₀ : ℂ) * (a₁ * star b₂)) := by
        rw [← hS_complex k₀, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
        rw [(hαB_out k₀ w hOut).1, (hαB_out k₀ w hOut).2.2.2, star_neg, star_mul', star_star]; ring
      rw [hEq] at h1; exact neg_eq_zero.mp h1
    have h10 : (S k₀ : ℂ) * (b₁ * star a₂) = 0 := by
      have h1 := hBB 1 0
      have hEq : ∑ w ∈ outSet, αB1 k₀ 1 w * star (αB2 k₀ 0 w) = -((S k₀ : ℂ) * (b₁ * star a₂)) := by
        rw [← hS_complex k₀, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
        rw [(hαB_out k₀ w hOut).2.2.1, (hαB_out k₀ w hOut).2.1, star_mul', star_star]; ring
      rw [hEq] at h1; exact neg_eq_zero.mp h1
    have h11 : (S k₀ : ℂ) * (b₁ * star b₂) = 0 := by
      have h1 := hBB 1 1
      have hEq : ∑ w ∈ outSet, αB1 k₀ 1 w * star (αB2 k₀ 1 w) = (S k₀ : ℂ) * (b₁ * star b₂) := by
        rw [← hS_complex k₀, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
        rw [(hαB_out k₀ w hOut).2.2.1, (hαB_out k₀ w hOut).2.2.2, star_neg, star_mul', star_star]; ring
      rw [← hEq]; exact h1
    have hSne : (S k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    have hz00 := (mul_eq_zero.mp h00).resolve_left hSne
    have hz01 := (mul_eq_zero.mp h01).resolve_left hSne
    have hz10 := (mul_eq_zero.mp h10).resolve_left hSne
    have hz11 := (mul_eq_zero.mp h11).resolve_left hSne
    have hProd : (star a₁ * a₁ + star b₁ * b₁) * (star a₂ * a₂ + star b₂ * b₂) = 0 := by
      calc (star a₁ * a₁ + star b₁ * b₁) * (star a₂ * a₂ + star b₂ * b₂)
          = star a₁ * a₂ * (a₁ * star a₂) + star a₁ * b₂ * (a₁ * star b₂) +
            star b₁ * a₂ * (b₁ * star a₂) + star b₁ * b₂ * (b₁ * star b₂) := by ring
        _ = 0 := by rw [hz00, hz01, hz10, hz11]; ring
    rw [hRow1, hRow2, mul_one] at hProd
    exact one_ne_zero hProd
  · -- Subcase B: `C₁ = {u₁, v₁}` with `v₁ ≠ u₁`!
    have hu1Mem : u₁ = e1 ∨ u₁ = e2 := by
      have : u₁ ∈ compSet h.H h.hermitian C₁ := by simp [C₁, compSet]
      rw [hCe] at this; simpa using this
    obtain ⟨v₁_c, hv1Ne, hCv1⟩ : ∃ v₁_c : Bus B, v₁_c ≠ u₁ ∧ compSet h.H h.hermitian C₁ = {u₁, v₁_c} := by
      rcases hu1Mem with rfl | rfl
      · exact ⟨e2, heNe.symm, hCe⟩
      · exact ⟨e1, heNe, by rw [hCe, Finset.pair_comm]⟩
    have hSplitOut (f : Bus B → ℂ) :
        ∑ w : Bus B, f w = f u₁ + f v₁_c + ∑ w ∈ outSet, f w := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : Bus B => compOf h.H h.hermitian w = C₁) f
      have hCeq : Finset.univ.filter (fun w : Bus B => compOf h.H h.hermitian w = C₁) = {u₁, v₁_c} := by
        simpa [compSet] using hCv1
      rw [hCeq, Finset.sum_pair hv1Ne.symm] at h1
      simpa [outSet] using h1.symm
    -- Norms from `g * gᴴ = 1` applied to `m1 k` and `m2 k`:
    have hUnitNorm (k : Qubit) (s : Qubit) (m : Bus B → ℂ) (rm : ℝ)
        (hm : ∑ x : Bus B, star (m x) * m x = (rm : ℂ)) :
        ∑ c : Qubit, ∑ w : Bus B,
          Complex.normSq (∑ x : Bus B, star (m x) * g (s, x) (c, w)) = rm := by
      have hC : ∑ c : Qubit, ∑ w : Bus B,
          star (∑ x : Bus B, star (m x) * g (s, x) (c, w)) *
          (∑ y : Bus B, star (m y) * g (s, y) (c, w)) = (rm : ℂ) := by
        calc ∑ c : Qubit, ∑ w : Bus B,
              star (∑ x : Bus B, star (m x) * g (s, x) (c, w)) *
              (∑ y : Bus B, star (m y) * g (s, y) (c, w))
            = ∑ x : Bus B, ∑ y : Bus B, m x * star (m y) *
                ((g * gᴴ) (s, y) (s, x)) := by
              simp_rw [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by simp [Matrix.conjTranspose_apply]; ring
          _ = ∑ x : Bus B, star (m x) * m x := by
              rw [hgR]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp; ring
              · intro y _ hyx; simp [Matrix.one_apply_ne (show (s, y) ≠ (s, x) from fun h => hyx (Prod.mk.inj h).2)]
              · intro hx; exact (hx (Finset.mem_univ x)).elim
          _ = (rm : ℂ) := hm
      have hRe := congrArg Complex.re hC
      simp only [Complex.re_sum, star_mul_self_re, Complex.ofReal_re] at hRe
      exact hRe
    -- Compute `|z|², |w|², |x|², |y|²` at any order `k : Qubit`:
    have hNormsAt (k : Qubit) :
        Complex.normSq (αA1 k 0 v₁_c) + Complex.normSq (αA1 k 1 v₁_c) = r1 k * (1 - r1 k) - T k ∧
        Complex.normSq (αA2 k 0 v₁_c) + Complex.normSq (αA2 k 1 v₁_c) = r2 k * (1 - r2 k) - T k ∧
        Complex.normSq (αB1 k 0 v₁_c) + Complex.normSq (αB1 k 1 v₁_c) = r1 k - S k ∧
        Complex.normSq (αB2 k 0 v₁_c) + Complex.normSq (αB2 k 1 v₁_c) = r2 k - S k := by
      have hA1 := hUnitNorm k sA (m1 k) (r1 k) (hr1_eq k)
      have hA2 := hUnitNorm k sA (m2 k) (r2 k) (hr2_eq k)
      have hB1 := hUnitNorm k sB (m1 k) (r1 k) (hr1_eq k)
      have hB2 := hUnitNorm k sB (m2 k) (r2 k) (hr2_eq k)
      have hSplitR (f : Bus B → ℝ) : ∑ w : Bus B, f w = f u₁ + f v₁_c + ∑ w ∈ outSet, f w := by
        have hC := hSplitOut (fun w => (f w : ℂ))
        have := congrArg Complex.re hC
        simpa [Complex.re_sum] using this
      have hRow1R : Complex.normSq a₁ + Complex.normSq b₁ = 1 := by
        have := congrArg Complex.re hRow1
        simpa [Complex.add_re, star_mul_self_re] using this
      have hRow2R : Complex.normSq a₂ + Complex.normSq b₂ = 1 := by
        have := congrArg Complex.re hRow2
        simpa [Complex.add_re, star_mul_self_re] using this
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_two] at hA1
        change (∑ w, Complex.normSq (αA1 k 0 w)) + (∑ w, Complex.normSq (αA1 k 1 w)) = r1 k at hA1
        rw [hSplitR, hSplitR] at hA1
        have hu : Complex.normSq (αA1 k 0 u₁) + Complex.normSq (αA1 k 1 u₁) = r1 k * r1 k := by
          rw [(hαA_u1 k).1, (hαA_u1 k).2.2.1, map_mul, map_mul, Complex.normSq_ofReal]
          nlinarith [hRow1R]
        have hout : (∑ w ∈ outSet, Complex.normSq (αA1 k 0 w)) +
            (∑ w ∈ outSet, Complex.normSq (αA1 k 1 w)) = T k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rw [(hαA_out k w hOut).1, (hαA_out k w hOut).2.2.1, Complex.normSq_neg, map_mul, map_mul]
          simp only [Complex.star_def, Complex.normSq_conj]
          calc Complex.normSq a₁ * Complex.normSq (dw k w) + Complex.normSq b₁ * Complex.normSq (dw k w)
              = (Complex.normSq a₁ + Complex.normSq b₁) * Complex.normSq (dw k w) := by ring
            _ = Complex.normSq (dw k w) := by rw [hRow1R, one_mul]
        nlinarith [hA1, hu, hout]
      · rw [Fin.sum_univ_two] at hA2
        change (∑ w, Complex.normSq (αA2 k 0 w)) + (∑ w, Complex.normSq (αA2 k 1 w)) = r2 k at hA2
        rw [hSplitR, hSplitR] at hA2
        have hu : Complex.normSq (αA2 k 0 u₁) + Complex.normSq (αA2 k 1 u₁) = r2 k * r2 k := by
          rw [(hαA_u1 k).2.1, (hαA_u1 k).2.2.2, map_mul, map_mul, Complex.normSq_ofReal]
          nlinarith [hRow2R]
        have hout : (∑ w ∈ outSet, Complex.normSq (αA2 k 0 w)) +
            (∑ w ∈ outSet, Complex.normSq (αA2 k 1 w)) = T k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rw [(hαA_out k w hOut).2.1, (hαA_out k w hOut).2.2.2, Complex.normSq_neg, map_mul, map_mul]
          simp only [Complex.star_def, Complex.normSq_conj]
          calc Complex.normSq a₂ * Complex.normSq (dw k w) + Complex.normSq b₂ * Complex.normSq (dw k w)
              = (Complex.normSq a₂ + Complex.normSq b₂) * Complex.normSq (dw k w) := by ring
            _ = Complex.normSq (dw k w) := by rw [hRow2R, one_mul]
        nlinarith [hA2, hu, hout]
      · rw [Fin.sum_univ_two] at hB1
        change (∑ w, Complex.normSq (αB1 k 0 w)) + (∑ w, Complex.normSq (αB1 k 1 w)) = r1 k at hB1
        rw [hSplitR, hSplitR] at hB1
        have hout : (∑ w ∈ outSet, Complex.normSq (αB1 k 0 w)) +
            (∑ w ∈ outSet, Complex.normSq (αB1 k 1 w)) = S k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rw [(hαB_out k w hOut).1, (hαB_out k w hOut).2.2.1, Complex.normSq_neg, map_mul, map_mul]
          simp only [Complex.star_def, Complex.normSq_conj]
          calc Complex.normSq a₁ * Complex.normSq (cw k w) + Complex.normSq b₁ * Complex.normSq (cw k w)
              = (Complex.normSq a₁ + Complex.normSq b₁) * Complex.normSq (cw k w) := by ring
            _ = Complex.normSq (cw k w) := by rw [hRow1R, one_mul]
        simp only [(hαB_u1 k 0).1, (hαB_u1 k 1).1, map_zero, zero_add] at hB1
        nlinarith [hB1, hout]
      · rw [Fin.sum_univ_two] at hB2
        change (∑ w, Complex.normSq (αB2 k 0 w)) + (∑ w, Complex.normSq (αB2 k 1 w)) = r2 k at hB2
        rw [hSplitR, hSplitR] at hB2
        have hout : (∑ w ∈ outSet, Complex.normSq (αB2 k 0 w)) +
            (∑ w ∈ outSet, Complex.normSq (αB2 k 1 w)) = S k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rw [(hαB_out k w hOut).2.1, (hαB_out k w hOut).2.2.2, Complex.normSq_neg, map_mul, map_mul]
          simp only [Complex.star_def, Complex.normSq_conj]
          calc Complex.normSq a₂ * Complex.normSq (cw k w) + Complex.normSq b₂ * Complex.normSq (cw k w)
              = (Complex.normSq a₂ + Complex.normSq b₂) * Complex.normSq (cw k w) := by ring
            _ = Complex.normSq (cw k w) := by rw [hRow2R, one_mul]
        simp only [(hαB_u1 k 0).2, (hαB_u1 k 1).2, map_zero, zero_add] at hB2
        nlinarith [hB2, hout]
    -- Key polynomial Cauchy-Schwarz inequality at ANY order `k : Qubit`:
    let δ : ℝ := 4 * Complex.normSq a₁ * Complex.normSq b₁
    have hRow1R : Complex.normSq a₁ + Complex.normSq b₁ = 1 := by
      have := congrArg Complex.re hRow1
      simpa [Complex.add_re, star_mul_self_re] using this
    have hRow2R : Complex.normSq a₂ + Complex.normSq b₂ = 1 := by
      have := congrArg Complex.re hRow2
      simpa [Complex.add_re, star_mul_self_re] using this
    have hδ_bounds : 0 ≤ δ ∧ δ ≤ 1 := by
      have h1 := Complex.normSq_nonneg a₁
      have h2 := Complex.normSq_nonneg b₁
      constructor
      · positivity
      · nlinarith [sq_nonneg (Complex.normSq a₁ - Complex.normSq b₁), hRow1R]
    have hAA_CS (k : Qubit) :
        (r1 k * r2 k - T k * (1 - δ)) ^ 2 ≤ (r1 k * (1 - r1 k) - T k) * (r2 k * (1 - r2 k) - T k) := by
      let u : Qubit → ℂ := fun c => if c = 0 then a₁ else b₁
      let v : Qubit → ℂ := fun c => if c = 0 then a₂ else b₂
      let u' : Qubit → ℂ := fun c => if c = 0 then a₁ else -b₁
      let v' : Qubit → ℂ := fun c => if c = 0 then a₂ else -b₂
      have hAA (c d : Qubit) :
          ((r1 k * r2 k : ℝ) : ℂ) * u c * star (v d) +
          (T k : ℂ) * u' c * star (v' d) +
          αA1 k c v₁_c * star (αA2 k d v₁_c) = 0 := by
        have h0 := hSameOrdOrth k sA sA c d
        change ∑ w : Bus B, αA1 k c w * star (αA2 k d w) = 0 at h0
        rw [hSplitOut] at h0
        have hu_term : αA1 k c u₁ * star (αA2 k d u₁) = ((r1 k * r2 k : ℝ) : ℂ) * u c * star (v d) := by
          rcases qubit_eq_zero_or_one c with rfl | rfl <;> rcases qubit_eq_zero_or_one d with rfl | rfl <;>
            simp only [u, v, ↓reduceIte, Fin.zero_ne_one.symm, (hαA_u1 k).1, (hαA_u1 k).2.1,
              (hαA_u1 k).2.2.1, (hαA_u1 k).2.2.2, star_mul', Complex.star_def, Complex.conj_ofReal,
              Complex.ofReal_mul] <;> ring
        have hout_term : ∑ w ∈ outSet, αA1 k c w * star (αA2 k d w) = (T k : ℂ) * u' c * star (v' d) := by
          rw [← hT_complex k, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rcases qubit_eq_zero_or_one c with rfl | rfl <;> rcases qubit_eq_zero_or_one d with rfl | rfl <;>
            simp only [u', v', ↓reduceIte, Fin.zero_ne_one.symm, (hαA_out k w hOut).1,
              (hαA_out k w hOut).2.1, (hαA_out k w hOut).2.2.1, (hαA_out k w hOut).2.2.2,
              star_neg, star_mul', star_star] <;> ring
        rw [hu_term, hout_term] at h0; linear_combination h0
      -- Contract with `star (u c) * v d`:
      let Zval : ℂ := star a₁ * αA1 k 0 v₁_c + star b₁ * αA1 k 1 v₁_c
      let Wval : ℂ := a₂ * star (αA2 k 0 v₁_c) + b₂ * star (αA2 k 1 v₁_c)
      have hContract : ((r1 k * r2 k - T k * (1 - δ) : ℝ) : ℂ) + Zval * Wval = 0 := by
        have hSum0 : ∑ c : Qubit, ∑ d : Qubit, star (u c) * v d *
            (((r1 k * r2 k : ℝ) : ℂ) * u c * star (v d) +
             (T k : ℂ) * u' c * star (v' d) +
             αA1 k c v₁_c * star (αA2 k d v₁_c)) = 0 :=
          Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by rw [hAA c d, mul_zero]
        have h1_δ : (star a₁ * a₁ - star b₁ * b₁) * (star a₂ * a₂ - star b₂ * b₂) = -(((1 - δ : ℝ) : ℂ)) := by
          have ha1' : star a₁ * a₁ = ((Complex.normSq a₁ : ℝ) : ℂ) := hStarSelf a₁
          have hb1' : star b₁ * b₁ = ((Complex.normSq b₁ : ℝ) : ℂ) := hStarSelf b₁
          have hDiff : star a₂ * a₂ - star b₂ * b₂ = -(star a₁ * a₁ - star b₁ * b₁) := by
            rw [hNormEq.1, hNormEq.2]; ring
          rw [hDiff, ha1', hb1']
          have hR : (Complex.normSq a₁ - Complex.normSq b₁) * (Complex.normSq a₁ - Complex.normSq b₁) = 1 - δ := by
            dsimp only [δ]; nlinarith [hRow1R]
          have hC : (((Complex.normSq a₁ : ℝ) : ℂ) - ((Complex.normSq b₁ : ℝ) : ℂ)) *
              (((Complex.normSq a₁ : ℝ) : ℂ) - ((Complex.normSq b₁ : ℝ) : ℂ)) = ((1 - δ : ℝ) : ℂ) := by
            exact_mod_cast hR
          linear_combination -hC
        rw [Fin.sum_univ_two] at hSum0
        simp only [Fin.sum_univ_two, u, v, u', v', ↓reduceIte, Fin.zero_ne_one.symm,
          star_neg, mul_neg, neg_mul] at hSum0
        have hAlg : ((r1 k * r2 k : ℝ) : ℂ) * (star a₁ * a₁ + star b₁ * b₁) * (star a₂ * a₂ + star b₂ * b₂) +
            (T k : ℂ) * ((star a₁ * a₁ - star b₁ * b₁) * (star a₂ * a₂ - star b₂ * b₂)) +
            Zval * Wval = 0 := by
          dsimp only [Zval, Wval]; linear_combination hSum0
        rw [hRow1, hRow2, h1_δ] at hAlg
        push_cast at hAlg ⊢; linear_combination hAlg
      -- By 2D Cauchy-Schwarz, `Complex.normSq Zval ≤ |αA1 0|² + |αA1 1|²` and `Complex.normSq Wval ≤ |αA2 0|² + |αA2 1|²`:
      have hCS_Z : Complex.normSq Zval ≤ Complex.normSq (αA1 k 0 v₁_c) + Complex.normSq (αA1 k 1 v₁_c) := by
        have hId : Complex.normSq Zval + Complex.normSq (b₁ * αA1 k 0 v₁_c - a₁ * αA1 k 1 v₁_c) =
            (Complex.normSq a₁ + Complex.normSq b₁) *
            (Complex.normSq (αA1 k 0 v₁_c) + Complex.normSq (αA1 k 1 v₁_c)) := by
          have hC : star Zval * Zval + star (b₁ * αA1 k 0 v₁_c - a₁ * αA1 k 1 v₁_c) *
              (b₁ * αA1 k 0 v₁_c - a₁ * αA1 k 1 v₁_c) =
              (star a₁ * a₁ + star b₁ * b₁) *
              (star (αA1 k 0 v₁_c) * αA1 k 0 v₁_c + star (αA1 k 1 v₁_c) * αA1 k 1 v₁_c) := by
            simp only [Zval, star_add, star_sub, star_mul', star_star]; ring
          rw [hStarSelf, hStarSelf, hStarSelf, hStarSelf, hStarSelf, hStarSelf] at hC
          exact_mod_cast hC
        rw [hRow1R, one_mul] at hId
        nlinarith [Complex.normSq_nonneg (b₁ * αA1 k 0 v₁_c - a₁ * αA1 k 1 v₁_c)]
      have hCS_W : Complex.normSq Wval ≤ Complex.normSq (αA2 k 0 v₁_c) + Complex.normSq (αA2 k 1 v₁_c) := by
        have hId : Complex.normSq Wval + Complex.normSq (star b₂ * star (αA2 k 0 v₁_c) - star a₂ * star (αA2 k 1 v₁_c)) =
            (Complex.normSq a₂ + Complex.normSq b₂) *
            (Complex.normSq (αA2 k 0 v₁_c) + Complex.normSq (αA2 k 1 v₁_c)) := by
          have hC : star Wval * Wval +
              star (star b₂ * star (αA2 k 0 v₁_c) - star a₂ * star (αA2 k 1 v₁_c)) *
              (star b₂ * star (αA2 k 0 v₁_c) - star a₂ * star (αA2 k 1 v₁_c)) =
              (star a₂ * a₂ + star b₂ * b₂) *
              (star (αA2 k 0 v₁_c) * αA2 k 0 v₁_c + star (αA2 k 1 v₁_c) * αA2 k 1 v₁_c) := by
            simp only [Wval, star_add, star_sub, star_mul', star_star]; ring
          rw [hStarSelf, hStarSelf, hStarSelf, hStarSelf, hStarSelf, hStarSelf] at hC
          exact_mod_cast hC
        rw [hRow2R, one_mul] at hId
        nlinarith [Complex.normSq_nonneg (star b₂ * star (αA2 k 0 v₁_c) - star a₂ * star (αA2 k 1 v₁_c))]
      have hSq : (r1 k * r2 k - T k * (1 - δ)) ^ 2 = Complex.normSq Zval * Complex.normSq Wval := by
        have hZW : Zval * Wval = -(((r1 k * r2 k - T k * (1 - δ) : ℝ) : ℂ)) :=
          eq_neg_of_add_eq_zero_right hContract
        have hNS := congrArg Complex.normSq hZW
        rw [map_mul, Complex.normSq_neg, Complex.normSq_ofReal] at hNS
        linarith [hNS]
      rw [hSq, ← (hNormsAt k).1, ← (hNormsAt k).2.1]
      exact mul_le_mul hCS_Z hCS_W (Complex.normSq_nonneg Wval)
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    -- From `hAA_CS`, whenever `r1 k > 0 ∧ r2 k > 0`, we MUST have `r1 k + r2 k ≤ 1`!
    have hrSumLeOne (k : Qubit) (h1 : 0 < r1 k) (h2 : 0 < r2 k) : r1 k + r2 k ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have hCS := hAA_CS k
      have hN1 : 0 ≤ r1 k * (1 - r1 k) - T k := by
        rw [← (hNormsAt k).1]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      have hN2 : 0 ≤ r2 k * (1 - r2 k) - T k := by
        rw [← (hNormsAt k).2.1]; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      have hLt1 : r1 k * (1 - r1 k) - T k < r1 k * r2 k - T k * (1 - δ) := by
        nlinarith [h1, hT_nn k, hδ_bounds.1]
      have hLt2 : r2 k * (1 - r2 k) - T k < r1 k * r2 k - T k * (1 - δ) := by
        nlinarith [h2, hT_nn k, hδ_bounds.1]
      nlinarith
    have hrk0_le : r1 k₀ + r2 k₀ ≤ 1 := hrSumLeOne k₀ hr1_k0_pos hr2_k0_pos
    let k₁ : Qubit := if k₀ = 0 then 1 else 0
    have hkNe : k₁ ≠ k₀ := by rcases qubit_eq_zero_or_one k₀ with rfl | rfl <;> simp [k₁]
    have hr1_k1 : r1 k₁ = 1 - r1 k₀ := by
      rcases qubit_eq_zero_or_one k₀ with rfl | rfl <;> simp [k₁] <;> linarith [hr1_sum]
    have hr2_k1 : r2 k₁ = 1 - r2 k₀ := by
      rcases qubit_eq_zero_or_one k₀ with rfl | rfl <;> simp [k₁] <;> linarith [hr2_sum]
    have hr1_k1_pos : 0 < r1 k₁ := by linarith
    have hr2_k1_pos : 0 < r2 k₁ := by linarith
    have hrk1_le : r1 k₁ + r2 k₁ ≤ 1 := hrSumLeOne k₁ hr1_k1_pos hr2_k1_pos
    -- Therefore `r1 k₀ + r2 k₀ = 1`!
    have hrSumEq : r1 k₀ + r2 k₀ = 1 := by linarith
    have hr1_lt1 : r1 k₀ < 1 := by linarith
    have hr2_lt1 : r2 k₀ < 1 := by linarith
    -- Plugging `r2 k₀ = 1 - r1 k₀` into `hAA_CS` immediately gives `T k * δ = 0` for BOTH orders `k = k₀, k₁`!
    have hTδ_zero (k : Qubit) : T k * δ = 0 := by
      have hEq1 : r1 k + r2 k = 1 := by
        rcases qubit_eq_zero_or_one k with rfl | rfl <;> rcases qubit_eq_zero_or_one k₀ with rfl | rfl <;>
          linarith [hrSumEq, hr1_sum, hr2_sum]
      have hCS := hAA_CS k
      have hProd : r1 k * (1 - r1 k) = r1 k * r2 k := by
        rw [show 1 - r1 k = r2 k by linarith [hEq1]]
      have hProd2 : r2 k * (1 - r2 k) = r1 k * r2 k := by
        rw [show 1 - r2 k = r1 k by linarith [hEq1], mul_comm]
      have hN1 : 0 ≤ r1 k * r2 k - T k := by
        rw [← hProd, ← (hNormsAt k).1]
        exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      rw [hProd, hProd2] at hCS
      have hFact : (r1 k * r2 k - T k * (1 - δ)) ^ 2 - (r1 k * r2 k - T k) ^ 2 =
          (T k * δ) * (2 * (r1 k * r2 k - T k) + T k * δ) := by ring
      have hGe0 : 0 ≤ (T k * δ) * (2 * (r1 k * r2 k - T k) + T k * δ) := by
        have hTD : 0 ≤ T k * δ := mul_nonneg (hT_nn k) hδ_bounds.1
        exact mul_nonneg hTD (by linarith)
      have hLe0 : (T k * δ) * (2 * (r1 k * r2 k - T k) + T k * δ) ≤ 0 := by linarith [hCS, hFact]
      have hEq0 : (T k * δ) * (2 * (r1 k * r2 k - T k) + T k * δ) = 0 := le_antisymm hLe0 hGe0
      rcases mul_eq_zero.mp hEq0 with h0 | h0
      · exact h0
      · have hTD : 0 ≤ T k * δ := mul_nonneg (hT_nn k) hδ_bounds.1
        linarith
    -- Also from `BB` orthogonality at `k₀`, `S k₀ = r1 k₀ * r2 k₀`!
    have hBB_S : S k₀ = r1 k₀ * r2 k₀ := by
      let u' : Qubit → ℂ := fun c => if c = 0 then a₁ else -b₁
      let v' : Qubit → ℂ := fun c => if c = 0 then a₂ else -b₂
      have hBB (c d : Qubit) : (S k₀ : ℂ) * u' c * star (v' d) + αB1 k₀ c v₁_c * star (αB2 k₀ d v₁_c) = 0 := by
        have h0 := hSameOrdOrth k₀ sB sB c d
        change ∑ w : Bus B, αB1 k₀ c w * star (αB2 k₀ d w) = 0 at h0
        rw [hSplitOut, (hαB_u1 k₀ c).1, zero_mul, zero_add] at h0
        have hout : ∑ w ∈ outSet, αB1 k₀ c w * star (αB2 k₀ d w) = (S k₀ : ℂ) * u' c * star (v' d) := by
          rw [← hS_complex k₀, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hOut : compOf h.H h.hermitian w ≠ C₁ := (Finset.mem_filter.mp hw).2
          rcases qubit_eq_zero_or_one c with rfl | rfl <;> rcases qubit_eq_zero_or_one d with rfl | rfl <;>
            simp only [u', v', ↓reduceIte, Fin.zero_ne_one.symm, (hαB_out k₀ w hOut).1,
              (hαB_out k₀ w hOut).2.1, (hαB_out k₀ w hOut).2.2.1, (hαB_out k₀ w hOut).2.2.2,
              star_neg, star_mul', star_star] <;> ring
        rw [hout] at h0; linear_combination h0
      -- Take Frobenius norm squared of `S k₀ u' v'ᴴ = - x yᴴ`:
      have hFrob : S k₀ * S k₀ = (r1 k₀ - S k₀) * (r2 k₀ - S k₀) := by
        have hL : ∑ c : Qubit, ∑ d : Qubit, Complex.normSq ((S k₀ : ℂ) * u' c * star (v' d)) = S k₀ * S k₀ := by
          simp only [Fin.sum_univ_two, u', v', ↓reduceIte, Fin.zero_ne_one.symm,
            map_mul, Complex.normSq_neg, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
          calc S k₀ * S k₀ * Complex.normSq a₁ * Complex.normSq a₂ +
               S k₀ * S k₀ * Complex.normSq a₁ * Complex.normSq b₂ +
               (S k₀ * S k₀ * Complex.normSq b₁ * Complex.normSq a₂ +
                S k₀ * S k₀ * Complex.normSq b₁ * Complex.normSq b₂)
              = S k₀ * S k₀ * (Complex.normSq a₁ + Complex.normSq b₁) *
                (Complex.normSq a₂ + Complex.normSq b₂) := by ring
            _ = S k₀ * S k₀ := by rw [hRow1R, hRow2R]; ring
        have hR : ∑ c : Qubit, ∑ d : Qubit, Complex.normSq (αB1 k₀ c v₁_c * star (αB2 k₀ d v₁_c)) =
            (r1 k₀ - S k₀) * (r2 k₀ - S k₀) := by
          simp only [Fin.sum_univ_two, map_mul, Complex.star_def, Complex.normSq_conj]
          nlinarith [(hNormsAt k₀).2.2.1, (hNormsAt k₀).2.2.2]
        rw [← hL, ← hR]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        have h1 : (S k₀ : ℂ) * u' c * star (v' d) = -(αB1 k₀ c v₁_c * star (αB2 k₀ d v₁_c)) :=
          eq_neg_of_add_eq_zero_left (hBB c d)
        rw [h1, Complex.normSq_neg]
      have hLin : S k₀ * (r1 k₀ + r2 k₀) = r1 k₀ * r2 k₀ := by linear_combination hFrob
      rw [hrSumEq, mul_one] at hLin; exact hLin
    -- Both `D₁` and `D₂` are cross-order edges (`r1 k₀, r1 k₁ > 0` and `r2 k₀, r2 k₁ > 0`):
    have hCrossComp (D : GraphComp h.H h.hermitian) (v : Bus B → ℂ)
        (hvSupp : ∀ m, compOf h.H h.hermitian m ≠ D → v m = 0)
        (hPos0 : 0 < ∑ x : Bus B, (star (if x.1 = k₀ then v x else 0) * (if x.1 = k₀ then v x else 0)).re)
        (hPos1 : 0 < ∑ x : Bus B, (star (if x.1 = k₁ then v x else 0) * (if x.1 = k₁ then v x else 0)).re) :
        ∃ r s : Bus B, r ≠ s ∧ compSet h.H h.hermitian D = {r, s} ∧ r.1 = k₀ ∧ s.1 = k₁ := by
      have hEx (k : Qubit) (hPos : 0 < ∑ x : Bus B, (star (if x.1 = k then v x else 0) * (if x.1 = k then v x else 0)).re) :
          ∃ x : Bus B, compOf h.H h.hermitian x = D ∧ x.1 = k := by
        by_contra hNone; push_neg at hNone
        have hZ : ∑ x : Bus B, (star (if x.1 = k then v x else 0) * (if x.1 = k then v x else 0)).re = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : compOf h.H h.hermitian x = D
          · simp [hNone x hx]
          · simp [hvSupp x hx]
        linarith
      obtain ⟨r, hrD, hrk⟩ := hEx k₀ hPos0
      obtain ⟨s, hsD, hsk⟩ := hEx k₁ hPos1
      have hrs : r ≠ s := fun hEq => hkNe (hsk.symm.trans (by rw [← hEq, hrk]))
      rcases small_component_vertices h.H h.hermitian D (h.small D) with ⟨w, hw⟩ | ⟨x, y, hxy, _, hCxy⟩
      · have h1 : r = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hrD)
        have h2 : s = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hsD)
        exact (hrs (h1.trans h2.symm)).elim
      · have hr' : r = x ∨ r = y := by
          have : r ∈ compSet h.H h.hermitian D := by simpa [compSet] using hrD
          rw [hCxy] at this; simpa using this
        have hs' : s = x ∨ s = y := by
          have : s ∈ compSet h.H h.hermitian D := by simpa [compSet] using hsD
          rw [hCxy] at this; simpa using this
        refine ⟨r, s, hrs, ?_, hrk, hsk⟩
        rw [hCxy]; rcases hr' with rfl | rfl <;> rcases hs' with rfl | rfl
        · exact (hrs rfl).elim
        · rfl
        · rw [Finset.pair_comm]
        · exact (hrs rfl).elim
    have hr1_k0_pos' : 0 < ∑ x : Bus B, (star (if x.1 = k₀ then v₁ x else 0) * (if x.1 = k₀ then v₁ x else 0)).re := by
      simpa only [r1, m1] using hr1_k0_pos
    have hr1_k1_pos' : 0 < ∑ x : Bus B, (star (if x.1 = k₁ then v₁ x else 0) * (if x.1 = k₁ then v₁ x else 0)).re := by
      simpa only [r1, m1] using hr1_k1_pos
    have hr2_k0_pos' : 0 < ∑ x : Bus B, (star (if x.1 = k₀ then v₂ x else 0) * (if x.1 = k₀ then v₂ x else 0)).re := by
      simpa only [r2, m2] using hr2_k0_pos
    have hr2_k1_pos' : 0 < ∑ x : Bus B, (star (if x.1 = k₁ then v₂ x else 0) * (if x.1 = k₁ then v₂ x else 0)).re := by
      simpa only [r2, m2] using hr2_k1_pos
    obtain ⟨r1v, s1v, hr1s1, hD1eq, hr1ord, hs1ord⟩ := hCrossComp D₁ v₁ hv₁Supp hr1_k0_pos' hr1_k1_pos'
    obtain ⟨r2v, s2v, hr2s2, hD2eq, hr2ord, hs2ord⟩ := hCrossComp D₂ v₂ hv₂Supp hr2_k0_pos' hr2_k1_pos'
    -- Therefore `m1 k₀` is supported ONLY on `{r1v}`, `m1 k₁` ONLY on `{s1v}`, `m2 k₀` ONLY on `{r2v}`, `m2 k₁` ONLY on `{s2v}`!
    have hm1_k0_only (x : Bus B) (hx : x ≠ r1v) : m1 k₀ x = 0 := by
      by_cases hD : compOf h.H h.hermitian x = D₁
      · have : x = r1v ∨ x = s1v := by
          have hmem : x ∈ compSet h.H h.hermitian D₁ := by simpa [compSet] using hD
          rw [hD1eq] at hmem; simpa using hmem
        have hxs : x = s1v := this.resolve_left hx
        subst hxs; simp [m1, hs1ord, hkNe]
      · simp [m1, hv₁Supp x hD]
    have hm1_k1_only (x : Bus B) (hx : x ≠ s1v) : m1 k₁ x = 0 := by
      by_cases hD : compOf h.H h.hermitian x = D₁
      · have : x = r1v ∨ x = s1v := by
          have hmem : x ∈ compSet h.H h.hermitian D₁ := by simpa [compSet] using hD
          rw [hD1eq] at hmem; simpa using hmem
        have hxr : x = r1v := this.resolve_right hx
        subst hxr; simp [m1, hr1ord, hkNe.symm]
      · simp [m1, hv₁Supp x hD]
    have hm2_k0_only (x : Bus B) (hx : x ≠ r2v) : m2 k₀ x = 0 := by
      by_cases hD : compOf h.H h.hermitian x = D₂
      · have : x = r2v ∨ x = s2v := by
          have hmem : x ∈ compSet h.H h.hermitian D₂ := by simpa [compSet] using hD
          rw [hD2eq] at hmem; simpa using hmem
        have hxs : x = s2v := this.resolve_left hx
        subst hxs; simp [m2, hs2ord, hkNe]
      · simp [m2, hv₂Supp x hD]
    have hm2_k1_only (x : Bus B) (hx : x ≠ s2v) : m2 k₁ x = 0 := by
      by_cases hD : compOf h.H h.hermitian x = D₂
      · have : x = r2v ∨ x = s2v := by
          have hmem : x ∈ compSet h.H h.hermitian D₂ := by simpa [compSet] using hD
          rw [hD2eq] at hmem; simpa using hmem
        have hxr : x = r2v := this.resolve_right hx
        subst hxr; simp [m2, hr2ord, hkNe.symm]
      · simp [m2, hv₂Supp x hD]
    -- Exact single-vertex expressions for `r1 k₀, r1 k₁, r2 k₀, r2 k₁` and `αA1, αA2, αB1, αB2`:
    have hv1r1_ns : Complex.normSq (v₁ r1v) = r1 k₀ := by
      dsimp only [r1]; rw [Finset.sum_eq_single r1v]
      · simp only [m1, hr1ord, ↓reduceIte]; exact (star_mul_self_re (v₁ r1v)).symm
      · intro x _ hx; simp [hm1_k0_only x hx]
      · intro h; exact (h (Finset.mem_univ r1v)).elim
    have hv1s1_ns : Complex.normSq (v₁ s1v) = r1 k₁ := by
      dsimp only [r1]; rw [Finset.sum_eq_single s1v]
      · simp only [m1, hs1ord, ↓reduceIte]; exact (star_mul_self_re (v₁ s1v)).symm
      · intro x _ hx; simp [hm1_k1_only x hx]
      · intro h; exact (h (Finset.mem_univ s1v)).elim
    have hv2r2_ns : Complex.normSq (v₂ r2v) = r2 k₀ := by
      dsimp only [r2]; rw [Finset.sum_eq_single r2v]
      · simp only [m2, hr2ord, ↓reduceIte]; exact (star_mul_self_re (v₂ r2v)).symm
      · intro x _ hx; simp [hm2_k0_only x hx]
      · intro h; exact (h (Finset.mem_univ r2v)).elim
    have hv2s2_ns : Complex.normSq (v₂ s2v) = r2 k₁ := by
      dsimp only [r2]; rw [Finset.sum_eq_single s2v]
      · simp only [m2, hs2ord, ↓reduceIte]; exact (star_mul_self_re (v₂ s2v)).symm
      · intro x _ hx; simp [hm2_k1_only x hx]
      · intro h; exact (h (Finset.mem_univ s2v)).elim
    have hα_single (s c : Qubit) (w : Bus B) :
        αA1 k₀ c w = star (v₁ r1v) * g (sA, r1v) (c, w) ∧
        αA1 k₁ c w = star (v₁ s1v) * g (sA, s1v) (c, w) ∧
        αA2 k₀ c w = star (v₂ r2v) * g (sA, r2v) (c, w) ∧
        αA2 k₁ c w = star (v₂ s2v) * g (sA, s2v) (c, w) ∧
        αB1 k₀ c w = star (v₁ r1v) * g (sB, r1v) (c, w) ∧
        αB2 k₀ c w = star (v₂ r2v) * g (sB, r2v) (c, w) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [αA1]; rw [Finset.sum_eq_single r1v]
        · simp [m1, hr1ord]
        · intro x _ hx; simp [hm1_k0_only x hx]
        · intro h; exact (h (Finset.mem_univ r1v)).elim
      · dsimp only [αA1]; rw [Finset.sum_eq_single s1v]
        · simp [m1, hs1ord]
        · intro x _ hx; simp [hm1_k1_only x hx]
        · intro h; exact (h (Finset.mem_univ s1v)).elim
      · dsimp only [αA2]; rw [Finset.sum_eq_single r2v]
        · simp [m2, hr2ord]
        · intro x _ hx; simp [hm2_k0_only x hx]
        · intro h; exact (h (Finset.mem_univ r2v)).elim
      · dsimp only [αA2]; rw [Finset.sum_eq_single s2v]
        · simp [m2, hs2ord]
        · intro x _ hx; simp [hm2_k1_only x hx]
        · intro h; exact (h (Finset.mem_univ s2v)).elim
      · dsimp only [αB1]; rw [Finset.sum_eq_single r1v]
        · simp [m1, hr1ord]
        · intro x _ hx; simp [hm1_k0_only x hx]
        · intro h; exact (h (Finset.mem_univ r1v)).elim
      · dsimp only [αB2]; rw [Finset.sum_eq_single r2v]
        · simp [m2, hr2ord]
        · intro x _ hx; simp [hm2_k0_only x hx]
        · intro h; exact (h (Finset.mem_univ r2v)).elim
    -- Now split on `δ > 0` (`a₁ ≠ 0 ∧ b₁ ≠ 0`) vs `δ = 0` (`a₁ = 0 ∨ b₁ = 0`)!
    by_cases hδPos : 0 < δ
    · -- Subcase B1: `δ > 0` ⇒ `T k₀ = 0` AND `T k₁ = 0`!
      have hTk0 : T k₀ = 0 := (mul_eq_zero.mp (hTδ_zero k₀)).resolve_right hδPos.ne'
      have hTk1 : T k₁ = 0 := (mul_eq_zero.mp (hTδ_zero k₁)).resolve_right hδPos.ne'
      -- Sum column-norm-squared of `(0, v₁_c)` and `(1, v₁_c)` on the 6 rows `{ (sA, r1v), (sA, s1v), (sA, r2v), (sA, s2v), (sB, r1v), (sB, r2v) }` (`≤ 2`)!
      have hColLe2 :
          (Complex.normSq (g (sA, r1v) (0, v₁_c)) + Complex.normSq (g (sA, r1v) (1, v₁_c))) +
          (Complex.normSq (g (sA, s1v) (0, v₁_c)) + Complex.normSq (g (sA, s1v) (1, v₁_c))) +
          (Complex.normSq (g (sA, r2v) (0, v₁_c)) + Complex.normSq (g (sA, r2v) (1, v₁_c))) +
          (Complex.normSq (g (sA, s2v) (0, v₁_c)) + Complex.normSq (g (sA, s2v) (1, v₁_c))) +
          (Complex.normSq (g (sB, r1v) (0, v₁_c)) + Complex.normSq (g (sB, r1v) (1, v₁_c))) +
          (Complex.normSq (g (sB, r2v) (0, v₁_c)) + Complex.normSq (g (sB, r2v) (1, v₁_c))) ≤ 2 := by
        have hCol (c : Qubit) : ∑ x : Qubit × Bus B, Complex.normSq (g x (c, v₁_c)) = 1 := by
          have h1 := congrFun (congrFun hgL (c, v₁_c)) (c, v₁_c)
          rw [Matrix.mul_apply] at h1
          have hRe := congrArg Complex.re h1
          simpa [Matrix.conjTranspose_apply, Complex.re_sum, star_mul_self_re] using hRe
        have hDistinct6 :
            let S6 : Finset (Qubit × Bus B) :=
              {(sA, r1v), (sA, s1v), (sA, r2v), (sA, s2v), (sB, r1v), (sB, r2v)}
            ∑ x ∈ S6, (Complex.normSq (g x (0, v₁_c)) + Complex.normSq (g x (1, v₁_c))) ≤ 2 := by
          intro S6
          have hLe := Finset.sum_le_univ_sum_of_nonneg (s := S6)
            (f := fun x : Qubit × Bus B => Complex.normSq (g x (0, v₁_c)) + Complex.normSq (g x (1, v₁_c)))
            (fun _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
          have hUniv : ∑ x : Qubit × Bus B, (Complex.normSq (g x (0, v₁_c)) + Complex.normSq (g x (1, v₁_c))) = 2 := by
            rw [Finset.sum_add_distrib, hCol 0, hCol 1]; norm_num
          linarith
        have hr1r2 : r1v ≠ r2v := fun hEq => hDne (by
          have h1 : compOf h.H h.hermitian r1v = D₁ := by
            have : r1v ∈ compSet h.H h.hermitian D₁ := by rw [hD1eq]; simp
            simpa [compSet] using this
          have h2 : compOf h.H h.hermitian r2v = D₂ := by
            have : r2v ∈ compSet h.H h.hermitian D₂ := by rw [hD2eq]; simp
            simpa [compSet] using this
          rw [← h1, ← h2, hEq])
        have hr1s2 : r1v ≠ s2v := fun hEq => hkNe (hs2ord.symm.trans (by rw [← hEq, hr1ord]))
        have hs1r2 : s1v ≠ r2v := fun hEq => hkNe (hs1ord.symm.trans (by rw [hEq, hr2ord]))
        have hs1s2 : s1v ≠ s2v := fun hEq => hDne (by
          have h1 : compOf h.H h.hermitian s1v = D₁ := by
            have : s1v ∈ compSet h.H h.hermitian D₁ := by rw [hD1eq]; simp
            simpa [compSet] using this
          have h2 : compOf h.H h.hermitian s2v = D₂ := by
            have : s2v ∈ compSet h.H h.hermitian D₂ := by rw [hD2eq]; simp
            simpa [compSet] using this
          rw [← h1, ← h2, hEq])
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          hsNe, hr1s1, hr1r2, hr1s2, hs1r2, hs1s2, hr2s2, false_and, and_false,
          or_self, not_false_eq_true, Finset.sum_singleton] at hDistinct6
        linarith
      -- Compute each of the 6 pairs by dividing `hNormsAt` by `r1 k₀, r1 k₁, r2 k₀, r2 k₁`:
      have hDiv (x y z : ℂ) (r : ℝ) (hr : 0 < r) (hx : Complex.normSq x = r) :
          Complex.normSq y + Complex.normSq z =
          (Complex.normSq (star x * y) + Complex.normSq (star x * z)) / r := by
        simp only [map_mul, Complex.star_def, Complex.normSq_conj, hx]
        rw [← mul_add, mul_div_cancel_left₀ _ hr.ne']
      have hP1 : Complex.normSq (g (sA, r1v) (0, v₁_c)) + Complex.normSq (g (sA, r1v) (1, v₁_c)) = 1 - r1 k₀ := by
        rw [hDiv (v₁ r1v) _ _ (r1 k₀) hr1_k0_pos hv1r1_ns,
          ← (hα_single sA 0 v₁_c).1, ← (hα_single sA 1 v₁_c).1, (hNormsAt k₀).1, hTk0, sub_zero,
          mul_div_cancel_left₀ _ hr1_k0_pos.ne']
      have hP2 : Complex.normSq (g (sA, s1v) (0, v₁_c)) + Complex.normSq (g (sA, s1v) (1, v₁_c)) = r1 k₀ := by
        rw [hDiv (v₁ s1v) _ _ (r1 k₁) hr1_k1_pos hv1s1_ns,
          ← (hα_single sA 0 v₁_c).2.1, ← (hα_single sA 1 v₁_c).2.1, (hNormsAt k₁).1, hTk1, sub_zero,
          mul_div_cancel_left₀ _ hr1_k1_pos.ne', hr1_k1]; ring
      have hP3 : Complex.normSq (g (sA, r2v) (0, v₁_c)) + Complex.normSq (g (sA, r2v) (1, v₁_c)) = 1 - r2 k₀ := by
        rw [hDiv (v₂ r2v) _ _ (r2 k₀) hr2_k0_pos hv2r2_ns,
          ← (hα_single sA 0 v₁_c).2.2.1, ← (hα_single sA 1 v₁_c).2.2.1, (hNormsAt k₀).2.1, hTk0, sub_zero,
          mul_div_cancel_left₀ _ hr2_k0_pos.ne']
      have hP4 : Complex.normSq (g (sA, s2v) (0, v₁_c)) + Complex.normSq (g (sA, s2v) (1, v₁_c)) = r2 k₀ := by
        rw [hDiv (v₂ s2v) _ _ (r2 k₁) hr2_k1_pos hv2s2_ns,
          ← (hα_single sA 0 v₁_c).2.2.2.1, ← (hα_single sA 1 v₁_c).2.2.2.1, (hNormsAt k₁).2.1, hTk1, sub_zero,
          mul_div_cancel_left₀ _ hr2_k1_pos.ne', hr2_k1]; ring
      have hP5 : Complex.normSq (g (sB, r1v) (0, v₁_c)) + Complex.normSq (g (sB, r1v) (1, v₁_c)) = 1 - r2 k₀ := by
        rw [hDiv (v₁ r1v) _ _ (r1 k₀) hr1_k0_pos hv1r1_ns,
          ← (hα_single sB 0 v₁_c).2.2.2.2.1, ← (hα_single sB 1 v₁_c).2.2.2.2.1, (hNormsAt k₀).2.2.1, hBB_S,
          show r1 k₀ - r1 k₀ * r2 k₀ = r1 k₀ * (1 - r2 k₀) by ring,
          mul_div_cancel_left₀ _ hr1_k0_pos.ne']
      have hP6 : Complex.normSq (g (sB, r2v) (0, v₁_c)) + Complex.normSq (g (sB, r2v) (1, v₁_c)) = 1 - r1 k₀ := by
        rw [hDiv (v₂ r2v) _ _ (r2 k₀) hr2_k0_pos hv2r2_ns,
          ← (hα_single sB 0 v₁_c).2.2.2.2.2, ← (hα_single sB 1 v₁_c).2.2.2.2.2, (hNormsAt k₀).2.2.2, hBB_S,
          show r2 k₀ - r1 k₀ * r2 k₀ = r2 k₀ * (1 - r1 k₀) by ring,
          mul_div_cancel_left₀ _ hr2_k0_pos.ne']
      rw [hP1, hP2, hP3, hP4, hP5, hP6] at hColLe2
      -- `2 + (1 - r2 k₀) + (1 - r1 k₀) = 3 ≤ 2`, contradiction!
      linarith
    · -- Subcase B2: `δ = 0` ⇒ `a₁ = 0 ∨ b₁ = 0`!
      have hδ0 : δ = 0 := le_antisymm (not_lt.mp hδPos) hδ_bounds.1
      have ha1b1_zero : a₁ = 0 ∨ b₁ = 0 := by
        have hmul : Complex.normSq a₁ * Complex.normSq b₁ = 0 := by linarith [hδ0]
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact Or.inl (Complex.normSq_eq_zero.mp h0)
        · exact Or.inr (Complex.normSq_eq_zero.mp h0)
      -- Dispatch the two branches of `a₁ = 0 ∨ b₁ = 0` into `c4_basis_vertex_two_comps_split_kill`:
      have hOrthSingle (s₁ s₂ c d : Qubit) :
          ∑ w : Bus B, (star (v₁ r1v) * g (s₁, r1v) (c, w)) *
            star (star (v₂ r2v) * g (s₂, r2v) (d, w)) = 0 := by
        have h0 := hSameOrdOrth k₀ s₁ s₂ c d
        rw [← h0]; refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : (∑ x : Bus B, star (m1 k₀ x) * g (s₁, x) (c, w)) = star (v₁ r1v) * g (s₁, r1v) (c, w) := by
          rw [Finset.sum_eq_single r1v]
          · simp [m1, hr1ord]
          · intro x _ hx; simp [hm1_k0_only x hx]
          · intro h; exact (h (Finset.mem_univ r1v)).elim
        have h2 : (∑ y : Bus B, star (m2 k₀ y) * g (s₂, y) (d, w)) = star (v₂ r2v) * g (s₂, r2v) (d, w) := by
          rw [Finset.sum_eq_single r2v]
          · simp [m2, hr2ord]
          · intro y _ hy; simp [hm2_k0_only y hy]
          · intro h; exact (h (Finset.mem_univ r2v)).elim
        rw [h1, h2]
      rcases ha1b1_zero with ha1 | hb1
      · have hb2 : b₂ = 0 := by
          have := hNormEq.1; rw [ha1, star_zero, zero_mul] at this
          exact Complex.normSq_eq_zero.mp (by rw [← star_mul_self_re]; simpa using congrArg Complex.re this.symm)
        exact c4_basis_vertex_two_comps_split_kill ctx h hR00 hP01 g hg hgR sA sB hsNe u₁ v₁_c hv1Ne hMap hCv1
          D₁ D₂ hDne r1v s1v r2v s2v hD1eq hD2eq v₁ v₂ hv₁Supp hv₂Supp k₀ (r1 k₀) (r2 k₀)
          hr1_k0_pos hr2_k0_pos hv1r1_ns hv2r2_ns w₀ hw₀Out hw₀Ord c₀ hc₀ (dw k₀) (cw k₀) hcw0
          (S k₀) rfl hBB_S hOrthSingle 1 0 Fin.zero_ne_one.symm b₁ a₂
          (by rw [ha1, star_zero, zero_mul, zero_add] at hRow1; exact hRow1)
          (by rw [hb2, star_zero, zero_mul, add_zero] at hRow2; exact hRow2)
          (fun m => by simp [hp1, hb2])
          (fun m => by simp [hp0, ha1])
          (fun w hw => by
            have h := hαA_out k₀ w hw
            rw [(hα_single sA 0 w).1, (hα_single sA 1 w).1, (hα_single sA 0 w).2.2.1, (hα_single sA 1 w).2.2.1] at h
            refine ⟨by simpa [pauliZ] using h.2.2.1, by rw [h.1, ha1, zero_mul],
                    by rw [h.2.2.2, hb2, zero_mul, neg_zero], by simpa [pauliZ] using h.2.1⟩)
          (fun w hw => by
            have h := hαB_out k₀ w hw
            rw [(hα_single sB 0 w).2.2.2.2.1, (hα_single sB 1 w).2.2.2.2.1,
                (hα_single sB 0 w).2.2.2.2.2, (hα_single sB 1 w).2.2.2.2.2] at h
            refine ⟨by simpa [pauliZ] using h.2.2.1, by rw [h.1, ha1, zero_mul],
                    by rw [h.2.2.2, hb2, zero_mul, neg_zero], by simpa [pauliZ] using h.2.1⟩)
      · have ha2 : a₂ = 0 := by
          have := hNormEq.2; rw [hb1, star_zero, zero_mul] at this
          exact Complex.normSq_eq_zero.mp (by rw [← star_mul_self_re]; simpa using congrArg Complex.re this)
        exact c4_basis_vertex_two_comps_split_kill ctx h hR00 hP01 g hg hgR sA sB hsNe u₁ v₁_c hv1Ne hMap hCv1
          D₁ D₂ hDne r1v s1v r2v s2v hD1eq hD2eq v₁ v₂ hv₁Supp hv₂Supp k₀ (r1 k₀) (r2 k₀)
          hr1_k0_pos hr2_k0_pos hv1r1_ns hv2r2_ns w₀ hw₀Out hw₀Ord c₀ hc₀ (dw k₀) (cw k₀) hcw0
          (S k₀) rfl hBB_S hOrthSingle 0 1 Fin.zero_ne_one a₁ b₂
          (by rw [hb1, star_zero, zero_mul, add_zero] at hRow1; exact hRow1)
          (by rw [ha2, star_zero, zero_mul, zero_add] at hRow2; exact hRow2)
          (fun m => by simp [hp0, ha2])
          (fun m => by simp [hp1, hb1])
          (fun w hw => by
            have h := hαA_out k₀ w hw
            rw [(hα_single sA 0 w).1, (hα_single sA 1 w).1, (hα_single sA 0 w).2.2.1, (hα_single sA 1 w).2.2.1] at h
            refine ⟨by simpa [pauliZ] using h.1, by rw [h.2.2.1, hb1, zero_mul, neg_zero],
                    by rw [h.2.1, ha2, zero_mul], by simpa [pauliZ] using h.2.2.2⟩)
          (fun w hw => by
            have h := hαB_out k₀ w hw
            rw [(hα_single sB 0 w).2.2.2.2.1, (hα_single sB 1 w).2.2.2.2.1,
                (hα_single sB 0 w).2.2.2.2.2, (hα_single sB 1 w).2.2.2.2.2] at h
            refine ⟨by simpa [pauliZ] using h.1, by rw [h.2.2.1, hb1, zero_mul, neg_zero],
                    by rw [h.2.1, ha2, zero_mul], by simpa [pauliZ] using h.2.2.2⟩)

/-- **Step 2B Combined (`c4_zeroCrossOff_basis_vertex_false`):**
Whenever `g(|c, u₁⟩) = |sA, p_c⟩` on a single basis vertex `u₁` (`a ≠ sA ⇒ g(a, m)(c, u₁) = 0`),
and there exists `w₀ ∉ compOf u₁` with `w₀.1 ≠ u₁.1` and nonzero Step-2A overlap `c₀ ≠ 0` on
some order `k₀`, we reach `False` (combining `c4_basis_vertex_proj_in_strictB2L`,
`c4_rank2_proj_inStrictB2L_decomp`, `c4_basis_vertex_same_comp_false`, and
`c4_basis_vertex_two_comps_false`)! -/
private lemma c4_zeroCrossOff_basis_vertex_false (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (sA sB : Qubit) (hsNe : sA ≠ sB)
    (u₁ : Bus B)
    (hMap : ∀ (c a : Qubit) (m : Bus B), a ≠ sA → g (a, m) (c, u₁) = 0)
    (w₀ : Bus B) (hw₀Out : compOf h.H h.hermitian w₀ ≠ compOf h.H h.hermitian u₁)
    (hw₀Ord : w₀.1 ≠ u₁.1)
    (k₀ : Qubit) (c₀ : ℂ) (hc₀ : c₀ ≠ 0)
    (hOverlap₀ : ∀ d c : Qubit,
      (∑ m : Bus B, if m.1 = k₀ then star (g (sB, m) (d, w₀)) * g (sA, m) (c, u₁) else 0) =
      c₀ * pauliZ d c) :
    False := by
  let p : Qubit → Bus B → ℂ := fun c m => g (sA, m) (c, u₁)
  have hPinL := c4_basis_vertex_proj_in_strictB2L ctx h g hg sA u₁ hMap
  have hp : ∀ c₁ c₂ : Qubit, ∑ m : Bus B, star (p c₁ m) * p c₂ m = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    have h1 := congrFun (congrFun hgL (c₁, u₁)) (c₂, u₁)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single sA] at h1
    · simpa [p, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    · intro a _ ha; exact Finset.sum_eq_zero fun m _ => by rw [hMap c₂ a m ha, mul_zero]
    · intro hs; exact (hs (Finset.mem_univ sA)).elim
  rcases c4_rank2_proj_inStrictB2L_decomp h p hp hPinL with
      ⟨r, s, hrs, hHrs, hSupp⟩ | ⟨D₁, D₂, v₁, v₂, a₁, a₂, b₁, b₂, hDne, hv₁Supp, hv₂Supp, hv₁Norm, hv₂Norm, hp0, hp1⟩
  · exact c4_basis_vertex_same_comp_false ctx h hR00 hR11 g hg hgL hgR sA u₁ hMap r s hrs hHrs hSupp
      (fun d m => g (sB, m) (d, w₀)) k₀ c₀ hc₀ hOverlap₀
  · exact c4_basis_vertex_two_comps_false ctx h hR00 hR11 hP01 g hg hgL hgR sA sB hsNe u₁ hMap
      D₁ D₂ hDne v₁ v₂ hv₁Supp hv₂Supp hv₁Norm hv₂Norm a₁ a₂ b₁ b₂ hp0 hp1
      w₀ hw₀Out hw₀Ord k₀ c₀ hc₀ hOverlap₀

/-- **Immediate Corollary for `edgeCount = 1` (or any case with no two same-order edges of opposite orders):**
At `edgeCount = 1`, `c4_lemma_Z2_Z3_component_pair` ALWAYS produces at least one component `C₁` (or `C₂`)
whose supported eigenvector is a single basis vertex `u₁`, which is IMMEDIATELY killed by
`c4_zeroCrossOff_basis_vertex_false`! Thus `ZeroCrossOff` and `ZeroOffPhaseA` hold unconditionally
whenever there are NO two distinct same-order edges of opposite orders! -/
private lemma c4_zeroCrossOff_of_no_two_sameOrder_edges (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (hNoPair : ¬ ∃ (u₁ v₁ u₂ v₂ : Bus B),
      u₁ ≠ v₁ ∧ h.H u₁ v₁ ≠ 0 ∧ u₁.1 = v₁.1 ∧
      u₂ ≠ v₂ ∧ h.H u₂ v₂ ≠ 0 ∧ u₂.1 = v₂.1 ∧ u₁.1 ≠ u₂.1)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1) :
    ∀ (O : QMat) (i j : Bus B), i ≠ j → h.H i j = 0 →
      siteBlock (mgMat g O) i j = 0 := by
  -- Helper: if `α` is supported on `C` and on a single order `o`, AND `C` is NOT a same-order edge of order `o`,
  -- then `α` is supported on a SINGLE basis vertex `u₁`!
  have hSingleVertex (C : GraphComp h.H h.hermitian) (o : Qubit) (α : Bus B → ℂ)
      (hαSupp : ∀ m, compOf h.H h.hermitian m ≠ C → α m = 0)
      (hαOrd : ∀ m, m.1 ≠ o → α m = 0)
      (hαNorm : ∑ m, star (α m) * α m = 1)
      (hNotSameEdge : ¬ ∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ r.1 = o ∧ s.1 = o ∧
        compSet h.H h.hermitian C = {r, s}) :
      ∃ u₁ : Bus B, compOf h.H h.hermitian u₁ = C ∧ u₁.1 = o ∧ α u₁ ≠ 0 ∧
        ∀ m, m ≠ u₁ → α m = 0 := by
    have hEx : ∃ u₁ : Bus B, α u₁ ≠ 0 := by
      by_contra h0; push_neg at h0
      rw [Finset.sum_eq_zero fun m _ => by simp [h0 m]] at hαNorm; exact zero_ne_one hαNorm
    obtain ⟨u₁, hu₁ne⟩ := hEx
    have hu₁C : compOf h.H h.hermitian u₁ = C := by by_contra hne; exact hu₁ne (hαSupp u₁ hne)
    have hu₁O : u₁.1 = o := by by_contra hne; exact hu₁ne (hαOrd u₁ hne)
    refine ⟨u₁, hu₁C, hu₁O, hu₁ne, fun m hmu => ?_⟩
    by_cases hmC : compOf h.H h.hermitian m = C
    · by_cases hmO : m.1 = o
      · rcases small_component_vertices h.H h.hermitian C (h.small C) with ⟨w, hw⟩ | ⟨r, s, hrs, hHrs, hCrs⟩
        · have h1 : u₁ = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hu₁C)
          have h2 : m = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [compSet] using hmC)
          exact (hmu (h2.trans h1.symm)).elim
        · have hu' : u₁ = r ∨ u₁ = s := by
            have : u₁ ∈ compSet h.H h.hermitian C := by simpa [compSet] using hu₁C
            rw [hCrs] at this; simpa using this
          have hm' : m = r ∨ m = s := by
            have : m ∈ compSet h.H h.hermitian C := by simpa [compSet] using hmC
            rw [hCrs] at this; simpa using this
          exfalso; apply hNotSameEdge
          rcases hu' with rfl | rfl <;> rcases hm' with rfl | rfl
          · exact (hmu rfl).elim
          · exact ⟨u₁, m, hmu.symm, hHrs, hu₁O, hmO, hCrs⟩
          · exact ⟨m, u₁, hmu, hHrs, hmO, hu₁O, hCrs⟩
          · exact (hmu rfl).elim
      · exact hαOrd m hmO
    · exact hαSupp m hmC
  -- Now prove `siteBlock (mgMat g O) i j = 0` for all `i ≠ j, h.H i j = 0`:
  intro O i j hij hHij
  by_cases hOrd : i.1 = j.1
  · have hR00' : ∀ w : ℂ, (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 ≠ w • pauliZ := fun w hw => hR00 ⟨w, hw⟩
    have hR11' : ∀ w : ℂ, (ctx.LA 1)ᴴ * pauliZ * ctx.LA 1 ≠ w • pauliZ := fun w hw => hR11 ⟨w, hw⟩
    exact regime3_same_order_off_edge_zero ctx h hR00' hR11' g hg O i j hij hOrd hHij
  · -- Cross-order off-edge: suppose `siteBlock (mgMat g O) i j ≠ 0` and apply `c4_lemma_Z2_Z3_component_pair`!
    by_contra hSBne
    let C₁ := compOf h.H h.hermitian i
    let C₂ := compOf h.H h.hermitian j
    have hCne : C₁ ≠ C₂ := by
      intro hEq
      have hPath := (compOf_eq_iff h.H h.hermitian i j).mp hEq
      rcases small_component_vertices h.H h.hermitian C₁ (h.small C₁) with ⟨w, hw⟩ | ⟨r, s, hrs, hHrs, hCrs⟩
      · have h1 : i = w := Finset.mem_singleton.mp (by rw [← hw]; simp [C₁, compSet])
        have h2 : j = w := Finset.mem_singleton.mp (by rw [← hw]; simpa [C₁, compSet] using hEq.symm)
        exact hij (h1.trans h2.symm)
      · have hi' : i = r ∨ i = s := by
          have : i ∈ compSet h.H h.hermitian C₁ := by simp [C₁, compSet]
          rw [hCrs] at this; simpa using this
        have hj' : j = r ∨ j = s := by
          have : j ∈ compSet h.H h.hermitian C₁ := by simpa [C₁, compSet] using hEq.symm
          rw [hCrs] at this; simpa using this
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact hij rfl
        · exact hHrs hHij
        · have hSym : h.H i j = star (h.H j i) := by
            have h1 := congrFun (congrFun h.hermitian.eq i) j
            simpa [Matrix.conjTranspose_apply] using h1.symm
          exact hHrs (star_eq_zero.mp (hSym.symm.trans hHij))
        · exact hij rfl
    have hDeltaNe : ∃ O' : QMat, Δg g O' i j ≠ 0 := by
      -- Since `siteBlock (mgMat g O) i j ≠ 0`, one of its 4 entries is nonzero; off-diagonals are in `StrictB2L(h.H)` so vanish!
      have hL := c4_S_M01_M10_in_strictB2L ctx h g hg O
      have h01 : mgMat g O (0, i) (1, j) = 0 := inStrictB2L_off_comp_zero h hL.2.1 hCne
      have h10 : mgMat g O (1, i) (0, j) = 0 := inStrictB2L_off_comp_zero h hL.2.2 hCne
      have hS0 : Sg g O i j = 0 := inStrictB2L_off_comp_zero h hL.1 hCne
      refine ⟨O, fun hD0 => hSBne ?_⟩
      ext a b
      have hSum : gBlk (mgMat g O) 0 0 i j + gBlk (mgMat g O) 1 1 i j = 0 := by
        simp only [Sg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hS0
        exact (mul_eq_zero.mp hS0).resolve_left (by norm_num)
      have hDiff : gBlk (mgMat g O) 0 0 i j - gBlk (mgMat g O) 1 1 i j = 0 := by
        simp only [Δg, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hD0
        exact (mul_eq_zero.mp hD0).resolve_left (by norm_num)
      rcases qubit_eq_zero_or_one a with rfl | rfl <;> rcases qubit_eq_zero_or_one b with rfl | rfl
      · change gBlk (mgMat g O) 0 0 i j = 0; linear_combination (hSum + hDiff) / 2
      · exact h01
      · exact h10
      · change gBlk (mgMat g O) 1 1 i j = 0; linear_combination (hSum - hDiff) / 2
    obtain ⟨O', hO'⟩ := hDeltaNe
    obtain ⟨sA, sB, oA, oB, α, β, hsNe, hoNe, hαSupp, hβSupp, hαOrd, hβOrd, hαNorm, hβNorm,
      hαMap, hβMap, hInnerNe⟩ :=
      (c4_lemma_Z2_Z3_component_pair ctx h hR00 hR11 g hg hgL hgR C₁ C₂ hCne).2
        ⟨O', i, j, rfl, rfl, hO'⟩
    -- Helper: kill whenever one side `(C_a, o_a, α_a)` is NOT a same-order edge!
    have hKillSide (s1 s2 o1 o2 : Qubit) (hs12 : s1 ≠ s2) (ho12 : o1 ≠ o2)
        (Ca Cb : GraphComp h.H h.hermitian) (hCab : Ca ≠ Cb)
        (α1 β1 : Bus B → ℂ)
        (hα1S : ∀ m, compOf h.H h.hermitian m ≠ Ca → α1 m = 0)
        (hβ1S : ∀ m, compOf h.H h.hermitian m ≠ Cb → β1 m = 0)
        (hα1O : ∀ m, m.1 ≠ o1 → α1 m = 0)
        (hβ1O : ∀ m, m.1 ≠ o2 → β1 m = 0)
        (hα1N : ∑ m, star (α1 m) * α1 m = 1)
        (hα1M : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 →
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α1 x.2 else 0)) (r, m) = 0)
        (hInNe : (∑ m : Bus B, star ((gBlk g s1 0 *ᵥ α1) m) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0)
        (hNotEdge : ¬ ∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ r.1 = o1 ∧ s.1 = o1 ∧
          compSet h.H h.hermitian Ca = {r, s}) : False := by
      obtain ⟨u₁, hu₁C, hu₁O, hu₁ne, hu₁Only⟩ := hSingleVertex Ca o1 α1 hα1S hα1O hα1N hNotEdge
      have hMapU1 (c r : Qubit) (m : Bus B) (hr : r ≠ s1) : g (r, m) (c, u₁) = 0 := by
        have h1 := hα1M c r m hr
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c] at h1
        · rw [Finset.sum_eq_single u₁] at h1
          · simpa using (mul_eq_zero.mp (by simpa using h1)).resolve_right hu₁ne
          · intro l _ hl; simp [hu₁Only l hl]
          · intro h; exact (h (Finset.mem_univ u₁)).elim
        · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
        · intro h; exact (h (Finset.mem_univ c)).elim
      -- Since `∑ m, star (p 0 m) * (gBlk g s2 0 *ᵥ β1) m ≠ 0`, pick `w₀` in `supp(β1)` and `k₀ ∈ {0, 1}` with nonzero overlap!
      have hExW : ∃ w₀ : Bus B, β1 w₀ ≠ 0 ∧
          (∑ m : Bus B, star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁)) ≠ 0 := by
        by_contra hAll; push_neg at hAll
        apply hInNe
        have hEq : ∑ m : Bus B, star ((gBlk g s1 0 *ᵥ α1) m) * (gBlk g s2 0 *ᵥ β1) m =
            star (α1 u₁) * ∑ w : Bus B, β1 w *
              star (∑ m : Bus B, star (g (s2, m) (0, w)) * g (s1, m) (0, u₁)) := by
          have hpU (m : Bus B) : (gBlk g s1 0 *ᵥ α1) m = g (s1, m) (0, u₁) * α1 u₁ := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₁]
            · simp [gBlk]
            · intro l _ hl; simp [hu₁Only l hl]
            · intro h; exact (h (Finset.mem_univ u₁)).elim
          simp_rw [hpU, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hEq, Finset.sum_eq_zero fun w _ => by
          by_cases hbw : β1 w = 0
          · simp [hbw]
          · rw [hAll w hbw, star_zero, mul_zero], mul_zero]
      obtain ⟨w₀, hw₀ne, hSumNe⟩ := hExW
      have hw₀C : compOf h.H h.hermitian w₀ = Cb := by by_contra hne; exact hw₀ne (hβ1S w₀ hne)
      have hw₀Out : compOf h.H h.hermitian w₀ ≠ compOf h.H h.hermitian u₁ := by
        rw [hw₀C, hu₁C]; exact hCab.symm
      have hw₀Ord : w₀.1 ≠ u₁.1 := by
        have hwO : w₀.1 = o2 := by by_contra hne; exact hw₀ne (hβ1O w₀ hne)
        rw [hwO, hu₁O]; exact ho12.symm
      have hSplit :
          (∑ m : Bus B, if m.1 = 0 then star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁) else 0) +
          (∑ m : Bus B, if m.1 = 1 then star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁) else 0) =
          ∑ m : Bus B, star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases qubit_eq_zero_or_one m.1 with hm | hm <;> simp [hm]
      have hExK : ∃ k₀ : Qubit,
          (∑ m : Bus B, if m.1 = k₀ then star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁) else 0) ≠ 0 := by
        by_contra h0; push_neg at h0
        rw [h0 0, h0 1, add_zero] at hSplit; exact hSumNe hSplit.symm
      obtain ⟨k₀, hk₀ne⟩ := hExK
      -- Apply Step 2A on `(u₁, w₀)` at order `k₀` to get `c₀ ≠ 0`:
      let eU : Bus B → ℂ := fun m => if m = u₁ then 1 else 0
      let eW : Bus B → ℂ := fun m => if m = w₀ then 1 else 0
      have heU_S : ∀ m, compOf h.H h.hermitian m ≠ Ca → eU m = 0 := fun m hm => by
        have : m ≠ u₁ := by rintro rfl; exact hm hu₁C
        simp [eU, this]
      have heW_S : ∀ m, compOf h.H h.hermitian m = Ca → eW m = 0 := fun m hm => by
        have : m ≠ w₀ := by rintro rfl; exact hw₀Out (hm.trans hu₁C.symm)
        simp [eW, this]
      have heU_M : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 →
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then eU x.2 else 0)) (r, m) = 0 := by
        intro c r m hr
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single u₁]
          · simp [eU, hMapU1 c r m hr]
          · intro l _ hl; simp [eU, hl]
          · intro h; exact (h (Finset.mem_univ u₁)).elim
        · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
        · intro h; exact (h (Finset.mem_univ c)).elim
      obtain ⟨c₀, hc₀Eq⟩ := (c4_D_mul_g_order_Z ctx h hR00 hP01 g hg hgL s1 s2 hs12 Ca eU eW heU_S heW_S heU_M k₀).2
      have hOv (d c : Qubit) :
          (∑ m : Bus B, if m.1 = k₀ then star (g (s2, m) (d, w₀)) * g (s1, m) (c, u₁) else 0) =
          c₀ * pauliZ d c := by
        have h1 := congrFun (congrFun hc₀Eq d) c
        simp only [Matrix.smul_apply, smul_eq_mul] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm
        · have hp : (gBlk g s1 c *ᵥ eU) m = g (s1, m) (c, u₁) := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₁]
            · simp [gBlk, eU]
            · intro l _ hl; simp [eU, hl]
            · intro h; exact (h (Finset.mem_univ u₁)).elim
          have hq : (gBlk g s2 d *ᵥ eW) m = g (s2, m) (d, w₀) := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w₀]
            · simp [gBlk, eW]
            · intro l _ hl; simp [eW, hl]
            · intro h; exact (h (Finset.mem_univ w₀)).elim
          rw [hp, hq]
        · rfl
      have hc₀Ne : c₀ ≠ 0 := fun h0 => hk₀ne (by simpa [h0, pauliZ] using hOv 0 0)
      exact c4_zeroCrossOff_basis_vertex_false ctx h hR00 hR11 hP01 g hg hgL hgR s1 s2 hs12
        u₁ hMapU1 w₀ hw₀Out hw₀Ord k₀ c₀ hc₀Ne hOv
    -- By `hNoPair`, at least ONE of `(C₁, oA)` or `(C₂, oB)` is NOT a same-order edge!
    by_cases hE1 : ∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ r.1 = oA ∧ s.1 = oA ∧
        compSet h.H h.hermitian C₁ = {r, s}
    · obtain ⟨u₁, v₁, huv1, hHuv1, hu1o, hv1o, _⟩ := hE1
      have hNotE2 : ¬ ∃ r s : Bus B, r ≠ s ∧ h.H r s ≠ 0 ∧ r.1 = oB ∧ s.1 = oB ∧
          compSet h.H h.hermitian C₂ = {r, s} := by
        rintro ⟨u₂, v₂, huv2, hHuv2, hu2o, hv2o, _⟩
        exact hNoPair ⟨u₁, v₁, u₂, v₂, huv1, hHuv1, hu1o.trans hv1o.symm,
          huv2, hHuv2, hu2o.trans hv2o.symm, by rw [hu1o, hu2o]; exact hoNe⟩
      have hInnerSwapped : (∑ m : Bus B, star ((gBlk g sB 0 *ᵥ β) m) * (gBlk g sA 0 *ᵥ α) m) ≠ 0 := by
        intro h0; apply hInnerNe
        have h1 := congrArg star h0
        simpa [star_sum, star_mul', star_star, mul_comm] using h1
      exact hKillSide sB sA oB oA hsNe.symm hoNe.symm C₂ C₁ hCne.symm β α
        hβSupp hαSupp hβOrd hαOrd hβNorm hβMap hInnerSwapped hNotE2
    · exact hKillSide sA sB oA oB hsNe hoNe C₁ C₂ hCne α β
        hαSupp hβSupp hαOrd hβOrd hαNorm hαMap hInnerNe hE1

end Section2ZeroCrossOff

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
