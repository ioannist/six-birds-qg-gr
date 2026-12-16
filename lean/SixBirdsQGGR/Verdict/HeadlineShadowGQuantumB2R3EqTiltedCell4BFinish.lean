import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose

/-!
# `V2.V.ROWS.Q.3.EQ_TILTED` — Unconditional `C4B_REGIME3_ADV_EDGE2_16` Closure (`ZeroCrossOff` & `3 → 2` Partition Shrink)

Strictly additive child module importing already-compiled, independently verified
`HeadlineShadowGQuantumB2R3EqTiltedCell4BClose` (ZERO edits to any frozen file).

## Main Results
1. **Uniform `ZeroCrossOff` (`c4b_zeroCrossOff_uniform`)**:
   Under `¬ ClockP00 ctx`, `¬ ClockP11 ctx`, `ClockP01 ctx`, EVERY Alice gate `g` with
   `localLiftA g ∈ ctx.G` satisfies `ZeroCrossOff g` across arbitrary `|B|`, arbitrary `edgeCount`,
   arbitrary `EquatorialTiltedMatchingContext ctx`, and arbitrary `C4` clocks `LA, LB`.
2. **`SixBirdsQGGR.Verdict.eq_tilted_cell4b_close`**:
   Unconditional whole-cell closure of `EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h` (exact `hC4B`
   callback of frozen `eq_tilted_edge_regime_4cell_partition`, zero unpaid callbacks).
3. **`SixBirdsQGGR.Verdict.eq_tilted_v2_2cells_remaining`**:
   Direct return wiring `eq_tilted_cell4b_close` into `eq_tilted_v2_3cells_c4a_paid`, shrinking
   `EQ_TILTED_EDGE_REGIME_4CELL_V2` from `3` to `2` open cells (`[C2_REGIME2_V2, C3_REGIME4_V2]`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB1 HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3G16AndLe2 HeadlineShadowGQuantumB2R3Le2Close
open HeadlineShadowGQuantumB2R3Le2Master HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2R3EqMatchCloseAll HeadlineShadowGQuantumB2R3EqMatchComplete
open HeadlineShadowGQuantumB2R3EqMatchFinal HeadlineShadowGQuantumB2R3EqMatchFinish
open HeadlineShadowGQuantumB2R3EqTiltedSignedOrbit
open HeadlineShadowGQuantumB2R3EqTiltedOrderProjClose
open HeadlineShadowGQuantumB2R3EqTiltedTemporalCapture
open HeadlineShadowGQuantumB2R3EqTiltedLetterListClose
open HeadlineShadowGQuantumB2R3EqTiltedUniformOrbitClose
open HeadlineShadowGQuantumB2R3EqTiltedRegimeClose
open HeadlineShadowGQuantumB2R3EqTiltedFinitePartition
open HeadlineShadowGQuantumB2R3EqTiltedCell1Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open HeadlineShadowGQuantumB2R3EqTiltedCell4Finish
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

open private siteBlock from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Master
open private small_component_vertices from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2
open private mgMat Sg Δg c4_S_M01_M10_in_strictB2L inStrictB2L_off_comp_zero from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4_LA1_eq_w_Z_LA0_Z c4_LA0_entries_ne_zero c4_UB_not_scalar c4_UB_det_one from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4_lemma_Z3_n_eq_pm_z c4_lemma_Z2_Z3_component_pair c4_D_mul_g_order_Z from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4_basis_vertex_proj_in_strictB2L c4_rank2_proj_inStrictB2L_decomp from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4_basis_vertex_same_comp_false c4_zeroCrossOff_basis_vertex_false from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4Close
open private c4b_psd_nonneg c4b_psd_mulVec_eq_zero c4b_m2_mul_ker_rank1 from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BClose

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Bus (B : Type) := Qubit × B
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)
private abbrev Gate (M : Type) := CMatrix (Path × M) (Path × M)

private lemma q_eq (a : Qubit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext a b
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
    simp [Matrix.mul_apply, pauliZ, Fin.sum_univ_two]

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.ofReal_re _

private lemma mul_star_self_re (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [Complex.star_def, Complex.mul_conj]; exact Complex.ofReal_re _

/-! ## Section 1: Reduced States `ρ_A`, `ρ_B`, Slice Maps, and Exact `SU(2)` Clock Decomposition -/

section Section1SlicesAndSU2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Slice map `O_B ↦ Tr_B(ω (I_A ⊗ O_B))` on `QMat`. -/
private def slA (ctx : QuantumContext B) (OB : QMat) : QMat :=
  fun a b => ∑ y1 : Qubit, ∑ y2 : Qubit, ctx.ω.matrix (a, y1) (b, y2) * OB y2 y1

/-- Slice map `O_A ↦ Tr_A(ω (O_A ⊗ I_B))` on `QMat`. -/
private def slB (ctx : QuantumContext B) (OA : QMat) : QMat :=
  fun b1 b2 => ∑ a1 : Qubit, ∑ a2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) * OA a2 a1

private def rhoA (ctx : QuantumContext B) : QMat := slA ctx 1
private def rhoB (ctx : QuantumContext B) : QMat := slB ctx 1

private lemma slA_mem_sliceSubspaceA (ctx : QuantumContext B) (OB : QMat) :
    slA ctx OB ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
  ⟨OB, rfl⟩

private lemma slB_mem_sliceSubspaceB (ctx : QuantumContext B) (OA : QMat) :
    slB ctx OA ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix := by
  refine ⟨OA, ?_⟩
  ext b1 b2
  change ∑ a1 : Qubit, ∑ a2 : Qubit, ctx.swap.ω.matrix (b1, a1) (b2, a2) * OA a2 a1 =
    ∑ a1 : Qubit, ∑ a2 : Qubit, ctx.ω.matrix (a1, b1) (a2, b2) * OA a2 a1
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  have hSwap : ctx.swap.ω.matrix (b1, a1) (b2, a2) = ctx.ω.matrix (a1, b1) (a2, b2) := by
    simp [QuantumContext.swap, Density.reindex]
  rw [hSwap]

private lemma slA_diag_eq (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) (OB : QMat) :
    slA ctx OB 0 0 = slA ctx OB 1 1 :=
  (h.sliceA (slA ctx OB)).mp (slA_mem_sliceSubspaceA ctx OB)

private lemma slB_diag_rel (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) (OA : QMat) :
    slB ctx OA 0 0 + (h.lamB : ℂ) * slB ctx OA 1 1 = 0 :=
  (h.sliceB (slB ctx OA)).mp (slB_mem_sliceSubspaceB ctx OA)

private lemma slA_trace_eq (ctx : QuantumContext B) (OB : QMat) :
    (slA ctx OB).trace = (rhoB ctx * OB).trace := by
  simp only [Matrix.trace, Matrix.diag, slA, rhoB, slB, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero,
    add_zero, zero_add]
  ring

private lemma slA_herm (ctx : QuantumContext B) (OB : QMat) (hH : OBᴴ = OB) :
    (slA ctx OB)ᴴ = slA ctx OB := by
  have hωH : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.1.eq
  ext a b
  simp only [Matrix.conjTranspose_apply, slA, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
  have h1 : star (ctx.ω.matrix (b, y2) (a, y1)) = ctx.ω.matrix (a, y1) (b, y2) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hωH (a, y1)) (b, y2)
  have h2 : star (OB y1 y2) = OB y2 y1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH y2) y1
  rw [h1, h2]

private lemma slB_herm (ctx : QuantumContext B) (OA : QMat) (hH : OAᴴ = OA) :
    (slB ctx OA)ᴴ = slB ctx OA := by
  have hωH : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.1.eq
  ext b1 b2
  simp only [Matrix.conjTranspose_apply, slB, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  have h1 : star (ctx.ω.matrix (a2, b2) (a1, b1)) = ctx.ω.matrix (a1, b1) (a2, b2) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hωH (a1, b1)) (a2, b2)
  have h2 : star (OA a1 a2) = OA a2 a1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH a2) a1
  rw [h1, h2]

private lemma rhoA_herm (ctx : QuantumContext B) : (rhoA ctx)ᴴ = rhoA ctx :=
  slA_herm ctx 1 Matrix.conjTranspose_one

private lemma rhoB_herm (ctx : QuantumContext B) : (rhoB ctx)ᴴ = rhoB ctx :=
  slB_herm ctx 1 Matrix.conjTranspose_one

private lemma rhoA_trace (ctx : QuantumContext B) : (rhoA ctx).trace = 1 := by
  have hTr := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two] at hTr
  simpa [Matrix.trace, Matrix.diag, rhoA, slA, Matrix.one_apply, Fin.sum_univ_two] using hTr

private lemma rhoB_trace (ctx : QuantumContext B) : (rhoB ctx).trace = 1 := by
  have hTr := ctx.ω.trace_one
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two] at hTr
  simp only [Matrix.trace, Matrix.diag, rhoB, slB, Matrix.one_apply, Fin.sum_univ_two,
    ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero, add_zero, zero_add]
  linear_combination hTr

private lemma rhoA_diag (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) (a : Qubit) :
    rhoA ctx a a = 1 / 2 := by
  have hEq : rhoA ctx 0 0 = rhoA ctx 1 1 := slA_diag_eq ctx h 1
  have hTr : rhoA ctx 0 0 + rhoA ctx 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using rhoA_trace ctx
  rcases q_eq a with rfl | rfl
  · linear_combination (1 / 2 : ℂ) * hTr + (1 / 2 : ℂ) * hEq
  · linear_combination (1 / 2 : ℂ) * hTr - (1 / 2 : ℂ) * hEq

private lemma rhoA_pos_def (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (v : Qubit → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (rhoA ctx *ᵥ v)).re := by
  have hQuad (b : Qubit) :
      let w : Path → ℂ := fun p => if p.2 = b then v p.1 else 0
      star w ⬝ᵥ (ctx.ω.matrix *ᵥ w) =
      ∑ a1 : Qubit, ∑ a2 : Qubit, star (v a1) * ctx.ω.matrix (a1, b) (a2, b) * v a2 := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, w]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]; ring
      · intro b2 _ hb2; simp [hb2]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro b1 _ hb1; exact Finset.sum_eq_zero fun a1 _ => by simp [hb1]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  have hSum : star v ⬝ᵥ (rhoA ctx *ᵥ v) =
      (star (fun p : Path => if p.2 = 0 then v p.1 else 0) ⬝ᵥ
        (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 0 then v p.1 else 0))) +
      (star (fun p : Path => if p.2 = 1 then v p.1 else 0) ⬝ᵥ
        (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 1 then v p.1 else 0))) := by
    rw [hQuad 0, hQuad 1]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, rhoA, slA, Matrix.one_apply,
      Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm,
      mul_one, mul_zero, add_zero, zero_add]
    ring
  have hNN0 := c4b_psd_nonneg ctx (fun p : Path => if p.2 = 0 then v p.1 else 0)
  have hNN1 := c4b_psd_nonneg ctx (fun p : Path => if p.2 = 1 then v p.1 else 0)
  have hRe0 : 0 ≤ (star (fun p : Path => if p.2 = 0 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 0 then v p.1 else 0))).re := (Complex.le_def.mp hNN0).1
  have hRe1 : 0 ≤ (star (fun p : Path => if p.2 = 1 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 1 then v p.1 else 0))).re := (Complex.le_def.mp hNN1).1
  have hIm0 : (star (fun p : Path => if p.2 = 0 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 0 then v p.1 else 0))).im = 0 := (Complex.le_def.mp hNN0).2.symm
  have hIm1 : (star (fun p : Path => if p.2 = 1 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 1 then v p.1 else 0))).im = 0 := (Complex.le_def.mp hNN1).2.symm
  by_contra hLe
  push_neg at hLe
  rw [hSum, Complex.add_re] at hLe
  have hR0 : (star (fun p : Path => if p.2 = 0 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 0 then v p.1 else 0))).re = 0 := by linarith
  have hR1 : (star (fun p : Path => if p.2 = 1 then v p.1 else 0) ⬝ᵥ
      (ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 1 then v p.1 else 0))).re = 0 := by linarith
  have hZ0 : ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 0 then v p.1 else 0) = 0 :=
    c4b_psd_mulVec_eq_zero ctx _ (Complex.ext hR0 hIm0)
  have hZ1 : ctx.ω.matrix *ᵥ (fun p : Path => if p.2 = 1 then v p.1 else 0) = 0 :=
    c4b_psd_mulVec_eq_zero ctx _ (Complex.ext hR1 hIm1)
  -- Then `Y *ᵥ v = 0` for every `Y ∈ sliceSubspaceA`, including `Y = 1`!
  have hOneMem : (1 : QMat) ∈ sliceSubspaceA_r3 ctx.ω.matrix := (h.sliceA 1).mpr rfl
  obtain ⟨OB, hOB⟩ := hOneMem
  have hv0 : (1 : QMat) *ᵥ v = 0 := by
    rw [← hOB]
    ext a
    change ∑ c : Qubit, sliceA_r3 ctx.ω.matrix OB a c * v c = 0
    have hEntry (b : Qubit) : ∑ c : Qubit, ctx.ω.matrix (a, b) (c, 0) * v c = 0 := by
      have h1 := congrFun hZ0 (a, b)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h1
      rw [Finset.sum_comm, Finset.sum_eq_single (0 : Qubit)] at h1
      · simpa using h1
      · intro b2 _ hb2; exact Finset.sum_eq_zero fun c _ => by simp [hb2]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    have hEntry1 (b : Qubit) : ∑ c : Qubit, ctx.ω.matrix (a, b) (c, 1) * v c = 0 := by
      have h1 := congrFun hZ1 (a, b)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h1
      rw [Finset.sum_comm, Finset.sum_eq_single (1 : Qubit)] at h1
      · simpa using h1
      · intro b2 _ hb2; exact Finset.sum_eq_zero fun c _ => by simp [hb2]
      · intro h0; exact (h0 (Finset.mem_univ 1)).elim
    simp only [sliceA_r3, Fin.sum_univ_two] at hEntry hEntry1 ⊢
    linear_combination OB 0 0 * hEntry 0 + OB 1 0 * hEntry1 0 + OB 0 1 * hEntry 1 + OB 1 1 * hEntry1 1
  rw [Matrix.one_mulVec] at hv0
  exact hv hv0

private lemma omega_01_ne_zero (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    ∃ b1 b2 : Qubit, ctx.ω.matrix (0, b1) (1, b2) ≠ 0 := by
  have hMem : Matrix.single (0 : Qubit) (1 : Qubit) (1 : ℂ) ∈ sliceSubspaceA_r3 ctx.ω.matrix :=
    (h.sliceA _).mpr (by simp)
  obtain ⟨OB, hOB⟩ := hMem
  by_contra h0
  push_neg at h0
  have h1 : sliceA_r3 ctx.ω.matrix OB 0 1 = 1 := by
    have := congrFun (congrFun hOB 0) 1
    simpa [Matrix.single_apply] using this
  have h2 : sliceA_r3 ctx.ω.matrix OB 0 1 = 0 := by
    simp [sliceA_r3, h0]
  exact zero_ne_one (h2.symm.trans h1)

private lemma slB_eq_zero_iff (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) (OA : QMat) :
    slB ctx OA = 0 ↔ ∃ c : ℂ, OA = c • pauliZ := by
  constructor
  · intro h0
    have hTr (Y : QMat) (hY : Y 0 0 = Y 1 1) : (OA * Y).trace = 0 := by
      obtain ⟨OB, hOB⟩ := (h.sliceA Y).mpr hY
      have hEq : (OA * Y).trace = (slB ctx OA * OB).trace := by
        rw [← hOB]
        change (OA * sliceA_r3 ctx.ω.matrix OB).trace = (slB ctx OA * OB).trace
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sliceA_r3, slB, Fin.sum_univ_two]
        ring
      rw [hEq, h0, Matrix.zero_mul, Matrix.trace_zero]
    have h10 : OA 1 0 = 0 := by
      have := hTr (Matrix.single 0 1 1) (by simp)
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
    have h01 : OA 0 1 = 0 := by
      have := hTr (Matrix.single 1 0 1) (by simp)
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] using this
    have h0011 : OA 0 0 + OA 1 1 = 0 := by
      have := hTr 1 (by simp)
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] using this
    refine ⟨OA 0 0, ?_⟩
    ext a b
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
    · simp [pauliZ]
    · simp [pauliZ, h01]
    · simp [pauliZ, h10]
    · have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
      simp only [Matrix.smul_apply, smul_eq_mul, hZ11, mul_neg, mul_one]
      linear_combination h0011
  · rintro ⟨c, rfl⟩
    ext b1 b2
    have hSl := slA_diag_eq ctx h (Matrix.single b2 b1 1)
    have hSl' : ctx.ω.matrix (0, b1) (0, b2) = ctx.ω.matrix (1, b1) (1, b2) := by
      have hEval (a : Qubit) : slA ctx (Matrix.single b2 b1 1) a a = ctx.ω.matrix (a, b1) (a, b2) := by
        simp only [slA]
        rw [Finset.sum_eq_single b1]
        · rw [Finset.sum_eq_single b2]
          · simp
          · intro y2 _ hy2; simp [hy2.symm]
          · intro hb2; exact (hb2 (Finset.mem_univ b2)).elim
        · intro y1 _ hy1; exact Finset.sum_eq_zero fun y2 _ => by simp [hy1.symm]
        · intro hb1; exact (hb1 (Finset.mem_univ b1)).elim
      simpa [hEval 0, hEval 1] using hSl
    have hZ00 : pauliZ 0 0 = 1 := by simp [pauliZ]
    have hZ01 : pauliZ 0 1 = 0 := by simp [pauliZ]
    have hZ10 : pauliZ 1 0 = 0 := by simp [pauliZ]
    have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
    simp only [slB, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hZ00, hZ01, hZ10, hZ11,
      mul_zero, add_zero, zero_add, mul_one, mul_neg, Matrix.zero_apply]
    linear_combination c * hSl'

private lemma rhoB_diag_ne (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx) :
    rhoB ctx 0 0 ≠ rhoB ctx 1 1 := by
  intro hEq
  have hRel := slB_diag_rel ctx h 1
  change rhoB ctx 0 0 + (h.lamB : ℂ) * rhoB ctx 1 1 = 0 at hRel
  have hTr : rhoB ctx 0 0 + rhoB ctx 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using rhoB_trace ctx
  have h11 : rhoB ctx 1 1 = 1 / 2 := by linear_combination (1 / 2 : ℂ) * hTr - (1 / 2 : ℂ) * hEq
  have hLam : (1 + h.lamB : ℝ) = 0 := by
    have hC : ((1 + h.lamB : ℝ) : ℂ) * (1 / 2 : ℂ) = 0 := by
      push_cast; linear_combination hRel - hEq + (1 + (h.lamB : ℂ)) * (h11.symm)
    have hC0 : ((1 + h.lamB : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hC).resolve_right (by norm_num)
    exact Complex.ofReal_eq_zero.mp hC0
  linarith [h.hloB]

/-- Pure `SU(2)` decomposition when `[U_B, ρ_B] = 0`:
`ρ_B = (1/2) I + δ H_B` and `U_B = c_0 I + i s_0 H_B` with `δ > 0`, `s_0 ≠ 0`, `H_Bᴴ = H_B`,
`H_B.trace = 0`, `H_B^2 = 1`, and `(slA ctx H_B) 0 0 = δ`! -/
private lemma c4b_UB_decomp (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (hComm : Commute ((ctx.LB 0)ᴴ * ctx.LB 1) (rhoB ctx)) :
    ∃ (HB : QMat) (δ c0 s0 : ℝ),
      0 < δ ∧ s0 ≠ 0 ∧ HBᴴ = HB ∧ HB.trace = 0 ∧ HB * HB = 1 ∧
      rhoB ctx = (1 / 2 : ℂ) • (1 : QMat) + (δ : ℂ) • HB ∧
      (ctx.LB 0)ᴴ * ctx.LB 1 = (c0 : ℂ) • (1 : QMat) + (Complex.I * (s0 : ℂ)) • HB ∧
      (ctx.LB 1)ᴴ * ctx.LB 0 = (c0 : ℂ) • (1 : QMat) - (Complex.I * (s0 : ℂ)) • HB ∧
      slA ctx HB 0 0 = (δ : ℂ) := by
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUB_L : UBᴴ * UB = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 1)ᴴ * ctx.LB 0 * ((ctx.LB 0)ᴴ * ctx.LB 1)
        = (ctx.LB 1)ᴴ * (ctx.LB 0 * (ctx.LB 0)ᴴ) * ctx.LB 1 := by noncomm_ring
      _ = (ctx.LB 1)ᴴ * 1 * ctx.LB 1 := by rw [(ctx.hLB_unit 0).2]
      _ = 1 := by rw [Matrix.mul_one]; exact (ctx.hLB_unit 1).1
  have hUB_det : UB.det = 1 := c4_UB_det_one ctx
  have hUB_nsc : ∀ c : ℂ, UB ≠ c • (1 : QMat) := c4_UB_not_scalar ctx
  -- Traceless Hermitian part `R0 := rhoB - (1/2) I ≠ 0`:
  let R0 : QMat := rhoB ctx - (1 / 2 : ℂ) • (1 : QMat)
  have hR0_herm : R0ᴴ = R0 := by
    simp only [R0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      rhoB_herm]
    congr 1; simp
  have hR0_tr : R0.trace = 0 := by
    simp only [R0, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, rhoB_trace]
    have h1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [h1]; ring
  have hR0_11 : R0 1 1 = -R0 0 0 := by
    have : R0 0 0 + R0 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hR0_tr
    linear_combination this
  have hR0_00_re : (R0 0 0).im = 0 := by
    have h1 := congrFun (congrFun hR0_herm 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1
    have := congrArg Complex.im h1; simp at this; linarith
  have hR0_10 : R0 1 0 = star (R0 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hR0_herm 1) 0).symm
  have hR0_00_ne : R0 0 0 ≠ 0 := by
    intro h0
    have h11 : R0 1 1 = 0 := by rw [hR0_11, h0, neg_zero]
    apply rhoB_diag_ne ctx h
    have e0 : rhoB ctx 0 0 - 1 / 2 = 0 := by simpa [R0] using h0
    have e1 : rhoB ctx 1 1 - 1 / 2 = 0 := by simpa [R0] using h11
    linear_combination e0 - e1
  let dsq : ℝ := Complex.normSq (R0 0 0) + Complex.normSq (R0 0 1)
  have hdsq_pos : 0 < dsq := add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hR0_00_ne) (Complex.normSq_nonneg _)
  let δ : ℝ := Real.sqrt dsq
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdsq_pos
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  have hR0_sq : R0 * R0 = ((dsq : ℝ) : ℂ) • (1 : QMat) := by
    have h00sq : R0 0 0 * R0 0 0 = (Complex.normSq (R0 0 0) : ℂ) := by
      have hst : star (R0 0 0) = R0 0 0 := Complex.ext rfl (by simp [hR0_00_re])
      calc R0 0 0 * R0 0 0 = R0 0 0 * star (R0 0 0) := by rw [hst]
        _ = (Complex.normSq (R0 0 0) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have h01sq : R0 0 1 * star (R0 0 1) = (Complex.normSq (R0 0 1) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    ext a b
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0_10, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one, dsq, Complex.ofReal_add]
      rw [h00sq, h01sq]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0_11, Matrix.smul_apply, Matrix.one_apply,
        Fin.zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0_11, hR0_10, Matrix.smul_apply, Matrix.one_apply,
        Fin.zero_ne_one.symm, ↓reduceIte, smul_eq_mul, mul_zero]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0_11, hR0_10, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one, dsq, Complex.ofReal_add]
      rw [mul_comm (star (R0 0 1)) (R0 0 1), h01sq]; linear_combination h00sq
  let HB : QMat := (δ⁻¹ : ℂ) • R0
  have hHB_herm : HBᴴ = HB := by
    simp only [HB, Matrix.conjTranspose_smul, hR0_herm]; congr 1
    simp
  have hHB_tr : HB.trace = 0 := by simp [HB, Matrix.trace_smul, hR0_tr]
  have hHB_sq : HB * HB = 1 := by
    simp only [HB, Matrix.smul_mul, Matrix.mul_smul, hR0_sq, smul_smul]
    have hInv : (δ⁻¹ : ℂ) * ((δ⁻¹ : ℂ) * (dsq : ℂ)) = 1 := by
      have hsq : (δ : ℂ) * (δ : ℂ) = (dsq : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hdsq_pos.le
      rw [← hsq]; field_simp [hδ_ne]
    rw [hInv, one_smul]
  have hRhoB_eq : rhoB ctx = (1 / 2 : ℂ) • (1 : QMat) + (δ : ℂ) • HB := by
    simp only [HB, smul_smul, R0]
    have hInv : (δ : ℂ) * (δ⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hδ_ne
    rw [hInv, one_smul]
    ext a b; simp
  -- SU(2) identity: `UBᴴ = [[UB 1 1, -UB 0 1], [-UB 1 0, UB 0 0]]`, so `UB + UBᴴ = UB.trace • 1`!
  have hUB_adj_inv : UBᴴ = Matrix.adjugate UB := by
    have h1 : UB * Matrix.adjugate UB = 1 := by rw [Matrix.mul_adjugate, hUB_det, one_smul]
    calc UBᴴ = UBᴴ * (UB * Matrix.adjugate UB) := by rw [h1, Matrix.mul_one]
      _ = (UBᴴ * UB) * Matrix.adjugate UB := (Matrix.mul_assoc UBᴴ UB (Matrix.adjugate UB)).symm
      _ = Matrix.adjugate UB := by rw [hUB_L, Matrix.one_mul]
  have hUB_sum : UB + UBᴴ = UB.trace • (1 : QMat) := by
    rw [hUB_adj_inv]
    ext a b
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
      (simp [Matrix.adjugate_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; try ring)
  have hUB_tr_re : UB.trace.im = 0 := by
    have hH : (UB + UBᴴ)ᴴ = UB + UBᴴ := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    rw [hUB_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at hH
    have h00 := congrFun (congrFun hH 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Complex.star_def] at h00
    have := congrArg Complex.im h00; simp at this; linarith
  let c0 : ℝ := (UB.trace / 2).re
  have hc0_eq : (c0 : ℂ) = UB.trace / 2 := by
    apply Complex.ext
    · rfl
    · simp [c0, Complex.div_ofNat_im, hUB_tr_re]
  let K0 : QMat := (-Complex.I) • (UB - (c0 : ℂ) • (1 : QMat))
  have hK0_herm : K0ᴴ = K0 := by
    have hSub : (UB - (c0 : ℂ) • (1 : QMat))ᴴ = -(UB - (c0 : ℂ) • (1 : QMat)) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
      have h1 : UBᴴ = (2 * (c0 : ℂ)) • (1 : QMat) - UB := by
        have h2c : (2 * (c0 : ℂ)) = UB.trace := by rw [hc0_eq]; ring
        rw [h2c]; exact eq_sub_of_add_eq' hUB_sum
      rw [h1]; ext a b; simp [smul_eq_mul]; ring
    simp only [K0, Matrix.conjTranspose_smul, hSub, smul_neg, Complex.star_def]
    simp [neg_smul]
  have hK0_tr : K0.trace = 0 := by
    simp only [K0, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
    have h1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
    rw [h1, hc0_eq]; ring
  have hK0_comm : Commute K0 HB := by
    have hUR0 : Commute UB R0 := by
      change UB * (rhoB ctx - (1 / 2 : ℂ) • 1) = (rhoB ctx - (1 / 2 : ℂ) • 1) * UB
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hComm.eq]
    have hUHB : Commute UB HB := by
      change UB * ((δ⁻¹ : ℂ) • R0) = ((δ⁻¹ : ℂ) • R0) * UB
      rw [Matrix.mul_smul, Matrix.smul_mul, hUR0.eq]
    show K0 * HB = HB * K0
    calc K0 * HB = (-Complex.I) • ((UB - (c0 : ℂ) • 1) * HB) := Matrix.smul_mul (-Complex.I) _ HB
      _ = (-Complex.I) • (UB * HB - (c0 : ℂ) • HB) := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (-Complex.I) • (HB * UB - (c0 : ℂ) • HB) := by rw [hUHB.eq]
      _ = (-Complex.I) • (HB * (UB - (c0 : ℂ) • 1)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = HB * K0 := (Matrix.mul_smul HB (-Complex.I) _).symm
  -- Elementary 2×2 traceless anti-commutator identity: `K0 * HB + HB * K0 = (K0 * HB).trace • 1`!
  have hAnti : K0 * HB + HB * K0 = (K0 * HB).trace • (1 : QMat) := by
    have hK11 : K0 1 1 = -K0 0 0 := by
      have : K0 0 0 + K0 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hK0_tr
      linear_combination this
    have hH11 : HB 1 1 = -HB 0 0 := by
      have : HB 0 0 + HB 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hHB_tr
      linear_combination this
    ext a b
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two, hK11, hH11] <;> ring
  have hK0_eq : K0 = ((K0 * HB).trace / 2) • HB := by
    have h1 : (2 : ℂ) • (K0 * HB) = (K0 * HB).trace • (1 : QMat) := by
      rw [← hAnti, hK0_comm.eq]; ext a b; simp [smul_eq_mul]; ring
    let tKH : ℂ := (K0 * HB).trace / 2
    have h2 : K0 * HB = tKH • (1 : QMat) := by
      have := congrArg ((1 / 2 : ℂ) • ·) h1
      simpa [tKH, smul_smul, div_eq_mul_inv, mul_comm] using this
    calc K0 = K0 * (HB * HB) := by rw [hHB_sq, Matrix.mul_one]
      _ = (K0 * HB) * HB := (Matrix.mul_assoc K0 HB HB).symm
      _ = (tKH • (1 : QMat)) * HB := by rw [h2]
      _ = tKH • HB := by rw [Matrix.smul_mul, Matrix.one_mul]
  let s0 : ℝ := ((K0 * HB).trace / 2).re
  have hs0_im : ((K0 * HB).trace / 2).im = 0 := by
    have hKH_herm : (K0 * HB)ᴴ = K0 * HB := by
      rw [Matrix.conjTranspose_mul, hHB_herm, hK0_herm, hK0_comm.eq]
    have h00 := congrFun (congrFun hKH_herm 0) 0
    have h11 := congrFun (congrFun hKH_herm 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h00 h11
    have i0 := congrArg Complex.im h00; have i1 := congrArg Complex.im h11
    simp only [Complex.conj_im] at i0 i1
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.div_ofNat_im, Complex.add_im]
    linarith
  have hs0_eq : (s0 : ℂ) = (K0 * HB).trace / 2 := Complex.ext rfl (by simp [s0, hs0_im])
  have hUB_form : UB = (c0 : ℂ) • (1 : QMat) + (Complex.I * (s0 : ℂ)) • HB := by
    have h1 : UB - (c0 : ℂ) • (1 : QMat) = Complex.I • K0 := by
      simp only [K0, smul_smul]; rw [mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hK0_eq, ← hs0_eq, smul_smul] at h1
    exact eq_add_of_sub_eq' (by simpa [add_comm] using h1)
  have hs0_ne : s0 ≠ 0 := by
    intro h0
    apply hUB_nsc (c0 : ℂ)
    rw [hUB_form, h0]; simp
  have hUBH_form : (ctx.LB 1)ᴴ * ctx.LB 0 = (c0 : ℂ) • (1 : QMat) - (Complex.I * (s0 : ℂ)) • HB := by
    have hAdj : UBᴴ = (ctx.LB 1)ᴴ * ctx.LB 0 := by
      simp [UB, Matrix.conjTranspose_mul]
    rw [← hAdj, hUB_form, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHB_herm]
    simp [sub_eq_add_neg, neg_smul]
  have hSlA_HB : slA ctx HB 0 0 = (δ : ℂ) := by
    have hTr1 : (slA ctx HB).trace = (rhoB ctx * HB).trace := slA_trace_eq ctx HB
    have hEq := slA_diag_eq ctx h HB
    have hTr2 : (slA ctx HB).trace = 2 * slA ctx HB 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; linear_combination -hEq
    have hTr3 : (rhoB ctx * HB).trace = 2 * (δ : ℂ) := by
      have hMul : rhoB ctx * HB = (1 / 2 : ℂ) • HB + (δ : ℂ) • (1 : QMat) := by
        rw [hRhoB_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hHB_sq]
      rw [hMul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hR0_tr]
      have h1 : (1 : QMat).trace = 2 := by simp [Matrix.trace]
      simp [h1]; ring
    linear_combination (1 / 2 : ℂ) * (hTr1.trans hTr3) - (1 / 2 : ℂ) * hTr2
  exact ⟨HB, δ, c0, s0, hδ_pos, hs0_ne, hHB_herm, hHB_tr, hHB_sq, hRhoB_eq, hUB_form, hUBH_form, hSlA_HB⟩

end Section1SlicesAndSU2

/-! ## Section 2: Single-Edge Normal Form, Order-Projection Matrices, and `g_0 ∈ {0, 1}` Elimination -/

section Section2EdgeNormalForm

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma qubit_ne_eq {a b c : Qubit} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;> rcases q_eq c with rfl | rfl <;>
    first | rfl | exact (hab rfl).elim | exact (hca rfl).elim

private lemma star_mulVec_dot {α : Type*} [Fintype α] (M : CMatrix α α) (v w : α → ℂ) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma star_mulVec_unit_dot {α : Type*} [Fintype α] [DecidableEq α] (M : CMatrix α α)
    (hU : Mᴴ * M = 1) (v w : α → ℂ) : star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec_dot, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma star_adj_mulVec_unit_dot {α : Type*} [Fintype α] [DecidableEq α] (M : CMatrix α α)
    (hU : M * Mᴴ = 1) (v w : α → ℂ) : star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec_dot, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private structure EdgeData (ctx : QuantumContext B) (h : EquatorialTiltedMatchingContext ctx)
    (g : SiteGate B) where
  sA : Qubit
  sB : Qubit
  hsNe : sA ≠ sB
  oA : Qubit
  C : GraphComp h.H h.hermitian
  u : Bus B
  v : Bus B
  huv : u ≠ v
  huC : compOf h.H h.hermitian u = C
  hvC : compOf h.H h.hermitian v = C
  hOnly : ∀ m, compOf h.H h.hermitian m = C → m = u ∨ m = v
  huOrd : u.1 = oA
  hvOrd : v.1 = oA
  cu : ℝ
  su : ℝ
  hcu : cu ≠ 0
  hsu : su ≠ 0
  hcs : cu ^ 2 + su ^ 2 = 1
  e1 : ℂ
  he1 : star e1 * e1 = 1
  α : Bus B → ℂ
  αp : Bus B → ℂ
  hα_def : ∀ m, α m = if m = u then (cu : ℂ) else if m = v then (su : ℂ) * e1 else 0
  hαp_def : ∀ m, αp m = if m = u then -(su : ℂ) else if m = v then (cu : ℂ) * e1 else 0
  hαMap : ∀ (c r : Qubit) (m : Bus B), r ≠ sA →
    (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0
  hrB_ne : ∃ (c : Qubit) (m : Bus B), (gBlk g sB c *ᵥ αp) m ≠ 0
  hXanti_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T (fun x y => α x * star (αp y) - αp x * star (α y))

private def EdgeData.p {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (c : Qubit) : Bus B → ℂ :=
  gBlk g E.sA c *ᵥ E.α

private def EdgeData.rA {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (c : Qubit) : Bus B → ℂ :=
  gBlk g E.sA c *ᵥ E.αp

private def EdgeData.rB {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (c : Qubit) : Bus B → ℂ :=
  gBlk g E.sB c *ᵥ E.αp

private lemma EdgeData.α_supp {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (m : Bus B) (hm : compOf h.H h.hermitian m ≠ E.C) :
    E.α m = 0 := by
  rw [E.hα_def]
  have h1 : m ≠ E.u := fun e => hm (e ▸ E.huC)
  have h2 : m ≠ E.v := fun e => hm (e ▸ E.hvC)
  simp [h1, h2]

private lemma EdgeData.αp_supp {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (m : Bus B) (hm : compOf h.H h.hermitian m ≠ E.C) :
    E.αp m = 0 := by
  rw [E.hαp_def]
  have h1 : m ≠ E.u := fun e => hm (e ▸ E.huC)
  have h2 : m ≠ E.v := fun e => hm (e ▸ E.hvC)
  simp [h1, h2]

private lemma EdgeData.α_ord {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (m : Bus B) (hm : m.1 ≠ E.oA) :
    E.α m = 0 := by
  rw [E.hα_def]
  have h1 : m ≠ E.u := fun e => hm (e ▸ E.huOrd)
  have h2 : m ≠ E.v := fun e => hm (e ▸ E.hvOrd)
  simp [h1, h2]

private lemma EdgeData.αp_ord {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (m : Bus B) (hm : m.1 ≠ E.oA) :
    E.αp m = 0 := by
  rw [E.hαp_def]
  have h1 : m ≠ E.u := fun e => hm (e ▸ E.huOrd)
  have h2 : m ≠ E.v := fun e => hm (e ▸ E.hvOrd)
  simp [h1, h2]

private lemma EdgeData.sum_C {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (f : Bus B → ℂ)
    (hf : ∀ m, m ≠ E.u → m ≠ E.v → f m = 0) :
    ∑ m : Bus B, f m = f E.u + f E.v := by
  rw [← Finset.sum_subset (Finset.subset_univ ({E.u, E.v} : Finset (Bus B)))]
  · exact Finset.sum_pair E.huv
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hf m hm.1 hm.2

private lemma EdgeData.α_norm {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) :
    ∑ m : Bus B, star (E.α m) * E.α m = 1 := by
  rw [E.sum_C _ (fun m h1 h2 => by simp [E.hα_def, h1, h2])]
  simp only [E.hα_def, ↓reduceIte, E.huv.symm, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hcsC : ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) = 1 := by exact_mod_cast E.hcs
  have he1' : (starRingEnd ℂ) E.e1 * E.e1 = 1 := E.he1
  linear_combination hcsC + (E.su : ℂ) ^ 2 * he1'

private lemma EdgeData.αp_norm {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) :
    ∑ m : Bus B, star (E.αp m) * E.αp m = 1 := by
  rw [E.sum_C _ (fun m h1 h2 => by simp [E.hαp_def, h1, h2])]
  simp only [E.hαp_def, ↓reduceIte, E.huv.symm, star_neg, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hcsC : ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) = 1 := by exact_mod_cast E.hcs
  have he1' : (starRingEnd ℂ) E.e1 * E.e1 = 1 := E.he1
  linear_combination hcsC + (E.cu : ℂ) ^ 2 * he1'

private lemma EdgeData.α_orth_αp {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) :
    ∑ m : Bus B, star (E.α m) * E.αp m = 0 := by
  rw [E.sum_C _ (fun m h1 h2 => by simp [E.hα_def, h1, h2])]
  simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have he1' : (starRingEnd ℂ) E.e1 * E.e1 = 1 := E.he1
  linear_combination (E.cu : ℂ) * (E.su : ℂ) * he1'

private lemma EdgeData.g_mulVec_α {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (c r : Qubit) (m : Bus B) :
    (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then E.α x.2 else 0)) (r, m) =
    if r = E.sA then E.p c m else 0 := by
  by_cases hr : r = E.sA
  · subst hr; simp only [↓reduceIte, EdgeData.p, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp [gBlk]
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  · rw [if_neg hr]; exact E.hαMap c r m hr

private lemma EdgeData.g_mulVec_αp {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (c r : Qubit) (m : Bus B) :
    (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then E.αp x.2 else 0)) (r, m) =
    if r = E.sA then E.rA c m else E.rB c m := by
  have hEval (r' : Qubit) :
      (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then E.αp x.2 else 0)) (r', m) =
      (gBlk g r' c *ᵥ E.αp) m := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp [gBlk]
    · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  rw [hEval]
  by_cases hr : r = E.sA
  · subst hr; simp [EdgeData.rA]
  · have hEqB : r = E.sB := by
      have hNe := E.hsNe
      rcases q_eq r with rfl | rfl <;> rcases q_eq E.sA with hA | hA <;> rcases q_eq E.sB with hB | hB <;>
        simp_all
    subst hEqB; simp [hr, EdgeData.rB]

private lemma EdgeData.rA_orth_p {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (hgL : gᴴ * g = 1) (d c : Qubit) :
    ∑ m : Bus B, star (E.rA d m) * E.p c m = 0 := by
  let v1 : Qubit × Bus B → ℂ := fun x => if x.1 = d then E.αp x.2 else 0
  let v2 : Qubit × Bus B → ℂ := fun x => if x.1 = c then E.α x.2 else 0
  have hL : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = star v1 ⬝ᵥ v2 := star_mulVec_unit_dot g hgL v1 v2
  have hRHS : star v1 ⬝ᵥ v2 = 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single d]
    · by_cases hdc : d = c
      · subst hdc
        have hConj : ∑ m : Bus B, star (E.αp m) * E.α m = star (∑ m : Bus B, star (E.α m) * E.αp m) := by
          simp only [star_sum, star_mul', star_star]; refine Finset.sum_congr rfl fun m _ => by ring
        simp only [Pi.star_apply, v1, v2, ↓reduceIte]
        rw [hConj, E.α_orth_αp, star_zero]
      · exact Finset.sum_eq_zero fun m _ => by simp [v1, v2, hdc]
    · intro a _ ha; exact Finset.sum_eq_zero fun m _ => by simp [v1, ha]
    · intro hd; exact (hd (Finset.mem_univ d)).elim
  have hLHS : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = ∑ m : Bus B, star (E.rA d m) * E.p c m := by
    rw [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single E.sA]
    · refine Finset.sum_congr rfl fun m _ => by
        simp only [Pi.star_apply]
        rw [E.g_mulVec_αp d E.sA m, E.g_mulVec_α c E.sA m]; simp
    · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by
        simp only [Pi.star_apply]
        rw [E.g_mulVec_α c r m, if_neg hr, mul_zero]
    · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
  rw [← hLHS, hL, hRHS]

omit [Nonempty B] in
private lemma matter_liftA_gen (ω : CMatrix Path Path) (g : SiteGate B)
    (X : CMatrix (Bus B) (Bus B)) (r1 b1 r2 b2 : Qubit) :
    partialTraceRight (localLiftA g * (ω ⊗ₖ X) * (localLiftA g)ᴴ) (r1, b1) (r2, b2) =
    ∑ c1 : Qubit, ∑ c2 : Qubit, ω (c1, b1) (c2, b2) *
      ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
        g (r1, m) (c1, x) * X x y * star (g (r2, m) (c2, y)) := by
  simp only [partialTraceRight]
  have hEntry (m : Bus B) :
      (localLiftA g * (ω ⊗ₖ X) * (localLiftA g)ᴴ) ((r1, b1), m) ((r2, b2), m) =
      ∑ c1 : Qubit, ∑ c2 : Qubit, ω (c1, b1) (c2, b2) *
        ∑ x : Bus B, ∑ y : Bus B, g (r1, m) (c1, x) * X x y * star (g (r2, m) (c2, y)) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
    have hL (a2 b2' : Qubit) (y : Bus B) :
        (localLiftA g * (ω ⊗ₖ X)) ((r1, b1), m) ((a2, b2'), y) =
        ∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ω (c1, b1) (a2, b2') * X x y) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_eq_single b1]
      · refine Finset.sum_congr rfl fun x _ => by
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl, Matrix.kroneckerMap_apply]
      · intro b1' _ hb1'; exact Finset.sum_eq_zero fun x _ => by
          rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_neg hb1'.symm, zero_mul]
      · intro hb; exact (hb (Finset.mem_univ b1)).elim
    have hOuter (a2 : Qubit) :
        ∑ b2' : Qubit, ∑ y : Bus B,
          (localLiftA g * (ω ⊗ₖ X)) ((r1, b1), m) ((a2, b2'), y) *
          (localLiftA g)ᴴ ((a2, b2'), y) ((r2, b2), m) =
        ∑ y : Bus B,
          (∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ω (c1, b1) (a2, b2) * X x y)) *
          star (g (r2, m) (a2, y)) := by
      rw [Finset.sum_eq_single b2]
      · refine Finset.sum_congr rfl fun y _ => by
          rw [hL a2 b2 y, Matrix.conjTranspose_apply,
            HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl]
      · intro b2' _ hb2'; exact Finset.sum_eq_zero fun y _ => by
          rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
            if_neg hb2'.symm, star_zero, mul_zero]
      · intro hb; exact (hb (Finset.mem_univ b2)).elim
    simp_rw [hOuter]
    calc ∑ c2 : Qubit, ∑ y : Bus B,
            (∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ω (c1, b1) (c2, b2) * X x y)) *
            star (g (r2, m) (c2, y))
        = ∑ c2 : Qubit, ∑ c1 : Qubit, ∑ y : Bus B, ∑ x : Bus B,
            ω (c1, b1) (c2, b2) * (g (r1, m) (c1, x) * X x y * star (g (r2, m) (c2, y))) := by
          refine Finset.sum_congr rfl fun c2 _ => ?_
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ c1 : Qubit, ∑ c2 : Qubit, ω (c1, b1) (c2, b2) *
            ∑ x : Bus B, ∑ y : Bus B, g (r1, m) (c1, x) * X x y * star (g (r2, m) (c2, y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
          rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  simp_rw [hEntry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c2 _ => by rw [Finset.mul_sum]

private lemma matter_liftA_apply (ctx : QuantumContext B) (g : SiteGate B)
    (X : CMatrix (Bus B) (Bus B)) (r1 b1 r2 b2 : Qubit) :
    partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) (r1, b1) (r2, b2) =
    ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
      ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
        g (r1, m) (c1, x) * X x y * star (g (r2, m) (c2, y)) :=
  matter_liftA_gen ctx.ω.matrix g X r1 b1 r2 b2

/-- `⟨rB_d | p_c⟩ = 0` for all `c, d` (from `matter(g)(X_anti) = 0` and `matter(g * D)(X_anti) = 0`). -/
private lemma EdgeData.rB_orth_p {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G) (d c : Qubit) :
    ∑ m : Bus B, star (E.rB d m) * E.p c m = 0 := by
  let Xanti : CMatrix (Bus B) (Bus B) := fun x y => E.α x * star (E.αp y) - E.αp x * star (E.α y)
  let A : QMat := fun d' c' => ∑ m : Bus B, star (E.rB d' m) * E.p c' m
  have hKernelSum (c1 c2 : Qubit) :
      ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
        g (E.sA, m) (c1, x) * Xanti x y * star (g (E.sB, m) (c2, y)) = A c2 c1 := by
    have hTerm (m : Bus B) :
        ∑ x : Bus B, ∑ y : Bus B, g (E.sA, m) (c1, x) * Xanti x y * star (g (E.sB, m) (c2, y)) =
        E.p c1 m * star (E.rB c2 m) := by
      have hSub : ∑ x : Bus B, ∑ y : Bus B,
            g (E.sA, m) (c1, x) * (E.α x * star (E.αp y) - E.αp x * star (E.α y)) * star (g (E.sB, m) (c2, y)) =
          (∑ x : Bus B, g (E.sA, m) (c1, x) * E.α x) * (∑ y : Bus B, star (E.αp y) * star (g (E.sB, m) (c2, y))) -
          (∑ x : Bus B, g (E.sA, m) (c1, x) * E.αp x) * (∑ y : Bus B, star (E.α y) * star (g (E.sB, m) (c2, y))) := by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hSub]
      have hαB : ∑ y : Bus B, star (E.α y) * star (g (E.sB, m) (c2, y)) = 0 := by
        have h0 := E.g_mulVec_α c2 E.sB m
        rw [if_neg E.hsNe.symm] at h0
        have hStar : star (∑ y : Bus B, g (E.sB, m) (c2, y) * E.α y) = 0 := by
          have hMv : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c2 then E.α x.2 else 0)) (E.sB, m) =
              ∑ y : Bus B, g (E.sB, m) (c2, y) * E.α y := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single c2]
            · simp
            · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
            · intro hc; exact (hc (Finset.mem_univ c2)).elim
          rw [← hMv, h0, star_zero]
        simpa [star_sum, star_mul', mul_comm] using hStar
      have hαpB : ∑ y : Bus B, star (E.αp y) * star (g (E.sB, m) (c2, y)) = star (E.rB c2 m) := by
        have : E.rB c2 m = ∑ y : Bus B, g (E.sB, m) (c2, y) * E.αp y := rfl
        rw [this, star_sum]; refine Finset.sum_congr rfl fun y _ => by rw [star_mul', mul_comm]
      have hαA : ∑ x : Bus B, g (E.sA, m) (c1, x) * E.α x = E.p c1 m := rfl
      rw [hαB, hαpB, hαA, mul_zero, sub_zero]
    simp_rw [hTerm]
    refine Finset.sum_congr rfl fun m _ => by ring
  -- (1) From `matter(g)(Xanti) = 0`: `slB ctx A = 0`, so `A = c0 • pauliZ`!
  have hSlA0 : slB ctx A = 0 := by
    ext b1 b2
    have h0 := congrFun (congrFun (ctx.hAnn (localLiftA g) hg Xanti E.hXanti_ker).1 (E.sA, b1)) (E.sB, b2)
    rw [matter_liftA_apply] at h0
    simp_rw [hKernelSum] at h0
    simpa [slB] using h0
  obtain ⟨c0, hAeq⟩ := (slB_eq_zero_iff ctx h A).mp hSlA0
  -- (2) From `matter(g * D)(Xanti) = 0`: since `Xanti` is supported on single order `E.oA`,
  -- `D` acts on `Xanti` as `LA(E.oA) ⊗ LB(E.oA)`, forcing `slB ctx (LA(E.oA)ᴴ * A * LA(E.oA)) = 0`!
  have hD_mem : sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G := ctx.hD_mem
  have hGD_mem : localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hg _ hD_mem
  let LAo : QMat := ctx.LA E.oA
  let LBo : QMat := ctx.LB E.oA
  have hSlConj0 : slB ctx (LAoᴴ * A * LAo) = 0 := by
    have hLBo_U : LBo * LBoᴴ = 1 := (ctx.hLB_unit E.oA).2
    have hLBo_L : LBoᴴ * LBo = 1 := (ctx.hLB_unit E.oA).1
    have hConjZero : LBo * slB ctx (LAoᴴ * A * LAo) * LBoᴴ = 0 := by
      ext b1 b2
      have h0 := congrFun (congrFun (ctx.hAnn _ hGD_mem Xanti E.hXanti_ker).1 (E.sA, b1)) (E.sB, b2)
      -- Since `Xanti x y = 0` unless `x.1 = E.oA ∧ y.1 = E.oA`, `D` acts as `(LAo ⊗ LBo) ⊗ 1` on `Xanti`!
      have hD_act : sharedTemporalOp (B := B) ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ Xanti) *
          (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ =
          ((LAo ⊗ₖ LBo) * ctx.ω.matrix * (LAo ⊗ₖ LBo)ᴴ) ⊗ₖ Xanti := by
        have hD_entry (a1 y1 a2 y2 : Qubit) (m1 m2 : Bus B) :
            sharedTemporalOp (B := B) ctx.LA ctx.LB ((a1, y1), m1) ((a2, y2), m2) =
            if m1 = m2 then ctx.LA m1.1 a1 a2 * ctx.LB m1.1 y1 y2 else 0 := by
          by_cases hm : m1 = m2
          · subst hm; rcases q_eq m1.1 with hm1 | hm1 <;>
              simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm1]
          · simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
        ext ⟨⟨a1, y1⟩, m1⟩ ⟨⟨a2, y2⟩, m2⟩
        have hL (p2 : Path) (l2 : Bus B) :
            (sharedTemporalOp (B := B) ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ Xanti)) ((a1, y1), m1) (p2, l2) =
            (∑ x : Qubit, ∑ y : Qubit, (ctx.LA m1.1 a1 x * ctx.LB m1.1 y1 y) * ctx.ω.matrix (x, y) p2) * Xanti m1 l2 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single m1]
          · simp [hD_entry, Matrix.kroneckerMap_apply]; ring
          · intro l _ hl; simp [hD_entry, hl.symm]
          · intro hm; exact (hm (Finset.mem_univ m1)).elim
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        have hEval : ∑ x2 : Qubit, ∑ y2' : Qubit, ∑ l2 : Bus B,
            (sharedTemporalOp (B := B) ctx.LA ctx.LB * (ctx.ω.matrix ⊗ₖ Xanti)) ((a1, y1), m1) ((x2, y2'), l2) *
            (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ ((x2, y2'), l2) ((a2, y2), m2) =
            (∑ x2 : Qubit, ∑ y2' : Qubit,
              (∑ x1 : Qubit, ∑ y1' : Qubit, (ctx.LA m1.1 a1 x1 * ctx.LB m1.1 y1 y1') * ctx.ω.matrix (x1, y1') (x2, y2')) *
              (star (ctx.LA m2.1 a2 x2) * star (ctx.LB m2.1 y2 y2'))) * Xanti m1 m2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x2 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y2' _ => ?_
          rw [Finset.sum_eq_single m2]
          · rw [hL (x2, y2') m2, Matrix.conjTranspose_apply, hD_entry, if_pos rfl, star_mul']; ring
          · intro l2 _ hl2; simp [Matrix.conjTranspose_apply, hD_entry, hl2.symm]
          · intro hm; exact (hm (Finset.mem_univ m2)).elim
        rw [hEval, Matrix.kroneckerMap_apply]
        by_cases hOrd : m1.1 = E.oA ∧ m2.1 = E.oA
        · rcases hOrd with ⟨hm1, hm2⟩
          rw [hm1, hm2]
          congr 1
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2' _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', LAo, LBo]
        · have hX0 : Xanti m1 m2 = 0 := by
            simp only [Xanti]
            by_cases hm1 : m1.1 = E.oA
            · have hm2 : m2.1 ≠ E.oA := fun h2 => hOrd ⟨hm1, h2⟩
              rw [E.α_ord m2 hm2, E.αp_ord m2 hm2]; simp
            · rw [E.α_ord m1 hm1, E.αp_ord m1 hm1]; simp
          rw [hX0, mul_zero, mul_zero]
      have hAssoc : (localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB) * (ctx.ω.matrix ⊗ₖ Xanti) *
          (localLiftA g * sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ =
          localLiftA g * (((LAo ⊗ₖ LBo) * ctx.ω.matrix * (LAo ⊗ₖ LBo)ᴴ) ⊗ₖ Xanti) * (localLiftA g)ᴴ := by
        rw [Matrix.conjTranspose_mul, ← hD_act]; noncomm_ring
      rw [hAssoc] at h0
      let ω' : CMatrix Path Path := (LAo ⊗ₖ LBo) * ctx.ω.matrix * (LAo ⊗ₖ LBo)ᴴ
      have hExp : partialTraceRight (localLiftA g * (ω' ⊗ₖ Xanti) * (localLiftA g)ᴴ) (E.sA, b1) (E.sB, b2) =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ω' (c1, b1) (c2, b2) * A c2 c1 := by
        rw [matter_liftA_gen]; simp_rw [hKernelSum]
      rw [hExp] at h0
      have hEq : (LBo * slB ctx (LAoᴴ * A * LAo) * LBoᴴ) b1 b2 =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ω' (c1, b1) (c2, b2) * A c2 c1 := by
        simp only [Matrix.mul_apply, slB, ω', Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, star_mul']
        ring
      rw [hEq]; exact h0
    calc slB ctx (LAoᴴ * A * LAo)
        = (LBoᴴ * LBo) * slB ctx (LAoᴴ * A * LAo) * (LBoᴴ * LBo) := by rw [hLBo_L, Matrix.one_mul, Matrix.mul_one]
      _ = LBoᴴ * (LBo * slB ctx (LAoᴴ * A * LAo) * LBoᴴ) * LBo := by noncomm_ring
      _ = 0 := by rw [hConjZero]; simp
  obtain ⟨c1, hConjEq⟩ := (slB_eq_zero_iff ctx h (LAoᴴ * A * LAo)).mp hSlConj0
  have hc0_zero : c0 = 0 := by
    by_contra hc0ne
    -- `LAoᴴ * (c0 • pauliZ) * LAo = c1 • pauliZ` ⇒ `LAoᴴ * pauliZ * LAo = (c1 / c0) • pauliZ`,
    -- contradicting `¬ ClockP00 ctx`!
    have hP00_o : LAoᴴ * pauliZ * LAo = (c1 / c0) • pauliZ := by
      have h1 : c0 • (LAoᴴ * pauliZ * LAo) = c1 • pauliZ := by
        rw [hAeq, Matrix.mul_smul, Matrix.smul_mul] at hConjEq; exact hConjEq
      have h2 := congrArg (c0⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hc0ne, div_eq_mul_inv, mul_comm] using h2
    -- Note `LA 1 = w • (Z * LA 0 * Z)` with `w = ±1` ⇒ `LA 1ᴴ * Z * LA 1 = Z * (LA 0ᴴ * Z * LA 0) * Z`!
    rcases q_eq E.oA with hoA | hoA
    · exact hR00 ⟨c1 / c0, by simpa [LAo, hoA] using hP00_o⟩
    · obtain ⟨w, hw, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
      have hw2 : w * star w = 1 := by rcases hw with rfl | rfl <;> simp
      have hZ_herm : (pauliZ : QMat)ᴴ = pauliZ := by
        ext a b; rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;> simp [pauliZ]
      have hRel : (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 = (c1 / c0) • pauliZ := by
        have h1 : pauliZ * (LAoᴴ * pauliZ * LAo) * pauliZ = (c1 / c0) • pauliZ := by
          rw [hP00_o, Matrix.mul_smul, Matrix.smul_mul]
          congr 1; rw [Matrix.mul_assoc, pauliZ_sq, Matrix.mul_one]
        have h2 : LAoᴴ * pauliZ * LAo = pauliZ * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * pauliZ := by
          simp only [LAo, hoA, hLA1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hZ_herm,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw2, one_smul]
          calc pauliZ * ((ctx.LA 0)ᴴ * pauliZ) * pauliZ * (pauliZ * ctx.LA 0 * pauliZ)
              = pauliZ * (ctx.LA 0)ᴴ * (pauliZ * pauliZ) * pauliZ * ctx.LA 0 * pauliZ := by noncomm_ring
            _ = pauliZ * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * pauliZ := by rw [pauliZ_sq]; noncomm_ring
        rw [h2] at h1
        calc (ctx.LA 0)ᴴ * pauliZ * ctx.LA 0
            = (pauliZ * pauliZ) * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * (pauliZ * pauliZ) := by
                rw [pauliZ_sq, Matrix.one_mul, Matrix.mul_one]
          _ = pauliZ * (pauliZ * ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) * pauliZ) * pauliZ := by noncomm_ring
          _ = (c1 / c0) • pauliZ := h1
      exact hR00 ⟨c1 / c0, hRel⟩
  have hA0 : A = 0 := by rw [hAeq, hc0_zero, zero_smul]
  exact congrFun (congrFun hA0 d) c

/-- Order-`k` inner-product matrices for `EdgeData`:
`G_k(d,c) = ⟨p_d | P_k | p_c⟩`, `A_k(d,c) = ⟨rB_d | P_k | p_c⟩`, `B_k(d,c) = ⟨rA_d | P_k | p_c⟩`. -/
private def EdgeData.Gk {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (k : Qubit) : QMat :=
  fun d c => ∑ m : Bus B, if m.1 = k then star (E.p d m) * E.p c m else 0

private def EdgeData.Ak {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (k : Qubit) : QMat :=
  fun d c => ∑ m : Bus B, if m.1 = k then star (E.rB d m) * E.p c m else 0

private def EdgeData.Bk {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (k : Qubit) : QMat :=
  fun d c => ∑ m : Bus B, if m.1 = k then star (E.rA d m) * E.p c m else 0

/-- Exact Step-B order-projection identities (arbitrary `|B|`, arbitrary `edgeCount`):
- `A_1 = -A_0`, `B_1 = -B_0`, `G_0 = g_0 • 1`, `G_1 = (1 - g_0) • 1` with `0 ≤ g_0 ≤ 1`,
- `A_0ᴴ * A_0 = a_0 • 1`, `B_0ᴴ * B_0 = b_0 • 1`, `b_0 + T_0 = g_0 * (1 - g_0)`, `A_0ᴴ * B_0 = -c_BA • 1`,
- and exact `k_0, n_0, n_1 : Bus B → ℂ` outside `E.C` matching `c4_D_mul_g_order_Z`! -/
private lemma EdgeData.order_matrices {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1) :
    ∃ (g0 a0 b0 T0 S0 S1 : ℝ) (cBA : ℂ) (k0 n0 n1 : Bus B → ℂ),
      0 ≤ g0 ∧ g0 ≤ 1 ∧ 0 ≤ a0 ∧ 0 ≤ b0 ∧ 0 ≤ T0 ∧ 0 ≤ S0 ∧ 0 ≤ S1 ∧
      b0 + T0 = g0 * (1 - g0) ∧
      g0 = (1 + S0 - S1) / 2 ∧
      a0 = (1 - S0 - S1) / 2 ∧
      E.Gk 0 = (g0 : ℂ) • (1 : QMat) ∧
      E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat) ∧
      E.Ak 1 = -E.Ak 0 ∧
      E.Bk 1 = -E.Bk 0 ∧
      (E.Ak 0)ᴴ * E.Ak 0 = (a0 : ℂ) • (1 : QMat) ∧
      (E.Bk 0)ᴴ * E.Bk 0 = (b0 : ℂ) • (1 : QMat) ∧
      (E.Ak 0)ᴴ * E.Bk 0 = (-cBA) • (1 : QMat) ∧
      (∀ m : Bus B, compOf h.H h.hermitian m = E.C → k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0) ∧
      (∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
        (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
        (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
        (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
        (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c) ∧
      (T0 : ℂ) = ∑ m : Bus B, star (k0 m) * k0 m ∧
      (S0 : ℂ) = ∑ m : Bus B, star (n0 m) * n0 m ∧
      (S1 : ℂ) = ∑ m : Bus B, star (n1 m) * n1 m ∧
      cBA = ∑ m : Bus B, star (n0 m) * k0 m ∧
      (a0 : ℂ) = ∑ m : Bus B, star (n1 m) * n0 m ∧
      -cBA = ∑ m : Bus B, star (n1 m) * k0 m := by
  -- Extract `k0, n0, n1` for each basis vertex `m ∉ E.C` via `c4_D_mul_g_order_Z`:
  have hOut (m : Bus B) (hm : compOf h.H h.hermitian m ≠ E.C) :
      ∃ (km n0m n1m : ℂ),
        (∀ d c : Qubit, (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = km * pauliZ d c) ∧
        (∀ d c : Qubit, (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -km * pauliZ d c) ∧
        (∀ d c : Qubit, (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0m * pauliZ d c) ∧
        (∀ d c : Qubit, (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1m * pauliZ d c) := by
    let em : Bus B → ℂ := fun l => if l = m then 1 else 0
    have hemSupp : ∀ l, compOf h.H h.hermitian l = E.C → em l = 0 := fun l hl => by
      simp [em, show l ≠ m from fun e => hm (e ▸ hl)]
    have h0 := c4_D_mul_g_order_Z ctx h hR00 hP01 g hg hgL E.sA E.sB E.hsNe E.C E.α em E.α_supp hemSupp E.hαMap 0
    have h1 := c4_D_mul_g_order_Z ctx h hR00 hP01 g hg hgL E.sA E.sB E.hsNe E.C E.α em E.α_supp hemSupp E.hαMap 1
    obtain ⟨⟨km, hKm0⟩, ⟨n0m, hNm0⟩⟩ := h0
    obtain ⟨⟨km1, hKm1⟩, ⟨n1m, hNm1⟩⟩ := h1
    have hG_em (r d l : Qubit × Bus B) : True := trivial
    have hBlkEm (r d l : Qubit) : True := trivial
    have hMulEm (r d : Qubit) (l : Bus B) : (gBlk g r d *ᵥ em) l = g (r, l) (d, m) := by
      simp only [Matrix.mulVec, dotProduct, em, gBlk]
      rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm'; exact (hm' (Finset.mem_univ m)).elim
    have hK0' (d c : Qubit) : (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = km * pauliZ d c := by
      have := congrFun (congrFun hKm0 d) c
      simpa [EdgeData.p, hMulEm, Matrix.smul_apply, smul_eq_mul] using this
    have hN0' (d c : Qubit) : (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0m * pauliZ d c := by
      have := congrFun (congrFun hNm0 d) c
      simpa [EdgeData.p, hMulEm, Matrix.smul_apply, smul_eq_mul] using this
    have hN1' (d c : Qubit) : (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1m * pauliZ d c := by
      have := congrFun (congrFun hNm1 d) c
      simpa [EdgeData.p, hMulEm, Matrix.smul_apply, smul_eq_mul] using this
    have hKsum (d c : Qubit) :
        (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) +
        (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hComb : (∑ l : Bus B, ((if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) +
          (if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0))) =
          ∑ l : Bus B, star (g (E.sA, l) (d, m)) * E.p c l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rcases q_eq l.1 with hl | hl <;> simp [hl]
      rw [hComb]
      let v1 : Qubit × Bus B → ℂ := fun x => if x.1 = d ∧ x.2 = m then 1 else 0
      let v2 : Qubit × Bus B → ℂ := fun x => if x.1 = c then E.α x.2 else 0
      have hU : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = star v1 ⬝ᵥ v2 := star_mulVec_unit_dot g hgL v1 v2
      have hRHS : star v1 ⬝ᵥ v2 = 0 := by
        simp only [dotProduct, Pi.star_apply, v1, v2]
        rw [Finset.sum_eq_single (d, m)]
        · simp [E.α_supp m hm]
        · intro x _ hx; simp [show ¬(x.1 = d ∧ x.2 = m) from fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)]
        · intro hdm; exact (hdm (Finset.mem_univ (d, m))).elim
      have hLHS : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = ∑ l : Bus B, star (g (E.sA, l) (d, m)) * E.p c l := by
        rw [dotProduct, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single E.sA]
        · refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Pi.star_apply]
          rw [E.g_mulVec_α c E.sA l, if_pos rfl]
          congr 2
          simp only [Matrix.mulVec, dotProduct, v1]
          rw [Finset.sum_eq_single (d, m)]
          · simp
          · intro x _ hx; simp [show ¬(x.1 = d ∧ x.2 = m) from fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)]
          · intro hdm; exact (hdm (Finset.mem_univ (d, m))).elim
        · intro r _ hr; exact Finset.sum_eq_zero fun l _ => by
            simp only [Pi.star_apply]; rw [E.g_mulVec_α c r l, if_neg hr, mul_zero]
        · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
      rw [← hLHS, hU, hRHS]
    refine ⟨km, n0m, n1m, hK0', fun d c => ?_, hN0', hN1'⟩
    linear_combination hKsum d c - hK0' d c
  choose k0_raw n0_raw n1_raw hk0_raw hk1_raw hn0_raw hn1_raw using hOut
  let k0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = E.C then 0 else k0_raw m hm
  let n0 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = E.C then 0 else n0_raw m hm
  let n1 : Bus B → ℂ := fun m => if hm : compOf h.H h.hermitian m = E.C then 0 else n1_raw m hm
  have hSupp0 (m : Bus B) (hm : compOf h.H h.hermitian m = E.C) : k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0 := by
    simp [k0, n0, n1, hm]
  have hOutEq (m : Bus B) (d c : Qubit) (hm : compOf h.H h.hermitian m ≠ E.C) :
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c := by
    simp only [k0, n0, n1, dif_neg hm]
    exact ⟨hk0_raw m hm d c, hk1_raw m hm d c, hn0_raw m hm d c, hn1_raw m hm d c⟩
  -- Resolution of identity on `Bus B`: `{α, αp}` is an orthonormal basis of `E.C = {E.u, E.v}`!
  have hProjC (x y : Bus B) :
      E.α x * star (E.α y) + E.αp x * star (E.αp y) =
      if compOf h.H h.hermitian x = E.C ∧ x = y then 1 else 0 := by
    have hcsC : ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) = 1 := by exact_mod_cast E.hcs
    have he1' : E.e1 * star E.e1 = 1 := by rw [mul_comm]; exact E.he1
    by_cases hx : compOf h.H h.hermitian x = E.C
    · rcases E.hOnly x hx with rfl | rfl
      · by_cases hy : compOf h.H h.hermitian y = E.C
        · rcases E.hOnly y hy with rfl | rfl
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, hx, and_self, star_neg, Complex.star_def,
              Complex.conj_ofReal]
            linear_combination hcsC
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv, E.huv.symm, and_false,
              star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
        · rw [E.α_supp y hy, E.αp_supp y hy]
          have hxy : E.u ≠ y := fun e => hy (e ▸ hx)
          simp [hxy]
      · by_cases hy : compOf h.H h.hermitian y = E.C
        · rcases E.hOnly y hy with rfl | rfl
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, and_false,
              star_neg, Complex.star_def, Complex.conj_ofReal]
            ring
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, hx, and_self, star_mul',
              Complex.star_def, Complex.conj_ofReal]
            have he1C : E.e1 * (starRingEnd ℂ) E.e1 = 1 := he1'
            linear_combination hcsC + ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) * he1C
        · rw [E.α_supp y hy, E.αp_supp y hy]
          have hxy : E.v ≠ y := fun e => hy (e ▸ hx)
          simp [hxy]
    · rw [E.α_supp x hx, E.αp_supp x hx]; simp [hx]
  have hBusRes (f1 f2 : Bus B → ℂ) :
      (∑ m : Bus B, star (f1 m) * f2 m) =
      star (∑ m : Bus B, star (E.α m) * f1 m) * (∑ m : Bus B, star (E.α m) * f2 m) +
      star (∑ m : Bus B, star (E.αp m) * f1 m) * (∑ m : Bus B, star (E.αp m) * f2 m) +
      (∑ m : Bus B, if compOf h.H h.hermitian m = E.C then 0 else star (f1 m) * f2 m) := by
    have hExp :
        star (∑ m : Bus B, star (E.α m) * f1 m) * (∑ m : Bus B, star (E.α m) * f2 m) +
        star (∑ m : Bus B, star (E.αp m) * f1 m) * (∑ m : Bus B, star (E.αp m) * f2 m) =
        ∑ x : Bus B, ∑ y : Bus B, star (f1 x) * f2 y * (E.α x * star (E.α y) + E.αp x * star (E.αp y)) := by
      have hTerm (u : Bus B → ℂ) :
          star (∑ m : Bus B, star (u m) * f1 m) * (∑ m : Bus B, star (u m) * f2 m) =
          ∑ x : Bus B, ∑ y : Bus B, star (f1 x) * f2 y * (u x * star (u y)) := by
        simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hTerm E.α, hTerm E.αp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hExp]
    have hCsum : ∑ x : Bus B, ∑ y : Bus B,
          star (f1 x) * f2 y * (E.α x * star (E.α y) + E.αp x * star (E.αp y)) =
        ∑ m : Bus B, if compOf h.H h.hermitian m = E.C then star (f1 m) * f2 m else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [hProjC]
      by_cases hx : compOf h.H h.hermitian x = E.C
      · rw [if_pos hx, Finset.sum_eq_single x]
        · simp [hx]
        · intro y _ hy; simp [hy.symm]
        · intro hx'; exact (hx' (Finset.mem_univ x)).elim
      · rw [if_neg hx]; exact Finset.sum_eq_zero fun y _ => by simp [hx]
    rw [hCsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by
      by_cases hm : compOf h.H h.hermitian m = E.C <;> simp [hm]
  -- Evaluate `(gᴴ *ᵥ |s, P_k p_c⟩)` against `α, αp, m ∉ E.C`:
  let pkVec (s k c : Qubit) : Qubit × Bus B → ℂ := fun x => if x.1 = s ∧ x.2.1 = k then E.p c x.2 else 0
  have hInner (s1 k1 d s2 k2 c : Qubit) :
      star (pkVec s1 k1 d) ⬝ᵥ (pkVec s2 k2 c) =
      if s1 = s2 ∧ k1 = k2 then E.Gk k1 d c else 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    by_cases hs : s1 = s2
    · subst hs
      rw [Finset.sum_eq_single s1]
      · by_cases hk : k1 = k2
        · subst hk; simp only [↓reduceIte, and_self, EdgeData.Gk]
          refine Finset.sum_congr rfl fun l _ => by
            simp only [Pi.star_apply, pkVec]
            by_cases hl : l.1 = k1 <;> simp [hl]
        · simp only [hk, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun l _ => by
            simp only [Pi.star_apply, pkVec]
            by_cases hl : l.1 = k1
            · have hl2 : l.1 ≠ k2 := fun h2 => hk (hl.symm.trans h2)
              rw [if_pos ⟨trivial, hl⟩, if_neg (fun h' => hl2 h'.2), mul_zero]
            · rw [if_neg (fun h' => hl h'.2), star_zero, zero_mul]
      · intro r _ hr; exact Finset.sum_eq_zero fun l _ => by simp [Pi.star_apply, pkVec, hr]
      · intro hs'; exact (hs' (Finset.mem_univ s1)).elim
    · simp only [hs, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => by
        simp only [Pi.star_apply, pkVec]
        by_cases h1 : r = s1
        · subst h1; simp [hs]
        · simp [h1]
  have hProjVec (v : Qubit × Bus B → ℂ) (s k c r : Qubit) (hEq : v = pkVec s k c) :
      (∑ m : Bus B, star (E.α m) * (gᴴ *ᵥ v) (r, m)) =
        (if s = E.sA then E.Gk k r c else 0) ∧
      (∑ m : Bus B, star (E.αp m) * (gᴴ *ᵥ v) (r, m)) =
        (if s = E.sA then E.Bk k r c else E.Ak k r c) ∧
      (∀ m : Bus B, compOf h.H h.hermitian m ≠ E.C →
        (gᴴ *ᵥ v) (r, m) =
        if s = E.sA then (if k = 0 then k0 m else -k0 m) * pauliZ r c
        else (if k = 0 then n0 m else n1 m) * pauliZ r c) := by
    subst hEq
    have hGH (m : Bus B) :
        (gᴴ *ᵥ pkVec s k c) (r, m) = ∑ l : Bus B, if l.1 = k then star (g (s, l) (r, m)) * E.p c l else 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun l _ => by
          simp only [Matrix.conjTranspose_apply, pkVec]
          by_cases hl : l.1 = k <;> simp [hl]
      · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [pkVec, hq]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    have hSumVec (u : Bus B → ℂ) :
        (∑ m : Bus B, star (u m) * (gᴴ *ᵥ pkVec s k c) (r, m)) =
        ∑ l : Bus B, if l.1 = k then star ((gBlk g s r *ᵥ u) l) * E.p c l else 0 := by
      simp_rw [hGH, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l.1 = k
      · simp only [hl, ↓reduceIte, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      · simp [hl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hSumVec E.α]
      by_cases hs : s = E.sA
      · subst hs; simp [EdgeData.Gk, EdgeData.p]
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun l _ => ?_
        have h0 : (gBlk g s r *ᵥ E.α) l = 0 := by
          have hMv : (gBlk g s r *ᵥ E.α) l =
              (g *ᵥ (fun x : Qubit × Bus B => if x.1 = r then E.α x.2 else 0)) (s, l) := by
            symm
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
            · simp [Matrix.mulVec, dotProduct, gBlk]
            · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
            · intro hr; exact (hr (Finset.mem_univ r)).elim
          rw [hMv, E.g_mulVec_α r s l, if_neg hs]
        simp [h0]
    · rw [hSumVec E.αp]
      by_cases hs : s = E.sA
      · subst hs; simp [EdgeData.Bk, EdgeData.rA]
      · have hsB : s = E.sB := qubit_ne_eq E.hsNe hs
        subst hsB; simp [hs, EdgeData.Ak, EdgeData.rB]
    · intro m hm
      rw [hGH m]
      obtain ⟨hK0, hK1, hN0, hN1⟩ := hOutEq m r c hm
      by_cases hs : s = E.sA
      · subst hs; simp only [↓reduceIte]
        rcases q_eq k with rfl | rfl
        · simpa using hK0
        · simpa using hK1
      · have hsB : s = E.sB := qubit_ne_eq E.hsNe hs
        subst hsB; simp only [hs, ↓reduceIte]
        rcases q_eq k with rfl | rfl
        · simpa using hN0
        · simpa using hN1
  -- Master identity for `⟨s1, P_{k1} p_d | s2, P_{k2} p_c⟩` via `g * gᴴ = 1` + `hBusRes`:
  have hMaster (s1 k1 d s2 k2 c : Qubit) :
      (if s1 = s2 ∧ k1 = k2 then E.Gk k1 d c else 0) =
      (∑ r : Qubit,
        (star (if s1 = E.sA then E.Gk k1 r d else 0) * (if s2 = E.sA then E.Gk k2 r c else 0) +
        star (if s1 = E.sA then E.Bk k1 r d else E.Ak k1 r d) *
          (if s2 = E.sA then E.Bk k2 r c else E.Ak k2 r c))) +
      (if d = c then
        ∑ m : Bus B,
          star (if s1 = E.sA then (if k1 = 0 then k0 m else -k0 m) else (if k1 = 0 then n0 m else n1 m)) *
          (if s2 = E.sA then (if k2 = 0 then k0 m else -k0 m) else (if k2 = 0 then n0 m else n1 m))
       else 0) := by
    rw [← hInner s1 k1 d s2 k2 c]
    have hUnit : star (pkVec s1 k1 d) ⬝ᵥ pkVec s2 k2 c =
        star (gᴴ *ᵥ pkVec s1 k1 d) ⬝ᵥ (gᴴ *ᵥ pkVec s2 k2 c) :=
      (star_adj_mulVec_unit_dot g hgR (pkVec s1 k1 d) (pkVec s2 k2 c)).symm
    rw [hUnit, dotProduct, Fintype.sum_prod_type]
    have hPerR (r : Qubit) :
        (∑ m : Bus B, star ((gᴴ *ᵥ pkVec s1 k1 d) (r, m)) * (gᴴ *ᵥ pkVec s2 k2 c) (r, m)) =
        star (if s1 = E.sA then E.Gk k1 r d else 0) * (if s2 = E.sA then E.Gk k2 r c else 0) +
        star (if s1 = E.sA then E.Bk k1 r d else E.Ak k1 r d) *
          (if s2 = E.sA then E.Bk k2 r c else E.Ak k2 r c) +
        (pauliZ r d * pauliZ r c) *
          ∑ m : Bus B,
            star (if s1 = E.sA then (if k1 = 0 then k0 m else -k0 m) else (if k1 = 0 then n0 m else n1 m)) *
            (if s2 = E.sA then (if k2 = 0 then k0 m else -k0 m) else (if k2 = 0 then n0 m else n1 m)) := by
      rw [hBusRes (fun m => (gᴴ *ᵥ pkVec s1 k1 d) (r, m)) (fun m => (gᴴ *ᵥ pkVec s2 k2 c) (r, m))]
      obtain ⟨h1a, h1b, h1c⟩ := hProjVec _ s1 k1 d r rfl
      obtain ⟨h2a, h2b, h2c⟩ := hProjVec _ s2 k2 c r rfl
      rw [h1a, h2a, h1b, h2b]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : compOf h.H h.hermitian m = E.C
      · rw [if_pos hm]
        obtain ⟨hk, hn0, hn1⟩ := hSupp0 m hm
        split_ifs <;> simp [hk, hn0, hn1]
      · rw [if_neg hm, h1c m hm, h2c m hm]
        have hZr : star (pauliZ r d) = pauliZ r d := by
          rcases q_eq r with rfl | rfl <;> rcases q_eq d with rfl | rfl <;> simp [pauliZ]
        split_ifs <;> (rw [star_mul', hZr]; ring)
    have hSumR : ∑ r : Qubit, ∑ m : Bus B,
          star ((gᴴ *ᵥ pkVec s1 k1 d) (r, m)) * (gᴴ *ᵥ pkVec s2 k2 c) (r, m) =
        ∑ r : Qubit,
          ((star (if s1 = E.sA then E.Gk k1 r d else 0) * (if s2 = E.sA then E.Gk k2 r c else 0) +
            star (if s1 = E.sA then E.Bk k1 r d else E.Ak k1 r d) *
              (if s2 = E.sA then E.Bk k2 r c else E.Ak k2 r c)) +
          (pauliZ r d * pauliZ r c) *
            ∑ m : Bus B,
              star (if s1 = E.sA then (if k1 = 0 then k0 m else -k0 m) else (if k1 = 0 then n0 m else n1 m)) *
              (if s2 = E.sA then (if k2 = 0 then k0 m else -k0 m) else (if k2 = 0 then n0 m else n1 m))) :=
      Finset.sum_congr rfl fun r _ => hPerR r
    change ∑ r : Qubit, ∑ m : Bus B,
        star ((gᴴ *ᵥ pkVec s1 k1 d) (r, m)) * (gᴴ *ᵥ pkVec s2 k2 c) (r, m) = _
    rw [hSumR, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul]
    have hZsum : ∑ r : Qubit, pauliZ r d * pauliZ r c = if d = c then 1 else 0 := by
      rcases q_eq d with rfl | rfl <;> rcases q_eq c with rfl | rfl <;>
        simp [Fin.sum_univ_two, pauliZ]
    rw [hZsum]; split_ifs <;> simp
  -- Basic sum identities `Gk 0 + Gk 1 = 1`, `Ak 0 + Ak 1 = 0`, `Bk 0 + Bk 1 = 0`:
  have hGsum : E.Gk 0 + E.Gk 1 = 1 := by
    ext d c
    have h1 : (E.Gk 0 + E.Gk 1) d c = ∑ m : Bus B, star (E.p d m) * E.p c m := by
      simp only [Matrix.add_apply, EdgeData.Gk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
    rw [h1]
    let v1 : Qubit × Bus B → ℂ := fun x => if x.1 = d then E.α x.2 else 0
    let v2 : Qubit × Bus B → ℂ := fun x => if x.1 = c then E.α x.2 else 0
    have hU : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = star v1 ⬝ᵥ v2 := star_mulVec_unit_dot g hgL v1 v2
    have hLHS : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = ∑ m : Bus B, star (E.p d m) * E.p c m := by
      rw [dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single E.sA]
      · refine Finset.sum_congr rfl fun m _ => by
          simp only [Pi.star_apply]
          rw [E.g_mulVec_α d E.sA m, E.g_mulVec_α c E.sA m]; simp
      · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by
          simp only [Pi.star_apply]; rw [E.g_mulVec_α c r m, if_neg hr, mul_zero]
      · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
    have hRHS : star v1 ⬝ᵥ v2 = if d = c then 1 else 0 := by
      rw [dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single d]
      · by_cases hdc : d = c
        · subst hdc; simp only [Pi.star_apply, v1, v2, ↓reduceIte]; exact E.α_norm
        · rw [if_neg hdc]; exact Finset.sum_eq_zero fun m _ => by simp [v1, v2, hdc]
      · intro r _ hr; exact Finset.sum_eq_zero fun m _ => by simp [v1, hr]
      · intro hd; exact (hd (Finset.mem_univ d)).elim
    rw [← hLHS, hU, hRHS]; simp [Matrix.one_apply]
  have hA1 : E.Ak 1 = -E.Ak 0 := by
    ext d c
    have hSum : E.Ak 0 d c + E.Ak 1 d c = 0 := by
      simp only [EdgeData.Ak, ← Finset.sum_add_distrib]
      have hC : (∑ m : Bus B, ((if m.1 = 0 then star (E.rB d m) * E.p c m else 0) +
          (if m.1 = 1 then star (E.rB d m) * E.p c m else 0))) =
          ∑ m : Bus B, star (E.rB d m) * E.p c m :=
        Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
      rw [hC]; exact E.rB_orth_p hR00 hP01 hg d c
    simp only [Matrix.neg_apply]; linear_combination hSum
  have hB1 : E.Bk 1 = -E.Bk 0 := by
    ext d c
    have hSum : E.Bk 0 d c + E.Bk 1 d c = 0 := by
      simp only [EdgeData.Bk, ← Finset.sum_add_distrib]
      have hC : (∑ m : Bus B, ((if m.1 = 0 then star (E.rA d m) * E.p c m else 0) +
          (if m.1 = 1 then star (E.rA d m) * E.p c m else 0))) =
          ∑ m : Bus B, star (E.rA d m) * E.p c m :=
        Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
      rw [hC]; exact E.rA_orth_p hgL d c
    simp only [Matrix.neg_apply]; linear_combination hSum
  -- Define `T0, S0, S1, g0, a0, b0, cBA`:
  let T0 : ℝ := ∑ m : Bus B, Complex.normSq (k0 m)
  let S0 : ℝ := ∑ m : Bus B, Complex.normSq (n0 m)
  let S1 : ℝ := ∑ m : Bus B, Complex.normSq (n1 m)
  have hT0_eq : (T0 : ℂ) = ∑ m : Bus B, star (k0 m) * k0 m := by
    simp only [T0, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hS0_eq : (S0 : ℂ) = ∑ m : Bus B, star (n0 m) * n0 m := by
    simp only [S0, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hS1_eq : (S1 : ℂ) = ∑ m : Bus B, star (n1 m) * n1 m := by
    simp only [S1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hT0_nn : 0 ≤ T0 := Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
  let g0 : ℝ := (1 + S0 - S1) / 2
  let a0 : ℝ := (1 - S0 - S1) / 2
  let cBA : ℂ := ∑ m : Bus B, star (n0 m) * k0 m
  -- Extract matrix equations from `hMaster`:
  have hM_BB0 : E.Gk 0 = (E.Ak 0)ᴴ * E.Ak 0 + (S0 : ℂ) • (1 : QMat) := by
    ext d c
    have h1 := hMaster E.sB 0 d E.sB 0 c
    simp only [and_self, ↓reduceIte, E.hsNe.symm, star_zero, mul_zero, zero_add] at h1
    rw [h1, hS0_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hM_BB1 : E.Gk 1 = (E.Ak 0)ᴴ * E.Ak 0 + (S1 : ℂ) • (1 : QMat) := by
    ext d c
    have h1 := hMaster E.sB 1 d E.sB 1 c
    simp only [and_self, ↓reduceIte, E.hsNe.symm, star_zero, mul_zero, zero_add,
      Fin.zero_ne_one.symm, hA1, Matrix.neg_apply, star_neg, neg_mul_neg] at h1
    rw [h1, hS1_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hGk0_eq : E.Gk 0 = (g0 : ℂ) • (1 : QMat) := by
    ext d c
    have hSub : (E.Gk 0 - E.Gk 1) d c = ((S0 - S1 : ℝ) : ℂ) * (1 : QMat) d c := by
      rw [hM_BB0, hM_BB1]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_sub]; ring
    have hAdd : (E.Gk 0 + E.Gk 1) d c = (1 : QMat) d c := congrFun (congrFun hGsum d) c
    simp only [Matrix.sub_apply, Matrix.add_apply, Complex.ofReal_sub] at hSub hAdd
    simp only [Matrix.smul_apply, smul_eq_mul, g0, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (1 / 2 : ℂ) * (hAdd + hSub)
  have hGk1_eq : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat) := by
    ext d c
    have hAdd : (E.Gk 0 + E.Gk 1) d c = (1 : QMat) d c := congrFun (congrFun hGsum d) c
    have h0 : E.Gk 0 d c = (g0 : ℂ) * (1 : QMat) d c := by simpa using congrFun (congrFun hGk0_eq d) c
    simp only [Matrix.add_apply] at hAdd
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination hAdd - h0
  have hAhA : (E.Ak 0)ᴴ * E.Ak 0 = (a0 : ℂ) • (1 : QMat) := by
    ext d c
    have h0 := congrFun (congrFun hM_BB0 d) c
    have hG := congrFun (congrFun hGk0_eq d) c
    rw [hG] at h0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g0, a0,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat] at h0 ⊢
    linear_combination -h0
  have hBhB : (E.Bk 0)ᴴ * E.Bk 0 = ((g0 * (1 - g0) - T0 : ℝ) : ℂ) • (1 : QMat) := by
    ext d c
    have h1 := hMaster E.sA 1 d E.sA 0 c
    simp only [Fin.zero_ne_one.symm, and_false, ↓reduceIte, hB1, Matrix.neg_apply, star_neg, neg_mul] at h1
    rw [hGk0_eq, hGk1_eq] at h1
    have hT0' : (∑ m : Bus B, -(star (k0 m) * k0 m)) = -(T0 : ℂ) := by
      rw [hT0_eq, Finset.sum_neg_distrib]
    rw [hT0'] at h1
    have hGprod : ∑ r : Qubit,
        star ((((1 - g0 : ℝ) : ℂ) • (1 : QMat)) r d) * (((g0 : ℂ) • (1 : QMat)) r c) =
        ((g0 * (1 - g0) : ℝ) : ℂ) * (1 : QMat) d c := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.star_def,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      rcases q_eq d with rfl | rfl <;> rcases q_eq c with rfl | rfl <;>
        (simp; try ring)
    have hSumSplit : (∑ r : Qubit,
        (star ((((1 - g0 : ℝ) : ℂ) • (1 : QMat)) r d) * (((g0 : ℂ) • (1 : QMat)) r c) +
          -(star (E.Bk 0 r d) * E.Bk 0 r c))) =
        ((g0 * (1 - g0) : ℝ) : ℂ) * (1 : QMat) d c - ((E.Bk 0)ᴴ * E.Bk 0) d c := by
      rw [Finset.sum_add_distrib, hGprod, Finset.sum_neg_distrib]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sub_eq_add_neg]
    rw [hSumSplit] at h1
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Matrix.one_apply]
    split_ifs at h1 ⊢ with hdc
    · subst hdc; simp only [Matrix.one_apply_eq, mul_one] at h1; linear_combination h1
    · simp only [Matrix.one_apply_ne hdc, mul_zero] at h1; linear_combination h1
  have hAhB : (E.Ak 0)ᴴ * E.Bk 0 = (-cBA) • (1 : QMat) := by
    ext d c
    have h1 := hMaster E.sB 0 d E.sA 0 c
    simp only [E.hsNe.symm, false_and, ↓reduceIte, star_zero, zero_mul, zero_add] at h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, cBA]
    split_ifs at h1 ⊢ with hdc
    · linear_combination -h1
    · simp only [add_zero] at h1; linear_combination -h1
  have hN1N0 : (a0 : ℂ) = ∑ m : Bus B, star (n1 m) * n0 m := by
    have h1 := hMaster E.sB 1 0 E.sB 0 0
    simp only [Fin.zero_ne_one.symm, and_false, ↓reduceIte, E.hsNe.symm, star_zero, mul_zero,
      hA1, Matrix.neg_apply, star_neg, neg_mul] at h1
    have hSumNeg : ∑ r : Qubit, (0 + -(star (E.Ak 0 r 0) * E.Ak 0 r 0)) = -((E.Ak 0)ᴴ * E.Ak 0) 0 0 := by
      simp only [zero_add, Finset.sum_neg_distrib]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hSumNeg, hAhA] at h1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    linear_combination h1
  have hN1K0 : -cBA = ∑ m : Bus B, star (n1 m) * k0 m := by
    have h1 := hMaster E.sB 1 0 E.sA 0 0
    simp only [E.hsNe.symm, false_and, ↓reduceIte, Fin.zero_ne_one.symm, star_zero, zero_mul,
      hA1, Matrix.neg_apply, star_neg, neg_mul] at h1
    have hSumNeg : ∑ r : Qubit, (0 + -(star (E.Ak 0 r 0) * E.Bk 0 r 0)) = -((E.Ak 0)ᴴ * E.Bk 0) 0 0 := by
      simp only [zero_add, Finset.sum_neg_distrib]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hSumNeg, hAhB] at h1
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    linear_combination h1
  -- Nonnegativity of `g0, 1 - g0, a0, b0`:
  have hg0_nn : 0 ≤ g0 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hGk0_eq 0) 0)
    simp only [EdgeData.Gk, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re] at h0
    rw [← h0, Complex.re_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    by_cases hm : m.1 = 0
    · simp only [hm, ↓reduceIte, star_mul_self_re]; exact Complex.normSq_nonneg _
    · simp [hm]
  have hg0_le : g0 ≤ 1 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hGk1_eq 0) 0)
    simp only [EdgeData.Gk, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_re] at h0
    have hNN : 0 ≤ 1 - g0 := by
      rw [← h0, Complex.re_sum]
      refine Finset.sum_nonneg fun m _ => ?_
      by_cases hm : m.1 = 1
      · simp only [hm, ↓reduceIte, star_mul_self_re]; exact Complex.normSq_nonneg _
      · simp [hm]
    linarith
  have ha0_nn : 0 ≤ a0 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hAhA 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_re] at h0
    rw [← h0, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _
  let b0 : ℝ := g0 * (1 - g0) - T0
  have hb0_nn : 0 ≤ b0 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hBhB 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_re] at h0
    change 0 ≤ g0 * (1 - g0) - T0
    rw [← h0, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => by rw [star_mul_self_re]; exact Complex.normSq_nonneg _
  refine ⟨g0, a0, b0, T0, S0, S1, cBA, k0, n0, n1,
    hg0_nn, hg0_le, ha0_nn, hb0_nn, hT0_nn, hS0_nn, hS1_nn,
    by ring, rfl, rfl, hGk0_eq, hGk1_eq, hA1, hB1, hAhA, hBhB, hAhB,
    hSupp0, hOutEq, hT0_eq, hS0_eq, hS1_eq, rfl, hN1N0, hN1K0⟩

/-- **Step 3 (`g_0 ∈ {0, 1}` Elimination):**
If `p_c` is supported entirely on a single order `k0` (`∀ c m, m.1 ≠ k0 → E.p c m = 0`),
then `w1 := ∑_{m ∉ E.C} star (n_{k0} m) |m⟩` satisfies `g(|c, w1⟩) = pauliZ c c • |sB, p_c⟩`,
and `matter(gᴴ * D * g)(|α⟩⟨w1|)_{(0, b1), (1, b2)} = -2 LA(k0)[sA,sA] star(LA(k0)[sA,sB]) *
(LB(k0) * ω_{01} * LB(k0)ᴴ)_{b1, b2} ≠ 0`, contradicting `ctx.hAnn (gᴴ * D * g)`! -/
private lemma EdgeData.single_order_p_false {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (k0 : Qubit) (hSingle : ∀ (c : Qubit) (m : Bus B), m.1 ≠ k0 → E.p c m = 0)
    (nK : Bus B → ℂ) (hnSupp : ∀ m, compOf h.H h.hermitian m = E.C → nK m = 0)
    (hnOut : ∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
      (∑ l : Bus B, if l.1 = k0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = nK m * pauliZ d c)
    (hNorm1 : (1 : ℂ) = ∑ m : Bus B, star (nK m) * nK m) :
    False := by
  -- Define `w1 m := nK m` (unit vector supported strictly outside `E.C`):
  let w1 : Bus B → ℂ := nK
  have hw1_supp (m : Bus B) (hm : compOf h.H h.hermitian m = E.C) : w1 m = 0 := hnSupp m hm
  have hw1_norm : ∑ m : Bus B, star (w1 m) * w1 m = 1 := hNorm1.symm
  -- Compute `gᴴ *ᵥ |sB, p_c⟩ = pauliZ c c • |c, w1⟩`, hence `g *ᵥ |c, w1⟩ = pauliZ c c • |sB, p_c⟩`!
  have hgH_sBp (c r : Qubit) (m : Bus B) :
      (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sB then E.p c x.2 else 0)) (r, m) =
      if r = c then pauliZ c c * w1 m else 0 := by
    have hSum : (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sB then E.p c x.2 else 0)) (r, m) =
        ∑ l : Bus B, if l.1 = k0 then star (g (E.sB, l) (r, m)) * E.p c l else 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single E.sB]
      · refine Finset.sum_congr rfl fun l _ => by
          by_cases hl : l.1 = k0
          · simp [Matrix.conjTranspose_apply, hl]
          · simp [hSingle c l hl, hl]
      · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
      · intro hs; exact (hs (Finset.mem_univ E.sB)).elim
    by_cases hm : compOf h.H h.hermitian m = E.C
    · simp only [hw1_supp m hm, mul_zero, ite_self]
      have hV0 (u : Bus B → ℂ) (hu : ∑ l : Bus B, star ((gBlk g E.sB r *ᵥ u) l) * E.p c l = 0) :
          ∑ x : Bus B, star (u x) * (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, x) = 0 := by
        have hLHS : ∑ x : Bus B, star (u x) *
              (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, x) =
            ∑ l : Bus B, star ((gBlk g E.sB r *ᵥ u) l) * E.p c l := by
          have hStep (x : Bus B) :
              (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, x) =
              ∑ l : Bus B, star (g (E.sB, l) (r, x)) * E.p c l := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single E.sB]
            · simp [Matrix.conjTranspose_apply]
            · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
            · intro hs; exact (hs (Finset.mem_univ E.sB)).elim
          simp_rw [hStep, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hLHS, hu]
      have hα0 : ∑ x : Bus B, star (E.α x) *
          (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, x) = 0 := by
        refine hV0 E.α (Finset.sum_eq_zero fun l _ => ?_)
        have hMv : (gBlk g E.sB r *ᵥ E.α) l =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = r then E.α y.2 else 0)) (E.sB, l) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · simp [Matrix.mulVec, dotProduct, gBlk]
          · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        rw [hMv, E.g_mulVec_α r E.sB l, if_neg E.hsNe.symm, star_zero, zero_mul]
      have hαp0 : ∑ x : Bus B, star (E.αp x) *
          (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, x) = 0 := by
        exact hV0 E.αp (E.rB_orth_p hR00 hP01 hg r c)
      rw [E.sum_C _ (fun x h1 h2 => by simp [E.hα_def, h1, h2])] at hα0
      rw [E.sum_C _ (fun x h1 h2 => by simp [E.hαp_def, h1, h2])] at hαp0
      simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, star_neg, star_mul',
        Complex.star_def, Complex.conj_ofReal] at hα0 hαp0
      have hcsC : ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) = 1 := by exact_mod_cast E.hcs
      have he1C : E.e1 * (starRingEnd ℂ) E.e1 = 1 := by rw [mul_comm]; exact E.he1
      rcases E.hOnly m hm with rfl | rfl
      · linear_combination (E.cu : ℂ) * hα0 - (E.su : ℂ) * hαp0 -
          (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, E.u) * hcsC
      · linear_combination E.e1 * (E.su : ℂ) * hα0 + E.e1 * (E.cu : ℂ) * hαp0 -
          (gᴴ *ᵥ (fun y : Qubit × Bus B => if y.1 = E.sB then E.p c y.2 else 0)) (r, E.v) *
            (hcsC + ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) * he1C)
    · rw [hSum, hnOut m r c hm]
      rcases q_eq r with rfl | rfl <;> rcases q_eq c with rfl | rfl <;>
        (simp [w1, pauliZ]; try ring)
  have hgH_sAp (c r : Qubit) (m : Bus B) :
      (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sA then E.p c x.2 else 0)) (r, m) =
      if r = c then E.α m else 0 := by
    have hVec : (fun x : Qubit × Bus B => if x.1 = E.sA then E.p c x.2 else 0) =
        g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then E.α x.2 else 0) := by
      ext ⟨q, l⟩; exact (E.g_mulVec_α c q l).symm
    rw [hVec, Matrix.mulVec_mulVec, hgL, Matrix.one_mulVec]
  have hg_w1 (c q : Qubit) (l : Bus B) :
      (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then w1 x.2 else 0)) (q, l) =
      if q = E.sB then pauliZ c c * E.p c l else 0 := by
    have hZ2 : pauliZ c c * pauliZ c c = 1 := by rcases q_eq c with rfl | rfl <;> simp [pauliZ]
    have hEq : (fun x : Qubit × Bus B => if x.1 = c then w1 x.2 else 0) =
        pauliZ c c • (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sB then E.p c x.2 else 0)) := by
      ext ⟨r, m⟩
      simp only [Pi.smul_apply, smul_eq_mul, hgH_sBp]
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte]; rw [← mul_assoc, hZ2, one_mul]
      · simp [hrc]
    rw [hEq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgR, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  -- Compute `(gᴴ * D * g)` applied to `|c, b, α⟩` and `|c, b, w1⟩`!
  let W : Gate (Bus B) := (localLiftA g)ᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g
  have hW_mem : W ∈ ctx.G :=
    ctx.hG_mul _ (ctx.hG_mul _ (ctx.hG_adj _ hg) _ ctx.hD_mem) _ hg
  have hLiftAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
    by_cases hb : b1 = b2
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  have hW_act_α (c b : Qubit) (q r : Qubit) (m : Bus B) :
      ∑ x : Bus B, W ((q, r), m) ((c, b), x) * E.α x =
      if q = c then
        ctx.LB k0 r b * (ctx.LA k0 E.sA E.sA * E.α m + pauliZ c c * ctx.LA k0 E.sB E.sA * w1 m)
      else 0 := by
    have hD_entry (a1 y1 a2 y2 : Qubit) (m1 m2 : Bus B) :
        sharedTemporalOp (B := B) ctx.LA ctx.LB ((a1, y1), m1) ((a2, y2), m2) =
        if m1 = m2 then ctx.LA m1.1 a1 a2 * ctx.LB m1.1 y1 y2 else 0 := by
      by_cases hm : m1 = m2
      · subst hm; rcases q_eq m1.1 with hm1 | hm1 <;>
          simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm1]
      · simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
    -- Expand `W = localLiftA gᴴ * D * localLiftA g`:
    have hStep1 (a2 y2 : Qubit) (l : Bus B) :
        ∑ x : Bus B, (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, y2), l) ((c, b), x) * E.α x =
        ctx.LA k0 a2 E.sA * ctx.LB k0 y2 b * E.p c l := by
      have hDG (x : Bus B) :
          (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, y2), l) ((c, b), x) =
          ∑ a1 : Qubit, (ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b) * g (a1, l) (c, x) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single l]
          · simp [hD_entry]
          · intro l1 _ hl1; simp [hD_entry, hl1.symm]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
        · intro y1 _ hy1; exact Finset.sum_eq_zero fun l1 _ => by simp [hy1]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      simp_rw [hDG, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hGα (a1 : Qubit) : ∑ x : Bus B, g (a1, l) (c, x) * E.α x = if a1 = E.sA then E.p c l else 0 := by
        have hMv : ∑ x : Bus B, g (a1, l) (c, x) * E.α x =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then E.α y.2 else 0)) (a1, l) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        rw [hMv, E.g_mulVec_α]
      have hPull (a1 : Qubit) :
          ∑ x : Bus B, ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b * g (a1, l) (c, x) * E.α x =
          (ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b) * (if a1 = E.sA then E.p c l else 0) := by
        rw [← hGα a1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hPull]
      rw [Finset.sum_eq_single E.sA]
      · by_cases hl : l.1 = k0
        · simp [hl]
        · simp [hSingle c l hl]
      · intro a1 _ ha1; simp [ha1]
      · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
    have hExp : ∑ x : Bus B, W ((q, r), m) ((c, b), x) * E.α x =
        ∑ a2 : Qubit, ∑ l : Bus B, gᴴ (q, m) (a2, l) * (ctx.LA k0 a2 E.sA * ctx.LB k0 r b * E.p c l) := by
      have hWmul (x : Bus B) :
          W ((q, r), m) ((c, b), x) =
          ∑ a2 : Qubit, ∑ l : Bus B, gᴴ (q, m) (a2, l) *
            (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, r), l) ((c, b), x) := by
        have hW_assoc : W = localLiftA gᴴ * (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) := by
          simp only [W, hLiftAdj, Matrix.mul_assoc]
        rw [hW_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun l _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl]
        · intro y2 _ hy2; exact Finset.sum_eq_zero fun l _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_neg hy2.symm, zero_mul]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      simp_rw [hWmul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => by
        rw [← hStep1 a2 r l, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hExp]
    have hSplitA2 : ∑ a2 : Qubit, ∑ l : Bus B, gᴴ (q, m) (a2, l) * (ctx.LA k0 a2 E.sA * ctx.LB k0 r b * E.p c l) =
        (ctx.LA k0 E.sA E.sA * ctx.LB k0 r b) *
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sA then E.p c x.2 else 0)) (q, m) +
        (ctx.LA k0 E.sB E.sA * ctx.LB k0 r b) *
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sB then E.p c x.2 else 0)) (q, m) := by
      have hTermS (s : Qubit) :
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = s then E.p c x.2 else 0)) (q, m) =
          ∑ l : Bus B, gᴴ (q, m) (s, l) * E.p c l := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      rw [hTermS E.sA, hTermS E.sB, Finset.sum_eq_add E.sA E.sB E.hsNe]
      · simp only [Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
      · intro a2 _ h2; exact (h2.2 (qubit_ne_eq E.hsNe h2.1)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
    rw [hSplitA2, hgH_sAp, hgH_sBp]
    by_cases hqc : q = c
    · subst hqc; simp only [↓reduceIte]; ring
    · simp [hqc]
  have hW_act_w1 (c b : Qubit) (q r : Qubit) (m : Bus B) :
      ∑ x : Bus B, W ((q, r), m) ((c, b), x) * w1 x =
      if q = c then
        ctx.LB k0 r b * (pauliZ c c * ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m)
      else 0 := by
    have hD_entry (a1 y1 a2 y2 : Qubit) (m1 m2 : Bus B) :
        sharedTemporalOp (B := B) ctx.LA ctx.LB ((a1, y1), m1) ((a2, y2), m2) =
        if m1 = m2 then ctx.LA m1.1 a1 a2 * ctx.LB m1.1 y1 y2 else 0 := by
      by_cases hm : m1 = m2
      · subst hm; rcases q_eq m1.1 with hm1 | hm1 <;>
          simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm1]
      · simp [sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
    have hStep1 (a2 y2 : Qubit) (l : Bus B) :
        ∑ x : Bus B, (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, y2), l) ((c, b), x) * w1 x =
        pauliZ c c * ctx.LA k0 a2 E.sB * ctx.LB k0 y2 b * E.p c l := by
      have hDG (x : Bus B) :
          (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, y2), l) ((c, b), x) =
          ∑ a1 : Qubit, (ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b) * g (a1, l) (c, x) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single l]
          · simp [hD_entry]
          · intro l1 _ hl1; simp [hD_entry, hl1.symm]
          · intro hl; exact (hl (Finset.mem_univ l)).elim
        · intro y1 _ hy1; exact Finset.sum_eq_zero fun l1 _ => by simp [hy1]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      simp_rw [hDG, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hGw (a1 : Qubit) : ∑ x : Bus B, g (a1, l) (c, x) * w1 x = if a1 = E.sB then pauliZ c c * E.p c l else 0 := by
        have hMv : ∑ x : Bus B, g (a1, l) (c, x) * w1 x =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then w1 y.2 else 0)) (a1, l) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        rw [hMv, hg_w1]
      have hPull (a1 : Qubit) :
          ∑ x : Bus B, ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b * g (a1, l) (c, x) * w1 x =
          (ctx.LA l.1 a2 a1 * ctx.LB l.1 y2 b) * (if a1 = E.sB then pauliZ c c * E.p c l else 0) := by
        rw [← hGw a1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hPull]
      rw [Finset.sum_eq_single E.sB]
      · by_cases hl : l.1 = k0
        · simp [hl]; ring
        · simp [hSingle c l hl]
      · intro a1 _ ha1; simp [ha1]
      · intro hs; exact (hs (Finset.mem_univ E.sB)).elim
    have hExp : ∑ x : Bus B, W ((q, r), m) ((c, b), x) * w1 x =
        ∑ a2 : Qubit, ∑ l : Bus B, gᴴ (q, m) (a2, l) * (pauliZ c c * ctx.LA k0 a2 E.sB * ctx.LB k0 r b * E.p c l) := by
      have hWmul (x : Bus B) :
          W ((q, r), m) ((c, b), x) =
          ∑ a2 : Qubit, ∑ l : Bus B, gᴴ (q, m) (a2, l) *
            (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) ((a2, r), l) ((c, b), x) := by
        have hW_assoc : W = localLiftA gᴴ * (sharedTemporalOp (B := B) ctx.LA ctx.LB * localLiftA g) := by
          simp only [W, hLiftAdj, Matrix.mul_assoc]
        rw [hW_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun l _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl]
        · intro y2 _ hy2; exact Finset.sum_eq_zero fun l _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_neg hy2.symm, zero_mul]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      simp_rw [hWmul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => by
        rw [← hStep1 a2 r l, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hExp]
    have hSplitA2 : ∑ a2 : Qubit, ∑ l : Bus B,
          gᴴ (q, m) (a2, l) * (pauliZ c c * ctx.LA k0 a2 E.sB * ctx.LB k0 r b * E.p c l) =
        (pauliZ c c * ctx.LA k0 E.sA E.sB * ctx.LB k0 r b) *
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sA then E.p c x.2 else 0)) (q, m) +
        (pauliZ c c * ctx.LA k0 E.sB E.sB * ctx.LB k0 r b) *
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = E.sB then E.p c x.2 else 0)) (q, m) := by
      have hTermS (s : Qubit) :
          (gᴴ *ᵥ (fun x : Qubit × Bus B => if x.1 = s then E.p c x.2 else 0)) (q, m) =
          ∑ l : Bus B, gᴴ (q, m) (s, l) * E.p c l := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single s]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      rw [hTermS E.sA, hTermS E.sB, Finset.sum_eq_add E.sA E.sB E.hsNe]
      · simp only [Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
      · intro a2 _ h2; exact (h2.2 (qubit_ne_eq E.hsNe h2.1)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
    rw [hSplitA2, hgH_sAp, hgH_sBp]
    have hZ2 : pauliZ c c * pauliZ c c = 1 := by rcases q_eq c with rfl | rfl <;> simp [pauliZ]
    by_cases hqc : q = c
    · subst hqc; simp only [↓reduceIte]; linear_combination ctx.LA k0 E.sB E.sB * ctx.LB k0 r b * w1 m * hZ2
    · simp [hqc]
  -- Now evaluate `matter(W)(|α⟩⟨w1|)` at `(0, r1), (1, r2)`!
  let Xaw : CMatrix (Bus B) (Bus B) := fun x y => E.α x * star (w1 y)
  have hXaw_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T Xaw := by
    refine (h.kernel Xaw).mpr ⟨fun m => ?_, ?_⟩
    · by_cases hm : compOf h.H h.hermitian m = E.C
      · simp [Xaw, hw1_supp m hm]
      · simp [Xaw, E.α_supp m hm]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Xaw]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : compOf h.H h.hermitian y = E.C
      · by_cases hx : compOf h.H h.hermitian x = E.C
        · simp [hw1_supp x hx]
        · have hH0 : h.H x y = 0 := by
            by_contra hne
            have hEq := (compOf_eq_iff h.H h.hermitian x y).mpr
              (Relation.ReflTransGen.single ⟨fun e => hne (e ▸ h.diagonal_zero x), hne⟩)
            exact hx (hEq.trans hy)
          simp [hH0]
      · simp [E.α_supp y hy]
  -- Compute `(matter W Xaw) (0, r1) (1, r2) = -2 * LA(k0)[sA,sA] * star(LA(k0)[sA,sB]) * (LB(k0) ω_{01} LB(k0)ᴴ)_{r1,r2}`:
  have hMat01 (r1 r2 : Qubit) :
      partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Xaw) * Wᴴ) (0, r1) (1, r2) =
      (-2 * ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sA E.sB)) *
        (∑ b1 : Qubit, ∑ b2 : Qubit, ctx.LB k0 r1 b1 * ctx.ω.matrix (0, b1) (1, b2) * star (ctx.LB k0 r2 b2)) := by
    simp only [partialTraceRight]
    have hPerM (m : Bus B) :
        (W * (ctx.ω.matrix ⊗ₖ Xaw) * Wᴴ) ((0, r1), m) ((1, r2), m) =
        ∑ b1 : Qubit, ∑ b2 : Qubit, ctx.ω.matrix (0, b1) (1, b2) *
          (ctx.LB k0 r1 b1 * (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m)) *
          star (ctx.LB k0 r2 b2 * (-ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
      have hL (c2 b2 : Qubit) (y : Bus B) :
          (W * (ctx.ω.matrix ⊗ₖ Xaw)) ((0, r1), m) ((c2, b2), y) =
          (∑ b1 : Qubit, ctx.ω.matrix (0, b1) (c2, b2) *
            (ctx.LB k0 r1 b1 * (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m))) * star (w1 y) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        have hIn (c1 b1 : Qubit) :
            ∑ x : Bus B, W ((0, r1), m) ((c1, b1), x) * (ctx.ω.matrix (c1, b1) (c2, b2) * (E.α x * star (w1 y))) =
            (ctx.ω.matrix (c1, b1) (c2, b2) * star (w1 y)) * (∑ x : Bus B, W ((0, r1), m) ((c1, b1), x) * E.α x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        simp_rw [Matrix.kroneckerMap_apply, Xaw, hIn, hW_act_α]
        rw [Finset.sum_eq_single (0 : Qubit)]
        · simp only [↓reduceIte, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b1 _ => by ring
        · intro c1 _ hc1; exact Finset.sum_eq_zero fun b1 _ => by simp [hc1.symm]
        · intro h0; exact (h0 (Finset.mem_univ 0)).elim
      simp_rw [hL]
      have hSumY (c2 b2 : Qubit) :
          ∑ y : Bus B,
            (∑ b1 : Qubit, ctx.ω.matrix (0, b1) (c2, b2) *
              (ctx.LB k0 r1 b1 * (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m))) *
            star (w1 y) * Wᴴ ((c2, b2), y) ((1, r2), m) =
          (∑ b1 : Qubit, ctx.ω.matrix (0, b1) (c2, b2) *
            (ctx.LB k0 r1 b1 * (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m))) *
          star (∑ y : Bus B, W ((1, r2), m) ((c2, b2), y) * w1 y) := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Matrix.conjTranspose_apply, star_mul']; ring
      simp_rw [hSumY, hW_act_w1]
      have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
      rw [Finset.sum_eq_single (1 : Qubit)]
      · simp only [↓reduceIte, hZ11, neg_mul, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
      · intro c2 _ hc2; exact Finset.sum_eq_zero fun b2 _ => by simp [hc2.symm]
      · intro h1; exact (h1 (Finset.mem_univ 1)).elim
    simp_rw [hPerM]
    rw [Finset.sum_comm]
    have hSwap1 : ∑ b1 : Qubit, ∑ m : Bus B, ∑ b2 : Qubit,
          ctx.ω.matrix (0, b1) (1, b2) *
            (ctx.LB k0 r1 b1 * (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m)) *
            star (ctx.LB k0 r2 b2 * (-ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m)) =
        ∑ b1 : Qubit, ∑ b2 : Qubit,
          (ctx.LB k0 r1 b1 * ctx.ω.matrix (0, b1) (1, b2) * star (ctx.LB k0 r2 b2)) *
          ∑ m : Bus B,
            (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m) *
            star (-ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m) := by
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [star_mul']; ring
    rw [hSwap1]
    have hMsum : ∑ m : Bus B,
          (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m) *
          star (-ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m) =
        -2 * ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sA E.sB) := by
      have hαw : ∑ m : Bus B, E.α m * star (w1 m) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          by_cases hm : compOf h.H h.hermitian m = E.C
          · simp [hw1_supp m hm]
          · simp [E.α_supp m hm]
      have hwα : ∑ m : Bus B, w1 m * star (E.α m) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          by_cases hm : compOf h.H h.hermitian m = E.C
          · simp [hw1_supp m hm]
          · simp [E.α_supp m hm]
      have hαα : ∑ m : Bus B, E.α m * star (E.α m) = 1 := by
        rw [← E.α_norm]; refine Finset.sum_congr rfl fun m _ => by ring
      have hww : ∑ m : Bus B, w1 m * star (w1 m) = 1 := by
        rw [← hw1_norm]; refine Finset.sum_congr rfl fun m _ => by ring
      have hExpM : ∑ m : Bus B,
            (ctx.LA k0 E.sA E.sA * E.α m + ctx.LA k0 E.sB E.sA * w1 m) *
            star (-ctx.LA k0 E.sA E.sB * E.α m + ctx.LA k0 E.sB E.sB * w1 m) =
          -(ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sA E.sB)) * (∑ m : Bus B, E.α m * star (E.α m)) +
          (ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sB E.sB)) * (∑ m : Bus B, E.α m * star (w1 m)) -
          (ctx.LA k0 E.sB E.sA * star (ctx.LA k0 E.sA E.sB)) * (∑ m : Bus B, w1 m * star (E.α m)) +
          (ctx.LA k0 E.sB E.sA * star (ctx.LA k0 E.sB E.sB)) * (∑ m : Bus B, w1 m * star (w1 m)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by
          simp only [star_add, star_mul', star_neg]; ring
      rw [hExpM, hαα, hαw, hwα, hww]
      -- Unitarity of `ctx.LA k0`: `LA[sA,sA] star(LA[sA,sB]) + LA[sB,sA] star(LA[sB,sB]) = 0`!
      have hUnit : ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sA E.sB) +
          ctx.LA k0 E.sB E.sA * star (ctx.LA k0 E.sB E.sB) = 0 := by
        have hU := congrFun (congrFun (ctx.hLA_unit k0).1 E.sA) E.sB
        have hSt := congrArg star hU
        rw [Matrix.mul_apply, Matrix.one_apply_ne E.hsNe, star_zero, star_sum] at hSt
        rw [Finset.sum_eq_add E.sA E.sB E.hsNe] at hSt
        · simp only [Matrix.conjTranspose_apply, star_mul', star_star] at hSt
          linear_combination hSt
        · intro x _ h2; exact (h2.2 (qubit_ne_eq E.hsNe h2.1)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
      linear_combination hUnit
    simp_rw [hMsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b2 _ => by ring
  -- Now contradict `ctx.hAnn W hW_mem Xaw hXaw_ker` using `LA(k0)` entries nonzero and `omega_01_ne_zero`!
  have hLA_nz (a b : Qubit) : ctx.LA k0 a b ≠ 0 := by
    rcases q_eq k0 with rfl | rfl
    · exact c4_LA0_entries_ne_zero ctx hR00 a b
    · obtain ⟨w, hw, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
      have hwNe : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
      have hE : ctx.LA 1 a b = w * pauliZ a a * ctx.LA 0 a b * pauliZ b b := by
        rw [hLA1]; simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
        rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
          (simp [pauliZ]; try ring)
      rw [hE]
      have hZa : pauliZ a a ≠ 0 := by rcases q_eq a with rfl | rfl <;> simp [pauliZ]
      have hZb : pauliZ b b ≠ 0 := by rcases q_eq b with rfl | rfl <;> simp [pauliZ]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hwNe hZa) (c4_LA0_entries_ne_zero ctx hR00 a b)) hZb
  have hCoeffNe : (-2 * ctx.LA k0 E.sA E.sA * star (ctx.LA k0 E.sA E.sB)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (hLA_nz E.sA E.sA)) (star_ne_zero.mpr (hLA_nz E.sA E.sB))
  let Ω01 : QMat := fun b1 b2 => ctx.ω.matrix (0, b1) (1, b2)
  have hConj0 : ctx.LB k0 * Ω01 * (ctx.LB k0)ᴴ = 0 := by
    ext r1 r2
    have h0 := congrFun (congrFun (ctx.hAnn W hW_mem Xaw hXaw_ker).1 (0, r1)) (1, r2)
    rw [hMat01 r1 r2] at h0
    have hFac := (mul_eq_zero.mp h0).resolve_left hCoeffNe
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply, Ω01, Fin.sum_univ_two] at hFac ⊢
    linear_combination hFac
  have hΩ0 : Ω01 = 0 := by
    calc Ω01 = ((ctx.LB k0)ᴴ * ctx.LB k0) * Ω01 * ((ctx.LB k0)ᴴ * ctx.LB k0) := by
          rw [(ctx.hLB_unit k0).1, Matrix.one_mul, Matrix.mul_one]
      _ = (ctx.LB k0)ᴴ * (ctx.LB k0 * Ω01 * (ctx.LB k0)ᴴ) * ctx.LB k0 := by noncomm_ring
      _ = 0 := by rw [hConj0]; simp
  obtain ⟨b1, b2, hbne⟩ := omega_01_ne_zero ctx h
  exact hbne (congrFun (congrFun hΩ0 b1) b2)

/-- **Step 3b (`0 < g0 < 1`):** Immediate corollary of `order_matrices` + `single_order_p_false`. -/
private lemma EdgeData.g0_pos_lt_one {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    {g0 a0 S0 S1 : ℝ} {k0 n0 n1 : Bus B → ℂ}
    (hg0_nn : 0 ≤ g0) (hg0_le : g0 ≤ 1) (ha0_nn : 0 ≤ a0) (hS0_nn : 0 ≤ S0) (hS1_nn : 0 ≤ S1)
    (hg0_eq : g0 = (1 + S0 - S1) / 2) (ha0_eq : a0 = (1 - S0 - S1) / 2)
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat)) (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hSupp0 : ∀ m : Bus B, compOf h.H h.hermitian m = E.C → k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0)
    (hOutEq : ∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c)
    (hS0_eq : (S0 : ℂ) = ∑ m : Bus B, star (n0 m) * n0 m)
    (hS1_eq : (S1 : ℂ) = ∑ m : Bus B, star (n1 m) * n1 m) :
    0 < g0 ∧ g0 < 1 := by
  have hZeroEntry (k : Qubit) (hGkZ : E.Gk k = 0) (c : Qubit) (m : Bus B) (hm : m.1 = k) : E.p c m = 0 := by
    have h0 := congrArg Complex.re (congrFun (congrFun hGkZ c) c)
    simp only [EdgeData.Gk, Matrix.zero_apply, Complex.zero_re, Complex.re_sum] at h0
    have hTerm : ∀ l ∈ (Finset.univ : Finset (Bus B)),
        0 ≤ (if l.1 = k then star (E.p c l) * E.p c l else 0).re := by
      intro l _; by_cases hl : l.1 = k
      · simp only [hl, ↓reduceIte, star_mul_self_re]; exact Complex.normSq_nonneg _
      · simp [hl]
    have hM := (Finset.sum_eq_zero_iff_of_nonneg hTerm).mp h0 m (Finset.mem_univ m)
    simp only [hm, ↓reduceIte, star_mul_self_re] at hM
    exact Complex.normSq_eq_zero.mp hM
  constructor
  · refine lt_of_le_of_ne hg0_nn fun hg0 => ?_
    have h0 : g0 = 0 := hg0.symm
    have hS1_one : S1 = 1 := by linarith
    have hGk0Z : E.Gk 0 = 0 := by rw [hGk0, h0]; simp
    refine E.single_order_p_false hR00 hP01 hg hgL hgR 1 ?_ n1
      (fun m hm => (hSupp0 m hm).2.2) (fun m d c hm => (hOutEq m d c hm).2.2.2) ?_
    · intro c m hm
      have hm0 : m.1 = 0 := by rcases q_eq m.1 with h1 | h1; exact h1; exact (hm h1).elim
      exact hZeroEntry 0 hGk0Z c m hm0
    · rw [← hS1_eq, hS1_one]; simp
  · refine lt_of_le_of_ne hg0_le fun hg1 => ?_
    have hS0_one : S0 = 1 := by linarith
    have hGk1Z : E.Gk 1 = 0 := by rw [hGk1, hg1]; simp
    refine E.single_order_p_false hR00 hP01 hg hgL hgR 0 ?_ n0
      (fun m hm => (hSupp0 m hm).2.1) (fun m d c hm => (hOutEq m d c hm).2.2.1) ?_
    · intro c m hm
      have hm1 : m.1 = 1 := by rcases q_eq m.1 with h1 | h1; exact (hm h1).elim; exact h1
      exact hZeroEntry 1 hGk1Z c m hm1
    · rw [← hS0_eq, hS0_one]; simp

/-- **Reusable `D' * g` on `X_anti` Commutator Lemma:**
For ANY clock pair `(LA', LB')` with `sharedTemporalOp LA' LB' ∈ ctx.G` (applied to BOTH `D` and `Dᴴ`!),
`M_0` commutes with `((LA' 0)ᴴ * LA' 1) ⊗ₖ ((LB' 0)ᴴ * LB' 1)`! -/
private lemma EdgeData.D_mul_g_Xanti_comm {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hg : localLiftA g ∈ ctx.G)
    (_hA1 : E.Ak 1 = -E.Ak 0) (_hB1 : E.Bk 1 = -E.Bk 0)
    (LA' LB' : Qubit → QMat)
    (hLA'U : ∀ k, (LA' k)ᴴ * LA' k = 1 ∧ LA' k * (LA' k)ᴴ = 1)
    (hLB'U : ∀ k, (LB' k)ᴴ * LB' k = 1 ∧ LB' k * (LB' k)ᴴ = 1)
    (hD'_mem : sharedTemporalOp (B := B) LA' LB' ∈ ctx.G) :
    let M0 : CMatrix Path Path := fun p1 p2 =>
      if p1.1 = E.sA ∧ p2.1 = E.sA then slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) p1.2 p2.2
      else if p1.1 = E.sA ∧ p2.1 = E.sB then slB ctx (E.Ak 0) p1.2 p2.2
      else if p1.1 = E.sB ∧ p2.1 = E.sA then -(slB ctx (E.Ak 0))ᴴ p1.2 p2.2
      else 0
    let U : CMatrix Path Path := ((LA' 0)ᴴ * LA' 1) ⊗ₖ ((LB' 0)ᴴ * LB' 1)
    U * M0 = M0 * U := by
  intro M0 U
  let Xanti : CMatrix (Bus B) (Bus B) := fun x y => E.α x * star (E.αp y) - E.αp x * star (E.α y)
  let D' : Gate (Bus B) := sharedTemporalOp (B := B) LA' LB'
  have hDG_mem : D' * localLiftA g ∈ ctx.G := ctx.hG_mul _ hD'_mem _ hg
  -- Compute order-`k` partial trace of `localLiftA g * (ω ⊗ Xanti) * (localLiftA g)ᴴ`:
  let Mk (k : Qubit) : CMatrix Path Path := fun p1 p2 =>
    ∑ m : Bus B, if m.1 = k then
      (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) (p1, m) (p2, m) else 0
  have hMk0 : Mk 0 = M0 := by
    ext ⟨r1, b1⟩ ⟨r2, b2⟩
    have hPerM (m : Bus B) :
        (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) ((r1, b1), m) ((r2, b2), m) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
          ((if r1 = E.sA then E.p c1 m else 0) * star (if r2 = E.sA then E.rA c2 m else E.rB c2 m) -
           (if r1 = E.sA then E.rA c1 m else E.rB c1 m) * star (if r2 = E.sA then E.p c2 m else 0)) := by
      -- Expand via `localLiftA_apply` (same 10-line pattern as `matter_liftA_gen`):
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
      have hL (a2 b2' : Qubit) (y : Bus B) :
          (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti)) ((r1, b1), m) ((a2, b2'), y) =
          ∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ctx.ω.matrix (c1, b1) (a2, b2') * Xanti x y) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Path => _)]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_eq_single b1]
        · refine Finset.sum_congr rfl fun x _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl, Matrix.kroneckerMap_apply]
        · intro b1' _ hb1'; exact Finset.sum_eq_zero fun x _ => by
            rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_neg hb1'.symm, zero_mul]
        · intro hb; exact (hb (Finset.mem_univ b1)).elim
      have hOuter (a2 : Qubit) :
          ∑ b2' : Qubit, ∑ y : Bus B,
            (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti)) ((r1, b1), m) ((a2, b2'), y) *
            (localLiftA g)ᴴ ((a2, b2'), y) ((r2, b2), m) =
          ∑ y : Bus B,
            (∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ctx.ω.matrix (c1, b1) (a2, b2) * Xanti x y)) *
            star (g (r2, m) (a2, y)) := by
        rw [Finset.sum_eq_single b2]
        · refine Finset.sum_congr rfl fun y _ => by
            rw [hL a2 b2 y, Matrix.conjTranspose_apply,
              HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, if_pos rfl]
        · intro b2' _ hb2'; exact Finset.sum_eq_zero fun y _ => by
            rw [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
              if_neg hb2'.symm, star_zero, mul_zero]
        · intro hb; exact (hb (Finset.mem_univ b2)).elim
      simp_rw [hOuter]
      have hGα (r c : Qubit) : ∑ x : Bus B, g (r, m) (c, x) * E.α x = if r = E.sA then E.p c m else 0 := by
        have hMv : ∑ x : Bus B, g (r, m) (c, x) * E.α x =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then E.α y.2 else 0)) (r, m) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        rw [hMv, E.g_mulVec_α]
      have hGαp (r c : Qubit) : ∑ x : Bus B, g (r, m) (c, x) * E.αp x = if r = E.sA then E.rA c m else E.rB c m := by
        have hMv : ∑ x : Bus B, g (r, m) (c, x) * E.αp x =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = c then E.αp y.2 else 0)) (r, m) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
          · simp
          · intro a _ ha; exact Finset.sum_eq_zero fun x _ => by simp [ha]
          · intro hc; exact (hc (Finset.mem_univ c)).elim
        rw [hMv, E.g_mulVec_αp]
      calc ∑ c2 : Qubit, ∑ y : Bus B,
              (∑ c1 : Qubit, ∑ x : Bus B, g (r1, m) (c1, x) * (ctx.ω.matrix (c1, b1) (c2, b2) * Xanti x y)) *
              star (g (r2, m) (c2, y))
          = ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
              ∑ x : Bus B, ∑ y : Bus B, g (r1, m) (c1, x) * Xanti x y * star (g (r2, m) (c2, y)) := by
            rw [Finset.sum_comm]
            -- Swap `(c2, y)` and `(c1, x)`:
            have hSw (c2 : Qubit) :
                ∑ y : Bus B, (∑ c1 : Qubit, ∑ x : Bus B,
                  g (r1, m) (c1, x) * (ctx.ω.matrix (c1, b1) (c2, b2) * Xanti x y)) * star (g (r2, m) (c2, y)) =
                ∑ c1 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
                  ∑ x : Bus B, ∑ y : Bus B, g (r1, m) (c1, x) * Xanti x y * star (g (r2, m) (c2, y)) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c1 _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            rw [Finset.sum_comm]
            simp_rw [hSw]
            exact Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
            congr 1
            have hFac : ∑ x : Bus B, ∑ y : Bus B,
                  g (r1, m) (c1, x) * (E.α x * star (E.αp y) - E.αp x * star (E.α y)) * star (g (r2, m) (c2, y)) =
                (∑ x : Bus B, g (r1, m) (c1, x) * E.α x) * star (∑ y : Bus B, g (r2, m) (c2, y) * E.αp y) -
                (∑ x : Bus B, g (r1, m) (c1, x) * E.αp x) * star (∑ y : Bus B, g (r2, m) (c2, y) * E.α y) := by
              simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, star_sum, star_mul']
              congr 1 <;> (rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
            rw [hFac, hGα, hGαp, hGαp, hGα]
    have hSumM : Mk 0 (r1, b1) (r2, b2) =
        ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
          ∑ m : Bus B, if m.1 = 0 then
            ((if r1 = E.sA then E.p c1 m else 0) * star (if r2 = E.sA then E.rA c2 m else E.rB c2 m) -
             (if r1 = E.sA then E.rA c1 m else E.rB c1 m) * star (if r2 = E.sA then E.p c2 m else 0))
          else 0 := by
      simp only [Mk]
      simp_rw [hPerM]
      have hPush (m : Bus B) :
          (if m.1 = 0 then ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
            ((if r1 = E.sA then E.p c1 m else 0) * star (if r2 = E.sA then E.rA c2 m else E.rB c2 m) -
             (if r1 = E.sA then E.rA c1 m else E.rB c1 m) * star (if r2 = E.sA then E.p c2 m else 0)) else 0) =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
            (if m.1 = 0 then
              ((if r1 = E.sA then E.p c1 m else 0) * star (if r2 = E.sA then E.rA c2 m else E.rB c2 m) -
               (if r1 = E.sA then E.rA c1 m else E.rB c1 m) * star (if r2 = E.sA then E.p c2 m else 0))
            else 0) := by
        by_cases hm : m.1 = 0 <;> simp [hm]
      simp_rw [hPush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c2 _ => by rw [Finset.mul_sum]
    rw [hSumM]
    by_cases h1 : r1 = E.sA
    · subst h1
      by_cases h2 : r2 = E.sA
      · subst h2
        simp only [M0, ↓reduceIte, slB, Matrix.sub_apply, Matrix.conjTranspose_apply, EdgeData.Bk]
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
        congr 1
        rw [star_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.1 = 0
        · simp only [hm, ↓reduceIte, star_mul', star_star]; ring
        · simp [hm]
      · have h2B : r2 = E.sB := qubit_ne_eq E.hsNe h2
        subst h2B
        simp only [M0, ↓reduceIte, h2, and_false, and_true, slB, EdgeData.Ak]
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.1 = 0
        · simp only [hm, ↓reduceIte, star_zero, mul_zero, sub_zero]; ring
        · simp [hm]
    · have h1B : r1 = E.sB := qubit_ne_eq E.hsNe h1
      subst h1B
      by_cases h2 : r2 = E.sA
      · subst h2
        simp only [M0, ↓reduceIte, h1, false_and, and_true, Matrix.conjTranspose_apply,
          slB, EdgeData.Ak]
        have hωH : ctx.ω.matrixᴴ = ctx.ω.matrix := ctx.ω.positive.1.eq
        rw [star_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [star_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c2 _ => ?_
        have hωConj : star (ctx.ω.matrix (c1, b2) (c2, b1)) = ctx.ω.matrix (c2, b1) (c1, b2) := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hωH (c2, b1)) (c1, b2)
        rw [star_mul', hωConj, star_sum, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m.1 = 0
        · simp only [hm, ↓reduceIte, zero_mul, zero_sub, star_mul', star_star]; ring
        · simp [hm]
      · have h2B : r2 = E.sB := qubit_ne_eq E.hsNe h2
        subst h2B
        simp only [M0, h1, false_and, and_false, ↓reduceIte, star_zero, mul_zero, zero_mul,
          sub_self, ite_self, Finset.sum_const_zero]
  -- Since `matter(g)(Xanti) = 0`, `Mk 0 + Mk 1 = 0`, so `Mk 1 = -M0`!
  have hMk1 : Mk 1 = -M0 := by
    have hSum0 : Mk 0 + Mk 1 = 0 := by
      ext p1 p2
      have h0 := congrFun (congrFun (ctx.hAnn (localLiftA g) hg Xanti E.hXanti_ker).1 p1) p2
      simp only [Matrix.add_apply, Mk, ← Finset.sum_add_distrib, Matrix.zero_apply]
      have hComb : ∑ m : Bus B,
            ((if m.1 = 0 then (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) (p1, m) (p2, m) else 0) +
             (if m.1 = 1 then (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) (p1, m) (p2, m) else 0)) =
          partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ) p1 p2 := by
        simp only [partialTraceRight]
        refine Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
      rw [hComb]; exact h0
    rw [hMk0] at hSum0
    exact eq_neg_of_add_eq_zero_right hSum0
  -- Evaluate `matter(D' * localLiftA g)(Xanti) = 0`:
  -- `((LA' 0 ⊗ LB' 0) * M0 * (LA' 0 ⊗ LB' 0)ᴴ) - ((LA' 1 ⊗ LB' 1) * M0 * (LA' 1 ⊗ LB' 1)ᴴ) = 0`!
  let L0 : CMatrix Path Path := LA' 0 ⊗ₖ LB' 0
  let L1 : CMatrix Path Path := LA' 1 ⊗ₖ LB' 1
  have hDiff0 : L0 * M0 * L0ᴴ - L1 * M0 * L1ᴴ = 0 := by
    ext p1 p2
    have h0 := congrFun (congrFun (ctx.hAnn _ hDG_mem Xanti E.hXanti_ker).1 p1) p2
    have hD'_entry (q1 q2 : Path) (m1 m2 : Bus B) :
        D' (q1, m1) (q2, m2) = if m1 = m2 then (LA' m1.1 ⊗ₖ LB' m1.1) q1 q2 else 0 := by
      by_cases hm : m1 = m2
      · subst hm; rcases q_eq m1.1 with hm1 | hm1 <;>
          simp [D', sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm1]
      · simp [D', sharedTemporalOp, orderProj, Matrix.kroneckerMap_apply, hm]
    let R : Gate (Bus B) := localLiftA g * (ctx.ω.matrix ⊗ₖ Xanti) * (localLiftA g)ᴴ
    have hAssoc : (D' * localLiftA g) * (ctx.ω.matrix ⊗ₖ Xanti) * (D' * localLiftA g)ᴴ = D' * R * D'ᴴ := by
      simp only [R, Matrix.conjTranspose_mul]; noncomm_ring
    rw [hAssoc] at h0
    have hPt : partialTraceRight (D' * R * D'ᴴ) p1 p2 = (L0 * Mk 0 * L0ᴴ + L1 * Mk 1 * L1ᴴ) p1 p2 := by
      have hPerM (m : Bus B) :
          (D' * R * D'ᴴ) (p1, m) (p2, m) =
          ∑ q1 : Path, ∑ q2 : Path,
            (LA' m.1 ⊗ₖ LB' m.1) p1 q1 * R (q1, m) (q2, m) * (LA' m.1 ⊗ₖ LB' m.1)ᴴ q2 p2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hL (q2 : Path) (l2 : Bus B) :
            (D' * R) (p1, m) (q2, l2) = ∑ q1 : Path, (LA' m.1 ⊗ₖ LB' m.1) p1 q1 * R (q1, m) (q2, l2) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.sum_eq_single m]
          · simp [hD'_entry]
          · intro l1 _ hl1; simp [hD'_entry, hl1.symm]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        have hSumQ2 : ∑ q2 : Path, ∑ l2 : Bus B, (D' * R) (p1, m) (q2, l2) * D'ᴴ (q2, l2) (p2, m) =
            ∑ q2 : Path, ∑ q1 : Path,
              (LA' m.1 ⊗ₖ LB' m.1) p1 q1 * R (q1, m) (q2, m) * (LA' m.1 ⊗ₖ LB' m.1)ᴴ q2 p2 := by
          refine Finset.sum_congr rfl fun q2 _ => ?_
          rw [Finset.sum_eq_single m]
          · rw [hL q2 m, Matrix.conjTranspose_apply, hD'_entry, if_pos rfl, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q1 _ => by simp [Matrix.conjTranspose_apply]
          · intro l2 _ hl2; simp [Matrix.conjTranspose_apply, hD'_entry, hl2.symm]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        rw [hSumQ2, Finset.sum_comm]
      have hSplit : partialTraceRight (D' * R * D'ᴴ) p1 p2 =
          (∑ m : Bus B, if m.1 = 0 then (D' * R * D'ᴴ) (p1, m) (p2, m) else 0) +
          (∑ m : Bus B, if m.1 = 1 then (D' * R * D'ᴴ) (p1, m) (p2, m) else 0) := by
        simp only [partialTraceRight, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
      have hPart (k : Qubit) :
          (∑ m : Bus B, if m.1 = k then (D' * R * D'ᴴ) (p1, m) (p2, m) else 0) =
          ((LA' k ⊗ₖ LB' k) * Mk k * (LA' k ⊗ₖ LB' k)ᴴ) p1 p2 := by
        simp_rw [hPerM]
        have hPush (m : Bus B) :
            (if m.1 = k then ∑ q1 : Path, ∑ q2 : Path,
              (LA' m.1 ⊗ₖ LB' m.1) p1 q1 * R (q1, m) (q2, m) * (LA' m.1 ⊗ₖ LB' m.1)ᴴ q2 p2 else 0) =
            ∑ q1 : Path, ∑ q2 : Path,
              (LA' k ⊗ₖ LB' k) p1 q1 * (if m.1 = k then R (q1, m) (q2, m) else 0) * (LA' k ⊗ₖ LB' k)ᴴ q2 p2 := by
          by_cases hm : m.1 = k
          · subst hm; simp
          · simp [hm]
        simp_rw [hPush]
        rw [Finset.sum_comm]
        have hComm2 : ∑ q1 : Path, ∑ m : Bus B, ∑ q2 : Path,
              (LA' k ⊗ₖ LB' k) p1 q1 * (if m.1 = k then R (q1, m) (q2, m) else 0) * (LA' k ⊗ₖ LB' k)ᴴ q2 p2 =
            ∑ q2 : Path, (∑ q1 : Path, (LA' k ⊗ₖ LB' k) p1 q1 * Mk k q1 q2) * (LA' k ⊗ₖ LB' k)ᴴ q2 p2 := by
          have h1 (q1 : Path) :
              ∑ m : Bus B, ∑ q2 : Path,
                (LA' k ⊗ₖ LB' k) p1 q1 * (if m.1 = k then R (q1, m) (q2, m) else 0) * (LA' k ⊗ₖ LB' k)ᴴ q2 p2 =
              ∑ q2 : Path, (LA' k ⊗ₖ LB' k) p1 q1 * Mk k q1 q2 * (LA' k ⊗ₖ LB' k)ᴴ q2 p2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q2 _ => ?_
            simp only [Mk, Finset.mul_sum, Finset.sum_mul]; rfl
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q2 _ => by rw [Finset.sum_mul]
        rw [hComm2]
        simp [Matrix.mul_apply]
      rw [hSplit, hPart 0, hPart 1]; rfl
    rw [hPt, hMk0, hMk1] at h0
    simpa [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg] using h0
  have hEq : L0 * M0 * L0ᴴ = L1 * M0 * L1ᴴ := sub_eq_zero.mp hDiff0
  have hL0L : L0ᴴ * L0 = 1 := by
    simp only [L0, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (hLA'U 0).1, (hLB'U 0).1, Matrix.one_kronecker_one]
  have hL1L : L1ᴴ * L1 = 1 := by
    simp only [L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (hLA'U 1).1, (hLB'U 1).1, Matrix.one_kronecker_one]
  have hUeq : U = L0ᴴ * L1 := by
    simp only [U, L0, L1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hUeq]
  calc (L0ᴴ * L1) * M0 = L0ᴴ * (L1 * M0 * (L1ᴴ * L1)) := by rw [hL1L, Matrix.mul_one]; noncomm_ring
    _ = L0ᴴ * (L1 * M0 * L1ᴴ) * L1 := by noncomm_ring
    _ = L0ᴴ * (L0 * M0 * L0ᴴ) * L1 := by rw [← hEq]
    _ = (L0ᴴ * L0) * M0 * (L0ᴴ * L1) := by noncomm_ring
    _ = M0 * (L0ᴴ * L1) := by rw [hL0L, Matrix.one_mul]

end Section2EdgeNormalForm

/-! ## Section 3: `A_0 = c_A • 1`, `H_p(0, 0) = 0`, Clock Locking, and Unified Population Kill -/

section Section3ScalarAndClockLock

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Reusable resolution of identity along `{E.α, E.αp} ∪ {m ∉ E.C}` on `Bus B`. -/
private lemma EdgeData.bus_res {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (f1 f2 : Bus B → ℂ) :
    (∑ m : Bus B, star (f1 m) * f2 m) =
    star (∑ m : Bus B, star (E.α m) * f1 m) * (∑ m : Bus B, star (E.α m) * f2 m) +
    star (∑ m : Bus B, star (E.αp m) * f1 m) * (∑ m : Bus B, star (E.αp m) * f2 m) +
    (∑ m : Bus B, if compOf h.H h.hermitian m = E.C then 0 else star (f1 m) * f2 m) := by
  have hProjC (x y : Bus B) :
      E.α x * star (E.α y) + E.αp x * star (E.αp y) =
      if compOf h.H h.hermitian x = E.C ∧ x = y then 1 else 0 := by
    have hcsC : ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) = 1 := by exact_mod_cast E.hcs
    have he1' : E.e1 * star E.e1 = 1 := by rw [mul_comm]; exact E.he1
    by_cases hx : compOf h.H h.hermitian x = E.C
    · rcases E.hOnly x hx with rfl | rfl
      · by_cases hy : compOf h.H h.hermitian y = E.C
        · rcases E.hOnly y hy with rfl | rfl
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, hx, and_self, star_neg, Complex.star_def,
              Complex.conj_ofReal]
            linear_combination hcsC
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv, E.huv.symm, and_false,
              star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
        · rw [E.α_supp y hy, E.αp_supp y hy]
          have hxy : E.u ≠ y := fun e => hy (e ▸ hx)
          simp [hxy]
      · by_cases hy : compOf h.H h.hermitian y = E.C
        · rcases E.hOnly y hy with rfl | rfl
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, and_false,
              star_neg, Complex.star_def, Complex.conj_ofReal]
            ring
          · simp only [E.hα_def, E.hαp_def, ↓reduceIte, E.huv.symm, hx, and_self, star_mul',
              Complex.star_def, Complex.conj_ofReal]
            have he1C : E.e1 * (starRingEnd ℂ) E.e1 = 1 := he1'
            linear_combination hcsC + ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) * he1C
        · rw [E.α_supp y hy, E.αp_supp y hy]
          have hxy : E.v ≠ y := fun e => hy (e ▸ hx)
          simp [hxy]
    · rw [E.α_supp x hx, E.αp_supp x hx]; simp [hx]
  have hExp :
      star (∑ m : Bus B, star (E.α m) * f1 m) * (∑ m : Bus B, star (E.α m) * f2 m) +
      star (∑ m : Bus B, star (E.αp m) * f1 m) * (∑ m : Bus B, star (E.αp m) * f2 m) =
      ∑ x : Bus B, ∑ y : Bus B, star (f1 x) * f2 y * (E.α x * star (E.α y) + E.αp x * star (E.αp y)) := by
    have hTerm (u : Bus B → ℂ) :
        star (∑ m : Bus B, star (u m) * f1 m) * (∑ m : Bus B, star (u m) * f2 m) =
        ∑ x : Bus B, ∑ y : Bus B, star (f1 x) * f2 y * (u x * star (u y)) := by
      simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hTerm E.α, hTerm E.αp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hExp]
  have hCsum : ∑ x : Bus B, ∑ y : Bus B,
        star (f1 x) * f2 y * (E.α x * star (E.α y) + E.αp x * star (E.αp y)) =
      ∑ m : Bus B, if compOf h.H h.hermitian m = E.C then star (f1 m) * f2 m else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [hProjC]
    by_cases hx : compOf h.H h.hermitian x = E.C
    · rw [if_pos hx, Finset.sum_eq_single x]
      · simp [hx]
      · intro y _ hy; simp [hy.symm]
      · intro hx'; exact (hx' (Finset.mem_univ x)).elim
    · rw [if_neg hx]; exact Finset.sum_eq_zero fun y _ => by simp [hx]
  rw [hCsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by
    by_cases hm : compOf h.H h.hermitian m = E.C <;> simp [hm]

/-- Exact `T`-tensor formula for `matter(gᴴ)` on `X_{a, b} := |P_0 p_a⟩⟨P_1 p_b|`. -/
private def EdgeData.Tmat {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g) (g0 a0 T0 : ℝ) (cBA : ℂ)
    (c2 c1 r2 r1 b a : Qubit) : ℂ :=
  if c2 = E.sA ∧ c1 = E.sA then
    ((g0 * (1 - g0) : ℝ) : ℂ) * (if r2 = b ∧ r1 = a then 1 else 0) -
      star (E.Bk 0 r2 b) * E.Bk 0 r1 a - (T0 : ℂ) * pauliZ r2 b * pauliZ r1 a
  else if c2 = E.sB ∧ c1 = E.sB then
    (a0 : ℂ) * pauliZ r2 b * pauliZ r1 a - star (E.Ak 0 r2 b) * E.Ak 0 r1 a
  else if c2 = E.sA ∧ c1 = E.sB then
    -star (E.Bk 0 r2 b) * E.Ak 0 r1 a - star cBA * pauliZ r2 b * pauliZ r1 a
  else
    -star (E.Ak 0 r2 b) * E.Bk 0 r1 a - cBA * pauliZ r2 b * pauliZ r1 a

private lemma EdgeData.matter_gH_P0_P1 {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    {g0 a0 T0 : ℝ} {cBA : ℂ} {k0 n0 n1 : Bus B → ℂ}
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat))
    (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hA1 : E.Ak 1 = -E.Ak 0) (hB1 : E.Bk 1 = -E.Bk 0)
    (hSupp0 : ∀ m : Bus B, compOf h.H h.hermitian m = E.C → k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0)
    (hOutEq : ∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c)
    (hT0_eq : (T0 : ℂ) = ∑ m : Bus B, star (k0 m) * k0 m)
    (hcBA_eq : cBA = ∑ m : Bus B, star (n0 m) * k0 m)
    (hN1N0 : (a0 : ℂ) = ∑ m : Bus B, star (n1 m) * n0 m)
    (hN1K0 : -cBA = ∑ m : Bus B, star (n1 m) * k0 m)
    (a b r1 b1 r2 b2 : Qubit) :
    let Xab : CMatrix (Bus B) (Bus B) := fun x y =>
      (if x.1 = 0 then E.p a x else 0) * star (if y.1 = 1 then E.p b y else 0)
    partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ Xab) * (localLiftA gᴴ)ᴴ) (r1, b1) (r2, b2) =
    ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) * E.Tmat g0 a0 T0 cBA c2 c1 r2 r1 b a := by
  intro Xab
  rw [matter_liftA_apply]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  congr 1
  -- Inner sum over `m, x, y` factors as `∑ m, star (f2 m) * f1 m` where
  -- `f1 m = ∑ x, if x.1 = 0 then gᴴ (r1, m) (c1, x) * E.p a x else 0` and
  -- `f2 m = ∑ y, if y.1 = 1 then gᴴ (r2, m) (c2, y) * E.p b y else 0`!
  let f1 : Bus B → ℂ := fun m => ∑ x : Bus B, if x.1 = 0 then star (g (c1, x) (r1, m)) * E.p a x else 0
  let f2 : Bus B → ℂ := fun m => ∑ y : Bus B, if y.1 = 1 then star (g (c2, y) (r2, m)) * E.p b y else 0
  have hFac : ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
        gᴴ (r1, m) (c1, x) * Xab x y * star (gᴴ (r2, m) (c2, y)) =
      ∑ m : Bus B, star (f2 m) * f1 m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [f1, f2, Xab, Matrix.conjTranspose_apply, star_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 1
    · simp only [hx, hy, ↓reduceIte, star_mul', star_star]; ring
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  rw [hFac, E.bus_res f2 f1]
  have hProj (u : Bus B → ℂ) (c r k q : Qubit) :
      (∑ m : Bus B, star (u m) * (∑ l : Bus B, if l.1 = k then star (g (c, l) (r, m)) * E.p q l else 0)) =
      ∑ l : Bus B, if l.1 = k then star ((gBlk g c r *ᵥ u) l) * E.p q l else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.1 = k
    · simp only [hl, ↓reduceIte, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    · simp [hl]
  have hα_eval (c r k q : Qubit) :
      (∑ m : Bus B, star (E.α m) * (∑ l : Bus B, if l.1 = k then star (g (c, l) (r, m)) * E.p q l else 0)) =
      if c = E.sA then E.Gk k r q else 0 := by
    rw [hProj]
    by_cases hc : c = E.sA
    · subst hc; simp [EdgeData.Gk, EdgeData.p]
    · rw [if_neg hc]; refine Finset.sum_eq_zero fun l _ => ?_
      have hMv : (gBlk g c r *ᵥ E.α) l =
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = r then E.α x.2 else 0)) (c, l) := by
        symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · simp [Matrix.mulVec, dotProduct, gBlk]
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      rw [hMv, E.g_mulVec_α r c l, if_neg hc]; simp
  have hαp_eval (c r k q : Qubit) :
      (∑ m : Bus B, star (E.αp m) * (∑ l : Bus B, if l.1 = k then star (g (c, l) (r, m)) * E.p q l else 0)) =
      if c = E.sA then E.Bk k r q else E.Ak k r q := by
    rw [hProj]
    by_cases hc : c = E.sA
    · subst hc; simp [EdgeData.Bk, EdgeData.rA]
    · have hcB : c = E.sB := qubit_ne_eq E.hsNe hc
      subst hcB; simp [hc, EdgeData.Ak, EdgeData.rB]
  have hα1 : ∑ m : Bus B, star (E.α m) * f1 m = if c1 = E.sA then E.Gk 0 r1 a else 0 := hα_eval c1 r1 0 a
  have hα2 : ∑ m : Bus B, star (E.α m) * f2 m = if c2 = E.sA then E.Gk 1 r2 b else 0 := hα_eval c2 r2 1 b
  have hαp1 : ∑ m : Bus B, star (E.αp m) * f1 m = if c1 = E.sA then E.Bk 0 r1 a else E.Ak 0 r1 a := hαp_eval c1 r1 0 a
  have hαp2 : ∑ m : Bus B, star (E.αp m) * f2 m = if c2 = E.sA then E.Bk 1 r2 b else E.Ak 1 r2 b := hαp_eval c2 r2 1 b
  rw [hα1, hα2, hαp1, hαp2, hGk0, hGk1, hA1, hB1]
  have hZst (x y : Qubit) : star (pauliZ x y) = pauliZ x y := by
    rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;> simp [pauliZ]
  by_cases hc2 : c2 = E.sA <;> by_cases hc1 : c1 = E.sA
  · subst hc2; subst hc1
    have hOut : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
        -(T0 : ℂ) * pauliZ r2 b * pauliZ r1 a := by
      have hStep : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
          -(pauliZ r2 b * pauliZ r1 a) * ∑ m : Bus B, star (k0 m) * k0 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · simp [hm, (hSupp0 m hm).1]
        · rw [if_neg hm]
          have hf1 : f1 m = k0 m * pauliZ r1 a := (hOutEq m r1 a hm).1
          have hf2 : f2 m = -k0 m * pauliZ r2 b := (hOutEq m r2 b hm).2.1
          rw [hf1, hf2, star_mul', star_neg, hZst]; ring
      rw [hStep, ← hT0_eq]; ring
    rw [hOut]
    simp only [EdgeData.Tmat, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.neg_apply, star_neg, neg_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    by_cases hr2 : r2 = b <;> by_cases hr1 : r1 = a <;>
      (simp only [hr2, hr1, ↓reduceIte, and_self, and_false, false_and, mul_one, mul_zero,
        star_zero, zero_mul, star_sub, star_one, Complex.star_def, Complex.conj_ofReal]; ring)
  · subst hc2
    have hc1B : c1 = E.sB := qubit_ne_eq E.hsNe hc1
    subst hc1B
    have hOut : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
        -star cBA * pauliZ r2 b * pauliZ r1 a := by
      have hStep : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
          -(pauliZ r2 b * pauliZ r1 a) * ∑ m : Bus B, star (k0 m) * n0 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · simp [hm, (hSupp0 m hm).1]
        · rw [if_neg hm]
          have hf1 : f1 m = n0 m * pauliZ r1 a := (hOutEq m r1 a hm).2.2.1
          have hf2 : f2 m = -k0 m * pauliZ r2 b := (hOutEq m r2 b hm).2.1
          rw [hf1, hf2, star_mul', star_neg, hZst]; ring
      have hConj : ∑ m : Bus B, star (k0 m) * n0 m = star cBA := by
        rw [hcBA_eq, star_sum]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star]; ring
      rw [hStep, hConj]; ring
    rw [hOut]
    simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe, E.hsNe.symm, and_false, and_true, Matrix.neg_apply,
      star_neg, neg_mul, mul_zero, zero_add]
    ring
  · subst hc1
    have hc2B : c2 = E.sB := qubit_ne_eq E.hsNe hc2
    subst hc2B
    have hOut : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
        -cBA * pauliZ r2 b * pauliZ r1 a := by
      have hStep : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
          (pauliZ r2 b * pauliZ r1 a) * ∑ m : Bus B, star (n1 m) * k0 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · simp [hm, (hSupp0 m hm).1]
        · rw [if_neg hm]
          have hf1 : f1 m = k0 m * pauliZ r1 a := (hOutEq m r1 a hm).1
          have hf2 : f2 m = n1 m * pauliZ r2 b := (hOutEq m r2 b hm).2.2.2
          rw [hf1, hf2, star_mul', hZst]; ring
      rw [hStep, ← hN1K0]; ring
    rw [hOut]
    simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe, E.hsNe.symm, and_false, and_true,
      Matrix.neg_apply, star_neg, neg_mul, star_zero, zero_mul, zero_add]
    ring
  · have hc2B : c2 = E.sB := qubit_ne_eq E.hsNe hc2
    have hc1B : c1 = E.sB := qubit_ne_eq E.hsNe hc1
    subst hc2B; subst hc1B
    have hOut : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
        (a0 : ℂ) * pauliZ r2 b * pauliZ r1 a := by
      have hStep : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
          (pauliZ r2 b * pauliZ r1 a) * ∑ m : Bus B, star (n1 m) * n0 m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · simp [hm, (hSupp0 m hm).2.1]
        · rw [if_neg hm]
          have hf1 : f1 m = n0 m * pauliZ r1 a := (hOutEq m r1 a hm).2.2.1
          have hf2 : f2 m = n1 m * pauliZ r2 b := (hOutEq m r2 b hm).2.2.2
          rw [hf1, hf2, star_mul', hZst]; ring
      rw [hStep, ← hN1N0]; ring
    rw [hOut]
    simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe.symm, and_self, Matrix.neg_apply,
      star_neg, neg_mul, star_zero, zero_mul, zero_add]
    ring

/-- **Step 4 (`A_0 = c_A • 1`, `c_A ≠ 0`, `B_0 = z * c_A • 1`):**
Uses `matter(gᴴ)` on `∑ C_{a,b} |P_0 p_a⟩⟨P_1 p_b|` (plus `D*g` on `X_anti` for `A_0 = 0`) to prove
`A_0` is a nonzero scalar multiple of `1`, `B_0` is a scalar multiple of `A_0`, and
`g_0 (1 - g_0) = 2 |c_A|^2 ⟨v_z | ρ_A | v_z⟩`! -/
private lemma EdgeData.A0_scalar_lock {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1)
    {g0 a0 b0 T0 : ℝ} {cBA : ℂ} {k0 n0 n1 : Bus B → ℂ}
    (hg0_pos : 0 < g0) (hg0_lt : g0 < 1)
    (ha0_nn : 0 ≤ a0) (_hb0_nn : 0 ≤ b0) (hT0_nn : 0 ≤ T0)
    (hbT : b0 + T0 = g0 * (1 - g0))
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat)) (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hA1 : E.Ak 1 = -E.Ak 0) (hB1 : E.Bk 1 = -E.Bk 0)
    (hAhA : (E.Ak 0)ᴴ * E.Ak 0 = (a0 : ℂ) • (1 : QMat))
    (hBhB : (E.Bk 0)ᴴ * E.Bk 0 = (b0 : ℂ) • (1 : QMat))
    (hAhB : (E.Ak 0)ᴴ * E.Bk 0 = (-cBA) • (1 : QMat))
    (hSupp0 : ∀ m : Bus B, compOf h.H h.hermitian m = E.C → k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0)
    (hOutEq : ∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c)
    (hT0_eq : (T0 : ℂ) = ∑ m : Bus B, star (k0 m) * k0 m)
    (hcBA_eq : cBA = ∑ m : Bus B, star (n0 m) * k0 m)
    (hN1N0 : (a0 : ℂ) = ∑ m : Bus B, star (n1 m) * n0 m)
    (hN1K0 : -cBA = ∑ m : Bus B, star (n1 m) * k0 m) :
    ∃ (cA z : ℂ),
      cA ≠ 0 ∧
      E.Ak 0 = cA • (1 : QMat) ∧
      E.Bk 0 = (z * cA) • (1 : QMat) ∧
      (a0 : ℂ) = star cA * cA ∧
      (b0 : ℂ) = (star z * z) * (star cA * cA) ∧
      cBA = -z * (a0 : ℂ) ∧
      let vz : Qubit → ℂ := fun c => if c = E.sA then star z else 1
      ((g0 * (1 - g0) : ℝ) : ℂ) = 2 * (a0 : ℂ) * (star vz ⬝ᵥ (rhoA ctx *ᵥ vz)) := by
  have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
    have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    rw [← hAdj]; exact ctx.hG_adj _ hg
  let Hp : QMat := fun b a =>
    ∑ x : Bus B, ∑ y : Bus B, (if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)
  let M (r2 r1 : Qubit) : QMat := fun b a =>
    ∑ c1 : Qubit, ∑ c2 : Qubit, rhoA ctx c1 c2 * E.Tmat g0 a0 T0 cBA c2 c1 r2 r1 b a
  -- Fundamental rank-1 annihilation property: `(Hp * C).trace = 0 → (M r2 r1 * C).trace = 0`!
  have hAnnM (r2 r1 : Qubit) (C : QMat) (hC : (Hp * C).trace = 0) : (M r2 r1 * C).trace = 0 := by
    let X : CMatrix (Bus B) (Bus B) := fun x y =>
      ∑ a : Qubit, ∑ b : Qubit, C a b * ((if x.1 = 0 then E.p a x else 0) * star (if y.1 = 1 then E.p b y else 0))
    have hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      refine (h.kernel X).mpr ⟨fun m => ?_, ?_⟩
      · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rcases q_eq m.1 with hm | hm <;> simp [hm]
      · have hTrEq : (h.H * X).trace = (Hp * C).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Hp]
          have h1 : ∑ x : Bus B, ∑ y : Bus B, h.H x y *
                ∑ a : Qubit, ∑ b : Qubit, C a b * ((if y.1 = 0 then E.p a y else 0) * star (if x.1 = 1 then E.p b x else 0)) =
              ∑ b : Qubit, ∑ a : Qubit,
                (∑ x : Bus B, ∑ y : Bus B, (if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) *
                C a b := by
            have hPush (x y : Bus B) :
                h.H x y * ∑ a : Qubit, ∑ b : Qubit, C a b * ((if y.1 = 0 then E.p a y else 0) * star (if x.1 = 1 then E.p b x else 0)) =
                ∑ b : Qubit, ∑ a : Qubit,
                  ((if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) * C a b := by
              rw [Finset.mul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by
                by_cases hx : x.1 = 1
                · simp [hx]; ring
                · simp [hx]
            simp_rw [hPush]
            rw [Finset.sum_comm]
            have hS1 : ∑ y : Bus B, ∑ x : Bus B, ∑ b : Qubit, ∑ a : Qubit,
                  ((if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) * C a b =
                ∑ b : Qubit, ∑ a : Qubit, ∑ x : Bus B, ∑ y : Bus B,
                  ((if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) * C a b := by
              rw [Finset.sum_comm]
              have hIn (x : Bus B) :
                  ∑ y : Bus B, ∑ b : Qubit, ∑ a : Qubit,
                    ((if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) * C a b =
                  ∑ b : Qubit, ∑ a : Qubit, ∑ y : Bus B,
                    ((if x.1 = 1 then star (E.p b x) else 0) * h.H x y * (if y.1 = 0 then E.p a y else 0)) * C a b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
              simp_rw [hIn]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            rw [hS1]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
              simp_rw [Finset.sum_mul]
          exact h1
        rw [hTrEq, hC]
    -- Sum `(ctx.hAnn (localLiftA gᴴ) hgH_mem X hXker).1` over `(r1, b0), (r2, b0)` for `b0 ∈ {0, 1}`!
    have hSum0 : ∑ b0 : Qubit,
        partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (r1, b0) (r2, b0) = 0 :=
      Finset.sum_eq_zero fun b0 _ =>
        congrFun (congrFun (ctx.hAnn (localLiftA gᴴ) hgH_mem X hXker).1 (r1, b0)) (r2, b0)
    -- Linearity in `X` + `matter_gH_P0_P1`:
    have hLin (b0 : Qubit) :
        partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X) * (localLiftA gᴴ)ᴴ) (r1, b0) (r2, b0) =
        ∑ a : Qubit, ∑ b : Qubit, C a b *
          ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b0) (c2, b0) * E.Tmat g0 a0 T0 cBA c2 c1 r2 r1 b a := by
      let Xab (a b : Qubit) : CMatrix (Bus B) (Bus B) := fun x y =>
        (if x.1 = 0 then E.p a x else 0) * star (if y.1 = 1 then E.p b y else 0)
      have hXeq : X = ∑ a : Qubit, ∑ b : Qubit, C a b • Xab a b := by
        ext x y
        simp only [X, Xab, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hPt (a b : Qubit) := E.matter_gH_P0_P1 hGk0 hGk1 hA1 hB1 hSupp0 hOutEq hT0_eq hcBA_eq hN1N0 hN1K0 a b r1 b0 r2 b0
      simp_rw [← hPt]
      rw [hXeq]
      -- Expand `partialTraceRight` linearity:
      simp only [matter_liftA_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hIn (c1 c2 : Qubit) :
          ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
            gᴴ (r1, m) (c1, x) * (∑ a : Qubit, ∑ b : Qubit, C a b * Xab a b x y) * star (gᴴ (r2, m) (c2, y)) =
          ∑ a : Qubit, ∑ b : Qubit, C a b *
            ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B, gᴴ (r1, m) (c1, x) * Xab a b x y * star (gᴴ (r2, m) (c2, y)) := by
        have hP1 (m x y : Bus B) :
            gᴴ (r1, m) (c1, x) * (∑ a : Qubit, ∑ b : Qubit, C a b * Xab a b x y) * star (gᴴ (r2, m) (c2, y)) =
            ∑ a : Qubit, ∑ b : Qubit, C a b * (gᴴ (r1, m) (c1, x) * Xab a b x y * star (gᴴ (r2, m) (c2, y))) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hP1]
        have hSw (f : Bus B → Bus B → Bus B → Qubit → Qubit → ℂ) :
            (∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B, ∑ a : Qubit, ∑ b : Qubit, f m x y a b) =
            ∑ a : Qubit, ∑ b : Qubit, ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B, f m x y a b := by
          have hSw1 (m x : Bus B) :
              (∑ y : Bus B, ∑ a : Qubit, ∑ b : Qubit, f m x y a b) =
              ∑ a : Qubit, ∑ b : Qubit, ∑ y : Bus B, f m x y a b := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [hSw1]
          have hSw2 (m : Bus B) :
              (∑ x : Bus B, ∑ a : Qubit, ∑ b : Qubit, ∑ y : Bus B, f m x y a b) =
              ∑ a : Qubit, ∑ b : Qubit, ∑ x : Bus B, ∑ y : Bus B, f m x y a b := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [hSw2]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hSw]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      simp_rw [hIn]
      have hPush2 : ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b0) (c2, b0) *
            ∑ a : Qubit, ∑ b : Qubit, C a b *
              ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B, gᴴ (r1, m) (c1, x) * Xab a b x y * star (gᴴ (r2, m) (c2, y)) =
          ∑ a : Qubit, ∑ b : Qubit, C a b *
            ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b0) (c2, b0) *
              ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B, gᴴ (r1, m) (c1, x) * Xab a b x y * star (gᴴ (r2, m) (c2, y)) := by
        simp_rw [Finset.mul_sum]
        have hS (f : Qubit → Qubit → Qubit → Qubit → ℂ) :
            (∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a : Qubit, ∑ b : Qubit, f c1 c2 a b) =
            ∑ a : Qubit, ∑ b : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, f c1 c2 a b := by
          have h1 (c1 : Qubit) : (∑ c2 : Qubit, ∑ a : Qubit, ∑ b : Qubit, f c1 c2 a b) =
              ∑ a : Qubit, ∑ b : Qubit, ∑ c2 : Qubit, f c1 c2 a b := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [hS]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => by ring
      exact hPush2
    simp_rw [hLin] at hSum0
    have hEqTr : (M r2 r1 * C).trace =
        ∑ b0 : Qubit, ∑ a : Qubit, ∑ b : Qubit, C a b *
          ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b0) (c2, b0) * E.Tmat g0 a0 T0 cBA c2 c1 r2 r1 b a := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, rhoA, slA, Matrix.one_apply,
        Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero,
        add_zero, zero_add]
      ring
    rw [hEqTr, hSum0]
  -- Immediate 2×2 determinant consequence: every pair `M r2 r1`, `M r2' r1'` is linearly dependent!
  have hDetM (r2 r1 r2' r1' x y u v : Qubit) :
      M r2 r1 x y * M r2' r1' u v = M r2 r1 u v * M r2' r1' x y := by
    by_cases hxy : Hp x y = 0
    · have h1 := hAnnM r2 r1 (Matrix.single y x 1) (by simp [Matrix.trace_mul_single, hxy])
      have h2 := hAnnM r2' r1' (Matrix.single y x 1) (by simp [Matrix.trace_mul_single, hxy])
      simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at h1 h2
      rw [h1, h2, zero_mul, mul_zero]
    · let C : QMat := Hp x y • Matrix.single v u 1 - Hp u v • Matrix.single y x 1
      have hC0 : (Hp * C).trace = 0 := by
        simp only [C, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul]; ring
      have h1 := hAnnM r2 r1 C hC0
      have h2 := hAnnM r2' r1' C hC0
      simp only [C, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_mul_single, smul_eq_mul, MulOpposite.op_one, one_smul] at h1 h2
      have hProd : Hp x y * (M r2 r1 x y * M r2' r1' u v - M r2 r1 u v * M r2' r1' x y) = 0 := by
        linear_combination M r2 r1 x y * h2 - M r2' r1' x y * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hxy)
  -- Helper: any `2×2` matrix `N` with `Nᴴ * N = n • 1` (`n > 0`) satisfies `|N 0 1|^2 = |N 1 0|^2`, `|N 0 0|^2 = |N 1 1|^2`, etc.
  have hScaledUnit (N : QMat) (n : ℝ) (hN : Nᴴ * N = (n : ℂ) • (1 : QMat)) :
      Complex.normSq (N 0 0) + Complex.normSq (N 1 0) = n ∧
      Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = n ∧
      star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1 = 0 ∧
      Complex.normSq (N 0 1) = Complex.normSq (N 1 0) ∧
      Complex.normSq (N 0 0) = Complex.normSq (N 1 1) := by
    have h00 : Complex.normSq (N 0 0) + Complex.normSq (N 1 0) = n := by
      have := congrArg Complex.re (congrFun (congrFun hN 0) 0)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul_self_re] using this
    have h11 : Complex.normSq (N 0 1) + Complex.normSq (N 1 1) = n := by
      have := congrArg Complex.re (congrFun (congrFun hN 1) 1)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_mul_self_re] using this
    have h01 : star (N 0 0) * N 0 1 + star (N 1 0) * N 1 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hN 0) 1
    -- `|N 0 0|^2 * |N 0 1|^2 = |N 1 0|^2 * |N 1 1|^2` from `h01`:
    have hEq1 : Complex.normSq (N 0 0) * Complex.normSq (N 0 1) = Complex.normSq (N 1 0) * Complex.normSq (N 1 1) := by
      have h1 : star (N 0 0) * N 0 1 = -(star (N 1 0) * N 1 1) := eq_neg_of_add_eq_zero_left h01
      have h2 := congrArg Complex.normSq h1
      simpa [map_mul, map_neg, Complex.normSq_conj] using h2
    have hDiff : n * (Complex.normSq (N 0 1) - Complex.normSq (N 1 0)) = 0 := by
      have hSub : Complex.normSq (N 1 1) = n - Complex.normSq (N 0 1) := by linarith
      have hSub0 : Complex.normSq (N 0 0) = n - Complex.normSq (N 1 0) := by linarith
      rw [hSub, hSub0] at hEq1; linarith
    have h01_10 : Complex.normSq (N 0 1) = Complex.normSq (N 1 0) := by
      by_cases hn0 : n = 0
      · have := Complex.normSq_nonneg (N 0 1); have := Complex.normSq_nonneg (N 1 0)
        have := Complex.normSq_nonneg (N 0 0); have := Complex.normSq_nonneg (N 1 1)
        linarith
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hn0)
    exact ⟨h00, h11, h01, h01_10, by linarith⟩
  -- **SUBCASE A (`a0 = 0`, i.e., `E.Ak 0 = 0`) ⇒ `False`!**
  have ha0_pos : 0 < a0 := by
    refine lt_of_le_of_ne ha0_nn fun ha0' => ?_
    have ha0 : a0 = 0 := ha0'.symm
    have hA0 : E.Ak 0 = 0 := by
      obtain ⟨h00, h11, _, _, _⟩ := hScaledUnit (E.Ak 0) a0 hAhA
      rw [ha0] at h00 h11
      have n00 := Complex.normSq_nonneg (E.Ak 0 0 0); have n10 := Complex.normSq_nonneg (E.Ak 0 1 0)
      have n01 := Complex.normSq_nonneg (E.Ak 0 0 1); have n11 := Complex.normSq_nonneg (E.Ak 0 1 1)
      ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;>
        exact Complex.normSq_eq_zero.mp (by linarith)
    have hcBA0 : cBA = 0 := by
      have h0 := congrFun (congrFun hAhB 0) 0
      rw [hA0] at h0; simpa using h0.symm
    -- Simplify `M r2 r1 b a = (1/2) * (g0(1-g0) δ_{r2,b} δ_{r1,a} - star(B0 r2 b) * B0 r1 a - T0 Z_{r2,b} Z_{r1,a})`!
    have hM_A0 (r2 r1 b a : Qubit) :
        M r2 r1 b a = (1 / 2 : ℂ) *
          (((g0 * (1 - g0) : ℝ) : ℂ) * (if r2 = b ∧ r1 = a then 1 else 0) -
           star (E.Bk 0 r2 b) * E.Bk 0 r1 a - (T0 : ℂ) * pauliZ r2 b * pauliZ r1 a) := by
      have hPair (f : Qubit → ℂ) : ∑ x : Qubit, f x = f E.sA + f E.sB := by
        rw [Finset.sum_eq_add E.sA E.sB E.hsNe]
        · intro x _ hx; exact (hx.2 (qubit_ne_eq E.hsNe hx.1)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
      simp only [M, hPair, EdgeData.Tmat, hA0, hcBA0, ha0,
        Matrix.zero_apply, star_zero, mul_zero, zero_mul, sub_zero, neg_zero, Complex.ofReal_zero,
        rhoA_diag ctx h, E.hsNe, E.hsNe.symm, and_self, and_false, false_and, ↓reduceIte,
        add_zero]
    -- Show `E.Bk 0 0 1 = 0 ∧ E.Bk 0 1 0 = 0` via `hDetM 0 0 0 1 0 0 1 0`!
    obtain ⟨hB00, hB11, hB01_orth, hB_off_eq, hB_diag_eq⟩ := hScaledUnit (E.Bk 0) b0 hBhB
    have hB01_zero : E.Bk 0 0 1 = 0 := by
      by_contra hne
      have hB10_ne : E.Bk 0 1 0 ≠ 0 := by
        intro h0; apply hne; exact Complex.normSq_eq_zero.mp (by rw [hB_off_eq, h0, map_zero])
      have hD := hDetM 0 0 0 1 0 0 1 0
      have h00_00 : M 0 0 0 0 = (1 / 2 : ℂ) * (Complex.normSq (E.Bk 0 1 0) : ℂ) := by
        rw [hM_A0]
        have h1 : ((g0 * (1 - g0) : ℝ) : ℂ) - (T0 : ℂ) = (b0 : ℂ) := by exact_mod_cast (by linarith : g0 * (1 - g0) - T0 = b0)
        have h2 : (b0 : ℂ) = (Complex.normSq (E.Bk 0 0 0) : ℂ) + (Complex.normSq (E.Bk 0 1 0) : ℂ) := by
          exact_mod_cast hB00.symm
        have h3 : star (E.Bk 0 0 0) * E.Bk 0 0 0 = (Complex.normSq (E.Bk 0 0 0) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, mul_one]
        linear_combination (1 / 2 : ℂ) * (h1 + h2 - h3)
      have h00_10 : M 0 0 1 0 = (1 / 2 : ℂ) * (-star (E.Bk 0 0 1) * E.Bk 0 0 0) := by
        rw [hM_A0]; simp [pauliZ]
      have h01_00 : M 0 1 0 0 = (1 / 2 : ℂ) * (-star (E.Bk 0 0 0) * E.Bk 0 1 0) := by
        rw [hM_A0]; simp [pauliZ]
      have h01_10 : M 0 1 1 0 = (1 / 2 : ℂ) * (-star (E.Bk 0 0 1) * E.Bk 0 1 0) := by
        rw [hM_A0]; simp [pauliZ]
      rw [h00_00, h00_10, h01_00, h01_10] at hD
      have hProd : (-(1 / 4 : ℂ) * star (E.Bk 0 0 1) * E.Bk 0 1 0) *
          ((Complex.normSq (E.Bk 0 1 0) : ℂ) + (Complex.normSq (E.Bk 0 0 0) : ℂ)) = 0 := by
        have h3 : star (E.Bk 0 0 0) * E.Bk 0 0 0 = (Complex.normSq (E.Bk 0 0 0) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        linear_combination hD + (1 / 4 : ℂ) * star (E.Bk 0 0 1) * E.Bk 0 1 0 * h3
      have hFacNe : (-(1 / 4 : ℂ) * star (E.Bk 0 0 1) * E.Bk 0 1 0) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (star_ne_zero.mpr hne)) hB10_ne
      have hSum0 : ((Complex.normSq (E.Bk 0 1 0) + Complex.normSq (E.Bk 0 0 0) : ℝ) : ℂ) = 0 := by
        push_cast; exact (mul_eq_zero.mp hProd).resolve_left hFacNe
      have hSumR : Complex.normSq (E.Bk 0 1 0) + Complex.normSq (E.Bk 0 0 0) = 0 :=
        Complex.ofReal_eq_zero.mp hSum0
      have := Complex.normSq_pos.mpr hB10_ne; have := Complex.normSq_nonneg (E.Bk 0 0 0)
      linarith
    have hB10_zero : E.Bk 0 1 0 = 0 :=
      Complex.normSq_eq_zero.mp (by rw [← hB_off_eq, hB01_zero, map_zero])
    -- Now `E.Bk 0 = diag(w0, w1)` with `|w0|^2 = |w1|^2 = b0`; use `hDetM 0 1 1 0 0 1 1 0`:
    have hM01_10 : M 0 1 1 0 = 0 := by rw [hM_A0]; simp [pauliZ, hB01_zero]
    have hM10_01 : M 1 0 0 1 = 0 := by rw [hM_A0]; simp [pauliZ, hB10_zero]
    have hM01_01 : M 0 1 0 1 = (1 / 2 : ℂ) * (((g0 * (1 - g0) + T0 : ℝ) : ℂ) - star (E.Bk 0 0 0) * E.Bk 0 1 1) := by
      rw [hM_A0]; simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.ofReal_add]; ring
    have hM10_10 : M 1 0 1 0 = star (M 0 1 0 1) := by
      rw [hM01_01, hM_A0]
      simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_mul', star_sub, star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
      push_cast; ring
    have hD2 := hDetM 0 1 1 0 0 1 1 0
    rw [hM01_10, hM10_01, hM10_10, mul_zero] at hD2
    have hM01_zero : M 0 1 0 1 = 0 := by
      have hNorm : Complex.normSq (M 0 1 0 1) = 0 := by
        rw [← mul_star_self_re, hD2, Complex.zero_re]
      exact Complex.normSq_eq_zero.mp hNorm
    rw [hM01_01] at hM01_zero
    have hWprod : star (E.Bk 0 0 0) * E.Bk 0 1 1 = ((g0 * (1 - g0) + T0 : ℝ) : ℂ) := by
      have := (mul_eq_zero.mp hM01_zero).resolve_left (by norm_num)
      linear_combination -this
    have hW0sq : Complex.normSq (E.Bk 0 0 0) = b0 := by
      rw [hB10_zero, map_zero, add_zero] at hB00; exact hB00
    have hW1sq : Complex.normSq (E.Bk 0 1 1) = b0 := by linarith
    have hDiffNN : 0 ≤ Complex.normSq (E.Bk 0 0 0 - E.Bk 0 1 1) := Complex.normSq_nonneg _
    have hDiffExp : Complex.normSq (E.Bk 0 0 0 - E.Bk 0 1 1) =
        Complex.normSq (E.Bk 0 0 0) + Complex.normSq (E.Bk 0 1 1) - 2 * (star (E.Bk 0 0 0) * E.Bk 0 1 1).re := by
      have h1 : (star (E.Bk 0 0 0 - E.Bk 0 1 1) * (E.Bk 0 0 0 - E.Bk 0 1 1)).re =
          (star (E.Bk 0 0 0) * E.Bk 0 0 0).re + (star (E.Bk 0 1 1) * E.Bk 0 1 1).re -
          (star (E.Bk 0 0 0) * E.Bk 0 1 1).re - (star (E.Bk 0 1 1) * E.Bk 0 0 0).re := by
        have hAlg : star (E.Bk 0 0 0 - E.Bk 0 1 1) * (E.Bk 0 0 0 - E.Bk 0 1 1) =
            star (E.Bk 0 0 0) * E.Bk 0 0 0 + star (E.Bk 0 1 1) * E.Bk 0 1 1 -
            star (E.Bk 0 0 0) * E.Bk 0 1 1 - star (E.Bk 0 1 1) * E.Bk 0 0 0 := by
          rw [star_sub]; ring
        rw [hAlg]; simp
      have hConjRe : (star (E.Bk 0 1 1) * E.Bk 0 0 0).re = (star (E.Bk 0 0 0) * E.Bk 0 1 1).re := by
        have hC : star (E.Bk 0 1 1) * E.Bk 0 0 0 = star (star (E.Bk 0 0 0) * E.Bk 0 1 1) := by
          rw [star_mul', star_star, mul_comm]
        rw [hC, Complex.star_def, Complex.conj_re]
      rw [← star_mul_self_re, h1, star_mul_self_re, star_mul_self_re, hConjRe]; ring
    have hReProd : (star (E.Bk 0 0 0) * E.Bk 0 1 1).re = g0 * (1 - g0) + T0 := by
      rw [hWprod, Complex.ofReal_re]
    rw [hW0sq, hW1sq, hReProd] at hDiffExp
    have hT0_zero : T0 = 0 := by linarith
    have hW0_eq_W1 : E.Bk 0 0 0 = E.Bk 0 1 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith))
    let w0 : ℂ := E.Bk 0 0 0
    have hBk_eq : E.Bk 0 = w0 • (1 : QMat) := by
      ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;>
        simp [w0, hB01_zero, hB10_zero, hW0_eq_W1]
    -- Use `D_mul_g_Xanti_comm` with `D` to prove `w0 = star w0` (real!), hence `rB = 0`!
    have hComm := E.D_mul_g_Xanti_comm hg hA1 hB1 ctx.LA ctx.LB ctx.hLA_unit ctx.hLB_unit ctx.hD_mem
    let UA : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
    let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
    have hw0_real : w0 - star w0 = 0 := by
      by_contra hwIm
      -- Check `(E.sA, b1), (E.sB, b2)` entry of `U * M0 = M0 * U`:
      -- LHS `(E.sA, b1), (E.sB, b2)` is `0` (since `M0` has zero `(·, E.sB)` column when `E.Ak 0 = 0`)!
      -- RHS `(E.sA, b1), (E.sB, b2)` is `(w0 - star w0) * UA E.sA E.sB * (rhoB ctx * UB) b1 b2`!
      have hSlB : slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) = (w0 - star w0) • rhoB ctx := by
        ext b1 b2
        simp only [hBk_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, slB, rhoB,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
      have hSlA0 : slB ctx (E.Ak 0) = 0 := by rw [hA0]; ext b1 b2; simp [slB]
      have hRBU0 : rhoB ctx * UB = 0 := by
        obtain ⟨w, hw, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
        have hwNe : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
        have hUA_off : UA E.sA E.sB ≠ 0 := by
          have h1 : UA = w • ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 * pauliZ) := by
            simp only [UA, hLA1, Matrix.mul_smul, Matrix.mul_assoc]
          have h01 : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 0 1 = 2 * star (ctx.LA 0 0 0) * ctx.LA 0 0 1 := by
            have hU := congrFun (congrFun (ctx.hLA_unit 0).1 0) 1
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne Fin.zero_ne_one,
              Fin.sum_univ_two] at hU
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
              mul_zero, add_zero, zero_add, mul_one, mul_neg]
            linear_combination -hU
          have h10 : ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0) 1 0 = 2 * star (ctx.LA 0 0 1) * ctx.LA 0 0 0 := by
            have hU := congrFun (congrFun (ctx.hLA_unit 0).1 1) 0
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne Fin.zero_ne_one.symm,
              Fin.sum_univ_two] at hU
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
              mul_zero, add_zero, zero_add, mul_one, mul_neg]
            linear_combination -hU
          have hZ00 : pauliZ 0 0 = 1 := by simp [pauliZ]
          have hZ01 : pauliZ 0 1 = 0 := by simp [pauliZ]
          have hZ10 : pauliZ 1 0 = 0 := by simp [pauliZ]
          have hZ11 : pauliZ 1 1 = -1 := by simp [pauliZ]
          rcases q_eq E.sA with hA | hA <;> rcases q_eq E.sB with hB | hB
          · exact (E.hsNe (hA.trans hB.symm)).elim
          · rw [hA, hB, h1, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
              hZ01, hZ11, mul_zero, zero_add, mul_neg, mul_one, smul_eq_mul, h01]
            exact mul_ne_zero hwNe (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
              (star_ne_zero.mpr (c4_LA0_entries_ne_zero ctx hR00 0 0))) (c4_LA0_entries_ne_zero ctx hR00 0 1)))
          · rw [hA, hB, h1, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
              hZ00, hZ10, mul_zero, add_zero, mul_one, smul_eq_mul, h10]
            exact mul_ne_zero hwNe (mul_ne_zero (mul_ne_zero (by norm_num)
              (star_ne_zero.mpr (c4_LA0_entries_ne_zero ctx hR00 0 1))) (c4_LA0_entries_ne_zero ctx hR00 0 0))
          · exact (E.hsNe (hA.trans hB.symm)).elim
        ext b1 b2
        let M0 : CMatrix Path Path := fun p1 p2 =>
          if p1.1 = E.sA ∧ p2.1 = E.sA then slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) p1.2 p2.2
          else if p1.1 = E.sA ∧ p2.1 = E.sB then slB ctx (E.Ak 0) p1.2 p2.2
          else if p1.1 = E.sB ∧ p2.1 = E.sA then -(slB ctx (E.Ak 0))ᴴ p1.2 p2.2
          else 0
        have hEq : ((UA ⊗ₖ UB) * M0) (E.sA, b1) (E.sB, b2) = (M0 * (UA ⊗ₖ UB)) (E.sA, b1) (E.sB, b2) :=
          congrFun (congrFun hComm (E.sA, b1)) (E.sB, b2)
        have hLHS0 : ((UA ⊗ₖ UB) * M0) (E.sA, b1) (E.sB, b2) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun y _ => ?_
          simp only [M0, hSlA0, E.hsNe.symm, and_false, ↓reduceIte, Matrix.zero_apply,
            Matrix.conjTranspose_zero, neg_zero, ite_self, mul_zero]
        have hRHS : (M0 * (UA ⊗ₖ UB)) (E.sA, b1) (E.sB, b2) =
            (w0 - star w0) * UA E.sA E.sB * (rhoB ctx * UB) b1 b2 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single E.sA]
          · simp only [M0, ↓reduceIte, and_self, hSlB, Matrix.smul_apply, smul_eq_mul,
              Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · intro q _ hq; exact Finset.sum_eq_zero fun y _ => by
              simp [M0, hq, hSlA0]
          · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
        rw [hLHS0, hRHS] at hEq
        exact (mul_eq_zero.mp hEq.symm).resolve_left (mul_ne_zero hwIm hUA_off)
      -- Contradiction: `rhoB * UB = 0` ⇒ `rhoB = 0` ⇒ `1 = Tr(rhoB) = 0`!
      have hUBR : UB * UBᴴ = 1 := by
        simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (ctx.LB 0)ᴴ * ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0)
            = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by noncomm_ring
          _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one]; exact (ctx.hLB_unit 0).1
      have hRhoB0 : rhoB ctx = 0 := by
        calc rhoB ctx = rhoB ctx * (UB * UBᴴ) := by rw [hUBR, Matrix.mul_one]
          _ = (rhoB ctx * UB) * UBᴴ := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [hRBU0, Matrix.zero_mul]
      have hTr := rhoB_trace ctx
      rw [hRhoB0, Matrix.trace_zero] at hTr; exact zero_ne_one hTr
    -- Now `w0 = star w0`, `w0^2 = b0 = g0 * (1 - g0) > 0`, so `‖E.rA c - u_c‖^2 = -‖E.rB c‖^2` ⇒ `rB = 0`!
    have hw0_st : star w0 = w0 := (sub_eq_zero.mp hw0_real).symm
    have hw0_sq : w0 * w0 = ((g0 * (1 - g0) : ℝ) : ℂ) := by
      have h1 : star w0 * w0 = (Complex.normSq w0 : ℂ) := by rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hw0_st, hW0sq, show b0 = g0 * (1 - g0) by linarith] at h1; exact h1
    have hw0_ne : w0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hw0_sq
      have hpos : (0 : ℝ) < g0 * (1 - g0) := mul_pos hg0_pos (by linarith)
      exact hpos.ne' (Complex.ofReal_eq_zero.mp hw0_sq.symm)
    obtain ⟨c0, m0, hrBne⟩ := E.hrB_ne
    let uc : Bus B → ℂ := fun m =>
      if m.1 = 0 then (((1 - g0 : ℝ) : ℂ) / w0) * E.p c0 m else (-((g0 : ℂ) / w0)) * E.p c0 m
    have hNormU : ∑ m : Bus B, star (uc m) * uc m = 1 := by
      have hSplit : ∑ m : Bus B, star (uc m) * uc m =
          ((((1 - g0 : ℝ) : ℂ) / w0) * (((1 - g0 : ℝ) : ℂ) / w0)) * E.Gk 0 c0 c0 +
          ((-((g0 : ℂ) / w0)) * (-((g0 : ℂ) / w0))) * E.Gk 1 c0 c0 := by
        simp only [EdgeData.Gk, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases q_eq m.1 with hm | hm
        · simp only [uc, hm, ↓reduceIte, Fin.zero_ne_one, mul_zero, add_zero, star_mul', star_div₀,
            hw0_st, Complex.star_def, Complex.conj_ofReal]; ring
        · simp only [uc, hm, ↓reduceIte, Fin.zero_ne_one.symm, mul_zero, zero_add, star_mul',
            star_neg, star_div₀, hw0_st, Complex.star_def, Complex.conj_ofReal]; ring
      rw [hSplit, hGk0, hGk1]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have h1 : (((1 - g0 : ℝ) : ℂ) / w0) * (((1 - g0 : ℝ) : ℂ) / w0) * (g0 : ℂ) +
          (-((g0 : ℂ) / w0)) * (-((g0 : ℂ) / w0)) * ((1 - g0 : ℝ) : ℂ) =
          (((g0 * (1 - g0) : ℝ) : ℂ)) / (w0 * w0) := by
        push_cast; field_simp [hw0_ne]; ring
      rw [h1, hw0_sq, div_self (Complex.ofReal_ne_zero.mpr (mul_pos hg0_pos (by linarith)).ne')]
    have hIP : ∑ m : Bus B, star (uc m) * E.rA c0 m = 1 := by
      have hSplit : ∑ m : Bus B, star (uc m) * E.rA c0 m =
          (((1 - g0 : ℝ) : ℂ) / w0) * star (E.Bk 0 c0 c0) + (-((g0 : ℂ) / w0)) * star (E.Bk 1 c0 c0) := by
        simp only [EdgeData.Bk, star_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases q_eq m.1 with hm | hm
        · simp only [uc, hm, ↓reduceIte, Fin.zero_ne_one, star_zero, mul_zero, add_zero, star_mul',
            star_div₀, hw0_st, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
        · simp only [uc, hm, ↓reduceIte, Fin.zero_ne_one.symm, star_zero, mul_zero, zero_add,
            star_mul', star_neg, star_div₀, hw0_st, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      rw [hSplit, hB1, Matrix.neg_apply, hBk_eq]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_neg, hw0_st]
      push_cast; field_simp [hw0_ne]; ring
    have hUnitR : (∑ m : Bus B, star (E.rA c0 m) * E.rA c0 m) +
        (∑ m : Bus B, star (E.rB c0 m) * E.rB c0 m) = 1 := by
      let v : Qubit × Bus B → ℂ := fun x => if x.1 = c0 then E.αp x.2 else 0
      have hU := star_mulVec_unit_dot g hgL v v
      have hLHS : star (g *ᵥ v) ⬝ᵥ (g *ᵥ v) =
          (∑ m : Bus B, star (E.rA c0 m) * E.rA c0 m) + (∑ m : Bus B, star (E.rB c0 m) * E.rB c0 m) := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_add E.sA E.sB E.hsNe]
        · congr 1
          · refine Finset.sum_congr rfl fun m _ => by simp only [v, Pi.star_apply, E.g_mulVec_αp, ↓reduceIte]
          · refine Finset.sum_congr rfl fun m _ => by simp only [v, Pi.star_apply, E.g_mulVec_αp, E.hsNe.symm, ↓reduceIte]
        · intro q _ hq; exact (hq.2 (qubit_ne_eq E.hsNe hq.1)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
        · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
      have hRHS : star v ⬝ᵥ v = 1 := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c0]
        · simp only [Pi.star_apply, v, ↓reduceIte]; exact E.αp_norm
        · intro q _ hq; exact Finset.sum_eq_zero fun m _ => by simp [v, hq]
        · intro hc; exact (hc (Finset.mem_univ c0)).elim
      rw [← hLHS, hU, hRHS]
    have hDiff0 : ∑ m : Bus B, Complex.normSq (E.rA c0 m - uc m) +
        ∑ m : Bus B, Complex.normSq (E.rB c0 m) = 0 := by
      have hC : (∑ m : Bus B, star (E.rA c0 m - uc m) * (E.rA c0 m - uc m)) +
          (∑ m : Bus B, star (E.rB c0 m) * E.rB c0 m) = 0 := by
        have hIP' : ∑ m : Bus B, star (E.rA c0 m) * uc m = 1 := by
          have := congrArg star hIP
          simp only [star_sum, star_mul', star_star, star_one] at this
          rw [← this]; refine Finset.sum_congr rfl fun m _ => by ring
        have hExp : ∑ m : Bus B, star (E.rA c0 m - uc m) * (E.rA c0 m - uc m) =
            (∑ m : Bus B, star (E.rA c0 m) * E.rA c0 m) -
            (∑ m : Bus B, star (E.rA c0 m) * uc m) -
            (∑ m : Bus B, star (uc m) * E.rA c0 m) +
            (∑ m : Bus B, star (uc m) * uc m) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by rw [star_sub]; ring
        rw [hExp, hIP, hIP', hNormU]; linear_combination hUnitR
      have hRe := congrArg Complex.re hC
      simp only [Complex.add_re, Complex.re_sum, star_mul_self_re, Complex.zero_re] at hRe
      exact hRe
    have hNN1 : 0 ≤ ∑ m : Bus B, Complex.normSq (E.rA c0 m - uc m) :=
      Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
    have hRB0 : ∑ m : Bus B, Complex.normSq (E.rB c0 m) = 0 := by
      have hNN2 : 0 ≤ ∑ m : Bus B, Complex.normSq (E.rB c0 m) :=
        Finset.sum_nonneg fun m _ => Complex.normSq_nonneg _
      linarith
    have hM0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Complex.normSq_nonneg (E.rB c0 m))).mp hRB0 m0 (Finset.mem_univ m0)
    exact hrBne (Complex.normSq_eq_zero.mp hM0)
  -- **SUBCASE B (`a0 > 0`):** First `E.Bk 0 = z • E.Ak 0`!
  let z : ℂ := -cBA / (a0 : ℂ)
  have ha0C_ne : (a0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0_pos.ne'
  have hcBA_eq_z : cBA = -z * (a0 : ℂ) := by simp only [z]; field_simp [ha0C_ne]
  have hBk_eq_zAk : E.Bk 0 = z • E.Ak 0 := by
    -- `(A0 * A0ᴴ) = a0 • 1` as well (since `A0ᴴ * A0 = a0 • 1` in `M₂(ℂ)`!)
    have hAAh : E.Ak 0 * (E.Ak 0)ᴴ = (a0 : ℂ) • (1 : QMat) := by
      have hInv : ((a0 : ℂ)⁻¹ • (E.Ak 0)ᴴ) * E.Ak 0 = 1 := by
        rw [Matrix.smul_mul, hAhA, smul_smul, inv_mul_cancel₀ ha0C_ne, one_smul]
      have hComm := mul_eq_one_comm.mp hInv
      have hMul := congrArg ((a0 : ℂ) • ·) hComm
      simpa [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha0C_ne, one_smul] using hMul
    calc E.Bk 0 = (1 : QMat) * E.Bk 0 := (Matrix.one_mul _).symm
      _ = ((a0 : ℂ)⁻¹ • (E.Ak 0 * (E.Ak 0)ᴴ)) * E.Bk 0 := by
          rw [hAAh, smul_smul, inv_mul_cancel₀ ha0C_ne, one_smul]
      _ = (a0 : ℂ)⁻¹ • (E.Ak 0 * ((E.Ak 0)ᴴ * E.Bk 0)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = z • E.Ak 0 := by
          rw [hAhB, Matrix.mul_smul, Matrix.mul_one, smul_smul]
          congr 1; simp only [z]; field_simp [ha0C_ne]
  have hb0_eq_z : (b0 : ℂ) = (star z * z) * (a0 : ℂ) := by
    have h1 := congrFun (congrFun hBhB 0) 0
    rw [hBk_eq_zAk, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hAhA, smul_smul, smul_smul] at h1
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using h1.symm
  -- Define `vz := (star z) |sA⟩ + |sB⟩ ≠ 0` and `κ := star vz ⬝ᵥ (rhoA ctx *ᵥ vz)` (`κ.re > 0`)!
  let vz : Qubit → ℂ := fun c => if c = E.sA then star z else 1
  have hvz_ne : vz ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [vz, E.hsNe.symm] using congrFun h0 E.sB)
  let κ : ℂ := star vz ⬝ᵥ (rhoA ctx *ᵥ vz)
  have hκ_pos : 0 < κ.re := rhoA_pos_def ctx h vz hvz_ne
  have hκ_im : κ.im = 0 := by
    have hSt : star κ = κ := by
      have hH := rhoA_herm ctx
      simp only [κ, dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h1 : star (rhoA ctx b a) = rhoA ctx a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH a) b
      rw [h1]; ring
    have := congrArg Complex.im hSt; simp at this; linarith
  have hκ_ne : κ ≠ 0 := fun h0 => hκ_pos.ne' (by rw [h0]; simp)
  have hPair (f : Qubit → ℂ) : ∑ x : Qubit, f x = f E.sA + f E.sB := by
    rw [Finset.sum_eq_add E.sA E.sB E.hsNe]
    · intro x _ hx; exact (hx.2 (qubit_ne_eq E.hsNe hx.1)).elim
    · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
    · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
  have hκ_exp : κ = (1 / 2 : ℂ) * (star z * z + 1) +
      rhoA ctx E.sA E.sB * z + rhoA ctx E.sB E.sA * star z := by
    simp only [κ, dotProduct, Pi.star_apply, Matrix.mulVec, hPair, vz, ↓reduceIte, E.hsNe.symm,
      rhoA_diag ctx h, star_star, star_one, mul_one, one_mul]
    ring
  -- Simplify `M r2 r1 b a` using `B0 = z A0`, `cBA = -z a0`, `T0 = g0(1-g0) - |z|^2 a0`!
  have hM_B (r2 r1 b a : Qubit) :
      M r2 r1 b a =
      (1 / 2 : ℂ) * ((g0 * (1 - g0) : ℝ) : ℂ) * ((if r2 = b ∧ r1 = a then 1 else 0) - pauliZ r2 b * pauliZ r1 a) +
      κ * ((a0 : ℂ) * pauliZ r2 b * pauliZ r1 a - star (E.Ak 0 r2 b) * E.Ak 0 r1 a) := by
    have hT0_val : (T0 : ℂ) = ((g0 * (1 - g0) : ℝ) : ℂ) - (star z * z) * (a0 : ℂ) := by
      have h1 : (T0 : ℂ) = ((g0 * (1 - g0) : ℝ) : ℂ) - (b0 : ℂ) := by
        exact_mod_cast (by linarith : T0 = g0 * (1 - g0) - b0)
      rw [h1, hb0_eq_z]
    simp only [M, hPair, EdgeData.Tmat, hBk_eq_zAk, hcBA_eq_z, hT0_val,
      rhoA_diag ctx h, E.hsNe, E.hsNe.symm, and_self, and_false, false_and, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
    rw [hκ_exp]
    simp only [Complex.star_def]
    ring
  -- Eliminate off-diagonal `E.Ak 0 0 1 ≠ 0` via `hDetM 0 0 0 1 0 0 1 0`!
  obtain ⟨hA00, hA11, _, hA_off_eq, hA_diag_eq⟩ := hScaledUnit (E.Ak 0) a0 hAhA
  have hA01_zero : E.Ak 0 0 1 = 0 := by
    by_contra hne
    have hA10_ne : E.Ak 0 1 0 ≠ 0 := by
      intro h0; apply hne; exact Complex.normSq_eq_zero.mp (by rw [hA_off_eq, h0, map_zero])
    have hD := hDetM 0 0 0 1 0 0 1 0
    have h00_00 : M 0 0 0 0 = κ * (Complex.normSq (E.Ak 0 1 0) : ℂ) := by
      rw [hM_B]
      have h1 : (a0 : ℂ) = (Complex.normSq (E.Ak 0 0 0) : ℂ) + (Complex.normSq (E.Ak 0 1 0) : ℂ) := by
        exact_mod_cast hA00.symm
      have h2 : star (E.Ak 0 0 0) * E.Ak 0 0 0 = (Complex.normSq (E.Ak 0 0 0) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, mul_one, sub_self, mul_zero, zero_add]
      linear_combination κ * (h1 - h2)
    have h00_10 : M 0 0 1 0 = κ * (-star (E.Ak 0 0 1) * E.Ak 0 0 0) := by
      rw [hM_B]; simp [pauliZ]
    have h01_00 : M 0 1 0 0 = κ * (-star (E.Ak 0 0 0) * E.Ak 0 1 0) := by
      rw [hM_B]; simp [pauliZ]
    have h01_10 : M 0 1 1 0 = κ * (-star (E.Ak 0 0 1) * E.Ak 0 1 0) := by
      rw [hM_B]; simp [pauliZ]
    rw [h00_00, h00_10, h01_00, h01_10] at hD
    have hProd : (-(κ * κ) * star (E.Ak 0 0 1) * E.Ak 0 1 0) *
        ((Complex.normSq (E.Ak 0 1 0) : ℂ) + (Complex.normSq (E.Ak 0 0 0) : ℂ)) = 0 := by
      have h2 : star (E.Ak 0 0 0) * E.Ak 0 0 0 = (Complex.normSq (E.Ak 0 0 0) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      linear_combination hD + (κ * κ) * star (E.Ak 0 0 1) * E.Ak 0 1 0 * h2
    have hFacNe : (-(κ * κ) * star (E.Ak 0 0 1) * E.Ak 0 1 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκ_ne hκ_ne)) (star_ne_zero.mpr hne)) hA10_ne
    have hSumR : Complex.normSq (E.Ak 0 1 0) + Complex.normSq (E.Ak 0 0 0) = 0 :=
      Complex.ofReal_eq_zero.mp (by push_cast; exact (mul_eq_zero.mp hProd).resolve_left hFacNe)
    have := Complex.normSq_pos.mpr hA10_ne; have := Complex.normSq_nonneg (E.Ak 0 0 0)
    linarith
  have hA10_zero : E.Ak 0 1 0 = 0 :=
    Complex.normSq_eq_zero.mp (by rw [← hA_off_eq, hA01_zero, map_zero])
  -- Now `E.Ak 0 = diag(z0, z1)` with `|z0|^2 = |z1|^2 = a0 > 0`; use `hDetM 0 1 1 0 0 1 1 0`:
  have hM01_10 : M 0 1 1 0 = 0 := by rw [hM_B]; simp [pauliZ, hA01_zero]
  have hM10_01 : M 1 0 0 1 = 0 := by rw [hM_B]; simp [pauliZ, hA10_zero]
  have hM01_01 : M 0 1 0 1 = ((g0 * (1 - g0) : ℝ) : ℂ) - κ * ((a0 : ℂ) + star (E.Ak 0 0 0) * E.Ak 0 1 1) := by
    rw [hM_B]; simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hM10_10 : M 1 0 1 0 = star (M 0 1 0 1) := by
    rw [hM01_01, hM_B]
    have hκSt : star κ = κ := Complex.ext rfl (by simp [hκ_im])
    simp only [↓reduceIte, and_self, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_sub, star_mul', star_add, hκSt,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hD2 := hDetM 0 1 1 0 0 1 1 0
  rw [hM01_10, hM10_01, hM10_10, mul_zero] at hD2
  have hM01_zero : M 0 1 0 1 = 0 := by
    have hNorm : Complex.normSq (M 0 1 0 1) = 0 := by
      rw [← mul_star_self_re, hD2, Complex.zero_re]
    exact Complex.normSq_eq_zero.mp hNorm
  rw [hM01_01] at hM01_zero
  have hEqProd : ((g0 * (1 - g0) : ℝ) : ℂ) = κ * ((a0 : ℂ) + star (E.Ak 0 0 0) * E.Ak 0 1 1) :=
    sub_eq_zero.mp hM01_zero
  -- Prove `E.Ak 0 0 0 = E.Ak 0 1 1` from `star (E.Ak 0 0 0) * E.Ak 0 1 1 ∈ ℝ` and `≠ -a0`!
  have hZ0sq : Complex.normSq (E.Ak 0 0 0) = a0 := by
    rw [hA10_zero, map_zero, add_zero] at hA00; exact hA00
  have hZ1sq : Complex.normSq (E.Ak 0 1 1) = a0 := by linarith
  have hProd_im : (star (E.Ak 0 0 0) * E.Ak 0 1 1).im = 0 := by
    have hIm := congrArg Complex.im hEqProd
    simp only [Complex.ofReal_im, Complex.mul_im, hκ_im, zero_mul, add_zero, Complex.add_im,
      zero_add] at hIm
    have h0 : (star (E.Ak 0 0 0) * E.Ak 0 1 1).im = 0 := by
      have hMul : κ.re * (star (E.Ak 0 0 0) * E.Ak 0 1 1).im = 0 := by
        simpa [Complex.mul_im] using hIm.symm
      exact (mul_eq_zero.mp hMul).resolve_left hκ_pos.ne'
    exact h0
  have hProd_re_sq : ((star (E.Ak 0 0 0) * E.Ak 0 1 1).re) ^ 2 = a0 ^ 2 := by
    have hN : Complex.normSq (star (E.Ak 0 0 0) * E.Ak 0 1 1) = a0 ^ 2 := by
      rw [map_mul, Complex.star_def, Complex.normSq_conj, hZ0sq, hZ1sq]; ring
    rw [Complex.normSq_apply, hProd_im, mul_zero, add_zero] at hN
    linarith
  have hProd_re_ne_neg : (star (E.Ak 0 0 0) * E.Ak 0 1 1).re ≠ -a0 := by
    intro hNeg
    have hRe := congrArg Complex.re hEqProd
    simp only [Complex.ofReal_re, Complex.mul_re, hκ_im, zero_mul, sub_zero, Complex.add_re, hNeg,
      add_neg_cancel, mul_zero] at hRe
    linarith [mul_pos hg0_pos (by linarith : 0 < 1 - g0)]
  have hProd_re_pos : (star (E.Ak 0 0 0) * E.Ak 0 1 1).re = a0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hProd_re_sq with h1 | h1
    · exact h1
    · exact (hProd_re_ne_neg h1).elim
  have hZ0_eq_Z1 : E.Ak 0 0 0 = E.Ak 0 1 1 := by
    have hDiff0 : Complex.normSq (E.Ak 0 0 0 - E.Ak 0 1 1) = 0 := by
      have h1 : star (E.Ak 0 0 0 - E.Ak 0 1 1) * (E.Ak 0 0 0 - E.Ak 0 1 1) =
          star (E.Ak 0 0 0) * E.Ak 0 0 0 + star (E.Ak 0 1 1) * E.Ak 0 1 1 -
          star (E.Ak 0 0 0) * E.Ak 0 1 1 - star (E.Ak 0 1 1) * E.Ak 0 0 0 := by
        rw [star_sub]; ring
      have hRe := congrArg Complex.re h1
      have hConjRe : (star (E.Ak 0 1 1) * E.Ak 0 0 0).re = (star (E.Ak 0 0 0) * E.Ak 0 1 1).re := by
        have hC : star (E.Ak 0 1 1) * E.Ak 0 0 0 = star (star (E.Ak 0 0 0) * E.Ak 0 1 1) := by
          rw [star_mul', star_star, mul_comm]
        rw [hC, Complex.star_def, Complex.conj_re]
      simp only [Complex.sub_re, Complex.add_re, star_mul_self_re, hZ0sq, hZ1sq, hConjRe,
        hProd_re_pos] at hRe
      linarith
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hDiff0)
  let cA : ℂ := E.Ak 0 0 0
  have hcA_ne : cA ≠ 0 := Complex.normSq_pos.mp (by rw [hZ0sq]; exact ha0_pos)
  have hAk_sc : E.Ak 0 = cA • (1 : QMat) := by
    ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;>
      simp [cA, hA01_zero, hA10_zero, hZ0_eq_Z1]
  have hBk_sc : E.Bk 0 = (z * cA) • (1 : QMat) := by rw [hBk_eq_zAk, hAk_sc, smul_smul]
  have ha0_cA : (a0 : ℂ) = star cA * cA := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hZ0sq]
  have hProd_eq : star (E.Ak 0 0 0) * E.Ak 0 1 1 = (a0 : ℂ) := by
    rw [← hZ0_eq_Z1]; exact ha0_cA.symm
  rw [hProd_eq] at hEqProd
  refine ⟨cA, z, hcA_ne, hAk_sc, hBk_sc, ha0_cA, ?_, hcBA_eq_z, ?_⟩
  · rw [hb0_eq_z, ha0_cA]
  · change ((g0 * (1 - g0) : ℝ) : ℂ) = 2 * (a0 : ℂ) * κ
    linear_combination hEqProd

/-- **Step 3B.1 (`EdgeData.Hp00_zero`):**
Once `E.Ak 0 = cA • 1` (`cA ≠ 0`) and `E.Bk 0 = (z * cA) • 1`, `H_p(0, 0)` MUST vanish
(so `|P_0 p_0⟩⟨P_1 p_0|` and `|P_1 p_0⟩⟨P_0 p_0|` lie strictly in `InQuantumShadowKernel`). -/
private lemma EdgeData.Hp00_zero {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx)
    (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    {g0 a0 b0 T0 : ℝ} {cBA cA z : ℂ} {k0 n0 n1 : Bus B → ℂ}
    (hg0_pos : 0 < g0) (hbT : b0 + T0 = g0 * (1 - g0))
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat))
    (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hA1 : E.Ak 1 = -E.Ak 0) (hB1 : E.Bk 1 = -E.Bk 0)
    (hSupp0 : ∀ m : Bus B, compOf h.H h.hermitian m = E.C → k0 m = 0 ∧ n0 m = 0 ∧ n1 m = 0)
    (hOutEq : ∀ (m : Bus B) (d c : Qubit), compOf h.H h.hermitian m ≠ E.C →
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sA, l) (d, m)) * E.p c l else 0) = -k0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 0 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n0 m * pauliZ d c ∧
      (∑ l : Bus B, if l.1 = 1 then star (g (E.sB, l) (d, m)) * E.p c l else 0) = n1 m * pauliZ d c)
    (hT0_eq : (T0 : ℂ) = ∑ m : Bus B, star (k0 m) * k0 m)
    (hcBA_eq : cBA = ∑ m : Bus B, star (n0 m) * k0 m)
    (hN1N0 : (a0 : ℂ) = ∑ m : Bus B, star (n1 m) * n0 m)
    (hN1K0 : -cBA = ∑ m : Bus B, star (n1 m) * k0 m)
    (hcA_ne : cA ≠ 0)
    (hAk_sc : E.Ak 0 = cA • (1 : QMat))
    (hBk_sc : E.Bk 0 = (z * cA) • (1 : QMat))
    (ha0_cA : (a0 : ℂ) = star cA * cA)
    (hb0_cA : (b0 : ℂ) = (star z * z) * (star cA * cA))
    (hcBA_eq_z : cBA = -z * (a0 : ℂ)) :
    (∑ x : Bus B, ∑ y : Bus B,
      (if x.1 = 1 then star (E.p 0 x) else 0) * h.H x y * (if y.1 = 0 then E.p 0 y else 0)) = 0 := by
  by_contra hHp00
  have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
    have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    rw [← hAdj]; exact ctx.hG_adj _ hg
  -- Step 1: `Tmat(c2, c1, r2, r1, 0, 0) = 0` identically, so `matter(gᴴ)(X00) = 0`!
  have hT00_zero (c2 c1 r2 r1 : Qubit) : E.Tmat g0 a0 T0 cBA c2 c1 r2 r1 0 0 = 0 := by
    have hT0_val : (T0 : ℂ) = ((g0 * (1 - g0) : ℝ) : ℂ) - (star z * z) * (star cA * cA) := by
      have h1 : (T0 : ℂ) = ((g0 * (1 - g0) : ℝ) : ℂ) - (b0 : ℂ) := by
        exact_mod_cast (by linarith : T0 = g0 * (1 - g0) - b0)
      rw [h1, hb0_cA]
    rcases q_eq r2 with rfl | rfl <;> rcases q_eq r1 with rfl | rfl <;>
    · by_cases h2 : c2 = E.sA <;> by_cases h1 : c1 = E.sA
      · subst h2; subst h1
        simp only [EdgeData.Tmat, ↓reduceIte, hBk_sc, hT0_val, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_ne_one.symm, and_self, and_false, false_and,
          mul_one, mul_zero, zero_mul, star_zero, star_mul', sub_self]
        try ring
      · subst h2
        have h1B : c1 = E.sB := qubit_ne_eq E.hsNe h1; subst h1B
        simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe, E.hsNe.symm, and_false, and_true, hAk_sc,
          hBk_sc, hcBA_eq_z, ha0_cA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_ne_one.symm, mul_one, mul_zero, star_zero, star_mul', star_neg, star_star]
        try ring
      · subst h1
        have h2B : c2 = E.sB := qubit_ne_eq E.hsNe h2; subst h2B
        simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe, E.hsNe.symm, and_false, and_true, hAk_sc,
          hBk_sc, hcBA_eq_z, ha0_cA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliZ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_ne_one.symm, mul_one, mul_zero, star_zero]
        try ring
      · have h2B : c2 = E.sB := qubit_ne_eq E.hsNe h2
        have h1B : c1 = E.sB := qubit_ne_eq E.hsNe h1
        subst h2B; subst h1B
        simp only [EdgeData.Tmat, ↓reduceIte, E.hsNe.symm, and_self, hAk_sc, ha0_cA,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_ne_one.symm,
          mul_one, mul_zero, zero_mul, star_zero]
        try ring
  let X00 : CMatrix (Bus B) (Bus B) := fun x y =>
    (if x.1 = 0 then E.p 0 x else 0) * star (if y.1 = 1 then E.p 0 y else 0)
  have hX00_mat : partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X00) * (localLiftA gᴴ)ᴴ) = 0 := by
    ext ⟨r1, b1⟩ ⟨r2, b2⟩
    have h1 := E.matter_gH_P0_P1 hGk0 hGk1 hA1 hB1 hSupp0 hOutEq hT0_eq hcBA_eq hN1N0 hN1K0 0 0 r1 b1 r2 b2
    simp only [hT00_zero, mul_zero, Finset.sum_const_zero] at h1
    exact h1
  have hX00_diag (m : Bus B) : X00 m m = 0 := by
    rcases q_eq m.1 with hm | hm <;> simp [X00, hm]
  have hX00_tr : (h.H * X00).trace =
      ∑ x : Bus B, ∑ y : Bus B,
        (if x.1 = 1 then star (E.p 0 x) else 0) * h.H x y * (if y.1 = 0 then E.p 0 y else 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X00]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x.1 = 1
    · by_cases hy : y.1 = 0
      · simp [hx, hy]; ring
      · simp [hx, hy]
    · simp [hx]
  -- Step 2: Derive `hAllZ_gH`: every off-diagonal siteBlock of `g * (O ⊗ 1) * gᴴ` is `z • pauliZ`!
  let P (O : QMat) : SiteGate B := g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ
  have hAllZ_gH (O : QMat) (u v : Bus B) (huv : u ≠ v) :
      ∃ w : ℂ, siteBlock (P O) u v = w • pauliZ := by
    -- First show `matter(gᴴ)(Matrix.single v u 1) = 0`!
    let Yvu : CMatrix (Bus B) (Bus B) := Matrix.single v u (1 : ℂ)
    let cY : ℂ := h.H u v / (h.H * X00).trace
    let Zmat : CMatrix (Bus B) (Bus B) := Yvu - cY • X00
    have hZker : InQuantumShadowKernel ctx.ω.matrix ctx.T Zmat := by
      rw [h.kernel]
      refine ⟨fun m => ?_, ?_⟩
      · simp only [Zmat, Yvu, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hX00_diag,
          mul_zero, sub_zero, Matrix.single_apply]
        split_ifs with hm
        · exact (huv (hm.2.trans hm.1.symm)).elim
        · rfl
      · have hTrY : (h.H * Yvu).trace = h.H u v := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Yvu, Matrix.single_apply]
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single v]
            · simp
            · intro y _ hy; simp [hy.symm]
            · intro hv; exact (hv (Finset.mem_univ v)).elim
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx.symm]
          · intro hu; exact (hu (Finset.mem_univ u)).elim
        have hTrZ : (h.H * Zmat).trace = (h.H * Yvu).trace - cY * (h.H * X00).trace := by
          simp only [Zmat, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        rw [hTrZ, hTrY, show cY * (h.H * X00).trace = h.H u v from by
          simp only [cY]; rw [div_mul_cancel₀ _ (by rw [hX00_tr]; exact hHp00)], sub_self]
    have hZmat0 := (ctx.hAnn (localLiftA gᴴ) hgH_mem Zmat hZker).1
    have hYvu0 (r1 b1 r2 b2 : Qubit) :
        partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ Yvu) * (localLiftA gᴴ)ᴴ) (r1, b1) (r2, b2) = 0 := by
      have hSub := congrFun (congrFun hZmat0 (r1, b1)) (r2, b2)
      have hLin : partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ Zmat) * (localLiftA gᴴ)ᴴ) (r1, b1) (r2, b2) =
          partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ Yvu) * (localLiftA gᴴ)ᴴ) (r1, b1) (r2, b2) -
          cY * partialTraceRight (localLiftA gᴴ * (ctx.ω.matrix ⊗ₖ X00) * (localLiftA gᴴ)ᴴ) (r1, b1) (r2, b2) := by
        simp only [matter_liftA_apply, Zmat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ =>
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring
      rw [hLin, congrFun (congrFun hX00_mat (r1, b1)) (r2, b2), Matrix.zero_apply, mul_zero, sub_zero] at hSub
      exact hSub
    -- Relate `matter(gᴴ)(Yvu)` to `slB ctx (siteBlock (P O) u v) = 0`:
    have hSlB0 : slB ctx (siteBlock (P O) u v) = 0 := by
      ext b1 b2
      have hEntry (c2 c1 : Qubit) :
          siteBlock (P O) u v c2 c1 =
          ∑ r2 : Qubit, ∑ r1 : Qubit, O r2 r1 *
            ∑ m : Bus B, gᴴ (r1, m) (c1, v) * star (gᴴ (r2, m) (c2, u)) := by
        change (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (c2, u) (c1, v) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        have hMid (r1 : Qubit) (m : Bus B) :
            (g * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (c2, u) (r1, m) =
            ∑ r2 : Qubit, g (c2, u) (r2, m) * O r2 r1 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r2 _ => ?_
          rw [Finset.sum_eq_single m]
          · simp [Matrix.kroneckerMap_apply]
          · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        simp_rw [hMid, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Bus B))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by
          simp only [Matrix.conjTranspose_apply, star_star]; ring
      have hMatY (r1 r2 : Qubit) :
          ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
            (∑ m : Bus B, gᴴ (r1, m) (c1, v) * star (gᴴ (r2, m) (c2, u))) = 0 := by
        have h0 := hYvu0 r1 b1 r2 b2
        rw [matter_liftA_apply] at h0
        convert h0 using 1
        refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single u]
          · simp [Yvu]
          · intro y _ hy; simp [Yvu, hy.symm]
          · intro hu; exact (hu (Finset.mem_univ u)).elim
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Yvu, hx.symm]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
      simp only [slB, Matrix.zero_apply, hEntry]
      have hSwapSum : ∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
              (∑ r2 : Qubit, ∑ r1 : Qubit, O r2 r1 * ∑ m : Bus B, gᴴ (r1, m) (c1, v) * star (gᴴ (r2, m) (c2, u))) =
            ∑ r2 : Qubit, ∑ r1 : Qubit, O r2 r1 *
              (∑ c1 : Qubit, ∑ c2 : Qubit, ctx.ω.matrix (c1, b1) (c2, b2) *
                ∑ m : Bus B, gᴴ (r1, m) (c1, v) * star (gᴴ (r2, m) (c2, u))) := by
        simp only [Fin.sum_univ_two]; ring
      rw [hSwapSum]
      exact Finset.sum_eq_zero fun r2 _ => Finset.sum_eq_zero fun r1 _ => by rw [hMatY r1 r2, mul_zero]
    exact (slB_eq_zero_iff ctx h _).mp hSlB0
  -- Step 3: Exhibit `x0, y0 : Bus B` with `x0.1 = 0`, `y0.1 = 1`, `E.p 0 y0 ≠ 0`, `E.p 1 x0 ≠ 0`,
  -- and `P (Matrix.single 0 1 1) (E.sB, y0) (E.sB, x0) ≠ 0` from `Tmat(sB, sB, 0, 1, 0, 1) = -2 a0 ≠ 0`!
  have hExPair : ∃ x0 y0 : Bus B,
      x0.1 = 0 ∧ y0.1 = 1 ∧ E.p 1 x0 ≠ 0 ∧ E.p 0 y0 ≠ 0 ∧
      P (Matrix.single 0 1 1) (E.sB, y0) (E.sB, x0) ≠ 0 := by
    let f1 : Bus B → ℂ := fun m => ∑ x : Bus B, if x.1 = 0 then star (g (E.sB, x) (1, m)) * E.p 1 x else 0
    let f2 : Bus B → ℂ := fun m => ∑ y : Bus B, if y.1 = 1 then star (g (E.sB, y) (0, m)) * E.p 0 y else 0
    have hVal : ∑ m : Bus B, star (f2 m) * f1 m = -2 * (a0 : ℂ) := by
      rw [E.bus_res f2 f1]
      have hProj (u : Bus B → ℂ) (r k q : Qubit) :
          (∑ m : Bus B, star (u m) * (∑ l : Bus B, if l.1 = k then star (g (E.sB, l) (r, m)) * E.p q l else 0)) =
          ∑ l : Bus B, if l.1 = k then star ((gBlk g E.sB r *ᵥ u) l) * E.p q l else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l.1 = k
        · simp only [hl, ↓reduceIte, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        · simp [hl]
      have hα1 : ∑ m : Bus B, star (E.α m) * f1 m = 0 := by
        rw [hProj]; refine Finset.sum_eq_zero fun l _ => ?_
        have hMv : (gBlk g E.sB 1 *ᵥ E.α) l =
            (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 1 then E.α x.2 else 0)) (E.sB, l) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
          · simp [Matrix.mulVec, dotProduct, gBlk]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro h1; exact (h1 (Finset.mem_univ (1 : Qubit))).elim
        rw [hMv, E.g_mulVec_α 1 E.sB l, if_neg E.hsNe.symm]; simp
      have hα2 : ∑ m : Bus B, star (E.α m) * f2 m = 0 := by
        rw [hProj]; refine Finset.sum_eq_zero fun l _ => ?_
        have hMv : (gBlk g E.sB 0 *ᵥ E.α) l =
            (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then E.α x.2 else 0)) (E.sB, l) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
          · simp [Matrix.mulVec, dotProduct, gBlk]
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
          · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
        rw [hMv, E.g_mulVec_α 0 E.sB l, if_neg E.hsNe.symm]; simp
      have hαp1 : ∑ m : Bus B, star (E.αp m) * f1 m = cA := by
        rw [hProj]; change E.Ak 0 1 1 = cA; rw [hAk_sc]; simp
      have hαp2 : ∑ m : Bus B, star (E.αp m) * f2 m = -cA := by
        rw [hProj]; change E.Ak 1 0 0 = -cA; rw [hA1, hAk_sc]; simp
      have hOut : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) = -(a0 : ℂ) := by
        have hS : ∑ m : Bus B, (if compOf h.H h.hermitian m = E.C then 0 else star (f2 m) * f1 m) =
            -(∑ m : Bus B, star (n1 m) * n0 m) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : compOf h.H h.hermitian m = E.C
          · simp [hm, (hSupp0 m hm).2.1]
          · rw [if_neg hm]
            have hf1 : f1 m = -n0 m := by
              have := (hOutEq m 1 1 hm).2.2.1; simpa [f1, pauliZ] using this
            have hf2 : f2 m = n1 m := by
              have := (hOutEq m 0 0 hm).2.2.2; simpa [f2, pauliZ] using this
            rw [hf1, hf2]; ring
        rw [hS, ← hN1N0]
      rw [hα1, hα2, hαp1, hαp2, hOut, ha0_cA]
      simp only [star_zero, zero_mul, zero_add, star_neg, neg_mul]; ring
    have hSumEq : ∑ m : Bus B, star (f2 m) * f1 m =
        ∑ x : Bus B, ∑ y : Bus B,
          (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
            P (Matrix.single 0 1 1) (E.sB, y) (E.sB, x) := by
      have hPentry (x y : Bus B) :
          P (Matrix.single 0 1 1) (E.sB, y) (E.sB, x) =
          ∑ m : Bus B, g (E.sB, y) (0, m) * star (g (E.sB, x) (1, m)) := by
        let E01 : QMat := Matrix.single 0 1 (1 : ℂ)
        change (g * (E01 ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (E.sB, y) (E.sB, x) = _
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (1 : Qubit)]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
          · rw [Finset.sum_eq_single m]
            · simp [E01, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
            · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
            · intro hm; exact (hm (Finset.mem_univ m)).elim
          · intro q _ hq; exact Finset.sum_eq_zero fun m' _ => by
              simp [E01, Matrix.kroneckerMap_apply, hq.symm]
          · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
        · intro q _ hq; exact Finset.sum_eq_zero fun m _ => by
            have hMid0 : (g * (E01 ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (E.sB, y) (q, m) = 0 := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun m' _ => by
                simp [E01, Matrix.kroneckerMap_apply, hq.symm]
            rw [hMid0, zero_mul]
        · intro h1; exact (h1 (Finset.mem_univ (1 : Qubit))).elim
      simp_rw [hPentry, Finset.mul_sum]
      have hSwap (x : Bus B) : ∑ y : Bus B, ∑ m : Bus B,
          (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
            (g (E.sB, y) (0, m) * star (g (E.sB, x) (1, m))) =
          ∑ m : Bus B, ∑ y : Bus B,
            (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
              (g (E.sB, y) (0, m) * star (g (E.sB, x) (1, m))) := Finset.sum_comm
      have hRHS_eq :
          (∑ x : Bus B, ∑ y : Bus B, ∑ m : Bus B,
            (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
              (g (E.sB, y) (0, m) * star (g (E.sB, x) (1, m)))) =
          ∑ m : Bus B, ∑ x : Bus B, ∑ y : Bus B,
            (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
              (g (E.sB, y) (0, m) * star (g (E.sB, x) (1, m))) := by
        simp_rw [hSwap]; exact Finset.sum_comm
      rw [hRHS_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f1, f2, star_sum]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x.1 = 0
      · by_cases hy : y.1 = 1
        · simp [hx, hy]; ring
        · simp [hx, hy]
      · simp [hx]
    have hNe0 : ∑ x : Bus B, ∑ y : Bus B,
        (if x.1 = 0 then E.p 1 x else 0) * (if y.1 = 1 then star (E.p 0 y) else 0) *
          P (Matrix.single 0 1 1) (E.sB, y) (E.sB, x) ≠ 0 := by
      rw [← hSumEq, hVal, ha0_cA]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (star_ne_zero.mpr hcA_ne) hcA_ne)
    by_contra hNone; push_neg at hNone
    apply hNe0
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x.1 = 0
    · by_cases hy : y.1 = 1
      · by_cases hp1 : E.p 1 x = 0
        · simp [hx, hp1]
        · by_cases hp0 : E.p 0 y = 0
          · simp [hy, hp0]
          · simp [hx, hy, hNone x y hx hy hp1 hp0]
      · simp [hy]
    · simp [hx]
  obtain ⟨x0, y0, hx0, hy0, _hp1_ne, hp0_ne, hP01_ne⟩ := hExPair
  have hyx : y0 ≠ x0 := fun e => by have := congrArg Prod.fst e; rw [hy0, hx0] at this; exact Fin.zero_ne_one.symm this
  -- Step 4: Apply `c4b_m2_mul_ker_rank1` to `ψ O := P O (0, y0) (0, x0)`!
  have hP_one : P 1 = 1 := by simp only [P, Matrix.one_kronecker_one, Matrix.mul_one, hgR]
  have hP_add (O₁ O₂ : QMat) : P (O₁ + O₂) = P O₁ + P O₂ := by
    have hk : (O₁ + O₂) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        (O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) + (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, add_mul]
    simp only [P, hk, Matrix.mul_add, Matrix.add_mul]
  have hP_smul (c : ℂ) (O : QMat) : P (c • O) = c • P O := by
    have hk : (c • O) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)) =
        c • (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
    simp only [P, hk, Matrix.mul_smul, Matrix.smul_mul]
  have hP_mul (O₁ O₂ : QMat) : P (O₁ * O₂) = P O₁ * P O₂ := by
    calc P (O₁ * O₂)
        = g * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) * gᴴ := by
          simp only [P, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      _ = g * ((O₁ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *
            ((gᴴ * g) * (O₂ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))))) * gᴴ := by
          rw [hgL, Matrix.one_mul]
      _ = P O₁ * P O₂ := by simp only [P, Matrix.mul_assoc]
  let ψ (O : QMat) : ℂ := P O (0, y0) (0, x0)
  have hSite_eq (O : QMat) (u v : Bus B) (huv : u ≠ v) :
      siteBlock (P O) u v = P O (0, u) (0, v) • pauliZ := by
    obtain ⟨w, hw⟩ := hAllZ_gH O u v huv
    have h00 := congrFun (congrFun hw 0) 0
    simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, pauliZ, Matrix.of_apply,
      Matrix.cons_val_zero, mul_one] at h00
    rw [h00.symm] at hw; exact hw
  have hKerMul (O₁ O₂ : QMat) (h1 : ψ O₁ = 0) (h2 : ψ O₂ = 0) : ψ (O₁ * O₂) = 0 := by
    have hBlock1 : siteBlock (P O₁) y0 x0 = 0 := by
      rw [hSite_eq O₁ y0 x0 hyx]; change ψ O₁ • pauliZ = 0; rw [h1, zero_smul]
    have hBlock2 : siteBlock (P O₂) y0 x0 = 0 := by
      rw [hSite_eq O₂ y0 x0 hyx]; change ψ O₂ • pauliZ = 0; rw [h2, zero_smul]
    have hDiag (a : Qubit) :
        P (O₁ * O₂) (a, y0) (a, x0) =
        ∑ z : Bus B, if z ≠ y0 ∧ z ≠ x0 then P O₁ (0, y0) (0, z) * P O₂ (0, z) (0, x0) else 0 := by
      rw [hP_mul, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzy : z = y0
      · subst hzy
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun q _ => by
          have := congrFun (congrFun hBlock2 q) a; simp only [siteBlock, Matrix.zero_apply] at this
          rw [this, mul_zero]
      · by_cases hzx : z = x0
        · subst hzx
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun q _ => by
            have := congrFun (congrFun hBlock1 a) q; simp only [siteBlock, Matrix.zero_apply] at this
            rw [this, zero_mul]
        · simp only [ne_eq, hzy, hzx, not_false_eq_true, and_self, ↓reduceIte]
          have hS1 := hSite_eq O₁ y0 z (Ne.symm hzy)
          have hS2 := hSite_eq O₂ z x0 hzx
          have hE1 (q : Qubit) : P O₁ (a, y0) (q, z) = P O₁ (0, y0) (0, z) * pauliZ a q :=
            congrFun (congrFun hS1 a) q
          have hE2 (q : Qubit) : P O₂ (q, z) (a, x0) = P O₂ (0, z) (0, x0) * pauliZ q a :=
            congrFun (congrFun hS2 q) a
          simp_rw [hE1, hE2]
          rcases q_eq a with rfl | rfl <;> simp [Fin.sum_univ_two, pauliZ]
    have h0 := hDiag 0
    have h1' := hDiag 1
    have hNeg : P (O₁ * O₂) (1, y0) (1, x0) = -ψ (O₁ * O₂) := by
      have := congrFun (congrFun (hSite_eq (O₁ * O₂) y0 x0 hyx) 1) 1
      simpa [siteBlock, ψ, pauliZ] using this
    have hEq : ψ (O₁ * O₂) = -ψ (O₁ * O₂) := by
      change P (O₁ * O₂) (0, y0) (0, x0) = -ψ (O₁ * O₂)
      rw [← hNeg, h0, h1']
    have hTwo : (2 : ℂ) * ψ (O₁ * O₂) = 0 := by linear_combination hEq
    exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)
  have hψNe : ψ (Matrix.single 0 1 1) ≠ 0 := by
    intro h0
    have hS := hSite_eq (Matrix.single 0 1 1) y0 x0 hyx
    change siteBlock (P (Matrix.single 0 1 1)) y0 x0 = ψ (Matrix.single 0 1 1) • pauliZ at hS
    rw [h0, zero_smul] at hS
    exact hP01_ne (congrFun (congrFun hS E.sB) E.sB)
  obtain ⟨em, ep, c, hemNorm, hepNorm, hOrth, hcNe, hψForm⟩ :=
    c4b_m2_mul_ker_rank1 ψ
      (fun O₁ O₂ => by simp only [ψ, hP_add, Matrix.add_apply])
      (fun c O => by simp only [ψ, hP_smul, Matrix.smul_apply, smul_eq_mul])
      (by simp only [ψ, hP_one, Matrix.one_apply_ne (show ((0 : Qubit), y0) ≠ ((0 : Qubit), x0) from fun e => hyx (congrArg Prod.snd e))])
      hKerMul ⟨Matrix.single 0 1 1, hψNe⟩
  -- Step 5: Diagonal projector bound on `P Pem` and `P Pep` (ZERO `hZeroAll` needed!)
  -- gives `gᴴ |a, y0⟩ = |em, p' a⟩` and `gᴴ |a, x0⟩ = |ep, q' a⟩` with `⟨p' a | q' b⟩ = c * pauliZ a b`!
  let Pem : QMat := fun a b => em a * star (em b)
  let Pep : QMat := fun a b => ep a * star (ep b)
  let Emp : QMat := fun a b => em a * star (ep b)
  have hPem_add_Pep : Pem + Pep = 1 := by
    let v0 : ℂ := -star (em 1)
    let v1 : ℂ := star (em 0)
    have hvNorm : star v0 * v0 + star v1 * v1 = 1 := by
      simp only [v0, v1, star_neg, star_star, neg_mul, mul_neg, neg_neg]
      rw [← hemNorm, Fin.sum_univ_two]; ring
    let θ : ℂ := star v0 * ep 0 + star v1 * ep 1
    have hOrthEq : star (em 0) * ep 0 + star (em 1) * ep 1 = 0 := by simpa [Fin.sum_univ_two] using hOrth
    have hemNorm' : star (em 0) * em 0 + star (em 1) * em 1 = 1 := by simpa [Fin.sum_univ_two] using hemNorm
    have hep0 : ep 0 = θ * v0 := by
      simp only [θ, v0, v1, star_neg, star_star]; linear_combination -ep 0 * hemNorm' + em 0 * hOrthEq
    have hep1 : ep 1 = θ * v1 := by
      simp only [θ, v0, v1, star_neg, star_star]; linear_combination -ep 1 * hemNorm' + em 1 * hOrthEq
    have hθUnit : star θ * θ = 1 := by
      have h1 : star (ep 0) * ep 0 + star (ep 1) * ep 1 = 1 := by simpa [Fin.sum_univ_two] using hepNorm
      rw [hep0, hep1] at h1; simp only [star_mul'] at h1
      linear_combination h1 - star θ * θ * hvNorm
    ext a b; simp only [Matrix.add_apply, Pem, Pep, Matrix.one_apply]
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
    · simp only [↓reduceIte, hep0, v0, star_mul', star_neg, star_star]
      linear_combination hemNorm' + em 1 * star (em 1) * hθUnit
    · simp only [Fin.zero_ne_one, ↓reduceIte, hep0, hep1, v0, v1, star_mul', star_star]
      linear_combination -em 0 * star (em 1) * hθUnit
    · simp only [Fin.zero_ne_one.symm, ↓reduceIte, hep0, hep1, v0, v1, star_mul', star_neg, star_star]
      linear_combination -em 1 * star (em 0) * hθUnit
    · simp only [↓reduceIte, hep1, v1, star_mul', star_star]
      linear_combination hemNorm' + em 0 * star (em 0) * hθUnit
  have hPem_Emp : Pem * Emp = Emp := by
    ext a b; simp only [Matrix.mul_apply, Pem, Emp]
    calc ∑ k, em a * star (em k) * (em k * star (ep b))
        = em a * (∑ k, star (em k) * em k) * star (ep b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (ep b) := by rw [hemNorm, mul_one]
  have hEmp_Pep : Emp * Pep = Emp := by
    ext a b; simp only [Matrix.mul_apply, Emp, Pep]
    calc ∑ k, em a * star (ep k) * (ep k * star (ep b))
        = em a * (∑ k, star (ep k) * ep k) * star (ep b) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = em a * star (ep b) := by rw [hepNorm, mul_one]
  have hψ_Pem : ψ Pem = 0 := by
    rw [hψForm Pem]
    have h0 : ∑ a : Qubit, ∑ b : Qubit, star (em a) * Pem a b * ep b = 0 := by
      calc ∑ a, ∑ b, star (em a) * (em a * star (em b)) * ep b
          = (∑ a, star (em a) * em a) * (∑ b, star (em b) * ep b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hemNorm, hOrth, mul_zero]
    rw [h0, mul_zero]
  have hψ_Pep : ψ Pep = 0 := by
    have := congrArg ψ hPem_add_Pep
    rw [show ψ (Pem + Pep) = ψ Pem + ψ Pep from by simp only [ψ, hP_add, Matrix.add_apply],
      show ψ 1 = 0 from by simp only [ψ, hP_one, Matrix.one_apply_ne (show ((0 : Qubit), y0) ≠ ((0 : Qubit), x0) from fun e => hyx (congrArg Prod.snd e))],
      hψ_Pem, zero_add] at this
    exact this
  have hψ_Emp : ψ Emp = c := by
    rw [hψForm Emp]
    have h1 : ∑ a : Qubit, ∑ b : Qubit, star (em a) * Emp a b * ep b = 1 := by
      calc ∑ a, ∑ b, star (em a) * (em a * star (ep b)) * ep b
          = (∑ a, star (em a) * em a) * (∑ b, star (ep b) * ep b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = 1 := by rw [hemNorm, hepNorm, mul_one]
    rw [h1, mul_one]
  -- Projector diagonal formula: `P (|v⟩⟨v|) (a, u) (a, u) = ∑ m, normSq (∑ q, star (v q) * gᴴ (q, m) (a, u))`!
  have hProjDiag (v : Qubit → ℂ) (a : Qubit) (u : Bus B) :
      P (fun x y => v x * star (v y)) (a, u) (a, u) =
      ∑ m : Bus B, (Complex.normSq (∑ q : Qubit, star (v q) * gᴴ (q, m) (a, u)) : ℂ) := by
    have hMid (r : Qubit) (m : Bus B) :
        (g * ((fun x y => v x * star (v y)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, u) (r, m) =
        (∑ q : Qubit, g (a, u) (q, m) * v q) * star (v r) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [Matrix.kroneckerMap_apply]; ring
      · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    change (g * ((fun x y => v x * star (v y)) ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, u) (a, u) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hMid]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    have hSt : ∑ q : Qubit, g (a, u) (q, m) * v q =
        star (∑ q : Qubit, star (v q) * gᴴ (q, m) (a, u)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun q _ => by
        simp [Matrix.conjTranspose_apply]; ring
    rw [hSt, mul_comm, Complex.star_def, Complex.mul_conj]
  -- Extract `(ep ⊗ 1) gᴴ |a, y0⟩ = 0` from `Pem * Emp = Emp`:
  have hY0_ep0 (a : Qubit) (m : Bus B) : ∑ q : Qubit, star (ep q) * gᴴ (q, m) (a, y0) = 0 := by
    have hDiagSum (q0 : Qubit) : P Pem (q0, y0) (q0, y0) + P Pep (q0, y0) (q0, y0) = 1 := by
      have h1 := congrFun (congrFun (by rw [← hP_add, hPem_add_Pep, hP_one] : P Pem + P Pep = 1) (q0, y0)) (q0, y0)
      simpa using h1
    have hEq (q0 : Qubit) :
        c * pauliZ q0 q0 = P Pem (q0, y0) (q0, y0) * (c * pauliZ q0 q0) +
          ∑ z : Bus B, if z ≠ y0 ∧ z ≠ x0 then P Pem (0, y0) (0, z) * P Emp (0, z) (0, x0) else 0 := by
      have h1 := congrFun (congrFun (by rw [← hP_mul, hPem_Emp] : P Pem * P Emp = P Emp) (q0, y0)) (q0, x0)
      have hL : P Emp (q0, y0) (q0, x0) = c * pauliZ q0 q0 := by
        have := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) q0) q0
        simpa [siteBlock, ψ, hψ_Emp] using this
      rw [hL, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h1
      conv_lhs => rw [← h1]
      have hSplit : ∀ z : Bus B,
          (∑ b : Qubit, P Pem (q0, y0) (b, z) * P Emp (b, z) (q0, x0)) =
          (if z = y0 then P Pem (q0, y0) (q0, y0) * (c * pauliZ q0 q0) else 0) +
          (if z ≠ y0 ∧ z ≠ x0 then P Pem (0, y0) (0, z) * P Emp (0, z) (0, x0) else 0) := by
        intro z
        by_cases hzy : z = y0
        · subst z
          simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
          rw [Finset.sum_eq_single q0]
          · have h2 := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) q0) q0
            simpa [siteBlock, ψ, hψ_Emp] using congrArg (P Pem (q0, y0) (q0, y0) * ·) h2
          · intro b _ hb
            have h2 := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) b) q0
            have hZ0 : pauliZ b q0 = 0 := by
              rcases q_eq b with rfl | rfl <;> rcases q_eq q0 with rfl | rfl <;>
                first | exact (hb rfl).elim | simp [pauliZ]
            simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, hZ0, mul_zero] at h2
            rw [h2, mul_zero]
          · intro hq; exact (hq (Finset.mem_univ q0)).elim
        · by_cases hzx : z = x0
          · subst z
            simp only [hzy, ↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
            exact Finset.sum_eq_zero fun b _ => by
              have h2 := congrFun (congrFun (hSite_eq Pem y0 x0 hyx) q0) b
              change P Pem (q0, y0) (b, x0) = ψ Pem * pauliZ q0 b at h2
              rw [hψ_Pem, zero_mul] at h2; rw [h2, zero_mul]
          · simp only [hzy, ↓reduceIte, ne_eq, hzx, not_false_eq_true, and_self, zero_add]
            have hS1 := hSite_eq Pem y0 z (Ne.symm hzy)
            have hS2 := hSite_eq Emp z x0 hzx
            have hE1 (b : Qubit) : P Pem (q0, y0) (b, z) = P Pem (0, y0) (0, z) * pauliZ q0 b :=
              congrFun (congrFun hS1 q0) b
            have hE2 (b : Qubit) : P Emp (b, z) (q0, x0) = P Emp (0, z) (0, x0) * pauliZ b q0 :=
              congrFun (congrFun hS2 b) q0
            simp_rw [hE1, hE2]
            rcases q_eq q0 with rfl | rfl <;> simp [Fin.sum_univ_two, pauliZ]
      simp_rw [hSplit, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single y0]
      · simp
      · intro z _ hz; simp [hz]
      · intro hy; exact (hy (Finset.mem_univ y0)).elim
    have h0 := hEq 0
    have h1 := hEq 1
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg] at h0 h1
    have hSumPep : P Pep (0, y0) (0, y0) + P Pep (1, y0) (1, y0) = 0 := by
      have hcSum : c * (P Pep (0, y0) (0, y0) + P Pep (1, y0) (1, y0)) = 0 := by
        have hd0 := hDiagSum 0
        have hd1 := hDiagSum 1
        linear_combination (h0 - h1) + c * (hd0 + hd1)
      exact (mul_eq_zero.mp hcSum).resolve_left hcNe
    have hRe0 : (∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (ep q) * gᴴ (q, m') (0, y0))) +
        (∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (ep q) * gᴴ (q, m') (1, y0))) = 0 := by
      have h1' := congrArg Complex.re hSumPep
      rw [hProjDiag ep 0 y0, hProjDiag ep 1 y0] at h1'
      simpa using h1'
    have hNN0 : 0 ≤ ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (ep q) * gᴴ (q, m') (0, y0)) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hNN1 : 0 ≤ ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (ep q) * gᴴ (q, m') (1, y0)) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hEach0 : ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (ep q) * gᴴ (q, m') (a, y0)) = 0 := by
      rcases q_eq a with rfl | rfl <;> linarith
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hEach0 m (Finset.mem_univ m))
  -- Exact same 25-line projector bound for `x0`: `(em ⊗ 1) gᴴ |a, x0⟩ = 0` from `Emp * Pep = Emp`!
  have hX0_em0 (a : Qubit) (m : Bus B) : ∑ q : Qubit, star (em q) * gᴴ (q, m) (a, x0) = 0 := by
    have hDiagSum (q0 : Qubit) : P Pem (q0, x0) (q0, x0) + P Pep (q0, x0) (q0, x0) = 1 := by
      have h1 := congrFun (congrFun (by rw [← hP_add, hPem_add_Pep, hP_one] : P Pem + P Pep = 1) (q0, x0)) (q0, x0)
      simpa using h1
    have hEq (q0 : Qubit) :
        c * pauliZ q0 q0 = (c * pauliZ q0 q0) * P Pep (q0, x0) (q0, x0) +
          ∑ z : Bus B, if z ≠ y0 ∧ z ≠ x0 then P Emp (0, y0) (0, z) * P Pep (0, z) (0, x0) else 0 := by
      have h1 := congrFun (congrFun (by rw [← hP_mul, hEmp_Pep] : P Emp * P Pep = P Emp) (q0, y0)) (q0, x0)
      have hL : P Emp (q0, y0) (q0, x0) = c * pauliZ q0 q0 := by
        have := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) q0) q0
        simpa [siteBlock, ψ, hψ_Emp] using this
      rw [hL, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at h1
      conv_lhs => rw [← h1]
      have hSplit : ∀ z : Bus B,
          (∑ b : Qubit, P Emp (q0, y0) (b, z) * P Pep (b, z) (q0, x0)) =
          (if z = x0 then (c * pauliZ q0 q0) * P Pep (q0, x0) (q0, x0) else 0) +
          (if z ≠ y0 ∧ z ≠ x0 then P Emp (0, y0) (0, z) * P Pep (0, z) (0, x0) else 0) := by
        intro z
        by_cases hzx : z = x0
        · subst z
          simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, add_zero]
          rw [Finset.sum_eq_single q0]
          · have h2 := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) q0) q0
            simpa [siteBlock, ψ, hψ_Emp] using congrArg (· * P Pep (q0, x0) (q0, x0)) h2
          · intro b _ hb
            have h2 := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) q0) b
            have hZ0 : pauliZ q0 b = 0 := by
              rcases q_eq q0 with rfl | rfl <;> rcases q_eq b with rfl | rfl <;>
                first | exact (hb rfl).elim | simp [pauliZ]
            simp only [siteBlock, Matrix.smul_apply, smul_eq_mul, hZ0, mul_zero] at h2
            rw [h2, zero_mul]
          · intro hq; exact (hq (Finset.mem_univ q0)).elim
        · by_cases hzy : z = y0
          · subst z
            simp only [hzx, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
            exact Finset.sum_eq_zero fun b _ => by
              have h2 := congrFun (congrFun (hSite_eq Pep y0 x0 hyx) b) q0
              change P Pep (b, y0) (q0, x0) = ψ Pep * pauliZ b q0 at h2
              rw [hψ_Pep, zero_mul] at h2; rw [h2, mul_zero]
          · simp only [hzx, ↓reduceIte, ne_eq, hzy, not_false_eq_true, and_self, zero_add]
            have hS1 := hSite_eq Emp y0 z (Ne.symm hzy)
            have hS2 := hSite_eq Pep z x0 hzx
            have hE1 (b : Qubit) : P Emp (q0, y0) (b, z) = P Emp (0, y0) (0, z) * pauliZ q0 b :=
              congrFun (congrFun hS1 q0) b
            have hE2 (b : Qubit) : P Pep (b, z) (q0, x0) = P Pep (0, z) (0, x0) * pauliZ b q0 :=
              congrFun (congrFun hS2 b) q0
            simp_rw [hE1, hE2]
            rcases q_eq q0 with rfl | rfl <;> simp [Fin.sum_univ_two, pauliZ]
      simp_rw [hSplit, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single x0]
      · simp
      · intro z _ hz; simp [hz]
      · intro hx; exact (hx (Finset.mem_univ x0)).elim
    have h0 := hEq 0
    have h1 := hEq 1
    simp only [pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg] at h0 h1
    have hSumPem : P Pem (0, x0) (0, x0) + P Pem (1, x0) (1, x0) = 0 := by
      have hcSum : c * (P Pem (0, x0) (0, x0) + P Pem (1, x0) (1, x0)) = 0 := by
        have hd0 := hDiagSum 0
        have hd1 := hDiagSum 1
        linear_combination (h0 - h1) + c * (hd0 + hd1)
      exact (mul_eq_zero.mp hcSum).resolve_left hcNe
    have hRe0 : (∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (em q) * gᴴ (q, m') (0, x0))) +
        (∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (em q) * gᴴ (q, m') (1, x0))) = 0 := by
      have h1' := congrArg Complex.re hSumPem
      rw [hProjDiag em 0 x0, hProjDiag em 1 x0] at h1'
      simpa using h1'
    have hNN0 : 0 ≤ ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (em q) * gᴴ (q, m') (0, x0)) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hNN1 : 0 ≤ ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (em q) * gᴴ (q, m') (1, x0)) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hEach0 : ∑ m' : Bus B, Complex.normSq (∑ q : Qubit, star (em q) * gᴴ (q, m') (a, x0)) = 0 := by
      rcases q_eq a with rfl | rfl <;> linarith
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hEach0 m (Finset.mem_univ m))
  -- Define `p' a m := ∑ q, star (em q) * gᴴ (q, m) (a, y0)` and `q' a m := ∑ q, star (ep q) * gᴴ (q, m) (a, x0)`:
  let p' : Qubit → Bus B → ℂ := fun a m => ∑ q : Qubit, star (em q) * gᴴ (q, m) (a, y0)
  let q' : Qubit → Bus B → ℂ := fun a m => ∑ q : Qubit, star (ep q) * gᴴ (q, m) (a, x0)
  have hgH_y0 (a q : Qubit) (m : Bus B) : gᴴ (q, m) (a, y0) = em q * p' a m := by
    have h1 : ∑ r : Qubit, (Pem + Pep) q r * gᴴ (r, m) (a, y0) = gᴴ (q, m) (a, y0) := by
      rw [hPem_add_Pep]; rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Matrix.one_apply_ne (Ne.symm hr)]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [← h1]
    simp only [Matrix.add_apply, Pem, Pep, add_mul, Finset.sum_add_distrib, p']
    have hT1 : ∑ r : Qubit, em q * star (em r) * gᴴ (r, m) (a, y0) =
        em q * ∑ r : Qubit, star (em r) * gᴴ (r, m) (a, y0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hT2 : ∑ r : Qubit, ep q * star (ep r) * gᴴ (r, m) (a, y0) = 0 := by
      calc ∑ r : Qubit, ep q * star (ep r) * gᴴ (r, m) (a, y0)
          = ep q * ∑ r : Qubit, star (ep r) * gᴴ (r, m) (a, y0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hY0_ep0 a m, mul_zero]
    rw [hT1, hT2, add_zero]
  have hgH_x0 (a q : Qubit) (m : Bus B) : gᴴ (q, m) (a, x0) = ep q * q' a m := by
    have h1 : ∑ r : Qubit, (Pem + Pep) q r * gᴴ (r, m) (a, x0) = gᴴ (q, m) (a, x0) := by
      rw [hPem_add_Pep]; rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [Matrix.one_apply_ne (Ne.symm hr)]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [← h1]
    simp only [Matrix.add_apply, Pem, Pep, add_mul, Finset.sum_add_distrib, q']
    have hT1 : ∑ r : Qubit, em q * star (em r) * gᴴ (r, m) (a, x0) = 0 := by
      calc ∑ r : Qubit, em q * star (em r) * gᴴ (r, m) (a, x0)
          = em q * ∑ r : Qubit, star (em r) * gᴴ (r, m) (a, x0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hX0_em0 a m, mul_zero]
    have hT2 : ∑ r : Qubit, ep q * star (ep r) * gᴴ (r, m) (a, x0) =
        ep q * ∑ r : Qubit, star (ep r) * gᴴ (r, m) (a, x0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hT1, hT2, zero_add]
  have hp'_orth (a b : Qubit) : ∑ m : Bus B, star (p' a m) * p' b m = if a = b then 1 else 0 := by
    have h1 := congrFun (congrFun hgR (a, y0)) (b, y0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h1
    have hLHS : ∑ q : Qubit, ∑ m : Bus B, g (a, y0) (q, m) * gᴴ (q, m) (b, y0) =
        ∑ m : Bus B, star (p' a m) * p' b m := by
      calc ∑ q : Qubit, ∑ m : Bus B, g (a, y0) (q, m) * gᴴ (q, m) (b, y0)
          = ∑ q : Qubit, ∑ m : Bus B, star (gᴴ (q, m) (a, y0)) * gᴴ (q, m) (b, y0) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by
              simp [Matrix.conjTranspose_apply]
        _ = (∑ q : Qubit, star (em q) * em q) * (∑ m : Bus B, star (p' a m) * p' b m) := by
            simp_rw [hgH_y0, star_mul']
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Bus B, star (p' a m) * p' b m := by rw [hemNorm, one_mul]
    rw [hLHS] at h1
    by_cases hab : a = b
    · subst hab; simpa using h1
    · simpa [hab, show (a, y0) ≠ (b, y0) from fun e => hab (congrArg Prod.fst e)] using h1
  have hp'q'_ip (a b : Qubit) : ∑ m : Bus B, star (p' a m) * q' b m = c * pauliZ a b := by
    have h1 := congrFun (congrFun (hSite_eq Emp y0 x0 hyx) a) b
    simp only [siteBlock, ψ, hψ_Emp, Matrix.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    have hMid (r : Qubit) (m : Bus B) :
        (g * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (a, y0) (r, m) = star (p' a m) * star (ep r) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hS (q : Qubit) :
          ∑ m' : Bus B, g (a, y0) (q, m') * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) (q, m') (r, m) =
          star (gᴴ (q, m) (a, y0)) * (em q * star (ep r)) := by
        rw [Finset.sum_eq_single m]
        · simp [Matrix.kroneckerMap_apply, Emp, Matrix.conjTranspose_apply]
        · intro m' _ hm'; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hm']
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      simp_rw [hS, hgH_y0, star_mul']
      calc ∑ q : Qubit, star (em q) * star (p' a m) * (em q * star (ep r))
          = (∑ q : Qubit, star (em q) * em q) * (star (p' a m) * star (ep r)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = star (p' a m) * star (ep r) := by rw [hemNorm, one_mul]
    symm
    change (g * (Emp ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * gᴴ) (a, y0) (b, x0) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hMid, hgH_x0]
    calc ∑ r : Qubit, ∑ m : Bus B, star (p' a m) * star (ep r) * (ep r * q' b m)
        = (∑ r : Qubit, star (ep r) * ep r) * (∑ m : Bus B, star (p' a m) * q' b m) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m : Bus B, star (p' a m) * q' b m := by rw [hepNorm, one_mul]
  -- Step 6: Apply `c4_lemma_Z3_n_eq_pm_z` to `gᴴ` on `em ⊗ p' 0` and `em ⊗ p' 1` ⇒ `em 0 = 0 ∨ em 1 = 0`!
  have hg_emp (a : Qubit) (r : Qubit) (m : Bus B) :
      (g *ᵥ (fun x : Qubit × Bus B => em x.1 * p' a x.2)) (r, m) =
      if r = a then (if m = y0 then 1 else 0) else 0 := by
    have hVec : (fun x : Qubit × Bus B => em x.1 * p' a x.2) = fun x => gᴴ x (a, y0) := by
      ext ⟨q, l⟩; exact (hgH_y0 a q l).symm
    rw [hVec]
    have h1 := congrFun (congrFun hgR (r, m)) (a, y0)
    rw [Matrix.mul_apply] at h1
    change (g *ᵥ (fun x => gᴴ x (a, y0))) (r, m) = _
    rw [Matrix.mulVec, dotProduct, h1]
    by_cases hr : r = a <;> by_cases hm : m = y0 <;> simp [hr, hm, Matrix.one_apply]
  have hp'0_ne : p' 0 ≠ 0 := by
    intro h0; have := hp'_orth 0 0; simp [h0] at this
  have hem_axis : em 0 = 0 ∨ em 1 = 0 := by
    have hZ3 := c4_lemma_Z3_n_eq_pm_z ctx h gᴴ hgH_mem
      (by simpa [Matrix.conjTranspose_conjTranspose] using hgL) em (p' 0) (p' 1) hp'0_ne
      (fun r m => by
        rw [Matrix.conjTranspose_conjTranspose, hg_emp 0 r m, hg_emp 0 0 m]
        by_cases hr : r = 0 <;> simp [hr])
      (fun r m => by simp [Matrix.conjTranspose_conjTranspose, hg_emp 1 r m, hg_emp 0 0 m])
    exact hZ3
  -- Since `E.p 0 y0 ≠ 0` and `E.p 0 y0 = ∑ m, star (gᴴ (0, m) (E.sA, y0)) * E.α m`, `em 0 ≠ 0`, hence `em 1 = 0`!
  have hem0_ne : em 0 ≠ 0 := by
    intro h0
    apply hp0_ne
    have hEq : E.p 0 y0 = ∑ m : Bus B, star (gᴴ (0, m) (E.sA, y0)) * E.α m := by
      simp [EdgeData.p, Matrix.mulVec, dotProduct, gBlk, Matrix.conjTranspose_apply]
    rw [hEq]; refine Finset.sum_eq_zero fun m _ => by rw [hgH_y0, h0, zero_mul, star_zero, zero_mul]
  have hem1_zero : em 1 = 0 := hem_axis.resolve_left hem0_ne
  have hem0_unit : star (em 0) * em 0 = 1 := by simpa [Fin.sum_univ_two, hem1_zero] using hemNorm
  have hep0_zero : ep 0 = 0 := by
    have h1 : star (em 0) * ep 0 = 0 := by simpa [Fin.sum_univ_two, hem1_zero] using hOrth
    exact (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr hem0_ne)
  have hep1_unit : star (ep 1) * ep 1 = 1 := by simpa [Fin.sum_univ_two, hep0_zero] using hepNorm
  have hep1_ne : ep 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hep1_unit; exact zero_ne_one hep1_unit
  -- Map property of `gᴴ` on `y0`: `r ≠ 0 ⇒ gᴴ (r, m) (a, y0) = 0`!
  have hMap_gH (a r : Qubit) (m : Bus B) (hr : r ≠ 0) : gᴴ (r, m) (a, y0) = 0 := by
    have hr1 : r = 1 := qubit_ne_eq Fin.zero_ne_one hr
    subst hr1; rw [hgH_y0, hem1_zero, zero_mul]
  -- Overlaps with `E.α`: `⟨p' E.sA | E.α⟩ ≠ 0` and `⟨p' E.sB | E.α⟩ = 0`!
  let p_hat : Qubit → Bus B → ℂ := fun a m => gᴴ (0, m) (a, y0)
  have hp_hat_eq (a : Qubit) (m : Bus B) : p_hat a m = em 0 * p' a m := hgH_y0 a 0 m
  have hp_hat_orth (a b : Qubit) : ∑ m : Bus B, star (p_hat a m) * p_hat b m = if a = b then 1 else 0 := by
    calc ∑ m : Bus B, star (p_hat a m) * p_hat b m
        = (star (em 0) * em 0) * ∑ m : Bus B, star (p' a m) * p' b m := by
          simp_rw [hp_hat_eq, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = if a = b then 1 else 0 := by rw [hem0_unit, one_mul, hp'_orth]
  have hip_sA : ∑ m : Bus B, star (p_hat E.sA m) * E.α m = E.p 0 y0 := by
    simp [p_hat, EdgeData.p, Matrix.mulVec, dotProduct, gBlk, Matrix.conjTranspose_apply]
  have hip_sB : ∑ m : Bus B, star (p_hat E.sB m) * E.α m = 0 := by
    have h1 := E.g_mulVec_α 0 E.sB y0
    rw [if_neg E.hsNe.symm] at h1
    rw [← h1]
    have hRHS : (g *ᵥ fun x : Qubit × Bus B => if x.1 = 0 then E.α x.2 else 0) (E.sB, y0) =
        ∑ m : Bus B, g (E.sB, y0) (0, m) * E.α m := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
      · simp
      · intro q _ hq; exact Finset.sum_eq_zero fun m _ => by simp [hq]
      · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
    rw [hRHS]
    refine Finset.sum_congr rfl fun m _ => by simp [p_hat, Matrix.conjTranspose_apply]
  -- Step 7: Apply `c4_basis_vertex_proj_in_strictB2L` + `c4_rank2_proj_inStrictB2L_decomp` to `gᴴ` on `y0`!
  have hPinL := c4_basis_vertex_proj_in_strictB2L ctx h gᴴ hgH_mem 0 y0 hMap_gH
  rcases c4_rank2_proj_inStrictB2L_decomp h p_hat hp_hat_orth hPinL with
      ⟨r, s, hrs, hHrs, hSupp⟩ |
      ⟨D₁, D₂, v₁, v₂, a₁, a₂, b₁, b₂, hDne, hv₁Supp, hv₂Supp, hv₁Norm, hv₂Norm, hp0_dec, hp1_dec⟩
  · -- Case 1: `p_hat` is supported on a single 2-vertex component `{r, s}`; since `⟨p_hat E.sA | E.α⟩ ≠ 0`, `{r, s} = E.C`,
    -- so EVERY vertex of `{r, s}` has order `E.oA`, and `c4_basis_vertex_same_comp_false` kills it immediately!
    have hOrdRS (m : Bus B) (hm : m = r ∨ m = s) : m.1 = E.oA := by
      have hExC : ∃ w : Bus B, (w = r ∨ w = s) ∧ compOf h.H h.hermitian w = E.C := by
        by_contra hNone; push_neg at hNone
        apply hp0_ne; rw [← hip_sA]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : w = r ∨ w = s
        · rw [E.α_supp w (hNone w hw), mul_zero]
        · push_neg at hw; rw [hSupp E.sA w hw.1 hw.2, star_zero, zero_mul]
      obtain ⟨w, hwRS, hwC⟩ := hExC
      have hCompRS : compOf h.H h.hermitian r = compOf h.H h.hermitian s :=
        (compOf_eq_iff h.H h.hermitian r s).mpr (Relation.ReflTransGen.single ⟨hrs, hHrs⟩)
      have hmC : compOf h.H h.hermitian m = E.C := by
        rcases hm with rfl | rfl <;> rcases hwRS with rfl | rfl <;>
          first | exact hwC | exact hCompRS.trans hwC | exact hCompRS.symm.trans hwC
      rcases E.hOnly m hmC with rfl | rfl
      · exact E.huOrd
      · exact E.hvOrd
    -- Overlap with `q_hat d m := gᴴ (1, m) (d, x0) = ep 1 * q' d m`:
    let c_ov : ℂ := star (ep 1) * em 0 * star c
    have hcov_ne : c_ov ≠ 0 :=
      mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hep1_ne) hem0_ne) (star_ne_zero.mpr hcNe)
    refine c4_basis_vertex_same_comp_false ctx h hR00 hR11 gᴴ hgH_mem
      (by simpa [Matrix.conjTranspose_conjTranspose] using hgR)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hgL)
      0 y0 hMap_gH r s hrs hHrs hSupp (fun d m => gᴴ (1, m) (d, x0)) E.oA c_ov hcov_ne ?_
    intro d c0
    have hDrop : (∑ m : Bus B, if m.1 = E.oA then star (gᴴ (1, m) (d, x0)) * gᴴ (0, m) (c0, y0) else 0) =
        ∑ m : Bus B, star (gᴴ (1, m) (d, x0)) * gᴴ (0, m) (c0, y0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = r ∨ m = s
      · rw [if_pos (hOrdRS m hm)]
      · push_neg at hm
        have h0 : gᴴ (0, m) (c0, y0) = 0 := hSupp c0 m hm.1 hm.2
        rw [h0, mul_zero]; split_ifs <;> rfl
    rw [hDrop]
    have hIP_q_p : ∑ m : Bus B, star (q' d m) * p' c0 m = star c * pauliZ d c0 := by
      have h1 := congrArg star (hp'q'_ip c0 d)
      have hZst : star (pauliZ c0 d) = pauliZ d c0 := by
        rcases q_eq c0 with rfl | rfl <;> rcases q_eq d with rfl | rfl <;> simp [pauliZ]
      rw [star_sum, star_mul', hZst] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
    calc ∑ m : Bus B, star (gᴴ (1, m) (d, x0)) * gᴴ (0, m) (c0, y0)
        = (star (ep 1) * em 0) * ∑ m : Bus B, star (q' d m) * p' c0 m := by
          simp_rw [hgH_x0, hgH_y0, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = c_ov * pauliZ d c0 := by rw [hIP_q_p]; simp only [c_ov]; ring
  · -- Case 2: `p_hat` splits across two distinct components `D₁ ≠ D₂`:
    -- Write a symmetric helper for whichever `D ∈ {D₁, D₂}` equals `E.C`!
    have hKillSplit (vC vO : Bus B → ℂ) (DO : GraphComp h.H h.hermitian) (hDOne : DO ≠ E.C)
        (hvCSupp : ∀ m, compOf h.H h.hermitian m ≠ E.C → vC m = 0)
        (hvOSupp : ∀ m, compOf h.H h.hermitian m ≠ DO → vO m = 0)
        (hvCNorm : ∑ m, star (vC m) * vC m = 1)
        (hvONorm : ∑ m, star (vO m) * vO m = 1)
        (αA βA αB βB : ℂ)
        (hSA : ∀ m, p_hat E.sA m = αA * vC m + βA * vO m)
        (hSB : ∀ m, p_hat E.sB m = αB * vC m + βB * vO m) : False := by
      have hvO_α : ∑ m : Bus B, star (vO m) * E.α m = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · rw [hvOSupp m (by rw [hm]; exact hDOne.symm), star_zero, zero_mul]
        · rw [E.α_supp m hm, mul_zero]
      have hvC_vO : ∑ m : Bus B, star (vC m) * vO m = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · rw [hvOSupp m (by rw [hm]; exact hDOne.symm), mul_zero]
        · rw [hvCSupp m hm, star_zero, zero_mul]
      have hvO_vC : ∑ m : Bus B, star (vO m) * vC m = 0 := by
        have := congrArg star hvC_vO
        simpa [star_sum, star_mul', star_star, mul_comm] using this
      -- `⟨p_hat E.sA | E.α⟩ = star αA * ⟨vC | E.α⟩ ≠ 0` and `⟨p_hat E.sB | E.α⟩ = star αB * ⟨vC | E.α⟩ = 0`!
      have hEval (c1 c2 : ℂ) (hEq : ∀ m, p_hat E.sA m = c1 * vC m + c2 * vO m) :
          ∑ m : Bus B, star (p_hat E.sA m) * E.α m = star c1 * ∑ m : Bus B, star (vC m) * E.α m := by
        simp_rw [hEq, star_add, star_mul', add_mul, Finset.sum_add_distrib]
        have h1 : ∑ m, star c1 * star (vC m) * E.α m = star c1 * ∑ m, star (vC m) * E.α m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        have h2 : ∑ m, star c2 * star (vO m) * E.α m = 0 := by
          calc ∑ m, star c2 * star (vO m) * E.α m
              = star c2 * ∑ m, star (vO m) * E.α m := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            _ = 0 := by rw [hvO_α, mul_zero]
        rw [h1, h2, add_zero]
      have hEvalB : ∑ m : Bus B, star (p_hat E.sB m) * E.α m = star αB * ∑ m : Bus B, star (vC m) * E.α m := by
        simp_rw [hSB, star_add, star_mul', add_mul, Finset.sum_add_distrib]
        have h1 : ∑ m, star αB * star (vC m) * E.α m = star αB * ∑ m, star (vC m) * E.α m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        have h2 : ∑ m, star βB * star (vO m) * E.α m = 0 := by
          calc ∑ m, star βB * star (vO m) * E.α m
              = star βB * ∑ m, star (vO m) * E.α m := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
            _ = 0 := by rw [hvO_α, mul_zero]
        rw [h1, h2, add_zero]
      have hA_ne : star αA * ∑ m : Bus B, star (vC m) * E.α m ≠ 0 := by
        rw [← hEval αA βA hSA, hip_sA]; exact hp0_ne
      have hvC_α_ne : ∑ m : Bus B, star (vC m) * E.α m ≠ 0 := (mul_ne_zero_iff.mp hA_ne).2
      have hαA_ne : αA ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp hA_ne).1
      have hαB_zero : αB = 0 := by
        rw [hip_sB] at hEvalB
        exact star_eq_zero.mp ((mul_eq_zero.mp hEvalB.symm).resolve_right hvC_α_ne)
      -- Orthonormality of `p_hat E.sA, p_hat E.sB` forces `βA = 0` and `|αA| = 1`!
      have hIP_expand (x1 y1 x2 y2 : ℂ) (f1 f2 : Bus B → ℂ)
          (hf1 : ∀ m, f1 m = x1 * vC m + y1 * vO m) (hf2 : ∀ m, f2 m = x2 * vC m + y2 * vO m) :
          ∑ m : Bus B, star (f1 m) * f2 m = star x1 * x2 + star y1 * y2 := by
        calc ∑ m : Bus B, star (f1 m) * f2 m
            = star x1 * x2 * (∑ m, star (vC m) * vC m) + star x1 * y2 * (∑ m, star (vC m) * vO m) +
              star y1 * x2 * (∑ m, star (vO m) * vC m) + star y1 * y2 * (∑ m, star (vO m) * vO m) := by
              simp_rw [hf1, hf2, star_add, star_mul', Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
          _ = star x1 * x2 + star y1 * y2 := by rw [hvCNorm, hvONorm, hvC_vO, hvO_vC]; ring
      have hNormB : star βB * βB = 1 := by
        have h1 := hp_hat_orth E.sB E.sB
        rw [hIP_expand αB βB αB βB _ _ hSB hSB, hαB_zero] at h1; simpa using h1
      have hβB_ne : βB ≠ 0 := fun h0 => by rw [h0, mul_zero] at hNormB; exact zero_ne_one hNormB
      have hβA_zero : βA = 0 := by
        have h1 := hp_hat_orth E.sA E.sB
        rw [if_neg E.hsNe, hIP_expand αA βA αB βB _ _ hSA hSB, hαB_zero] at h1
        simp only [mul_zero, zero_add] at h1
        exact star_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hβB_ne)
      -- Now `p_hat E.sA = αA • vC`, so `g *ᵥ |0, vC⟩ = αA⁻¹ • |E.sA, y0⟩`!
      have hg_vC (r : Qubit) (m : Bus B) :
          (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then vC x.2 else 0)) (r, m) =
          if r = E.sA ∧ m = y0 then αA⁻¹ else 0 := by
        have hVec : (fun x : Qubit × Bus B => if x.1 = 0 then vC x.2 else 0) =
            fun x => αA⁻¹ * gᴴ x (E.sA, y0) := by
          ext ⟨q, l⟩
          rcases q_eq q with rfl | rfl
          · simp only [↓reduceIte]
            have h1 := hSA l; rw [hβA_zero, zero_mul, add_zero] at h1
            change vC l = αA⁻¹ * p_hat E.sA l
            rw [h1, ← mul_assoc, inv_mul_cancel₀ hαA_ne, one_mul]
          · simp only [Fin.zero_ne_one.symm, ↓reduceIte, hMap_gH E.sA 1 l Fin.zero_ne_one.symm, mul_zero]
        rw [hVec]
        have h1 := congrFun (congrFun hgR (r, m)) (E.sA, y0)
        rw [Matrix.mul_apply] at h1
        change ∑ x : Qubit × Bus B, g (r, m) x * (αA⁻¹ * gᴴ x (E.sA, y0)) = _
        have hPull : ∑ x : Qubit × Bus B, g (r, m) x * (αA⁻¹ * gᴴ x (E.sA, y0)) =
            αA⁻¹ * ∑ x : Qubit × Bus B, g (r, m) x * gᴴ x (E.sA, y0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [hPull, h1]
        by_cases hr : r = E.sA <;> by_cases hm : m = y0 <;> simp [hr, hm, Matrix.one_apply]
      -- Expand `vC = μ • E.α + ν • E.αp` on `E.C` via `E.bus_res`!
      let μ : ℂ := ∑ m : Bus B, star (E.α m) * vC m
      let ν : ℂ := ∑ m : Bus B, star (E.αp m) * vC m
      have hvC_decomp (m : Bus B) : vC m = μ * E.α m + ν * E.αp m := by
        have h1 := E.bus_res (fun l => if l = m then (1 : ℂ) else 0) vC
        have hLHS : (∑ l : Bus B, star (if l = m then (1 : ℂ) else 0) * vC l) = vC m := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro l _ hl; simp [hl]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        have hOut0 : ∑ l : Bus B, (if compOf h.H h.hermitian l = E.C then 0
            else star (if l = m then (1 : ℂ) else 0) * vC l) = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : compOf h.H h.hermitian l = E.C
          · simp [hl]
          · simp [hl, hvCSupp l hl]
        have hL1 : ∑ l : Bus B, star (E.α l) * (if l = m then (1 : ℂ) else 0) = star (E.α m) := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro l _ hl; simp [hl]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        have hL2 : ∑ l : Bus B, star (E.αp l) * (if l = m then (1 : ℂ) else 0) = star (E.αp m) := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro l _ hl; simp [hl]
          · intro hm; exact (hm (Finset.mem_univ m)).elim
        rw [hLHS, hOut0, add_zero, hL1, hL2, star_star, star_star] at h1
        rw [h1]; simp only [μ, ν]; ring
      by_cases hν : ν = 0
      · -- `vC = μ • E.α` (`μ ≠ 0`) ⇒ `E.p 0 m = 0` for all `m.1 = 0` (since `y0.1 = 1`) ⇒ `g0 = 0`, contradicting `hg0_pos`!
        have hμ_ne : μ ≠ 0 := by
          intro h0; apply hvC_α_ne
          refine Finset.sum_eq_zero fun m _ => by rw [hvC_decomp m, h0, hν]; simp
        have hp0_zero (m : Bus B) (hm : m.1 = 0) : E.p 0 m = 0 := by
          have hm_ne : m ≠ y0 := fun e => by rw [e, hy0] at hm; exact Fin.zero_ne_one.symm hm
          have h1 := hg_vC E.sA m
          simp only [hm_ne, and_false, ↓reduceIte] at h1
          have h2 : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then vC x.2 else 0)) (E.sA, m) = μ * E.p 0 m := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
            · simp only [↓reduceIte, EdgeData.p, Matrix.mulVec, dotProduct, gBlk, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [hvC_decomp l, hν, zero_mul, add_zero]; ring
            · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
            · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
          rw [h2] at h1
          exact (mul_eq_zero.mp h1).resolve_left hμ_ne
        have hg0_zero : (g0 : ℂ) = 0 := by
          have h1 := congrFun (congrFun hGk0 0) 0
          simp only [EdgeData.Gk, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
          rw [← h1]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : m.1 = 0
          · simp [hm, hp0_zero m hm]
          · simp [hm]
        exact hg0_pos.ne' (Complex.ofReal_eq_zero.mp hg0_zero)
      · -- `ν ≠ 0` ⇒ `E.rB 0 m = 0` for all `m` ⇒ `cA = E.Ak 0 0 0 = 0`, contradicting `hcA_ne`!
        have hrB0_zero (m : Bus B) : E.rB 0 m = 0 := by
          have h1 := hg_vC E.sB m
          simp only [E.hsNe.symm, false_and, ↓reduceIte] at h1
          have h2 : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then vC x.2 else 0)) (E.sB, m) = ν * E.rB 0 m := by
            have hLin : (fun x : Qubit × Bus B => if x.1 = 0 then vC x.2 else 0) =
                (fun x => μ * (if x.1 = 0 then E.α x.2 else 0) + ν * (if x.1 = 0 then E.αp x.2 else 0)) := by
              ext ⟨q, l⟩; by_cases hq : q = 0 <;> simp [hq, hvC_decomp l]
            rw [hLin, Matrix.mulVec, dotProduct]
            have hSplit : ∑ x : Qubit × Bus B, g (E.sB, m) x *
                  (μ * (if x.1 = 0 then E.α x.2 else 0) + ν * (if x.1 = 0 then E.αp x.2 else 0)) =
                μ * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then E.α x.2 else 0)) (E.sB, m) +
                ν * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = 0 then E.αp x.2 else 0)) (E.sB, m) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [hSplit, E.g_mulVec_α 0 E.sB m, if_neg E.hsNe.symm, mul_zero, zero_add,
              E.g_mulVec_αp 0 E.sB m, if_neg E.hsNe.symm]
          rw [h2] at h1
          exact (mul_eq_zero.mp h1).resolve_left hν
        apply hcA_ne
        have h1 := congrFun (congrFun hAk_sc 0) 0
        simp only [EdgeData.Ak, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
        rw [← h1]
        exact Finset.sum_eq_zero fun m _ => by simp [hrB0_zero m]
    -- One of `D₁, D₂` MUST equal `E.C` (since `⟨p_hat E.sA | E.α⟩ ≠ 0` and `supp(E.α) ⊆ E.C`)!
    by_cases hD1 : D₁ = E.C
    · subst hD1
      rcases q_eq E.sA with hA | hA
      · have hB : E.sB = 1 := by rcases q_eq E.sB with hB | hB; exact (E.hsNe (hA.trans hB.symm)).elim; exact hB
        exact hKillSplit v₁ v₂ D₂ hDne.symm hv₁Supp hv₂Supp hv₁Norm hv₂Norm a₁ a₂ b₁ b₂
          (by rw [hA]; exact hp0_dec) (by rw [hB]; exact hp1_dec)
      · have hB : E.sB = 0 := by rcases q_eq E.sB with hB | hB; exact hB; exact (E.hsNe (hA.trans hB.symm)).elim
        exact hKillSplit v₁ v₂ D₂ hDne.symm hv₁Supp hv₂Supp hv₁Norm hv₂Norm b₁ b₂ a₁ a₂
          (by rw [hA]; exact hp1_dec) (by rw [hB]; exact hp0_dec)
    · by_cases hD2 : D₂ = E.C
      · subst hD2
        rcases q_eq E.sA with hA | hA
        · have hB : E.sB = 1 := by rcases q_eq E.sB with hB | hB; exact (E.hsNe (hA.trans hB.symm)).elim; exact hB
          exact hKillSplit v₂ v₁ D₁ hDne hv₂Supp hv₁Supp hv₂Norm hv₁Norm a₂ a₁ b₂ b₁
            (fun m => by rw [hA, hp0_dec m]; ring) (fun m => by rw [hB, hp1_dec m]; ring)
        · have hB : E.sB = 0 := by rcases q_eq E.sB with hB | hB; exact hB; exact (E.hsNe (hA.trans hB.symm)).elim
          exact hKillSplit v₂ v₁ D₁ hDne hv₂Supp hv₁Supp hv₂Norm hv₁Norm b₂ b₁ a₂ a₁
            (fun m => by rw [hA, hp1_dec m]; ring) (fun m => by rw [hB, hp0_dec m]; ring)
      · -- Neither `D₁` nor `D₂` equals `E.C` ⇒ `p_hat E.sA` vanishes on `E.C` ⇒ `⟨p_hat E.sA | E.α⟩ = 0`!
        apply hp0_ne; rw [← hip_sA]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E.C
        · have h0 : p_hat E.sA m = 0 := by
            rcases q_eq E.sA with hA | hA
            · rw [hA, hp0_dec m, hv₁Supp m (by rw [hm]; exact Ne.symm hD1),
                hv₂Supp m (by rw [hm]; exact Ne.symm hD2)]; ring
            · rw [hA, hp1_dec m, hv₁Supp m (by rw [hm]; exact Ne.symm hD1),
                hv₂Supp m (by rw [hm]; exact Ne.symm hD2)]; ring
          rw [h0, star_zero, zero_mul]
        · rw [E.α_supp m hm, mul_zero]

/-- **Step 3B.2 (`EdgeData.clock_lock`):**
Applies `D_mul_g_Xanti_comm` to BOTH `D` and `Dᴴ` to lock:
1. `Commute ((ctx.LB 0)ᴴ * ctx.LB 1) (rhoB ctx)`,
2. `E.Bk 0 = (rB : ℂ) • 1` (`rB ∈ ℝ`),
3. `ξ ∈ {+1, -1}` with `LA 0 1 1 = ξ * LA 0 0 0` and `LA 0 1 0 = -ξ * (a / a^*) * b^*`,
4. `cA = r * (if E.sA = 0 then a^* b else a b^*)` (`r ∈ ℝ \ {0}`). -/
private lemma EdgeData.clock_lock {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hR00 : ¬ ClockP00 ctx) (hP01 : ClockP01 ctx)
    (hg : localLiftA g ∈ ctx.G)
    (hA1 : E.Ak 1 = -E.Ak 0) (hB1 : E.Bk 1 = -E.Bk 0)
    {cA z : ℂ} (hcA_ne : cA ≠ 0)
    (hAk_sc : E.Ak 0 = cA • (1 : QMat)) (hBk_sc : E.Bk 0 = (z * cA) • (1 : QMat)) :
    ∃ (rB r : ℝ) (ξ : ℂ),
      r ≠ 0 ∧ (ξ = 1 ∨ ξ = -1) ∧
      Commute ((ctx.LB 0)ᴴ * ctx.LB 1) (rhoB ctx) ∧
      E.Bk 0 = (rB : ℂ) • (1 : QMat) ∧
      ctx.LA 0 1 1 = ξ * ctx.LA 0 0 0 ∧
      ctx.LA 0 1 0 = -ξ * (ctx.LA 0 0 0 / star (ctx.LA 0 0 0)) * star (ctx.LA 0 0 1) ∧
      cA = (r : ℂ) * (if E.sA = 0 then star (ctx.LA 0 0 0) * ctx.LA 0 0 1
                      else ctx.LA 0 0 0 * star (ctx.LA 0 0 1)) := by
  let a : ℂ := ctx.LA 0 0 0
  let b : ℂ := ctx.LA 0 0 1
  let c : ℂ := ctx.LA 0 1 0
  let d : ℂ := ctx.LA 0 1 1
  have ha_ne : a ≠ 0 := c4_LA0_entries_ne_zero ctx hR00 0 0
  have hb_ne : b ≠ 0 := c4_LA0_entries_ne_zero ctx hR00 0 1
  obtain ⟨w, hw, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hw_real : star w = w := by rcases hw with rfl | rfl <;> simp
  have hw_ne : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  let w0 : ℂ := z * cA
  have hSlB_diff : slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) = (w0 - star w0) • rhoB ctx := by
    ext b1 b2
    simp only [hBk_sc, w0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, slB, rhoB,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  have hSlB_A : slB ctx (E.Ak 0) = cA • rhoB ctx := by
    ext b1 b2
    simp only [hAk_sc, slB, rhoB, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  have hSlB_AH : -(slB ctx (E.Ak 0))ᴴ = (-star cA) • rhoB ctx := by
    rw [hSlB_A, Matrix.conjTranspose_smul, rhoB_herm ctx, ← neg_smul]
  have hSlB_AH_entry (b1 b2 : Qubit) : -((slB ctx (E.Ak 0))ᴴ b1 b2) = (-star cA) * rhoB ctx b1 b2 := by
    have h1 := congrFun (congrFun hSlB_AH b1) b2
    simpa [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] using h1
  -- Reusable `(sB, sB)` block extractor for ANY unitary pair `(UA', UB')` commuting with `M0`!
  have hExtract_sB (UA' UB' : QMat) (hUB'R : UB' * UB'ᴴ = 1)
      (hComm :
        let M0 : CMatrix Path Path := fun p1 p2 =>
          if p1.1 = E.sA ∧ p2.1 = E.sA then slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) p1.2 p2.2
          else if p1.1 = E.sA ∧ p2.1 = E.sB then slB ctx (E.Ak 0) p1.2 p2.2
          else if p1.1 = E.sB ∧ p2.1 = E.sA then -(slB ctx (E.Ak 0))ᴴ p1.2 p2.2
          else 0
        (UA' ⊗ₖ UB') * M0 = M0 * (UA' ⊗ₖ UB')) :
      (UA' E.sB E.sA * cA) • (UB' * rhoB ctx) = ((-star cA) * UA' E.sA E.sB) • (rhoB ctx * UB') ∧
      UA' E.sB E.sA * cA = (-star cA) * UA' E.sA E.sB := by
    let M0 : CMatrix Path Path := fun p1 p2 =>
      if p1.1 = E.sA ∧ p2.1 = E.sA then slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) p1.2 p2.2
      else if p1.1 = E.sA ∧ p2.1 = E.sB then slB ctx (E.Ak 0) p1.2 p2.2
      else if p1.1 = E.sB ∧ p2.1 = E.sA then -(slB ctx (E.Ak 0))ᴴ p1.2 p2.2
      else 0
    have hMat : (UA' E.sB E.sA * cA) • (UB' * rhoB ctx) = ((-star cA) * UA' E.sA E.sB) • (rhoB ctx * UB') := by
      ext b1 b2
      have hEq : ((UA' ⊗ₖ UB') * M0) (E.sB, b1) (E.sB, b2) = (M0 * (UA' ⊗ₖ UB')) (E.sB, b1) (E.sB, b2) :=
        congrFun (congrFun hComm (E.sB, b1)) (E.sB, b2)
      have hLHS : ((UA' ⊗ₖ UB') * M0) (E.sB, b1) (E.sB, b2) =
          (UA' E.sB E.sA * cA) * (UB' * rhoB ctx) b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single E.sA]
        · simp only [M0, ↓reduceIte, E.hsNe.symm, and_false, and_self, hSlB_A, Matrix.smul_apply,
            smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · intro q _ hq
          have hqB : q = E.sB := qubit_ne_eq E.hsNe hq; subst hqB
          exact Finset.sum_eq_zero fun y _ => by simp [M0, E.hsNe.symm]
        · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
      have hRHS : (M0 * (UA' ⊗ₖ UB')) (E.sB, b1) (E.sB, b2) =
          ((-star cA) * UA' E.sA E.sB) * (rhoB ctx * UB') b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single E.sA]
        · simp only [M0, ↓reduceIte, E.hsNe.symm, false_and, and_self, hSlB_AH_entry,
            Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · intro q _ hq
          have hqB : q = E.sB := qubit_ne_eq E.hsNe hq; subst hqB
          exact Finset.sum_eq_zero fun y _ => by simp [M0, E.hsNe.symm]
        · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← hLHS, hEq, hRHS]
    have hScal : UA' E.sB E.sA * cA = (-star cA) * UA' E.sA E.sB := by
      have hUB'L : UB'ᴴ * UB' = 1 := mul_eq_one_comm.mp hUB'R
      have hMul := congrArg (fun X => (X * UB'ᴴ).trace) hMat
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hMul
      have hTr1 : (UB' * rhoB ctx * UB'ᴴ).trace = 1 := by
        rw [Matrix.trace_mul_cycle, hUB'L, Matrix.one_mul, rhoB_trace ctx]
      have hTr2 : (rhoB ctx * UB' * UB'ᴴ).trace = 1 := by
        rw [Matrix.mul_assoc, hUB'R, Matrix.mul_one, rhoB_trace ctx]
      rw [hTr1, hTr2, mul_one, mul_one] at hMul
      exact hMul
    exact ⟨hMat, hScal⟩
  -- Part 1: Apply `D_mul_g_Xanti_comm` to `D` (`ctx.LA, ctx.LB`)!
  let UA : QMat := (ctx.LA 0)ᴴ * ctx.LA 1
  let UB : QMat := (ctx.LB 0)ᴴ * ctx.LB 1
  have hUBR : UB * UBᴴ = 1 := by
    simp only [UB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (ctx.LB 0)ᴴ * ctx.LB 1 * ((ctx.LB 1)ᴴ * ctx.LB 0)
        = (ctx.LB 0)ᴴ * (ctx.LB 1 * (ctx.LB 1)ᴴ) * ctx.LB 0 := by noncomm_ring
      _ = 1 := by rw [(ctx.hLB_unit 1).2, Matrix.mul_one]; exact (ctx.hLB_unit 0).1
  have hCommD := E.D_mul_g_Xanti_comm hg hA1 hB1 ctx.LA ctx.LB ctx.hLA_unit ctx.hLB_unit ctx.hD_mem
  obtain ⟨hMatD, hScalD⟩ := hExtract_sB UA UB hUBR hCommD
  -- Compute entries of `UA = w • ((LA 0)ᴴ * Z * LA 0 * Z)`:
  have hUA_form : UA = w • ((ctx.LA 0)ᴴ * pauliZ * ctx.LA 0 * pauliZ) := by
    simp only [UA, hLA1, Matrix.mul_smul, Matrix.mul_assoc]
  have hLA0_c0 : star a * a + star c * c = 1 := by
    simpa [a, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).1 0) 0
  have hLA0_c1 : star b * b + star d * d = 1 := by
    simpa [b, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).1 1) 1
  have hLA0_c01 : star a * b + star c * d = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).1 0) 1
  have hLA0_c10 : star b * a + star d * c = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).1 1) 0
  have hLA0_r0 : a * star a + b * star b = 1 := by
    simpa [a, b, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).2 0) 0
  have hLA0_r01 : a * star c + b * star d = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).2 0) 1
  have hLA0_r10 : c * star a + d * star b = 0 := by
    simpa [a, b, c, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using
      congrFun (congrFun (ctx.hLA_unit 0).2 1) 0
  have hUA01 : UA 0 1 = -2 * w * star a * b := by
    rw [hUA_form]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, mul_neg]
    dsimp only [a, b, c, d] at hLA0_c01 ⊢
    linear_combination w * hLA0_c01
  have hUA10 : UA 1 0 = 2 * w * star b * a := by
    rw [hUA_form]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, mul_neg]
    dsimp only [a, b, c, d] at hLA0_c10 ⊢
    linear_combination -w * hLA0_c10
  have hUA00_eq_11 : UA 0 0 = UA 1 1 := by
    rw [hUA_form]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, mul_neg]
    have hN : star a * a + star b * b = 1 := by linear_combination hLA0_r0
    dsimp only [a, b, c, d] at hLA0_c0 hLA0_c1 hN ⊢
    linear_combination -w * hLA0_c0 - w * hLA0_c1 + 2 * w * hN
  have hUA_off_ne (q1 q2 : Qubit) (hne : q1 ≠ q2) : UA q1 q2 ≠ 0 := by
    rcases q_eq q1 with rfl | rfl <;> rcases q_eq q2 with rfl | rfl
    · exact (hne rfl).elim
    · rw [hUA01]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw_ne) (star_ne_zero.mpr ha_ne)) hb_ne
    · rw [hUA10]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw_ne) (star_ne_zero.mpr hb_ne)) ha_ne
    · exact (hne rfl).elim
  -- 1a. `Commute UB (rhoB ctx)` from `hMatD` + `hScalD`!
  have hCommUB : Commute UB (rhoB ctx) := by
    change UB * rhoB ctx = rhoB ctx * UB
    rw [← hScalD] at hMatD
    have hPreNe : UA E.sB E.sA * cA ≠ 0 := mul_ne_zero (hUA_off_ne E.sB E.sA E.hsNe.symm) hcA_ne
    exact smul_right_injective QMat hPreNe hMatD
  -- 1b. `rB ∈ ℝ` (`w0 = star w0`) from `(E.sA, E.sB)` block of `hCommD`!
  have hw0_real : w0 - star w0 = 0 := by
    let M0 : CMatrix Path Path := fun p1 p2 =>
      if p1.1 = E.sA ∧ p2.1 = E.sA then slB ctx (E.Bk 0 - (E.Bk 0)ᴴ) p1.2 p2.2
      else if p1.1 = E.sA ∧ p2.1 = E.sB then slB ctx (E.Ak 0) p1.2 p2.2
      else if p1.1 = E.sB ∧ p2.1 = E.sA then -(slB ctx (E.Ak 0))ᴴ p1.2 p2.2
      else 0
    have hMatAB : (UA E.sA E.sA * cA) • (UB * rhoB ctx) =
        ((w0 - star w0) * UA E.sA E.sB + cA * UA E.sB E.sB) • (rhoB ctx * UB) := by
      ext b1 b2
      have hEq : ((UA ⊗ₖ UB) * M0) (E.sA, b1) (E.sB, b2) = (M0 * (UA ⊗ₖ UB)) (E.sA, b1) (E.sB, b2) :=
        congrFun (congrFun hCommD (E.sA, b1)) (E.sB, b2)
      have hLHS : ((UA ⊗ₖ UB) * M0) (E.sA, b1) (E.sB, b2) =
          (UA E.sA E.sA * cA) * (UB * rhoB ctx) b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single E.sA]
        · simp only [M0, ↓reduceIte, E.hsNe.symm, and_false, and_self, hSlB_A, Matrix.smul_apply,
            smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · intro q _ hq
          have hqB : q = E.sB := qubit_ne_eq E.hsNe hq; subst hqB
          exact Finset.sum_eq_zero fun y _ => by simp [M0, E.hsNe.symm]
        · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
      have hRHS : (M0 * (UA ⊗ₖ UB)) (E.sA, b1) (E.sB, b2) =
          ((w0 - star w0) * UA E.sA E.sB + cA * UA E.sB E.sB) * (rhoB ctx * UB) b1 b2 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add E.sA E.sB E.hsNe]
        · simp only [M0, ↓reduceIte, E.hsNe.symm, and_false, and_self, hSlB_diff, hSlB_A,
            Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.mul_apply,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        · intro q _ hq; exact (hq.2 (qubit_ne_eq E.hsNe hq.1)).elim
        · intro hs; exact (hs (Finset.mem_univ E.sA)).elim
        · intro hs; exact (hs (Finset.mem_univ E.sB)).elim
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← hLHS, hEq, hRHS]
    have hDiagEq : UA E.sA E.sA = UA E.sB E.sB := by
      rcases q_eq E.sA with hA | hA <;> rcases q_eq E.sB with hB | hB
      · exact (E.hsNe (hA.trans hB.symm)).elim
      · rw [hA, hB]; exact hUA00_eq_11
      · rw [hA, hB]; exact hUA00_eq_11.symm
      · exact (E.hsNe (hA.trans hB.symm)).elim
    have hUBL : UBᴴ * UB = 1 := mul_eq_one_comm.mp hUBR
    have hTr := congrArg (fun X => (X * UBᴴ).trace) hMatAB
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hTr
    have hTr1 : (UB * rhoB ctx * UBᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hUBL, Matrix.one_mul, rhoB_trace ctx]
    have hTr2 : (rhoB ctx * UB * UBᴴ).trace = 1 := by
      rw [Matrix.mul_assoc, hUBR, Matrix.mul_one, rhoB_trace ctx]
    rw [hTr1, hTr2, mul_one, mul_one, hDiagEq] at hTr
    have hZero : (w0 - star w0) * UA E.sA E.sB = 0 := by linear_combination -hTr
    exact (mul_eq_zero.mp hZero).resolve_right (hUA_off_ne E.sA E.sB E.hsNe)
  have hrB_eq : E.Bk 0 = (w0.re : ℂ) • (1 : QMat) := by
    have hwIm : w0.im = 0 := by
      have := congrArg Complex.im hw0_real; simp at this; linarith
    have hwEq : w0 = (w0.re : ℂ) := Complex.ext rfl (by simp [hwIm])
    rw [hBk_sc]; change w0 • (1 : QMat) = (w0.re : ℂ) • (1 : QMat); conv_lhs => rw [hwEq]
  -- 1c. Phase of `cA`: `cA = r * (if E.sA = 0 then a^* b else a b^*)` (`r ∈ ℝ \ {0}`)!
  have hcA_phase : ∃ r : ℝ, r ≠ 0 ∧
      cA = (r : ℂ) * (if E.sA = 0 then star a * b else a * star b) := by
    have hPhaseIm : (cA / (if E.sA = 0 then star a * b else a * star b)).im = 0 := by
      rcases q_eq E.sA with hA | hA
      · have hB : E.sB = 1 := by rcases q_eq E.sB with h | h; exact (E.hsNe (hA.trans h.symm)).elim; exact h
        rw [hA, hB, hUA10, hUA01] at hScalD
        have hEq : a * star b * cA = star a * b * star cA := by
          have h1 : (2 * w) * (a * star b * cA - star a * b * star cA) = 0 := by linear_combination hScalD
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hw_ne))
        have hSt : star (cA / (star a * b)) = cA / (star a * b) := by
          rw [star_div₀, star_mul', star_star]
          have hDen1 : a * star b ≠ 0 := mul_ne_zero ha_ne (star_ne_zero.mpr hb_ne)
          have hDen2 : star a * b ≠ 0 := mul_ne_zero (star_ne_zero.mpr ha_ne) hb_ne
          rw [div_eq_div_iff hDen1 hDen2]; linear_combination -hEq
        have hIm : (star (cA / (star a * b))).im = (cA / (star a * b)).im := congrArg Complex.im hSt
        have hNeg : (star (cA / (star a * b))).im = -(cA / (star a * b)).im := by
          rw [Complex.star_def, Complex.conj_im]
        simp only [hA, ↓reduceIte]; linarith
      · have hB : E.sB = 0 := by rcases q_eq E.sB with h | h; exact h; exact (E.hsNe (hA.trans h.symm)).elim
        rw [hA, hB, hUA01, hUA10] at hScalD
        have hEq : star a * b * cA = a * star b * star cA := by
          have h1 : (-2 * w) * (star a * b * cA - a * star b * star cA) = 0 := by linear_combination hScalD
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hw_ne))
        have hSt : star (cA / (a * star b)) = cA / (a * star b) := by
          rw [star_div₀, star_mul', star_star]
          have hDen1 : star a * b ≠ 0 := mul_ne_zero (star_ne_zero.mpr ha_ne) hb_ne
          have hDen2 : a * star b ≠ 0 := mul_ne_zero ha_ne (star_ne_zero.mpr hb_ne)
          rw [div_eq_div_iff hDen1 hDen2]; linear_combination -hEq
        have hIm : (star (cA / (a * star b))).im = (cA / (a * star b)).im := congrArg Complex.im hSt
        have hNeg : (star (cA / (a * star b))).im = -(cA / (a * star b)).im := by
          rw [Complex.star_def, Complex.conj_im]
        simp only [hA, Fin.zero_ne_one.symm, ↓reduceIte]; linarith
    let q : ℂ := cA / (if E.sA = 0 then star a * b else a * star b)
    have hDenNe : (if E.sA = 0 then star a * b else a * star b) ≠ 0 := by
      split_ifs
      · exact mul_ne_zero (star_ne_zero.mpr ha_ne) hb_ne
      · exact mul_ne_zero ha_ne (star_ne_zero.mpr hb_ne)
    have hq_eq : q = (q.re : ℂ) := Complex.ext rfl (by exact hPhaseIm)
    have hcA_eq : cA = (q.re : ℂ) * (if E.sA = 0 then star a * b else a * star b) := by
      rw [← hq_eq]; exact (div_mul_cancel₀ cA hDenNe).symm
    have hr_ne : q.re ≠ 0 := fun h0 => hcA_ne (by rw [hcA_eq, h0]; simp)
    exact ⟨q.re, hr_ne, hcA_eq⟩
  obtain ⟨r, hr_ne, hcA_eq⟩ := hcA_phase
  -- Part 2: Apply `D_mul_g_Xanti_comm` to `Dᴴ` (`fun k => (ctx.LA k)ᴴ`, `fun k => (ctx.LB k)ᴴ`)!
  have hDH_eq : sharedTemporalOp (B := B) (fun k => (ctx.LA k)ᴴ) (fun k => (ctx.LB k)ᴴ) =
      (sharedTemporalOp (B := B) ctx.LA ctx.LB)ᴴ := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [sharedTemporalOp, Matrix.conjTranspose_apply, orderProj]
    by_cases hm : m1 = m2
    · subst hm; rcases q_eq m1.1 with h1 | h1 <;> simp [h1]
    · simp [hm, Ne.symm hm]
  have hDH_mem : sharedTemporalOp (B := B) (fun k => (ctx.LA k)ᴴ) (fun k => (ctx.LB k)ᴴ) ∈ ctx.G := by
    rw [hDH_eq]; exact ctx.hG_adj _ ctx.hD_mem
  have hLA'U (k : Qubit) : ((ctx.LA k)ᴴ)ᴴ * (ctx.LA k)ᴴ = 1 ∧ (ctx.LA k)ᴴ * ((ctx.LA k)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨(ctx.hLA_unit k).2, (ctx.hLA_unit k).1⟩
  have hLB'U (k : Qubit) : ((ctx.LB k)ᴴ)ᴴ * (ctx.LB k)ᴴ = 1 ∧ (ctx.LB k)ᴴ * ((ctx.LB k)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨(ctx.hLB_unit k).2, (ctx.hLB_unit k).1⟩
  have hCommDH := E.D_mul_g_Xanti_comm hg hA1 hB1 (fun k => (ctx.LA k)ᴴ) (fun k => (ctx.LB k)ᴴ) hLA'U hLB'U hDH_mem
  let UA' : QMat := ((ctx.LA 0)ᴴ)ᴴ * (ctx.LA 1)ᴴ
  let UB' : QMat := ((ctx.LB 0)ᴴ)ᴴ * (ctx.LB 1)ᴴ
  have hUB'R : UB' * UB'ᴴ = 1 := by
    simp only [UB', Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul]
    calc ctx.LB 0 * (ctx.LB 1)ᴴ * (ctx.LB 1 * (ctx.LB 0)ᴴ)
        = ctx.LB 0 * ((ctx.LB 1)ᴴ * ctx.LB 1) * (ctx.LB 0)ᴴ := by noncomm_ring
      _ = 1 := by rw [(ctx.hLB_unit 1).1, Matrix.mul_one]; exact (ctx.hLB_unit 0).2
  obtain ⟨_, hScalDH⟩ := hExtract_sB UA' UB' hUB'R hCommDH
  have hUA'_form : UA' = w • (ctx.LA 0 * pauliZ * (ctx.LA 0)ᴴ * pauliZ) := by
    have hZ_H : pauliZᴴ = pauliZ := by
      ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;> simp [pauliZ]
    simp only [UA', Matrix.conjTranspose_conjTranspose, hLA1, Matrix.conjTranspose_smul, hw_real,
      Matrix.conjTranspose_mul, hZ_H, Matrix.mul_smul, Matrix.mul_assoc]
  have hUA'01 : UA' 0 1 = 2 * w * b * star d := by
    rw [hUA'_form]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, mul_neg]
    dsimp only [a, b, c, d] at hLA0_r01 ⊢
    linear_combination -w * hLA0_r01
  have hUA'10 : UA' 1 0 = -2 * w * d * star b := by
    rw [hUA'_form]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add, mul_neg]
    dsimp only [a, b, c, d] at hLA0_r10 ⊢
    linear_combination w * hLA0_r10
  have had_real : star a * d = a * star d := by
    have hFacNe : (2 * w * (r : ℂ) * (star b * b)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw_ne) (Complex.ofReal_ne_zero.mpr hr_ne))
        (mul_ne_zero (star_ne_zero.mpr hb_ne) hb_ne)
    have hrSt : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rcases q_eq E.sA with hA | hA
    · have hB : E.sB = 1 := by rcases q_eq E.sB with h | h; exact (E.hsNe (hA.trans h.symm)).elim; exact h
      rw [hA, hB, hUA'10, hUA'01, hcA_eq] at hScalDH
      simp only [hA, ↓reduceIte, star_mul', star_star, hrSt] at hScalDH
      have hZ : (2 * w * (r : ℂ) * (star b * b)) * (star a * d - a * star d) = 0 := by
        linear_combination -hScalDH
      exact sub_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_left hFacNe)
    · have hB : E.sB = 0 := by rcases q_eq E.sB with h | h; exact h; exact (E.hsNe (hA.trans h.symm)).elim
      rw [hA, hB, hUA'01, hUA'10, hcA_eq] at hScalDH
      simp only [hA, Fin.zero_ne_one.symm, ↓reduceIte, star_mul', star_star, hrSt] at hScalDH
      have hZ : (2 * w * (r : ℂ) * (star b * b)) * (star a * d - a * star d) = 0 := by
        linear_combination -hScalDH
      exact sub_eq_zero.mp ((mul_eq_zero.mp hZ).resolve_left hFacNe)
  -- Since `|a|^2 = |d|^2 > 0` and `(star a * d).im = 0`, we get `d = ξ * a` with `ξ ∈ {+1, -1}`!
  have hNorm_ad : Complex.normSq a = Complex.normSq d := by
    have h1 : Complex.normSq a + Complex.normSq b = 1 := by
      have := congrArg Complex.re hLA0_r0
      rw [Complex.add_re, mul_star_self_re, mul_star_self_re, Complex.one_re] at this; exact this
    have h2 : Complex.normSq b + Complex.normSq d = 1 := by
      have := congrArg Complex.re hLA0_c1
      rw [Complex.add_re, star_mul_self_re, star_mul_self_re, Complex.one_re] at this; exact this
    linarith
  have had_im : (star a * d).im = 0 := by
    have hSt : star (star a * d) = star a * d := by
      have h1 : star (star a * d) = a * star d := by rw [star_mul', star_star, mul_comm]
      rw [h1, ← had_real]
    have hIm := congrArg Complex.im hSt
    have hNeg : (star (star a * d)).im = -(star a * d).im := by
      change (starRingEnd ℂ (star a * d)).im = -(star a * d).im
      exact Complex.conj_im _
    linarith
  have had_sq : ((star a * d).re) ^ 2 = (Complex.normSq a) ^ 2 := by
    have hN : Complex.normSq (star a * d) = (Complex.normSq a) ^ 2 := by
      rw [map_mul, Complex.star_def, Complex.normSq_conj, ← hNorm_ad]; ring
    rw [Complex.normSq_apply, had_im, mul_zero, add_zero] at hN; linarith
  have hd_pm : d = a ∨ d = -a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp had_sq with hRe | hRe
    · left
      have hEq : star a * d = star a * a := by
        apply Complex.ext
        · rw [hRe, star_mul_self_re]
        · rw [had_im]; have : (star a * a).im = 0 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.ofReal_im _
          exact this.symm
      exact mul_left_cancel₀ (star_ne_zero.mpr ha_ne) hEq
    · right
      have hEq : star a * d = star a * (-a) := by
        apply Complex.ext
        · rw [hRe, mul_neg, Complex.neg_re, star_mul_self_re]
        · rw [had_im, mul_neg, Complex.neg_im]
          have : (star a * a).im = 0 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj]; exact Complex.ofReal_im _
          rw [this, neg_zero]
      exact mul_left_cancel₀ (star_ne_zero.mpr ha_ne) hEq
  obtain ⟨ξ, hξ, hd_eq⟩ : ∃ ξ : ℂ, (ξ = 1 ∨ ξ = -1) ∧ d = ξ * a := by
    rcases hd_pm with h1 | h1
    · exact ⟨1, Or.inl rfl, by simp [h1]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h1]⟩
  have hc_eq : c = -ξ * (a / star a) * star b := by
    have hξSt : star ξ = ξ := by rcases hξ with rfl | rfl <;> simp
    have hξSq : ξ * ξ = 1 := by rcases hξ with rfl | rfl <;> norm_num
    have h1 : c * (ξ * star a) = -a * star b := by
      have h2 := congrArg star hLA0_c01
      simp only [star_add, star_mul', star_star, star_zero, hd_eq, hξSt] at h2
      linear_combination h2
    have hDen : star a ≠ 0 := star_ne_zero.mpr ha_ne
    have hξNe : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
    have hCancel : (a / star a) * star a = a := div_mul_cancel₀ a hDen
    have hMul : c * (ξ * star a) = (-ξ * (a / star a) * star b) * (ξ * star a) := by
      calc c * (ξ * star a) = -a * star b := h1
        _ = -(ξ * ξ) * ((a / star a) * star a) * star b := by rw [hξSq, hCancel]; ring
        _ = (-ξ * (a / star a) * star b) * (ξ * star a) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hξNe hDen) hMul
  exact ⟨w0.re, r, ξ, hr_ne, hξ, hCommUB, hrB_eq, hd_eq, hc_eq, hcA_eq⟩

/-- **Step 3B.3 (`EdgeData.fpop_edge`):**
Evaluates BOTH population readouts `-cu^2 pop_u + su^2 pop_v = 0` AND `pop_u + pop_v = 0` on
`X01 = |P_0 p_0⟩⟨P_1 p_0|` and `X10 = |P_1 p_0⟩⟨P_0 p_0|` for `gᴴ` and `gᴴ * D`.
Produces:
1. `u_ρ ∈ ℝ` with `rhoA ctx E.sB E.sA * cA = (u_ρ : ℂ)`,
2. `a0 + 4 rB u_ρ = g0(1 - g0) - rB^2`,
3. Exact `E_edge = 0` (independent of `rB`, which cancels identically!) AND `P_edge = 0` on
   `Q01 := LA 0 * slA ((LB 1)ᴴ * LB 0) * (pauliZ * (LA 0)ᴴ * pauliZ)`. -/
private lemma EdgeData.fpop_edge {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hP01 : ClockP01 ctx) (hg : localLiftA g ∈ ctx.G)
    {g0 a0 rB : ℝ} {cA : ℂ}
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat))
    (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hA1 : E.Ak 1 = -E.Ak 0) (hB1 : E.Bk 1 = -E.Bk 0)
    (hAk_sc : E.Ak 0 = cA • (1 : QMat))
    (hBk_sc : E.Bk 0 = (rB : ℂ) • (1 : QMat))
    (ha0_cA : (a0 : ℂ) = star cA * cA)
    (hHp00 : (∑ x : Bus B, ∑ y : Bus B,
      (if x.1 = 1 then star (E.p 0 x) else 0) * h.H x y * (if y.1 = 0 then E.p 0 y else 0)) = 0) :
    let Q01 : QMat := ctx.LA 0 * slA ctx ((ctx.LB 1)ᴴ * ctx.LB 0) * (pauliZ * (ctx.LA 0)ᴴ * pauliZ)
    ∃ uρ : ℝ,
      rhoA ctx E.sB E.sA * cA = (uρ : ℂ) ∧
      ((g0 * (1 - g0) : ℝ) : ℂ) - (rB : ℂ) ^ 2 = (a0 : ℂ) + 4 * (rB : ℂ) * (uρ : ℂ) ∧
      -2 * ((1 - 2 * g0 : ℝ) : ℂ) * (uρ : ℂ) * Q01 E.sA E.sA +
        ((1 - g0 : ℝ) : ℂ) * Q01 E.sB E.sA * cA - (g0 : ℂ) * Q01 E.sA E.sB * star cA = 0 ∧
      Q01 E.sA E.sA * ((a0 : ℂ) + 4 * (rB : ℂ) * (uρ : ℂ)) -
        Q01 E.sB E.sA * (rB : ℂ) * cA - Q01 E.sA E.sB * (rB : ℂ) * star cA -
        Q01 E.sB E.sB * (a0 : ℂ) = 0 := by
  intro Q01
  have hgH_mem : localLiftA gᴴ ∈ ctx.G := by
    have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
      ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
      simp only [Matrix.conjTranspose_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    rw [← hAdj]; exact ctx.hG_adj _ hg
  have hgHD_mem : localLiftA gᴴ * sharedTemporalOp (B := B) ctx.LA ctx.LB ∈ ctx.G :=
    ctx.hG_mul _ hgH_mem _ ctx.hD_mem
  let X01 : CMatrix (Bus B) (Bus B) := fun x y =>
    (if x.1 = 0 then E.p 0 x else 0) * star (if y.1 = 1 then E.p 0 y else 0)
  let X10 : CMatrix (Bus B) (Bus B) := fun x y =>
    (if x.1 = 1 then E.p 0 x else 0) * star (if y.1 = 0 then E.p 0 y else 0)
  have hX01_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X01 := by
    rw [h.kernel]
    refine ⟨fun m => by rcases q_eq m.1 with hm | hm <;> simp [X01, hm], ?_⟩
    have hTr : (h.H * X01).trace = ∑ x : Bus B, ∑ y : Bus B,
        (if x.1 = 1 then star (E.p 0 x) else 0) * h.H x y * (if y.1 = 0 then E.p 0 y else 0) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X01]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x.1 = 1
      · by_cases hy : y.1 = 0
        · simp [hx, hy]; ring
        · simp [hx, hy]
      · simp [hx]
    rw [hTr, hHp00]
  have hX10_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X10 := by
    rw [h.kernel]
    refine ⟨fun m => by rcases q_eq m.1 with hm | hm <;> simp [X10, hm], ?_⟩
    have hH_herm : h.Hᴴ = h.H := h.hermitian.eq
    have hTr : (h.H * X10).trace = star (∑ x : Bus B, ∑ y : Bus B,
        (if x.1 = 1 then star (E.p 0 x) else 0) * h.H x y * (if y.1 = 0 then E.p 0 y else 0)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X10, star_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hHxy : h.H y x = star (h.H x y) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH_herm y) x).symm
      rw [hHxy]
      by_cases hx : x.1 = 1
      · by_cases hy : y.1 = 0
        · simp [hx, hy]; ring
        · simp [hx, hy]
      · simp [hx]
    rw [hTr, hHp00, star_zero]
  -- Master population evaluator for `U = localLiftA gᴴ * sharedTemporalOp LA' LB'` on `(o1, o2)` rank-1 `X`:
  have hPopEval (LA' LB' : Qubit → QMat) (hU : localLiftA gᴴ * sharedTemporalOp (B := B) LA' LB' ∈ ctx.G)
      (o1 o2 : Qubit) (hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T
        (fun x y => (if x.1 = o1 then E.p 0 x else 0) * star (if y.1 = o2 then E.p 0 y else 0)))
      (u : Bus B) :
      let Q : QMat := LA' o1 * slA ctx ((LB' o2)ᴴ * LB' o1) * (LA' o2)ᴴ
      ∑ r : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, Q c1 c2 *
        (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
        star (∑ y : Bus B, if y.1 = o2 then star (g (c2, y) (r, u)) * E.p 0 y else 0) = 0 := by
    intro Q
    let X : CMatrix (Bus B) (Bus B) := fun x y =>
      (if x.1 = o1 then E.p 0 x else 0) * star (if y.1 = o2 then E.p 0 y else 0)
    let U : Gate (Bus B) := localLiftA gᴴ * sharedTemporalOp (B := B) LA' LB'
    have h0 : Matrix.trace (compressedEffect ctx.ω.matrix U u * X) = 0 :=
      (ctx.hAnn U hU X hXker).2 u
    rw [compressedEffect_trace_eq_diag_sum] at h0
    conv_rhs => rw [← h0, Fintype.sum_prod_type]
    have hUentry (r b a1 b1' : Qubit) (x : Bus B) :
        U ((r, b), u) ((a1, b1'), x) =
        ∑ c1 : Qubit, gᴴ (r, u) (c1, x) * LA' x.1 c1 a1 * LB' x.1 b b1' := by
      change (localLiftA gᴴ * sharedTemporalOp (B := B) LA' LB') ((r, b), u) ((a1, b1'), x) = _
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hSwap (c1 : Qubit) :
          ∑ b' : Qubit, ∑ x' : Bus B,
            localLiftA gᴴ ((r, b), u) ((c1, b'), x') * sharedTemporalOp (B := B) LA' LB' ((c1, b'), x') ((a1, b1'), x) =
          gᴴ (r, u) (c1, x) * LA' x.1 c1 a1 * LB' x.1 b b1' := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single x]
          · rcases q_eq x.1 with hx | hx <;>
              simp [sharedTemporalOp, orderProj, hx] <;> ring
          · intro x' _ hx'; simp [sharedTemporalOp, orderProj, hx']
          · intro hx; exact (hx (Finset.mem_univ x)).elim
        · intro b' _ hb'; exact Finset.sum_eq_zero fun x' _ => by
            simp [Ne.symm hb']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      exact Finset.sum_congr rfl fun c1 _ => hSwap c1
    have hTerm (r b : Qubit) :
        (U * (ctx.ω.matrix ⊗ₖ X) * Uᴴ) ((r, b), u) ((r, b), u) =
        ∑ c1 : Qubit, ∑ c2 : Qubit,
          (∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1' : Qubit, ∑ b2' : Qubit,
            LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
              star (LA' o2 c2 a2) * star (LB' o2 b b2')) *
          (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
          star (∑ y : Bus B, if y.1 = o2 then star (g (c2, y) (r, u)) * E.p 0 y else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hLeft (a2 b2' : Qubit) (y : Bus B) :
          (U * (ctx.ω.matrix ⊗ₖ X)) ((r, b), u) ((a2, b2'), y) =
          ∑ a1 : Qubit, ∑ b1' : Qubit, ∑ x : Bus B,
            U ((r, b), u) ((a1, b1'), x) * (ctx.ω.matrix (a1, b1') (a2, b2') * X x y) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp [Matrix.kroneckerMap_apply]
      simp_rw [hLeft, Matrix.conjTranspose_apply, hUentry]
      have hStep1 (a2 b2' : Qubit) (y : Bus B) :
          (∑ a1 : Qubit, ∑ b1' : Qubit, ∑ x : Bus B,
            (∑ c1 : Qubit, gᴴ (r, u) (c1, x) * LA' x.1 c1 a1 * LB' x.1 b b1') *
              (ctx.ω.matrix (a1, b1') (a2, b2') * X x y)) *
          star (∑ c2 : Qubit, gᴴ (r, u) (c2, y) * LA' y.1 c2 a2 * LB' y.1 b b2') =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a1 : Qubit, ∑ b1' : Qubit,
            (LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
              star (LA' o2 c2 a2) * star (LB' o2 b b2')) *
            (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
            (if y.1 = o2 then g (c2, y) (r, u) * star (E.p 0 y) else 0) := by
        have hIn (a1 b1' : Qubit) :
            ∑ x : Bus B, (∑ c1 : Qubit, gᴴ (r, u) (c1, x) * LA' x.1 c1 a1 * LB' x.1 b b1') *
              (ctx.ω.matrix (a1, b1') (a2, b2') * X x y) =
            ∑ c1 : Qubit, (LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2')) *
              (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
              star (if y.1 = o2 then E.p 0 y else 0) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x.1 = o1
          · simp only [hx, ↓reduceIte, X, Matrix.conjTranspose_apply]; ring
          · simp [hx, X]
        simp_rw [hIn]
        by_cases hy : y.1 = o2
        · simp only [hy, ↓reduceIte, star_sum, star_mul', Matrix.conjTranspose_apply, star_star]
          simp only [Fin.sum_univ_two]; ring
        · simp only [hy, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, zero_mul]
      simp_rw [hStep1]
      have hSwapY (a2 b2' : Qubit) :
          ∑ y : Bus B, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a1 : Qubit, ∑ b1' : Qubit,
            (LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
              star (LA' o2 c2 a2) * star (LB' o2 b b2')) *
            (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
            (if y.1 = o2 then g (c2, y) (r, u) * star (E.p 0 y) else 0) =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a1 : Qubit, ∑ b1' : Qubit,
            (LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
              star (LA' o2 c2 a2) * star (LB' o2 b b2')) *
            (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
            star (∑ y : Bus B, if y.1 = o2 then star (g (c2, y) (r, u)) * E.p 0 y else 0) := by
        have hY (c2 : Qubit) :
            (∑ y : Bus B, if y.1 = o2 then g (c2, y) (r, u) * star (E.p 0 y) else 0) =
            star (∑ y : Bus B, if y.1 = o2 then star (g (c2, y) (r, u)) * E.p 0 y else 0) := by
          rw [star_sum]; refine Finset.sum_congr rfl fun y _ => by
            by_cases hy : y.1 = o2 <;> simp [hy]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c2 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1' _ => ?_
        rw [← Finset.mul_sum, hY c2]
      simp_rw [hSwapY]
      have hPull (F : Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → ℂ) :
          (∑ a2 : Qubit, ∑ b2' : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a1 : Qubit, ∑ b1' : Qubit,
            F c1 c2 a1 a2 b1' b2') =
          ∑ c1 : Qubit, ∑ c2 : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1' : Qubit, ∑ b2' : Qubit,
            F c1 c2 a1 a2 b1' b2' := by
        simp only [Fin.sum_univ_two]; ring
      rw [hPull (fun c1 c2 a1 a2 b1' b2' =>
        LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
          star (LA' o2 c2 a2) * star (LB' o2 b b2') *
        (∑ x : Bus B, if x.1 = o1 then star (g (c1, x) (r, u)) * E.p 0 x else 0) *
        star (∑ y : Bus B, if y.1 = o2 then star (g (c2, y) (r, u)) * E.p 0 y else 0))]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
      simp_rw [← Finset.sum_mul]
    simp_rw [hTerm]
    symm
    refine Finset.sum_congr rfl fun r _ => ?_
    have hQeq (c1 c2 : Qubit) :
        ∑ b : Qubit, ∑ a1 : Qubit, ∑ a2 : Qubit, ∑ b1' : Qubit, ∑ b2' : Qubit,
          LA' o1 c1 a1 * LB' o1 b b1' * ctx.ω.matrix (a1, b1') (a2, b2') *
            star (LA' o2 c2 a2) * star (LB' o2 b b2') = Q c1 c2 := by
      simp only [Q, slA, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hQeq c1 c2]
  -- Combine `u = E.u` and `u = E.v` into BOTH `-cu^2 pop_u + su^2 pop_v = 0` AND `pop_u + pop_v = 0`!
  have hPair (f : Qubit → ℂ) : ∑ x : Qubit, f x = f E.sA + f E.sB := by
    rw [Finset.sum_eq_add E.sA E.sB E.hsNe]
    · intro x _ hx; exact (hx.2 (qubit_ne_eq E.hsNe hx.1)).elim
    · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
    · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
  have hLinearUV (LA' LB' : Qubit → QMat)
      (hU : localLiftA gᴴ * sharedTemporalOp (B := B) LA' LB' ∈ ctx.G)
      (o1 o2 : Qubit) (hXker : InQuantumShadowKernel ctx.ω.matrix ctx.T
        (fun x y => (if x.1 = o1 then E.p 0 x else 0) * star (if y.1 = o2 then E.p 0 y else 0))) :
      let Q : QMat := LA' o1 * slA ctx ((LB' o2)ᴴ * LB' o1) * (LA' o2)ᴴ
      let g1 : ℂ := if o1 = 0 then (g0 : ℂ) else ((1 - g0 : ℝ) : ℂ)
      let g2 : ℂ := if o2 = 0 then (g0 : ℂ) else ((1 - g0 : ℝ) : ℂ)
      let s1 : ℂ := if o1 = 0 then 1 else -1
      let s2 : ℂ := if o2 = 0 then 1 else -1
      -- Equation L₂ (`-cu^2 pop_u + su^2 pop_v = 0`):
      (-(((E.cu ^ 2 - E.su ^ 2 : ℝ) : ℂ)) * g1 * g2 * Q E.sA E.sA +
        ((E.cu * E.su : ℝ) : ℂ) *
          (Q E.sA E.sA * (g2 * s1 + g1 * s2) * (rB : ℂ) +
           Q E.sB E.sA * (g2 * s1) * cA + Q E.sA E.sB * (g1 * s2) * star cA) = 0) ∧
      -- Equation L₁ (`pop_u + pop_v = 0`):
      (Q E.sA E.sA * (g1 * g2 + s1 * s2 * (rB : ℂ) ^ 2) +
        Q E.sB E.sA * (s1 * s2 * (rB : ℂ) * cA) +
        Q E.sA E.sB * (s1 * s2 * (rB : ℂ) * star cA) +
        Q E.sB E.sB * (s1 * s2 * (a0 : ℂ)) = 0) := by
    intro Q g1 g2 s1 s2
    have hPu := hPopEval LA' LB' hU o1 o2 hXker E.u
    have hPv := hPopEval LA' LB' hU o1 o2 hXker E.v
    -- Evaluate `a_k = ⟨E.α | f_k⟩` and `b_k = ⟨E.αp | f_k⟩` for any `(c, r, o)`!
    let fvec (c r o : Qubit) (m : Bus B) : ℂ :=
      ∑ x : Bus B, if x.1 = o then star (g (c, x) (r, m)) * E.p 0 x else 0
    have hA_ip (c r o : Qubit) :
        (E.cu : ℂ) * fvec c r o E.u + (E.su : ℂ) * star E.e1 * fvec c r o E.v =
        if r = 0 ∧ c = E.sA then (if o = 0 then (g0 : ℂ) else ((1 - g0 : ℝ) : ℂ)) else 0 := by
      have h1 : (E.cu : ℂ) * fvec c r o E.u + (E.su : ℂ) * star E.e1 * fvec c r o E.v =
          ∑ m : Bus B, star (E.α m) * fvec c r o m := by
        rw [Finset.sum_eq_add E.u E.v E.huv]
        · simp [E.hα_def, E.huv.symm]; try ring
        · intro m _ hm; simp [E.hα_def, hm.1, hm.2]
        · intro hu; exact (hu (Finset.mem_univ E.u)).elim
        · intro hv; exact (hv (Finset.mem_univ E.v)).elim
      rw [h1]
      have hProj : ∑ m : Bus B, star (E.α m) * fvec c r o m =
          ∑ x : Bus B, if x.1 = o then star ((gBlk g c r *ᵥ E.α) x) * E.p 0 x else 0 := by
        simp only [fvec, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 = o
        · simp only [hx, ↓reduceIte, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        · simp [hx]
      rw [hProj]
      by_cases hc : c = E.sA
      · subst hc
        have hEq : (∑ x : Bus B, if x.1 = o then star ((gBlk g E.sA r *ᵥ E.α) x) * E.p 0 x else 0) = E.Gk o r 0 := rfl
        rw [hEq]
        rcases q_eq o with rfl | rfl <;> rcases q_eq r with rfl | rfl <;>
          simp [hGk0, hGk1]
      · simp only [hc, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hMv : (gBlk g c r *ᵥ E.α) x =
            (g *ᵥ (fun y : Qubit × Bus B => if y.1 = r then E.α y.2 else 0)) (c, x) := by
          symm; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · simp [Matrix.mulVec, dotProduct, gBlk]
          · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        rw [hMv, E.g_mulVec_α r c x, if_neg hc]; simp
    have hB_ip (c r o : Qubit) :
        -(E.su : ℂ) * fvec c r o E.u + (E.cu : ℂ) * star E.e1 * fvec c r o E.v =
        if r = 0 then (if o = 0 then 1 else -1) * (if c = E.sA then (rB : ℂ) else cA) else 0 := by
      have h1 : -(E.su : ℂ) * fvec c r o E.u + (E.cu : ℂ) * star E.e1 * fvec c r o E.v =
          ∑ m : Bus B, star (E.αp m) * fvec c r o m := by
        rw [Finset.sum_eq_add E.u E.v E.huv]
        · simp [E.hαp_def, E.huv.symm]; try ring
        · intro m _ hm; simp [E.hαp_def, hm.1, hm.2]
        · intro hu; exact (hu (Finset.mem_univ E.u)).elim
        · intro hv; exact (hv (Finset.mem_univ E.v)).elim
      rw [h1]
      have hProj : ∑ m : Bus B, star (E.αp m) * fvec c r o m =
          ∑ x : Bus B, if x.1 = o then star ((gBlk g c r *ᵥ E.αp) x) * E.p 0 x else 0 := by
        simp only [fvec, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 = o
        · simp only [hx, ↓reduceIte, Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        · simp [hx]
      rw [hProj]
      by_cases hc : c = E.sA
      · subst hc
        have hEq : (∑ x : Bus B, if x.1 = o then star ((gBlk g E.sA r *ᵥ E.αp) x) * E.p 0 x else 0) = E.Bk o r 0 := rfl
        rw [hEq]
        rcases q_eq o with rfl | rfl <;> rcases q_eq r with rfl | rfl <;>
          simp [hB1, hBk_sc]
      · have hcB : c = E.sB := qubit_ne_eq E.hsNe hc; subst hcB
        have hEq : (∑ x : Bus B, if x.1 = o then star ((gBlk g E.sB r *ᵥ E.αp) x) * E.p 0 x else 0) = E.Ak o r 0 := rfl
        rw [hEq]
        rcases q_eq o with rfl | rfl <;> rcases q_eq r with rfl | rfl <;>
          simp [hc, hA1, hAk_sc]
    -- Pure algebra identities for `-cu^2 u2^* u1 + su^2 v2^* v1` and `u2^* u1 + v2^* v1`:
    have hcsC : (E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2 = 1 := by exact_mod_cast E.hcs
    have he1' : E.e1 * star E.e1 = 1 := by rw [mul_comm]; exact E.he1
    have hComb2 (u1 v1 u2 v2 : ℂ) :
        let a1 := (E.cu : ℂ) * u1 + (E.su : ℂ) * star E.e1 * v1;
        let b1 := -(E.su : ℂ) * u1 + (E.cu : ℂ) * star E.e1 * v1;
        let a2 := (E.cu : ℂ) * u2 + (E.su : ℂ) * star E.e1 * v2;
        let b2 := -(E.su : ℂ) * u2 + (E.cu : ℂ) * star E.e1 * v2;
        -(((E.cu : ℂ) ^ 2)) * (u1 * star u2) + ((E.su : ℂ) ^ 2) * (v1 * star v2) =
        -(((E.cu : ℂ) ^ 2 - (E.su : ℂ) ^ 2)) * (a1 * star a2) +
          ((E.cu : ℂ) * (E.su : ℂ)) * (a1 * star b2 + b1 * star a2) := by
      have hcuSt : star (E.cu : ℂ) = (E.cu : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hsuSt : star (E.su : ℂ) = (E.su : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      simp only [star_add, star_mul', star_neg, star_star, hcuSt, hsuSt]
      linear_combination ((E.cu : ℂ) ^ 2 * (u1 * star u2) - (E.su : ℂ) ^ 2 * (v1 * star v2)) * hcsC
        + (-(E.su : ℂ) ^ 2 * ((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) * (v1 * star v2)) * he1'
    have hComb1 (u1 v1 u2 v2 : ℂ) :
        let a1 := (E.cu : ℂ) * u1 + (E.su : ℂ) * star E.e1 * v1;
        let b1 := -(E.su : ℂ) * u1 + (E.cu : ℂ) * star E.e1 * v1;
        let a2 := (E.cu : ℂ) * u2 + (E.su : ℂ) * star E.e1 * v2;
        let b2 := -(E.su : ℂ) * u2 + (E.cu : ℂ) * star E.e1 * v2;
        u1 * star u2 + v1 * star v2 = a1 * star a2 + b1 * star b2 := by
      have hcuSt : star (E.cu : ℂ) = (E.cu : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hsuSt : star (E.su : ℂ) = (E.su : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      simp only [star_add, star_mul', star_neg, star_star, hcuSt, hsuSt]
      linear_combination -(u1 * star u2 + v1 * star v2) * hcsC
        + (-((E.cu : ℂ) ^ 2 + (E.su : ℂ) ^ 2) * (v1 * star v2)) * he1'
    have hL2 : -((E.cu : ℂ) ^ 2) * (∑ r : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, Q c1 c2 * fvec c1 r o1 E.u * star (fvec c2 r o2 E.u)) +
        ((E.su : ℂ) ^ 2) * (∑ r : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, Q c1 c2 * fvec c1 r o1 E.v * star (fvec c2 r o2 E.v)) = 0 := by
      change -((E.cu : ℂ) ^ 2) * _ + ((E.su : ℂ) ^ 2) * _ = 0
      rw [hPu, hPv]; ring
    have hL1 : (∑ r : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, Q c1 c2 * fvec c1 r o1 E.u * star (fvec c2 r o2 E.u)) +
        (∑ r : Qubit, ∑ c1 : Qubit, ∑ c2 : Qubit, Q c1 c2 * fvec c1 r o1 E.v * star (fvec c2 r o2 E.v)) = 0 := by
      change _ + _ = 0; rw [hPu, hPv, add_zero]
    have hL2_exp : -(((E.cu ^ 2 - E.su ^ 2 : ℝ) : ℂ)) * g1 * g2 * Q E.sA E.sA +
        ((E.cu * E.su : ℝ) : ℂ) *
          (Q E.sA E.sA * (g2 * s1 + g1 * s2) * (rB : ℂ) +
           Q E.sB E.sA * (g2 * s1) * cA + Q E.sA E.sB * (g1 * s2) * star cA) = 0 := by
      rw [← hL2]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hTermEq (r c1 c2 : Qubit) :
          -((E.cu : ℂ) ^ 2) * (Q c1 c2 * fvec c1 r o1 E.u * star (fvec c2 r o2 E.u)) +
            (E.su : ℂ) ^ 2 * (Q c1 c2 * fvec c1 r o1 E.v * star (fvec c2 r o2 E.v)) =
          Q c1 c2 * (-(((E.cu : ℂ) ^ 2 - (E.su : ℂ) ^ 2)) *
              ((if r = 0 ∧ c1 = E.sA then g1 else 0) * star (if r = 0 ∧ c2 = E.sA then g2 else 0)) +
            ((E.cu : ℂ) * (E.su : ℂ)) *
              ((if r = 0 ∧ c1 = E.sA then g1 else 0) * star (if r = 0 then s2 * (if c2 = E.sA then (rB : ℂ) else cA) else 0) +
               (if r = 0 then s1 * (if c1 = E.sA then (rB : ℂ) else cA) else 0) * star (if r = 0 ∧ c2 = E.sA then g2 else 0))) := by
        have hC := hComb2 (fvec c1 r o1 E.u) (fvec c1 r o1 E.v) (fvec c2 r o2 E.u) (fvec c2 r o2 E.v)
        dsimp only at hC
        rw [hA_ip c1 r o1, hB_ip c1 r o1, hA_ip c2 r o2, hB_ip c2 r o2] at hC
        linear_combination Q c1 c2 * hC
      simp_rw [hTermEq]
      rw [Fin.sum_univ_two]
      simp only [hPair, ↓reduceIte, Fin.zero_ne_one.symm, false_and, E.hsNe.symm, and_false, and_true,
        mul_zero, zero_mul, star_zero, add_zero, zero_add]
      have hg2St : star g2 = g2 := by
        simp only [g2]; split_ifs <;> simp
      have hs2St : star s2 = s2 := by
        simp only [s2]; split_ifs <;> simp
      simp only [star_mul', hg2St, hs2St, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hL1_exp : Q E.sA E.sA * (g1 * g2 + s1 * s2 * (rB : ℂ) ^ 2) +
        Q E.sB E.sA * (s1 * s2 * (rB : ℂ) * cA) +
        Q E.sA E.sB * (s1 * s2 * (rB : ℂ) * star cA) +
        Q E.sB E.sB * (s1 * s2 * (a0 : ℂ)) = 0 := by
      rw [← hL1]
      simp_rw [← Finset.sum_add_distrib]
      have hTermEq (r c1 c2 : Qubit) :
          Q c1 c2 * fvec c1 r o1 E.u * star (fvec c2 r o2 E.u) +
            Q c1 c2 * fvec c1 r o1 E.v * star (fvec c2 r o2 E.v) =
          Q c1 c2 * ((if r = 0 ∧ c1 = E.sA then g1 else 0) * star (if r = 0 ∧ c2 = E.sA then g2 else 0) +
            (if r = 0 then s1 * (if c1 = E.sA then (rB : ℂ) else cA) else 0) *
              star (if r = 0 then s2 * (if c2 = E.sA then (rB : ℂ) else cA) else 0)) := by
        have hC := hComb1 (fvec c1 r o1 E.u) (fvec c1 r o1 E.v) (fvec c2 r o2 E.u) (fvec c2 r o2 E.v)
        dsimp only at hC
        rw [hA_ip c1 r o1, hB_ip c1 r o1, hA_ip c2 r o2, hB_ip c2 r o2] at hC
        linear_combination Q c1 c2 * hC
      simp_rw [hTermEq]
      rw [Fin.sum_univ_two]
      simp only [hPair, ↓reduceIte, Fin.zero_ne_one.symm, false_and, E.hsNe.symm, and_false, and_true,
        mul_zero, zero_mul, star_zero, add_zero, zero_add]
      have hg2St : star g2 = g2 := by simp only [g2]; split_ifs <;> simp
      have hs2St : star s2 = s2 := by simp only [s2]; split_ifs <;> simp
      simp only [star_mul', hg2St, hs2St, Complex.star_def, Complex.conj_ofReal, ha0_cA]
      ring
    exact ⟨hL2_exp, hL1_exp⟩
  -- Apply `hLinearUV` at `LA' = 1, LB' = 1` (`sharedTemporalOp 1 1 = 1`, `Q = rhoA ctx`) on `X01` and `X10`!
  have hTemp1 : sharedTemporalOp (B := B) (fun _ => (1 : QMat)) (fun _ => (1 : QMat)) = 1 := by
    ext ⟨⟨a1, b1⟩, m1⟩ ⟨⟨a2, b2⟩, m2⟩
    simp only [sharedTemporalOp, Matrix.one_apply]
    by_cases hm : m1 = m2
    · subst hm; rcases q_eq m1.1 with hm1 | hm1 <;>
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;> simp [hm1, ha, hb, orderProj]
    · simp [orderProj, show ((a1, b1), m1) ≠ ((a2, b2), m2) from fun e => hm (congrArg Prod.snd e), hm]
  have hU1 : localLiftA gᴴ * sharedTemporalOp (B := B) (fun _ => (1 : QMat)) (fun _ => (1 : QMat)) ∈ ctx.G := by
    rw [hTemp1, Matrix.mul_one]; exact hgH_mem
  have hQ1 : (1 : QMat) * slA ctx ((1 : QMat)ᴴ * 1) * (1 : QMat)ᴴ = rhoA ctx := by
    simp [rhoA]
  obtain ⟨h01_L2, h01_L1⟩ := hLinearUV (fun _ => 1) (fun _ => 1) hU1 0 1 hX01_ker
  obtain ⟨h10_L2, _⟩ := hLinearUV (fun _ => 1) (fun _ => 1) hU1 1 0 hX10_ker
  simp only [hQ1, ↓reduceIte, Fin.zero_ne_one.symm, rhoA_diag ctx h] at h01_L2 h01_L1 h10_L2
  have hcsu_ne : ((E.cu * E.su : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero E.hcu E.hsu)
  -- Subtract `h01_L2 - h10_L2` ⇒ `rhoA E.sB E.sA * cA = star (rhoA E.sB E.sA * cA)` (`u_ρ ∈ ℝ`)!
  have hRhoH : rhoA ctx E.sA E.sB = star (rhoA ctx E.sB E.sA) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (rhoA_herm ctx) E.sA) E.sB).symm
  have huρ_real : rhoA ctx E.sB E.sA * cA = star (rhoA ctx E.sB E.sA * cA) := by
    have hDiff : ((E.cu * E.su : ℝ) : ℂ) * (rhoA ctx E.sB E.sA * cA - star (rhoA ctx E.sB E.sA * cA)) = 0 := by
      rw [hRhoH] at h01_L2 h10_L2
      rw [star_mul']
      push_cast at h01_L2 h10_L2 ⊢
      linear_combination h01_L2 - h10_L2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left hcsu_ne)
  let uρ : ℝ := (rhoA ctx E.sB E.sA * cA).re
  have huρ_eq : rhoA ctx E.sB E.sA * cA = (uρ : ℂ) := by
    have hIm : (rhoA ctx E.sB E.sA * cA).im = 0 := by
      have h1 := congrArg Complex.im huρ_real
      have h2 : (star (rhoA ctx E.sB E.sA * cA)).im = -(rhoA ctx E.sB E.sA * cA).im := by
        change (starRingEnd ℂ (rhoA ctx E.sB E.sA * cA)).im = -(rhoA ctx E.sB E.sA * cA).im
        exact Complex.conj_im _
      linarith
    exact Complex.ext rfl (by simp [hIm])
  have huρ_conj : rhoA ctx E.sA E.sB * star cA = (uρ : ℂ) := by
    rw [hRhoH, ← star_mul', huρ_eq, Complex.star_def, Complex.conj_ofReal]
  -- Extract `-(cu^2 - su^2) g0(1-g0) = -(cu * su) (1 - 2 g0) (rB + 2 uρ)` from `h01_L2`:
  have hRatio : -(((E.cu ^ 2 - E.su ^ 2 : ℝ) : ℂ)) * ((g0 : ℂ) * ((1 - g0 : ℝ) : ℂ)) =
      -((E.cu * E.su : ℝ) : ℂ) * ((1 - 2 * g0 : ℝ) : ℂ) * ((rB : ℂ) + 2 * (uρ : ℂ)) := by
    have h1 : (1 / 2 : ℂ) * (-(((E.cu ^ 2 - E.su ^ 2 : ℝ) : ℂ)) * ((g0 : ℂ) * ((1 - g0 : ℝ) : ℂ)) +
        ((E.cu * E.su : ℝ) : ℂ) * ((1 - 2 * g0 : ℝ) : ℂ) * ((rB : ℂ) + 2 * (uρ : ℂ))) = 0 := by
      have hA : rhoA ctx E.sB E.sA * ((1 - g0 : ℝ) : ℂ) * cA = ((1 - g0 : ℝ) : ℂ) * (uρ : ℂ) := by
        rw [← huρ_eq]; ring
      have hB : rhoA ctx E.sA E.sB * ((g0 : ℂ) * -1) * star cA = -(g0 : ℂ) * (uρ : ℂ) := by
        rw [← huρ_conj]; ring
      push_cast at h01_L2 hA hB ⊢
      linear_combination h01_L2 - ((E.cu : ℂ) * (E.su : ℂ)) * (hA + hB)
    have h2 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
    linear_combination h2
  -- Extract `g0(1-g0) - rB^2 = a0 + 4 rB uρ` from `h01_L1`:
  have hG0_rB : ((g0 * (1 - g0) : ℝ) : ℂ) - (rB : ℂ) ^ 2 = (a0 : ℂ) + 4 * (rB : ℂ) * (uρ : ℂ) := by
    have h1 : (1 / 2 : ℂ) * (((g0 * (1 - g0) : ℝ) : ℂ) - (rB : ℂ) ^ 2 - (a0 : ℂ) - 4 * (rB : ℂ) * (uρ : ℂ)) = 0 := by
      have hA : rhoA ctx E.sB E.sA * (1 * -1 * (rB : ℂ) * cA) = -(rB : ℂ) * (uρ : ℂ) := by
        rw [← huρ_eq]; ring
      have hB : rhoA ctx E.sA E.sB * (1 * -1 * (rB : ℂ) * star cA) = -(rB : ℂ) * (uρ : ℂ) := by
        rw [← huρ_conj]; ring
      push_cast at h01_L1 hA hB ⊢
      linear_combination h01_L1 - hA - hB
    linear_combination (mul_eq_zero.mp h1).resolve_left (by norm_num)
  -- Now apply `hLinearUV` at `ctx.LA, ctx.LB` (`gᴴ * D`) on `X01`!
  obtain ⟨w, hw, hLA1⟩ := c4_LA1_eq_w_Z_LA0_Z ctx hP01
  have hw_real : star w = w := by rcases hw with rfl | rfl <;> simp
  have hw_ne : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hQ_eq : ctx.LA 0 * slA ctx ((ctx.LB 1)ᴴ * ctx.LB 0) * (ctx.LA 1)ᴴ = w • Q01 := by
    have hZ_H : pauliZᴴ = pauliZ := by
      ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;> simp [pauliZ]
    simp only [Q01, hLA1, Matrix.conjTranspose_smul, hw_real, Matrix.conjTranspose_mul, hZ_H,
      Matrix.mul_smul, Matrix.mul_assoc]
  obtain ⟨hD_L2, hD_L1⟩ := hLinearUV ctx.LA ctx.LB hgHD_mem 0 1 hX01_ker
  simp only [hQ_eq, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, Fin.zero_ne_one.symm] at hD_L2 hD_L1
  -- Substitute `hRatio` into `hD_L2` (`rB` CANCELS IDENTICALLY!) and cancel `w * (cu * su) ≠ 0`:
  have hE_eq : -2 * ((1 - 2 * g0 : ℝ) : ℂ) * (uρ : ℂ) * Q01 E.sA E.sA +
      ((1 - g0 : ℝ) : ℂ) * Q01 E.sB E.sA * cA - (g0 : ℂ) * Q01 E.sA E.sB * star cA = 0 := by
    have h1 : (w * ((E.cu * E.su : ℝ) : ℂ)) *
        (-2 * ((1 - 2 * g0 : ℝ) : ℂ) * (uρ : ℂ) * Q01 E.sA E.sA +
         ((1 - g0 : ℝ) : ℂ) * Q01 E.sB E.sA * cA - (g0 : ℂ) * Q01 E.sA E.sB * star cA) = 0 := by
      push_cast at hD_L2 hRatio ⊢
      linear_combination hD_L2 - w * Q01 E.sA E.sA * hRatio
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hw_ne hcsu_ne)
  -- Substitute `hG0_rB` into `hD_L1` and cancel `w ≠ 0`:
  have hP_eq : Q01 E.sA E.sA * ((a0 : ℂ) + 4 * (rB : ℂ) * (uρ : ℂ)) -
      Q01 E.sB E.sA * (rB : ℂ) * cA - Q01 E.sA E.sB * (rB : ℂ) * star cA -
      Q01 E.sB E.sB * (a0 : ℂ) = 0 := by
    have h1 : w * (Q01 E.sA E.sA * ((a0 : ℂ) + 4 * (rB : ℂ) * (uρ : ℂ)) -
        Q01 E.sB E.sA * (rB : ℂ) * cA - Q01 E.sA E.sB * (rB : ℂ) * star cA -
        Q01 E.sB E.sB * (a0 : ℂ)) = 0 := by
      push_cast at hD_L1 hG0_rB ⊢
      linear_combination hD_L1 - w * Q01 E.sA E.sA * hG0_rB
    exact (mul_eq_zero.mp h1).resolve_left hw_ne
  exact ⟨uρ, huρ_eq, hG0_rB, hE_eq, hP_eq⟩

/-- **Step 3B.4 (`EdgeData.rB0_eq_of_rB_zero`):**
Once `rB = 0` (so `a0 = g0 * (1 - g0)`), unitarity `‖E.rA 0‖^2 + ‖E.rB 0‖^2 = 1` locks `E.rB 0`
EXACTLY to `(star cA / g0) P_0 p_0 - (star cA / (1 - g0)) P_1 p_0` via the 3-line
`‖E.rB 0 - u_0‖^2 + ‖E.rA 0‖^2 = 0` identity (ZERO `sqrt`!). -/
private lemma EdgeData.rB0_eq_of_rB_zero {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    {g : SiteGate B} (E : EdgeData ctx h g)
    (hgL : gᴴ * g = 1)
    {g0 a0 : ℝ} {cA : ℂ}
    (hg0_pos : 0 < g0) (hg0_lt : g0 < 1)
    (hGk0 : E.Gk 0 = (g0 : ℂ) • (1 : QMat))
    (hGk1 : E.Gk 1 = ((1 - g0 : ℝ) : ℂ) • (1 : QMat))
    (hA1 : E.Ak 1 = -E.Ak 0)
    (hAk_sc : E.Ak 0 = cA • (1 : QMat))
    (ha0_cA : (a0 : ℂ) = star cA * cA)
    (ha0_eq : (a0 : ℂ) = ((g0 * (1 - g0) : ℝ) : ℂ)) :
    ∀ m : Bus B, E.rB 0 m =
      if m.1 = 0 then (star cA / (g0 : ℂ)) * E.p 0 m
      else -(star cA / ((1 - g0 : ℝ) : ℂ)) * E.p 0 m := by
  let u0 : Bus B → ℂ := fun m =>
    if m.1 = 0 then (star cA / (g0 : ℂ)) * E.p 0 m
    else -(star cA / ((1 - g0 : ℝ) : ℂ)) * E.p 0 m
  have hg0_ne : (g0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0_pos.ne'
  have hg1_ne : (1 : ℂ) - (g0 : ℂ) ≠ 0 := by
    have : ((1 - g0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using this
  have hNormU : ∑ m : Bus B, star (u0 m) * u0 m = 1 := by
    have hSplit : ∑ m : Bus B, star (u0 m) * u0 m =
        ((cA * star cA) / ((g0 : ℂ) * (g0 : ℂ))) * E.Gk 0 0 0 +
        ((cA * star cA) / (((1 - g0 : ℝ) : ℂ) * ((1 - g0 : ℝ) : ℂ))) * E.Gk 1 0 0 := by
      simp only [EdgeData.Gk, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases q_eq m.1 with hm | hm
      · simp only [u0, hm, ↓reduceIte, Fin.zero_ne_one, mul_zero, add_zero, star_mul', star_div₀,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      · simp only [u0, hm, ↓reduceIte, Fin.zero_ne_one.symm, mul_zero, zero_add, star_mul',
          star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
    rw [hSplit, hGk0, hGk1]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hcA_sq : cA * star cA = ((g0 * (1 - g0) : ℝ) : ℂ) := by rw [mul_comm, ← ha0_cA, ha0_eq]
    rw [hcA_sq]; push_cast; field_simp [hg0_ne, hg1_ne]; ring
  have hIP : ∑ m : Bus B, star (u0 m) * E.rB 0 m = 1 := by
    have hSplit : ∑ m : Bus B, star (u0 m) * E.rB 0 m =
        (cA / (g0 : ℂ)) * star (E.Ak 0 0 0) - (cA / ((1 - g0 : ℝ) : ℂ)) * star (E.Ak 1 0 0) := by
      simp only [EdgeData.Ak, star_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rcases q_eq m.1 with hm | hm
      · simp only [u0, hm, ↓reduceIte, Fin.zero_ne_one, star_zero, mul_zero, neg_zero, add_zero,
          star_mul', star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      · simp only [u0, hm, ↓reduceIte, Fin.zero_ne_one.symm, star_zero, mul_zero, zero_add,
          star_mul', star_neg, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
    rw [hSplit, hA1, Matrix.neg_apply, hAk_sc]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_neg]
    have hcA_sq : cA * star cA = ((g0 * (1 - g0) : ℝ) : ℂ) := by rw [mul_comm, ← ha0_cA, ha0_eq]
    have hAlg : cA / (g0 : ℂ) * star cA - cA / ((1 - g0 : ℝ) : ℂ) * -star cA =
        (cA * star cA) * (1 / (g0 : ℂ) + 1 / ((1 - g0 : ℝ) : ℂ)) := by ring
    rw [hAlg, hcA_sq]; push_cast; field_simp [hg0_ne, hg1_ne]; ring
  have hUnitR : (∑ m : Bus B, star (E.rA 0 m) * E.rA 0 m) +
      (∑ m : Bus B, star (E.rB 0 m) * E.rB 0 m) = 1 := by
    let v : Qubit × Bus B → ℂ := fun x => if x.1 = 0 then E.αp x.2 else 0
    have hU := star_mulVec_unit_dot g hgL v v
    have hLHS : star (g *ᵥ v) ⬝ᵥ (g *ᵥ v) =
        (∑ m : Bus B, star (E.rA 0 m) * E.rA 0 m) + (∑ m : Bus B, star (E.rB 0 m) * E.rB 0 m) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_add E.sA E.sB E.hsNe]
      · congr 1
        · refine Finset.sum_congr rfl fun m _ => by simp only [v, Pi.star_apply, E.g_mulVec_αp, ↓reduceIte]
        · refine Finset.sum_congr rfl fun m _ => by simp only [v, Pi.star_apply, E.g_mulVec_αp, E.hsNe.symm, ↓reduceIte]
      · intro q _ hq; exact (hq.2 (qubit_ne_eq E.hsNe hq.1)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sA)).elim
      · intro h'; exact (h' (Finset.mem_univ E.sB)).elim
    have hRHS : star v ⬝ᵥ v = 1 := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
      · simp only [Pi.star_apply, v, ↓reduceIte]; exact E.αp_norm
      · intro q _ hq; exact Finset.sum_eq_zero fun m _ => by simp [v, hq]
      · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
    rw [← hLHS, hU, hRHS]
  have hDiff0 : (∑ m : Bus B, Complex.normSq (E.rB 0 m - u0 m)) +
      (∑ m : Bus B, Complex.normSq (E.rA 0 m)) = 0 := by
    have hC : (∑ m : Bus B, star (E.rB 0 m - u0 m) * (E.rB 0 m - u0 m)) +
        (∑ m : Bus B, star (E.rA 0 m) * E.rA 0 m) = 0 := by
      have hIP' : ∑ m : Bus B, star (E.rB 0 m) * u0 m = 1 := by
        have := congrArg star hIP
        simpa [star_sum, star_mul', star_star, mul_comm] using this
      have hExp : ∑ m : Bus B, star (E.rB 0 m - u0 m) * (E.rB 0 m - u0 m) =
          (∑ m : Bus B, star (E.rB 0 m) * E.rB 0 m) - (∑ m : Bus B, star (E.rB 0 m) * u0 m) -
          (∑ m : Bus B, star (u0 m) * E.rB 0 m) + (∑ m : Bus B, star (u0 m) * u0 m) := by
        simp only [star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hExp, hIP, hIP', hNormU]; linear_combination hUnitR
    have hRe := congrArg Complex.re hC
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.zero_re] at hRe
    simpa only [star_mul_self_re] using hRe
  have hNN1 : 0 ≤ ∑ m : Bus B, Complex.normSq (E.rB 0 m - u0 m) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hNN2 : 0 ≤ ∑ m : Bus B, Complex.normSq (E.rA 0 m) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hSumZero : ∑ m : Bus B, Complex.normSq (E.rB 0 m - u0 m) = 0 := by linarith
  intro m
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hSumZero m (Finset.mem_univ m)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hm0)

end Section3ScalarAndClockLock

/-! ## Section 4: Two-Edge Contradiction, Uniform `ZeroCrossOff`, & `C4B` Whole-Cell Closure -/

section Section4TwoEdgeClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Unified Two-Edge Contradiction (`c4b_two_edge_false`):**
Given two distinct same-order edges `E₁, E₂` (`E₁.C ≠ E₂.C`) with opposite Alice output axes
(`E₂.sA = E₁.sB`, `E₂.sB = E₁.sA`) and nonzero overlap `⟨E₁.p 0 | E₂.p 0⟩ ≠ 0`:
1. `fpop_edge` + `clock_lock` + `c4b_UB_decomp` give unified imaginary-part equations
   `Im(E1/r1) = ξR s0 (2 |a|^2 |b|^2 δ + (2 g1 - 1) K) = 0`,
   `Im(E2/r2) = ξR s0 (-2 |a|^2 |b|^2 δ + (2 g2 - 1) K) = 0`,
   `Im(P1) = 2 rB1 r1 ξR s0 K = 0`, `Im(P2) = 2 rB2 r2 ξR s0 K = 0`,
   forcing `K ≠ 0`, `g1 + g2 = 1`, and `rB1 = rB2 = 0`!
2. `rB0_eq_of_rB_zero` + unitarity orthogonality `⟨E₁.rB 0 | E₂.p 0⟩ = 0` and
   `⟨E₁.p 0 | E₂.rB 0⟩ = 0` force `g1 = g2`!
3. Together `g1 = g2 = 1/2`, contradicting `2 |a|^2 |b|^2 δ > 0`! -/
private lemma c4b_two_edge_false {ctx : QuantumContext B} {h : EquatorialTiltedMatchingContext ctx}
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    {g : SiteGate B} (hg : localLiftA g ∈ ctx.G) (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1)
    (E₁ E₂ : EdgeData ctx h g)
    (hCne : E₁.C ≠ E₂.C)
    (hSwapA : E₂.sA = E₁.sB) (hSwapB : E₂.sB = E₁.sA)
    (hInnerNe : (∑ m : Bus B, star (E₁.p 0 m) * E₂.p 0 m) ≠ 0) : False := by
  -- Helper assuming `E1.sA = 0, E1.sB = 1, E2.sA = 1, E2.sB = 0`:
  have hMain (E1 E2 : EdgeData ctx h g)
      (h1A : E1.sA = 0) (h1B : E1.sB = 1) (h2A : E2.sA = 1) (h2B : E2.sB = 0)
      (hC : E1.C ≠ E2.C)
      (hIn : (∑ m : Bus B, star (E1.p 0 m) * E2.p 0 m) ≠ 0) : False := by
    -- Extract full scalar/clock/fpop data for `E1`:
    obtain ⟨g1, a1, b1, T1, S01, S11, cBA1, k01, n01, n11,
      hg1_nn, hg1_le, ha1_nn, hb1_nn, hT1_nn, hS01_nn, hS11_nn, hbT1, hg1_S, ha1_S,
      hGk0_1, hGk1_1, hA1_1, hB1_1, hAhA1, hBhB1, hAhB1, hSupp1, hOut1, hT1_eq, hS01_eq, hS11_eq,
      hcBA1_eq, hN1N0_1, hN1K0_1⟩ := E1.order_matrices hR00 hP01 hg hgL hgR
    obtain ⟨hg1_pos, hg1_lt⟩ := E1.g0_pos_lt_one hR00 hP01 hg hgL hgR
      hg1_nn hg1_le ha1_nn hS01_nn hS11_nn hg1_S ha1_S hGk0_1 hGk1_1 hSupp1 hOut1 hS01_eq hS11_eq
    obtain ⟨cA1, z1, hcA1_ne, hAk_sc1, hBk_sc1, ha1_cA, hb1_cA, hcBA1_z, _⟩ :=
      E1.A0_scalar_lock hR00 hP01 hg hgL hg1_pos hg1_lt ha1_nn hb1_nn hT1_nn hbT1
        hGk0_1 hGk1_1 hA1_1 hB1_1 hAhA1 hBhB1 hAhB1 hSupp1 hOut1 hT1_eq hcBA1_eq hN1N0_1 hN1K0_1
    have hHp1 := E1.Hp00_zero hR00 hR11 hg hgL hgR hg1_pos hbT1 hGk0_1 hGk1_1 hA1_1 hB1_1
      hSupp1 hOut1 hT1_eq hcBA1_eq hN1N0_1 hN1K0_1 hcA1_ne hAk_sc1 hBk_sc1 ha1_cA hb1_cA hcBA1_z
    obtain ⟨rB1, r1, ξ1, hr1_ne, hξ1, hCommUB, hrB1_eq, hLA11_1, hLA10_1, hcA1_eq⟩ :=
      E1.clock_lock hR00 hP01 hg hA1_1 hB1_1 hcA1_ne hAk_sc1 hBk_sc1
    obtain ⟨u1, hu1_eq, hG1_rB1, hE1_eq, hP1_eq⟩ :=
      E1.fpop_edge hP01 hg hGk0_1 hGk1_1 hA1_1 hB1_1 hAk_sc1 hrB1_eq ha1_cA hHp1
    -- Extract full scalar/clock/fpop data for `E2`:
    obtain ⟨g2, a2, b2, T2, S02, S12, cBA2, k02, n02, n12,
      hg2_nn, hg2_le, ha2_nn, hb2_nn, hT2_nn, hS02_nn, hS12_nn, hbT2, hg2_S, ha2_S,
      hGk0_2, hGk1_2, hA1_2, hB1_2, hAhA2, hBhB2, hAhB2, hSupp2, hOut2, hT2_eq, hS02_eq, hS12_eq,
      hcBA2_eq, hN1N0_2, hN1K0_2⟩ := E2.order_matrices hR00 hP01 hg hgL hgR
    obtain ⟨hg2_pos, hg2_lt⟩ := E2.g0_pos_lt_one hR00 hP01 hg hgL hgR
      hg2_nn hg2_le ha2_nn hS02_nn hS12_nn hg2_S ha2_S hGk0_2 hGk1_2 hSupp2 hOut2 hS02_eq hS12_eq
    obtain ⟨cA2, z2, hcA2_ne, hAk_sc2, hBk_sc2, ha2_cA, hb2_cA, hcBA2_z, _⟩ :=
      E2.A0_scalar_lock hR00 hP01 hg hgL hg2_pos hg2_lt ha2_nn hb2_nn hT2_nn hbT2
        hGk0_2 hGk1_2 hA1_2 hB1_2 hAhA2 hBhB2 hAhB2 hSupp2 hOut2 hT2_eq hcBA2_eq hN1N0_2 hN1K0_2
    have hHp2 := E2.Hp00_zero hR00 hR11 hg hgL hgR hg2_pos hbT2 hGk0_2 hGk1_2 hA1_2 hB1_2
      hSupp2 hOut2 hT2_eq hcBA2_eq hN1N0_2 hN1K0_2 hcA2_ne hAk_sc2 hBk_sc2 ha2_cA hb2_cA hcBA2_z
    obtain ⟨rB2, r2, _ξ2, hr2_ne, _hξ2, _hCommUB2, hrB2_eq, _hLA11_2, _hLA10_2, hcA2_eq⟩ :=
      E2.clock_lock hR00 hP01 hg hA1_2 hB1_2 hcA2_ne hAk_sc2 hBk_sc2
    obtain ⟨u2, hu2_eq, hG2_rB2, hE2_eq, hP2_eq⟩ :=
      E2.fpop_edge hP01 hg hGk0_2 hGk1_2 hA1_2 hB1_2 hAk_sc2 hrB2_eq ha2_cA hHp2
    -- `SU(2)` clock decomposition of `UB`:
    obtain ⟨HB, δ, c0, s0, hδ_pos, hs0_ne, hHB_herm, _hHB_tr, _hHB_sq, _hrhoB, _hUB, hUBH, hYB00⟩ :=
      c4b_UB_decomp ctx h hCommUB
    -- Set coordinates `(a, b, Asq, Bsq, ξR, ur, U, V)`:
    let a : ℂ := ctx.LA 0 0 0
    let b : ℂ := ctx.LA 0 0 1
    have ha_ne : a ≠ 0 := c4_LA0_entries_ne_zero ctx hR00 0 0
    have hb_ne : b ≠ 0 := c4_LA0_entries_ne_zero ctx hR00 0 1
    let Asq : ℝ := Complex.normSq a
    let Bsq : ℝ := Complex.normSq b
    have hAsq_pos : 0 < Asq := Complex.normSq_pos.mpr ha_ne
    have hBsq_pos : 0 < Bsq := Complex.normSq_pos.mpr hb_ne
    have ha_sq : a * star a = (Asq : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    have hb_sq : b * star b = (Bsq : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
    obtain ⟨ξR, hξR_pm, hξ_eq⟩ : ∃ ξR : ℝ, (ξR = 1 ∨ ξR = -1) ∧ ξ1 = (ξR : ℂ) := by
      rcases hξ1 with rfl | rfl
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨-1, Or.inr rfl, by simp⟩
    have hξR_ne : ξR ≠ 0 := by rcases hξR_pm with rfl | rfl <;> norm_num
    have hξR_sq : ξR ^ 2 = 1 := by rcases hξR_pm with rfl | rfl <;> norm_num
    have hξC_sq : (ξR : ℂ) * (ξR : ℂ) = 1 := by rcases hξR_pm with rfl | rfl <;> norm_num
    have hξC_st : star (ξR : ℂ) = (ξR : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hLA11 : ctx.LA 0 1 1 = (ξR : ℂ) * a := by rw [hLA11_1, hξ_eq]
    have hLA10 : ctx.LA 0 1 0 * star a = -(ξR : ℂ) * a * star b := by
      have hst : star a ≠ 0 := star_ne_zero.mpr ha_ne
      dsimp only [a, b] at hst ⊢
      rw [hLA10_1, hξ_eq]
      field_simp [hst]
    have hLA10_st : star (ctx.LA 0 1 0) * a = -(ξR : ℂ) * star a * b := by
      have h1 := congrArg star hLA10
      simp only [star_mul', star_neg, star_star, hξC_st] at h1
      linear_combination h1
    have hcA1 : cA1 = (r1 : ℂ) * (star a * b) := by simpa [h1A] using hcA1_eq
    have hcA2 : cA2 = (r2 : ℂ) * (a * star b) := by simpa [h2A] using hcA2_eq
    have hr1_st : star (r1 : ℂ) = (r1 : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hr2_st : star (r2 : ℂ) = (r2 : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hcA1_st : star cA1 = (r1 : ℂ) * (a * star b) := by
      rw [hcA1, star_mul', star_mul', star_star, hr1_st]
    have hcA2_st : star cA2 = (r2 : ℂ) * (star a * b) := by
      rw [hcA2, star_mul', star_mul', star_star, hr2_st]
    let ur : ℝ := u1 / r1
    have hur_st : star (ur : ℂ) = (ur : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hu1_val : u1 = r1 * ur := by simp only [ur]; field_simp [hr1_ne]
    have hRho10 : rhoA ctx 1 0 * (star a * b) = (ur : ℂ) := by
      have h1 : (r1 : ℂ) * (rhoA ctx 1 0 * (star a * b) - (ur : ℂ)) = 0 := by
        rw [h1A, h1B, hcA1, hu1_val] at hu1_eq
        push_cast at hu1_eq ⊢; linear_combination hu1_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hr1_ne))
    have hRho01 : rhoA ctx 0 1 * (a * star b) = (ur : ℂ) := by
      have hH : rhoA ctx 0 1 = star (rhoA ctx 1 0) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun (rhoA_herm ctx) 0) 1).symm
      have h1 := congrArg star hRho10
      simp only [star_mul', star_star, hur_st] at h1
      rw [hH]; linear_combination h1
    have hu2_val : u2 = r2 * ur := by
      rw [h2A, h2B, hcA2] at hu2_eq
      have h1 : ((u2 : ℂ)) = ((r2 * ur : ℝ) : ℂ) := by
        push_cast; rw [← hu2_eq, ← hRho01]; ring
      exact Complex.ofReal_injective h1
    let YB : QMat := slA ctx HB
    have hYB11 : YB 1 1 = (δ : ℂ) := by
      change slA ctx HB 1 1 = (δ : ℂ)
      rw [← slA_diag_eq ctx h HB, hYB00]
    have hYB_herm : YBᴴ = YB := slA_herm ctx HB hHB_herm
    let U : ℝ := (YB 0 1 * (a * star b)).re
    let V : ℝ := (YB 0 1 * (a * star b)).im
    have hU_st : star (U : ℂ) = (U : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hV_st : star (V : ℂ) = (V : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hI_st : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    have hYB01 : YB 0 1 * (a * star b) = (U : ℂ) + Complex.I * (V : ℂ) := by
      apply Complex.ext <;> simp [U, V]
    have hYB10 : YB 1 0 * (star a * b) = (U : ℂ) - Complex.I * (V : ℂ) := by
      have hH : YB 1 0 = star (YB 0 1) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hYB_herm 1) 0).symm
      have h1 := congrArg star hYB01
      simp only [star_add, star_mul', star_star, hU_st, hV_st, hI_st] at h1
      rw [hH]; linear_combination h1
    -- Express `Y := slA ctx ((LB 1)ᴴ * LB 0) = c0 • rhoA - (I * s0) • YB`:
    let Y : QMat := slA ctx ((ctx.LB 1)ᴴ * ctx.LB 0)
    have hY_eq : Y = (c0 : ℂ) • rhoA ctx - (Complex.I * (s0 : ℂ)) • YB := by
      ext x y
      simp only [Y, YB, rhoA, slA, hUBH, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
      by_cases hy : y2 = y1
      · simp [hy]; ring
      · simp [hy]; ring
    have hY00 : Y 0 0 = (c0 : ℂ) / 2 - Complex.I * (s0 : ℂ) * (δ : ℂ) := by
      rw [hY_eq]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rhoA_diag ctx h]
      change (c0 : ℂ) * (1 / 2) - Complex.I * (s0 : ℂ) * slA ctx HB 0 0 = _
      rw [hYB00]; ring
    have hY11 : Y 1 1 = (c0 : ℂ) / 2 - Complex.I * (s0 : ℂ) * (δ : ℂ) := by
      rw [hY_eq]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rhoA_diag ctx h, hYB11]; ring
    have hY01 : Y 0 1 * (a * star b) = (c0 : ℂ) * (ur : ℂ) - Complex.I * (s0 : ℂ) * ((U : ℂ) + Complex.I * (V : ℂ)) := by
      rw [hY_eq]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (c0 : ℂ) * hRho01 - Complex.I * (s0 : ℂ) * hYB01
    have hY10 : Y 1 0 * (star a * b) = (c0 : ℂ) * (ur : ℂ) - Complex.I * (s0 : ℂ) * ((U : ℂ) - Complex.I * (V : ℂ)) := by
      rw [hY_eq]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (c0 : ℂ) * hRho10 - Complex.I * (s0 : ℂ) * hYB10
    -- Compute the 4 exact coordinate formulas for `Q01`:
    let Q01 : QMat := ctx.LA 0 * Y * (pauliZ * (ctx.LA 0)ᴴ * pauliZ)
    have hQ00 : Q01 0 0 = ((Asq : ℂ) - (Bsq : ℂ)) * ((c0 : ℂ) / 2 - Complex.I * (s0 : ℂ) * (δ : ℂ)) -
        2 * (V : ℂ) * (s0 : ℂ) := by
      have hRaw : Q01 0 0 = a * star a * Y 0 0 - b * star b * Y 1 1 -
          (Y 0 1 * (a * star b) - Y 1 0 * (star a * b)) := by
        simp only [Q01, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
        dsimp only [a, b]; ring
      rw [hRaw, ha_sq, hb_sq, hY00, hY11, hY01, hY10]
      linear_combination (2 * (V : ℂ) * (s0 : ℂ)) * Complex.I_sq
    have hQ11 : Q01 1 1 = Q01 0 0 := by
      have hRaw : Q01 1 1 = -(ctx.LA 0 1 0 * star (ctx.LA 0 1 0)) * Y 0 0 +
          (ctx.LA 0 1 1 * star (ctx.LA 0 1 1)) * Y 1 1 +
          (ctx.LA 0 1 0 * star (ctx.LA 0 1 1)) * Y 0 1 -
          (ctx.LA 0 1 1 * star (ctx.LA 0 1 0)) * Y 1 0 := by
        simp only [Q01, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]; ring
      have hc_sq : ctx.LA 0 1 0 * star (ctx.LA 0 1 0) = (Bsq : ℂ) := by
        have h1 : (a * star a) * (ctx.LA 0 1 0 * star (ctx.LA 0 1 0) - (Bsq : ℂ)) = 0 := by
          have h2 : (ctx.LA 0 1 0 * star a) * (star (ctx.LA 0 1 0) * a) = (Asq : ℂ) * (Bsq : ℂ) := by
            rw [hLA10, hLA10_st]
            linear_combination (a * star a) * (b * star b) * hξC_sq + (b * star b) * ha_sq + (Asq : ℂ) * hb_sq
          linear_combination h2 - (Bsq : ℂ) * ha_sq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero ha_ne (star_ne_zero.mpr ha_ne)))
      have hd_sq : ctx.LA 0 1 1 * star (ctx.LA 0 1 1) = (Asq : ℂ) := by
        rw [hLA11, star_mul', hξC_st]
        linear_combination (a * star a) * hξC_sq + ha_sq
      have hcd : ctx.LA 0 1 0 * star (ctx.LA 0 1 1) = -(a * star b) := by
        rw [hLA11, star_mul', hξC_st]
        have h1 : ctx.LA 0 1 0 * ((ξR : ℂ) * star a) = (ξR : ℂ) * (ctx.LA 0 1 0 * star a) := by ring
        rw [h1, hLA10]
        linear_combination -(a * star b) * hξC_sq
      have hdc : ctx.LA 0 1 1 * star (ctx.LA 0 1 0) = -(star a * b) := by
        rw [hLA11]
        have h1 : (ξR : ℂ) * a * star (ctx.LA 0 1 0) = (ξR : ℂ) * (star (ctx.LA 0 1 0) * a) := by ring
        rw [h1, hLA10_st]
        linear_combination -(star a * b) * hξC_sq
      rw [hRaw, hc_sq, hd_sq, hcd, hdc, hQ00, hY00, hY11]
      linear_combination -hY01 + hY10 + (2 * (V : ℂ) * (s0 : ℂ)) * Complex.I_sq
    have hQ10 : Q01 1 0 * (star a * b) = (ξR : ℂ) *
        (-(Asq : ℂ) * (Bsq : ℂ) * (c0 : ℂ) + 2 * Complex.I * (Asq : ℂ) * (Bsq : ℂ) * (δ : ℂ) * (s0 : ℂ) -
         Complex.I * ((Asq : ℂ) + (Bsq : ℂ)) * (U : ℂ) * (s0 : ℂ) -
         ((Asq : ℂ) - (Bsq : ℂ)) * (V : ℂ) * (s0 : ℂ) +
         ((Asq : ℂ) + (Bsq : ℂ)) * (c0 : ℂ) * (ur : ℂ)) := by
      have hRaw : Q01 1 0 * (star a * b) =
          (ctx.LA 0 1 0 * star a) * (star a * b) * Y 0 0 -
          (ctx.LA 0 1 1) * star b * (star a * b) * Y 1 1 +
          (ctx.LA 0 1 1) * star a * (star a * b) * Y 1 0 -
          (ctx.LA 0 1 0 * star a) * star b * b * Y 0 1 := by
        simp only [Q01, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
        dsimp only [a, b]; ring
      rw [hRaw, hLA10, hLA11]
      have hT1 : -(ξR : ℂ) * a * star b * (star a * b) = -(ξR : ℂ) * (Asq : ℂ) * (Bsq : ℂ) := by
        linear_combination -(ξR : ℂ) * (b * star b) * ha_sq - (ξR : ℂ) * (Asq : ℂ) * hb_sq
      have hT2 : (ξR : ℂ) * a * star b * (star a * b) = (ξR : ℂ) * (Asq : ℂ) * (Bsq : ℂ) := by
        linear_combination (ξR : ℂ) * (b * star b) * ha_sq + (ξR : ℂ) * (Asq : ℂ) * hb_sq
      have hT3 : (ξR : ℂ) * a * star a * (star a * b) * Y 1 0 = (ξR : ℂ) * (Asq : ℂ) * (Y 1 0 * (star a * b)) := by
        linear_combination (ξR : ℂ) * (Y 1 0 * (star a * b)) * ha_sq
      have hT4 : -(ξR : ℂ) * a * star b * star b * b * Y 0 1 = -(ξR : ℂ) * (Bsq : ℂ) * (Y 0 1 * (a * star b)) := by
        linear_combination -(ξR : ℂ) * (Y 0 1 * (a * star b)) * hb_sq
      rw [hT1, hT2, hT3, hT4, hY00, hY11, hY10, hY01]
      linear_combination (ξR : ℂ) * (((Asq : ℂ) - (Bsq : ℂ)) * (V : ℂ) * (s0 : ℂ)) * Complex.I_sq
    have hQ01 : Q01 0 1 * (a * star b) = (ξR : ℂ) *
        ((Asq : ℂ) * (Bsq : ℂ) * (c0 : ℂ) - 2 * Complex.I * (Asq : ℂ) * (Bsq : ℂ) * (δ : ℂ) * (s0 : ℂ) -
         Complex.I * ((Asq : ℂ) + (Bsq : ℂ)) * (U : ℂ) * (s0 : ℂ) +
         ((Asq : ℂ) - (Bsq : ℂ)) * (V : ℂ) * (s0 : ℂ) +
         ((Asq : ℂ) + (Bsq : ℂ)) * (c0 : ℂ) * (ur : ℂ)) := by
      have hRaw : Q01 0 1 * (a * star b) =
          -(a * (star (ctx.LA 0 1 0) * a) * star b * Y 0 0) +
          b * star (ctx.LA 0 1 1) * (a * star b) * Y 1 1 +
          a * star (ctx.LA 0 1 1) * (a * star b) * Y 0 1 -
          b * (star (ctx.LA 0 1 0) * a) * star b * Y 1 0 := by
        simp only [Q01, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliZ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
        dsimp only [a, b]; ring
      rw [hRaw, hLA10_st, hLA11, star_mul', hξC_st]
      have hT1 : -(a * (-(ξR : ℂ) * star a * b) * star b) = (ξR : ℂ) * (Asq : ℂ) * (Bsq : ℂ) := by
        linear_combination (ξR : ℂ) * (b * star b) * ha_sq + (ξR : ℂ) * (Asq : ℂ) * hb_sq
      have hT2 : b * ((ξR : ℂ) * star a) * (a * star b) = (ξR : ℂ) * (Asq : ℂ) * (Bsq : ℂ) := by
        linear_combination (ξR : ℂ) * (b * star b) * ha_sq + (ξR : ℂ) * (Asq : ℂ) * hb_sq
      have hT3 : a * ((ξR : ℂ) * star a) * (a * star b) * Y 0 1 = (ξR : ℂ) * (Asq : ℂ) * (Y 0 1 * (a * star b)) := by
        linear_combination (ξR : ℂ) * (Y 0 1 * (a * star b)) * ha_sq
      have hT4 : -(b * (-(ξR : ℂ) * star a * b) * star b * Y 1 0) = (ξR : ℂ) * (Bsq : ℂ) * (Y 1 0 * (star a * b)) := by
        linear_combination (ξR : ℂ) * (Y 1 0 * (star a * b)) * hb_sq
      have hSplit : -(a * (-(ξR : ℂ) * star a * b) * star b * Y 0 0) +
          b * ((ξR : ℂ) * star a) * (a * star b) * Y 1 1 +
          a * ((ξR : ℂ) * star a) * (a * star b) * Y 0 1 -
          b * (-(ξR : ℂ) * star a * b) * star b * Y 1 0 =
          (-(a * (-(ξR : ℂ) * star a * b) * star b)) * Y 0 0 +
          (b * ((ξR : ℂ) * star a) * (a * star b)) * Y 1 1 +
          (a * ((ξR : ℂ) * star a) * (a * star b) * Y 0 1) +
          (-(b * (-(ξR : ℂ) * star a * b) * star b * Y 1 0)) := by ring
      rw [hSplit, hT1, hT2, hT3, hT4, hY00, hY11, hY01, hY10]
      linear_combination -(ξR : ℂ) * (((Asq : ℂ) - (Bsq : ℂ)) * (V : ℂ) * (s0 : ℂ)) * Complex.I_sq
    -- Take imaginary parts of `E1 / r1`, `E2 / r2`, `P1`, `P2`:
    let K : ℝ := (Asq + Bsq) * U - 2 * ξR * (Asq - Bsq) * δ * ur
    have hE1_im : ξR * s0 * (2 * Asq * Bsq * δ + (2 * g1 - 1) * K) = 0 := by
      have hDiv : -2 * ((1 - 2 * g1 : ℝ) : ℂ) * (ur : ℂ) * Q01 0 0 +
          ((1 - g1 : ℝ) : ℂ) * (Q01 1 0 * (star a * b)) - (g1 : ℂ) * (Q01 0 1 * (a * star b)) = 0 := by
        have h1 : (r1 : ℂ) * (-2 * ((1 - 2 * g1 : ℝ) : ℂ) * (ur : ℂ) * Q01 0 0 +
            ((1 - g1 : ℝ) : ℂ) * (Q01 1 0 * (star a * b)) - (g1 : ℂ) * (Q01 0 1 * (a * star b))) = 0 := by
          change -2 * ((1 - 2 * g1 : ℝ) : ℂ) * (u1 : ℂ) * Q01 E1.sA E1.sA +
            ((1 - g1 : ℝ) : ℂ) * Q01 E1.sB E1.sA * cA1 - (g1 : ℂ) * Q01 E1.sA E1.sB * star cA1 = 0 at hE1_eq
          rw [h1A, h1B, hcA1_st, hcA1, hu1_val] at hE1_eq
          push_cast at hE1_eq ⊢; linear_combination hE1_eq
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hr1_ne)
      rw [hQ00, hQ10, hQ01] at hDiv
      have hIm := congrArg Complex.im hDiv
      simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul, neg_zero] at hIm
      dsimp only [K]; linear_combination hIm + (2 * (1 - 2 * g1) * ur * (Asq - Bsq) * δ * s0) * hξR_sq
    have hE2_im : ξR * s0 * (-2 * Asq * Bsq * δ + (2 * g2 - 1) * K) = 0 := by
      have hDiv : -2 * ((1 - 2 * g2 : ℝ) : ℂ) * (ur : ℂ) * Q01 1 1 +
          ((1 - g2 : ℝ) : ℂ) * (Q01 0 1 * (a * star b)) - (g2 : ℂ) * (Q01 1 0 * (star a * b)) = 0 := by
        have h1 : (r2 : ℂ) * (-2 * ((1 - 2 * g2 : ℝ) : ℂ) * (ur : ℂ) * Q01 1 1 +
            ((1 - g2 : ℝ) : ℂ) * (Q01 0 1 * (a * star b)) - (g2 : ℂ) * (Q01 1 0 * (star a * b))) = 0 := by
          change -2 * ((1 - 2 * g2 : ℝ) : ℂ) * (u2 : ℂ) * Q01 E2.sA E2.sA +
            ((1 - g2 : ℝ) : ℂ) * Q01 E2.sB E2.sA * cA2 - (g2 : ℂ) * Q01 E2.sA E2.sB * star cA2 = 0 at hE2_eq
          rw [h2A, h2B, hcA2_st, hcA2, hu2_val] at hE2_eq
          push_cast at hE2_eq ⊢; linear_combination hE2_eq
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hr2_ne)
      rw [hQ11, hQ00, hQ10, hQ01] at hDiv
      have hIm := congrArg Complex.im hDiv
      simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul, neg_zero] at hIm
      dsimp only [K]; linear_combination hIm + (2 * (1 - 2 * g2) * ur * (Asq - Bsq) * δ * s0) * hξR_sq
    have hP1_im : 2 * rB1 * r1 * ξR * s0 * K = 0 := by
      change Q01 E1.sA E1.sA * ((a1 : ℂ) + 4 * (rB1 : ℂ) * (u1 : ℂ)) -
        Q01 E1.sB E1.sA * (rB1 : ℂ) * cA1 - Q01 E1.sA E1.sB * (rB1 : ℂ) * star cA1 -
        Q01 E1.sB E1.sB * (a1 : ℂ) = 0 at hP1_eq
      rw [h1A, h1B, hQ11, hcA1_st, hcA1, hu1_val] at hP1_eq
      have hSimp : (rB1 : ℂ) * (r1 : ℂ) * (4 * (ur : ℂ) * Q01 0 0 - Q01 1 0 * (star a * b) - Q01 0 1 * (a * star b)) = 0 := by
        push_cast at hP1_eq ⊢; linear_combination hP1_eq
      rw [hQ00, hQ10, hQ01] at hSimp
      have hIm := congrArg Complex.im hSimp
      simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul, neg_zero] at hIm
      dsimp only [K]; linear_combination hIm - (4 * rB1 * r1 * ur * (Asq - Bsq) * δ * s0) * hξR_sq
    have hP2_im : 2 * rB2 * r2 * ξR * s0 * K = 0 := by
      change Q01 E2.sA E2.sA * ((a2 : ℂ) + 4 * (rB2 : ℂ) * (u2 : ℂ)) -
        Q01 E2.sB E2.sA * (rB2 : ℂ) * cA2 - Q01 E2.sA E2.sB * (rB2 : ℂ) * star cA2 -
        Q01 E2.sB E2.sB * (a2 : ℂ) = 0 at hP2_eq
      rw [h2A, h2B, hQ11, hcA2_st, hcA2, hu2_val] at hP2_eq
      have hSimp : (rB2 : ℂ) * (r2 : ℂ) * (4 * (ur : ℂ) * Q01 0 0 - Q01 0 1 * (a * star b) - Q01 1 0 * (star a * b)) = 0 := by
        push_cast at hP2_eq ⊢; linear_combination hP2_eq
      rw [hQ00, hQ10, hQ01] at hSimp
      have hIm := congrArg Complex.im hSimp
      simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one, one_mul, neg_zero] at hIm
      dsimp only [K]; linear_combination hIm - (4 * rB2 * r2 * ur * (Asq - Bsq) * δ * s0) * hξR_sq
    -- Deduce `K ≠ 0`, `g1 + g2 = 1`, `rB1 = 0`, `rB2 = 0`:
    have hξs0_ne : ξR * s0 ≠ 0 := mul_ne_zero hξR_ne hs0_ne
    have hLin1 : 2 * Asq * Bsq * δ + (2 * g1 - 1) * K = 0 := (mul_eq_zero.mp hE1_im).resolve_left hξs0_ne
    have hLin2 : -2 * Asq * Bsq * δ + (2 * g2 - 1) * K = 0 := (mul_eq_zero.mp hE2_im).resolve_left hξs0_ne
    have hPosC : 0 < 2 * Asq * Bsq * δ := by positivity
    have hK_ne : K ≠ 0 := by
      intro hK0; rw [hK0, mul_zero, add_zero] at hLin1; linarith
    have hg1_add_g2 : g1 + g2 = 1 := by
      have hSum : 2 * (g1 + g2 - 1) * K = 0 := by linear_combination hLin1 + hLin2
      have h1 : g1 + g2 - 1 = 0 := by
        have := (mul_eq_zero.mp hSum).resolve_right hK_ne
        linarith
      linarith
    have hrB1_zero : rB1 = 0 := by
      have h1 : rB1 * (2 * r1 * (ξR * s0) * K) = 0 := by linear_combination hP1_im
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr1_ne) hξs0_ne) hK_ne)
    have hrB2_zero : rB2 = 0 := by
      have h1 : rB2 * (2 * r2 * (ξR * s0) * K) = 0 := by linear_combination hP2_im
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) hξs0_ne) hK_ne)
    -- Apply `rB0_eq_of_rB_zero` on `E1` and `E2`:
    have ha1_eq : (a1 : ℂ) = ((g1 * (1 - g1) : ℝ) : ℂ) := by
      rw [hrB1_zero] at hG1_rB1; simp at hG1_rB1; push_cast; linear_combination -hG1_rB1
    have ha2_eq : (a2 : ℂ) = ((g2 * (1 - g2) : ℝ) : ℂ) := by
      rw [hrB2_zero] at hG2_rB2; simp at hG2_rB2; push_cast; linear_combination -hG2_rB2
    have hR1 := E1.rB0_eq_of_rB_zero hgL hg1_pos hg1_lt hGk0_1 hGk1_1 hA1_1 hAk_sc1 ha1_cA ha1_eq
    have hR2 := E2.rB0_eq_of_rB_zero hgL hg2_pos hg2_lt hGk0_2 hGk1_2 hA1_2 hAk_sc2 ha2_cA ha2_eq
    -- Unitarity orthogonality `⟨E1.rB 0 | E2.p 0⟩ = 0` and `⟨E1.p 0 | E2.rB 0⟩ = 0`:
    have hOrth1 : ∑ m : Bus B, star (E1.rB 0 m) * E2.p 0 m = 0 := by
      let v1 : Qubit × Bus B → ℂ := fun x => if x.1 = 0 then E1.αp x.2 else 0
      let v2 : Qubit × Bus B → ℂ := fun x => if x.1 = 0 then E2.α x.2 else 0
      have hU := star_mulVec_unit_dot g hgL v1 v2
      have hRHS : star v1 ⬝ᵥ v2 = 0 := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E1.C
        · simp [v1, v2, E2.α_supp m (by rw [hm]; exact hC)]
        · simp [v1, v2, E1.αp_supp m hm]
      have hLHS : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = ∑ m : Bus B, star (E1.rB 0 m) * E2.p 0 m := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (1 : Qubit)]
        · refine Finset.sum_congr rfl fun m _ => ?_
          have h1 : (g *ᵥ v1) (1, m) = E1.rB 0 m := by
            have := E1.g_mulVec_αp 0 1 m; rw [h1A, if_neg Fin.zero_ne_one.symm] at this; exact this
          have h2 : (g *ᵥ v2) (1, m) = E2.p 0 m := by
            have := E2.g_mulVec_α 0 1 m; rw [h2A, if_pos rfl] at this; exact this
          simp only [Pi.star_apply, h1, h2]
        · intro q _ hq
          exact Finset.sum_eq_zero fun m _ => by
            have h2 := E2.g_mulVec_α 0 q m
            rw [h2A, if_neg hq] at h2; simp only [v2, h2, mul_zero]
        · intro h1; exact (h1 (Finset.mem_univ (1 : Qubit))).elim
      rw [← hLHS, hU, hRHS]
    have hOrth2 : ∑ m : Bus B, star (E1.p 0 m) * E2.rB 0 m = 0 := by
      let v1 : Qubit × Bus B → ℂ := fun x => if x.1 = 0 then E1.α x.2 else 0
      let v2 : Qubit × Bus B → ℂ := fun x => if x.1 = 0 then E2.αp x.2 else 0
      have hU := star_mulVec_unit_dot g hgL v1 v2
      have hRHS : star v1 ⬝ᵥ v2 = 0 := by
        rw [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : compOf h.H h.hermitian m = E1.C
        · simp [v1, v2, E2.αp_supp m (by rw [hm]; exact hC)]
        · simp [v1, v2, E1.α_supp m hm]
      have hLHS : star (g *ᵥ v1) ⬝ᵥ (g *ᵥ v2) = ∑ m : Bus B, star (E1.p 0 m) * E2.rB 0 m := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Qubit)]
        · refine Finset.sum_congr rfl fun m _ => ?_
          have h1 : (g *ᵥ v1) (0, m) = E1.p 0 m := by
            have := E1.g_mulVec_α 0 0 m; rw [h1A, if_pos rfl] at this; exact this
          have h2 : (g *ᵥ v2) (0, m) = E2.rB 0 m := by
            have := E2.g_mulVec_αp 0 0 m; rw [h2A, if_neg Fin.zero_ne_one] at this; exact this
          simp only [Pi.star_apply, h1, h2]
        · intro q _ hq
          exact Finset.sum_eq_zero fun m _ => by
            have h1 := E1.g_mulVec_α 0 q m
            rw [h1A, if_neg hq] at h1; simp only [v1, Pi.star_apply, h1, star_zero, zero_mul]
        · intro h0; exact (h0 (Finset.mem_univ (0 : Qubit))).elim
      rw [← hLHS, hU, hRHS]
    -- Deduce `g1 = g2` from `hOrth1`, `hOrth2`, and `hIn ≠ 0`:
    let z0 : ℂ := ∑ m : Bus B, if m.1 = 0 then star (E1.p 0 m) * E2.p 0 m else 0
    let z1 : ℂ := ∑ m : Bus B, if m.1 = 1 then star (E1.p 0 m) * E2.p 0 m else 0
    have hz_sum : z0 + z1 = ∑ m : Bus B, star (E1.p 0 m) * E2.p 0 m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
    have hg1_ne : (g1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg1_pos.ne'
    have hg1'_ne : ((1 - g1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hg2_ne : (g2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg2_pos.ne'
    have hg2'_ne : ((1 - g2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hz_eq1 : z0 = (g1 : ℂ) * (z0 + z1) := by
      have hExp : ∑ m : Bus B, star (E1.rB 0 m) * E2.p 0 m =
          (cA1 / (g1 : ℂ)) * z0 - (cA1 / ((1 - g1 : ℝ) : ℂ)) * z1 := by
        simp only [z0, z1, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hR1 m]
        rcases q_eq m.1 with hm | hm
        · simp only [hm, ↓reduceIte, Fin.zero_ne_one, mul_zero, neg_zero, add_zero, star_mul',
            star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
        · simp only [hm, ↓reduceIte, Fin.zero_ne_one.symm, mul_zero, zero_add, star_mul', star_neg,
            star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]; ring
      rw [hExp] at hOrth1
      have h1 : cA1 * (z0 / (g1 : ℂ) - z1 / ((1 - g1 : ℝ) : ℂ)) = 0 := by linear_combination hOrth1
      have h2 := (mul_eq_zero.mp h1).resolve_left hcA1_ne
      have h3 : z0 * ((1 - g1 : ℝ) : ℂ) - z1 * (g1 : ℂ) = 0 := by
        have := congrArg (· * ((g1 : ℂ) * ((1 - g1 : ℝ) : ℂ))) h2
        simp only [zero_mul] at this
        have h4 : (z0 / (g1 : ℂ) - z1 / ((1 - g1 : ℝ) : ℂ)) * ((g1 : ℂ) * ((1 - g1 : ℝ) : ℂ)) =
            z0 * ((1 - g1 : ℝ) : ℂ) - z1 * (g1 : ℂ) := by field_simp [hg1_ne, hg1'_ne]
        rw [h4] at this; exact this
      push_cast at h3; linear_combination h3
    have hz_eq2 : z0 = (g2 : ℂ) * (z0 + z1) := by
      have hExp : ∑ m : Bus B, star (E1.p 0 m) * E2.rB 0 m =
          (star cA2 / (g2 : ℂ)) * z0 - (star cA2 / ((1 - g2 : ℝ) : ℂ)) * z1 := by
        simp only [z0, z1, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hR2 m]
        rcases q_eq m.1 with hm | hm
        · simp only [hm, ↓reduceIte, Fin.zero_ne_one, mul_zero, neg_zero, add_zero]; ring
        · simp only [hm, ↓reduceIte, Fin.zero_ne_one.symm, mul_zero, zero_add]; ring
      rw [hExp] at hOrth2
      have h1 : star cA2 * (z0 / (g2 : ℂ) - z1 / ((1 - g2 : ℝ) : ℂ)) = 0 := by linear_combination hOrth2
      have h2 := (mul_eq_zero.mp h1).resolve_left (star_ne_zero.mpr hcA2_ne)
      have h3 : z0 * ((1 - g2 : ℝ) : ℂ) - z1 * (g2 : ℂ) = 0 := by
        have := congrArg (· * ((g2 : ℂ) * ((1 - g2 : ℝ) : ℂ))) h2
        simp only [zero_mul] at this
        have h4 : (z0 / (g2 : ℂ) - z1 / ((1 - g2 : ℝ) : ℂ)) * ((g2 : ℂ) * ((1 - g2 : ℝ) : ℂ)) =
            z0 * ((1 - g2 : ℝ) : ℂ) - z1 * (g2 : ℂ) := by field_simp [hg2_ne, hg2'_ne]
        rw [h4] at this; exact this
      push_cast at h3; linear_combination h3
    have hg1_eq_g2 : g1 = g2 := by
      have hDiff : (((g1 - g2 : ℝ) : ℂ)) * (z0 + z1) = 0 := by
        push_cast; linear_combination hz_eq2 - hz_eq1
      have hNe : z0 + z1 ≠ 0 := by rw [hz_sum]; exact hIn
      exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hNe))
    -- Contradiction: `g1 = g2` + `g1 + g2 = 1` ⇒ `2 g1 - 1 = 0` ⇒ `2 Asq Bsq δ = 0`!
    have hHalf : 2 * g1 - 1 = 0 := by linarith
    rw [hHalf, zero_mul, add_zero] at hLin1
    linarith
  -- WLOG `E₁.sA = 0` (else swap `E₁` and `E₂`):
  rcases q_eq E₁.sA with h1A | h1A
  · have h1B : E₁.sB = 1 := by
      rcases q_eq E₁.sB with hB | hB; exact (E₁.hsNe (h1A.trans hB.symm)).elim; exact hB
    exact hMain E₁ E₂ h1A h1B (hSwapA.trans h1B) (hSwapB.trans h1A) hCne hInnerNe
  · have h1B : E₁.sB = 0 := by
      rcases q_eq E₁.sB with hB | hB; exact hB; exact (E₁.hsNe (h1A.trans hB.symm)).elim
    have hIn' : (∑ m : Bus B, star (E₂.p 0 m) * E₁.p 0 m) ≠ 0 := by
      intro h0; apply hInnerNe
      have h1 := congrArg star h0
      rw [star_sum, star_zero] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
    exact hMain E₂ E₁ (hSwapA.trans h1B) (hSwapB.trans h1A) h1A h1B hCne.symm hIn'

/-- **UNIFORM `ZeroCrossOff` ON ALL OF `C4B_REGIME3_ADV_EDGE2_16` (`c4b_zeroCrossOff_uniform`):**
Under `¬ ClockP00 ctx`, `¬ ClockP11 ctx`, `ClockP01 ctx`, EVERY Alice gate `g` with
`localLiftA g ∈ ctx.G` satisfies `ZeroCrossOff g` across arbitrary `|B|`, arbitrary `edgeCount`,
arbitrary `EquatorialTiltedMatchingContext ctx`, and arbitrary `C4` clocks `LA, LB`. -/
lemma c4b_zeroCrossOff_uniform (ctx : QuantumContext B)
    (h : EquatorialTiltedMatchingContext ctx)
    (hR00 : ¬ ClockP00 ctx) (hR11 : ¬ ClockP11 ctx) (hP01 : ClockP01 ctx)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hgL : gᴴ * g = 1) (hgR : g * gᴴ = 1) :
    ∀ (O : QMat) (i j : Bus B), i.1 ≠ j.1 → h.H i j = 0 →
      siteBlock (gᴴ * (O ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) i j = 0 := by
  -- Reusable basis-vertex killer: if `u₁ ∈ Ca` maps purely into `s1` and has nonzero overlap with `β1` on `Cb ≠ Ca` (`o1 ≠ o2`), `False`!
  have hKillVertex (s1 s2 o1 o2 : Qubit) (hs12 : s1 ≠ s2) (ho12 : o1 ≠ o2)
      (Ca Cb : GraphComp h.H h.hermitian) (hCab : Ca ≠ Cb)
      (u₁ : Bus B) (hu₁C : compOf h.H h.hermitian u₁ = Ca) (hu₁O : u₁.1 = o1)
      (hMapU1 : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 → g (r, m) (c, u₁) = 0)
      (β1 : Bus B → ℂ)
      (hβ1S : ∀ m, compOf h.H h.hermitian m ≠ Cb → β1 m = 0)
      (hβ1O : ∀ m, m.1 ≠ o2 → β1 m = 0)
      (hOvU : (∑ m : Bus B, star (g (s1, m) (0, u₁)) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0) : False := by
    have hExW : ∃ w₀ : Bus B, β1 w₀ ≠ 0 ∧
        (∑ m : Bus B, star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁)) ≠ 0 := by
      by_contra hAll; push_neg at hAll
      apply hOvU
      have hEq : ∑ m : Bus B, star (g (s1, m) (0, u₁)) * (gBlk g s2 0 *ᵥ β1) m =
          ∑ w : Bus B, β1 w * star (∑ m : Bus B, star (g (s2, m) (0, w)) * g (s1, m) (0, u₁)) := by
        simp_rw [Matrix.mulVec, dotProduct, gBlk, star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hEq]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hbw : β1 w = 0
      · simp [hbw]
      · rw [hAll w hbw, star_zero, mul_zero]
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
      refine Finset.sum_congr rfl fun m _ => by rcases q_eq m.1 with hm | hm <;> simp [hm]
    have hExK : ∃ k₀ : Qubit,
        (∑ m : Bus B, if m.1 = k₀ then star (g (s2, m) (0, w₀)) * g (s1, m) (0, u₁) else 0) ≠ 0 := by
      by_contra h0; push_neg at h0
      rw [h0 0, h0 1, add_zero] at hSplit; exact hSumNe hSplit.symm
    obtain ⟨k₀, hk₀ne⟩ := hExK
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
        · intro h'; exact (h' (Finset.mem_univ u₁)).elim
      · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
      · intro h'; exact (h' (Finset.mem_univ c)).elim
    obtain ⟨c₀, hc₀Eq⟩ := (c4_D_mul_g_order_Z ctx h hR00 hP01 g hg hgL s1 s2 hs12 Ca eU eW heU_S heW_S heU_M k₀).2
    have hOv (d c : Qubit) :
        (∑ m : Bus B, if m.1 = k₀ then star (g (s2, m) (d, w₀)) * g (s1, m) (c, u₁) else 0) =
        c₀ * pauliZ d c := by
      have h1 := congrFun (congrFun hc₀Eq d) c
      simp only [Matrix.smul_apply, smul_eq_mul] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m.1 = k₀
      · simp only [hm, ↓reduceIte]
        have hL : (gBlk g s2 d *ᵥ eW) m = g (s2, m) (d, w₀) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single w₀]
          · simp [eW, gBlk]
          · intro l _ hl; simp [eW, hl]
          · intro h'; exact (h' (Finset.mem_univ w₀)).elim
        have hR : (gBlk g s1 c *ᵥ eU) m = g (s1, m) (c, u₁) := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₁]
          · simp [eU, gBlk]
          · intro l _ hl; simp [eU, hl]
          · intro h'; exact (h' (Finset.mem_univ u₁)).elim
        rw [hL, hR]
      · simp [hm]
    have hc₀ne : c₀ ≠ 0 := by
      intro h0; apply hk₀ne; rw [hOv 0 0, h0, zero_mul]
    exact c4_zeroCrossOff_basis_vertex_false ctx h hR00 hR11 hP01 g hg hgL hgR s1 s2 hs12
      u₁ hMapU1 w₀ hw₀Out hw₀Ord k₀ c₀ hc₀ne hOv
  -- Reusable `EdgeData` promoter: either promotes `(Ca, o1, α1)` to `EdgeData ctx h g` (with phase `ζ`) OR kills directly via `hKillVertex`!
  have hPromoteEdge (s1 s2 o1 o2 : Qubit) (hs12 : s1 ≠ s2) (ho12 : o1 ≠ o2)
      (Ca Cb : GraphComp h.H h.hermitian) (hCab : Ca ≠ Cb)
      (α1 β1 : Bus B → ℂ)
      (hα1S : ∀ m, compOf h.H h.hermitian m ≠ Ca → α1 m = 0)
      (hβ1S : ∀ m, compOf h.H h.hermitian m ≠ Cb → β1 m = 0)
      (hα1O : ∀ m, m.1 ≠ o1 → α1 m = 0)
      (hβ1O : ∀ m, m.1 ≠ o2 → β1 m = 0)
      (hα1N : ∑ m, star (α1 m) * α1 m = 1)
      (hα1M : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 →
        (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α1 x.2 else 0)) (r, m) = 0)
      (hInNe : (∑ m : Bus B, star ((gBlk g s1 0 *ᵥ α1) m) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0) :
      ∃ (E : EdgeData ctx h g) (ζ : ℂ),
        ζ ≠ 0 ∧ E.sA = s1 ∧ E.sB = s2 ∧ E.C = Ca ∧
        (∀ m, E.α m = ζ * α1 m) := by
    -- Helper: if `α1` is supported on a single vertex `u₁`, `hKillVertex` immediately yields `False`:
    have hKillSingle (u₁ : Bus B) (hu₁C : compOf h.H h.hermitian u₁ = Ca) (hu₁O : u₁.1 = o1)
        (hu₁ne : α1 u₁ ≠ 0) (hu₁Only : ∀ m, m ≠ u₁ → α1 m = 0) : False := by
      have hMapU1 (c r : Qubit) (m : Bus B) (hr : r ≠ s1) : g (r, m) (c, u₁) = 0 := by
        have h1 := hα1M c r m hr
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c] at h1
        · rw [Finset.sum_eq_single u₁] at h1
          · simpa using (mul_eq_zero.mp (by simpa using h1)).resolve_right hu₁ne
          · intro l _ hl; simp [hu₁Only l hl]
          · intro h'; exact (h' (Finset.mem_univ u₁)).elim
        · intro a _ ha; exact Finset.sum_eq_zero fun l _ => by simp [ha]
        · intro h'; exact (h' (Finset.mem_univ c)).elim
      have hOvU : (∑ m : Bus B, star (g (s1, m) (0, u₁)) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0 := by
        intro h0; apply hInNe
        have hpU (m : Bus B) : (gBlk g s1 0 *ᵥ α1) m = g (s1, m) (0, u₁) * α1 u₁ := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single u₁]
          · simp [gBlk]
          · intro l _ hl; simp [hu₁Only l hl]
          · intro h'; exact (h' (Finset.mem_univ u₁)).elim
        have hPull : ∑ m : Bus B, star ((gBlk g s1 0 *ᵥ α1) m) * (gBlk g s2 0 *ᵥ β1) m =
            star (α1 u₁) * ∑ m : Bus B, star (g (s1, m) (0, u₁)) * (gBlk g s2 0 *ᵥ β1) m := by
          simp_rw [hpU, star_mul', Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        rw [hPull, h0, mul_zero]
      exact hKillVertex s1 s2 o1 o2 hs12 ho12 Ca Cb hCab u₁ hu₁C hu₁O hMapU1 β1 hβ1S hβ1O hOvU
    -- Helper: if BOTH vertices `u, v ∈ Ca` map purely into `s1`, at least one has nonzero overlap with `β1` ⇒ `False`!
    have hKillPair (u v : Bus B) (huC : compOf h.H h.hermitian u = Ca) (hvC : compOf h.H h.hermitian v = Ca)
        (huO : u.1 = o1) (hvO : v.1 = o1) (hOnly : ∀ m, compOf h.H h.hermitian m = Ca → m = u ∨ m = v)
        (huv : u ≠ v)
        (hMapU : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 → g (r, m) (c, u) = 0)
        (hMapV : ∀ (c r : Qubit) (m : Bus B), r ≠ s1 → g (r, m) (c, v) = 0) : False := by
      by_cases hOvU : (∑ m : Bus B, star (g (s1, m) (0, u)) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0
      · exact hKillVertex s1 s2 o1 o2 hs12 ho12 Ca Cb hCab u huC huO hMapU β1 hβ1S hβ1O hOvU
      · push_neg at hOvU
        have hOvV : (∑ m : Bus B, star (g (s1, m) (0, v)) * (gBlk g s2 0 *ᵥ β1) m) ≠ 0 := by
          intro hOvV; apply hInNe
          have hpUV (m : Bus B) : (gBlk g s1 0 *ᵥ α1) m =
              g (s1, m) (0, u) * α1 u + g (s1, m) (0, v) * α1 v := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add u v huv]
            · simp [gBlk]
            · intro l _ hl
              have hlC : compOf h.H h.hermitian l ≠ Ca := fun hc => (hOnly l hc).elim hl.1 hl.2
              simp [hα1S l hlC]
            · intro h'; exact (h' (Finset.mem_univ u)).elim
            · intro h'; exact (h' (Finset.mem_univ v)).elim
          have hSplit : ∑ m : Bus B, star ((gBlk g s1 0 *ᵥ α1) m) * (gBlk g s2 0 *ᵥ β1) m =
              star (α1 u) * (∑ m : Bus B, star (g (s1, m) (0, u)) * (gBlk g s2 0 *ᵥ β1) m) +
              star (α1 v) * (∑ m : Bus B, star (g (s1, m) (0, v)) * (gBlk g s2 0 *ᵥ β1) m) := by
            simp_rw [hpUV, star_add, star_mul', Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [hSplit, hOvU, hOvV, mul_zero, mul_zero, add_zero]
        exact hKillVertex s1 s2 o1 o2 hs12 ho12 Ca Cb hCab v hvC hvO hMapV β1 hβ1S hβ1O hOvV
    -- Decompose `Ca` via `small_component_vertices`:
    rcases small_component_vertices h.H h.hermitian Ca (h.small Ca) with ⟨w, hw⟩ | ⟨u, v, huv, hHuv, hCuv⟩
    · have hwC : compOf h.H h.hermitian w = Ca := by
        have : w ∈ compSet h.H h.hermitian Ca := by rw [hw]; simp
        simpa [compSet] using this
      have hwOnly : ∀ m, m ≠ w → α1 m = 0 := fun m hm => by
        refine hα1S m fun hc => hm ?_
        have : m ∈ compSet h.H h.hermitian Ca := by simpa [compSet] using hc
        rw [hw] at this; exact Finset.mem_singleton.mp this
      have hwNe : α1 w ≠ 0 := by
        intro h0
        have hZ : ∑ m : Bus B, star (α1 m) * α1 m = 0 :=
          Finset.sum_eq_zero fun m _ => by
            by_cases hm : m = w
            · subst hm; simp [h0]
            · simp [hwOnly m hm]
        rw [hZ] at hα1N; exact zero_ne_one hα1N
      have hwO : w.1 = o1 := by by_contra hne; exact hwNe (hα1O w hne)
      exact (hKillSingle w hwC hwO hwNe hwOnly).elim
    · have huC : compOf h.H h.hermitian u = Ca := by
        have : u ∈ compSet h.H h.hermitian Ca := by rw [hCuv]; simp
        simpa [compSet] using this
      have hvC : compOf h.H h.hermitian v = Ca := by
        have : v ∈ compSet h.H h.hermitian Ca := by rw [hCuv]; simp
        simpa [compSet] using this
      have hOnly : ∀ m, compOf h.H h.hermitian m = Ca → m = u ∨ m = v := fun m hm => by
        have : m ∈ compSet h.H h.hermitian Ca := by simpa [compSet] using hm
        rw [hCuv] at this; simpa using this
      by_cases hu0 : α1 u = 0
      · have hvOnly : ∀ m, m ≠ v → α1 m = 0 := fun m hm => by
          by_cases hc : compOf h.H h.hermitian m = Ca
          · rcases hOnly m hc with rfl | rfl
            · exact hu0
            · exact (hm rfl).elim
          · exact hα1S m hc
        have hvNe : α1 v ≠ 0 := by
          intro h0
          have hZ : ∑ m : Bus B, star (α1 m) * α1 m = 0 :=
            Finset.sum_eq_zero fun m _ => by
              by_cases hm : m = v
              · subst hm; simp [h0]
              · simp [hvOnly m hm]
          rw [hZ] at hα1N; exact zero_ne_one hα1N
        have hvO : v.1 = o1 := by by_contra hne; exact hvNe (hα1O v hne)
        exact (hKillSingle v hvC hvO hvNe hvOnly).elim
      · by_cases hv0 : α1 v = 0
        · have huOnly : ∀ m, m ≠ u → α1 m = 0 := fun m hm => by
            by_cases hc : compOf h.H h.hermitian m = Ca
            · rcases hOnly m hc with rfl | rfl
              · exact (hm rfl).elim
              · exact hv0
            · exact hα1S m hc
          have huO : u.1 = o1 := by by_contra hne; exact hu0 (hα1O u hne)
          exact (hKillSingle u huC huO hu0 huOnly).elim
        · -- Both `α1 u ≠ 0` and `α1 v ≠ 0`: so BOTH have order `o1`!
          have huO : u.1 = o1 := by by_contra hne; exact hu0 (hα1O u hne)
          have hvO : v.1 = o1 := by by_contra hne; exact hv0 (hα1O v hne)
          -- Normalize phase so `α u = cu > 0`, `α v = su * e1` (`su > 0`, `|e1| = 1`):
          let cu : ℝ := ‖α1 u‖
          let su : ℝ := ‖α1 v‖
          have hcu_pos : 0 < cu := norm_pos_iff.mpr hu0
          have hsu_pos : 0 < su := norm_pos_iff.mpr hv0
          have hcu_ne : cu ≠ 0 := hcu_pos.ne'
          have hsu_ne : su ≠ 0 := hsu_pos.ne'
          have hcu_sq : cu ^ 2 = Complex.normSq (α1 u) := by
            simp only [cu, Complex.normSq_eq_norm_sq]
          have hsu_sq : su ^ 2 = Complex.normSq (α1 v) := by
            simp only [su, Complex.normSq_eq_norm_sq]
          have hcs : cu ^ 2 + su ^ 2 = 1 := by
            have h1 := congrArg Complex.re hα1N
            rw [Finset.sum_eq_add u v huv] at h1
            · rw [Complex.add_re, star_mul_self_re, star_mul_self_re, Complex.one_re] at h1
              linarith [hcu_sq, hsu_sq]
            · intro l _ hl
              have hlC : compOf h.H h.hermitian l ≠ Ca := fun hc => (hOnly l hc).elim hl.1 hl.2
              simp [hα1S l hlC]
            · intro h'; exact (h' (Finset.mem_univ u)).elim
            · intro h'; exact (h' (Finset.mem_univ v)).elim
          let ζ : ℂ := star (α1 u) / (cu : ℂ)
          have hζ_unit : star ζ * ζ = 1 := by
            simp only [ζ, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
            have hCne : (cu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu_ne
            have hMul : α1 u * (starRingEnd ℂ) (α1 u) = (cu : ℂ) ^ 2 := by
              rw [Complex.mul_conj, ← hcu_sq]; push_cast; ring
            field_simp [hCne]; exact hMul
          have hζ_ne : ζ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hζ_unit; exact zero_ne_one hζ_unit
          have hζ_u : ζ * α1 u = (cu : ℂ) := by
            simp only [ζ]
            have hCne : (cu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcu_ne
            have hMul : star (α1 u) * α1 u = (cu : ℂ) ^ 2 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, ← hcu_sq]; push_cast; ring
            field_simp [hCne]; exact hMul
          let e1 : ℂ := (ζ * α1 v) / (su : ℂ)
          have he1 : star e1 * e1 = 1 := by
            simp only [e1, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal]
            have hSne : (su : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu_ne
            have hMul : (starRingEnd ℂ) (α1 v) * α1 v = (su : ℂ) ^ 2 := by
              rw [mul_comm, Complex.mul_conj, ← hsu_sq]; push_cast; ring
            have hZ : (starRingEnd ℂ) ζ * ζ = 1 := hζ_unit
            field_simp [hSne]
            calc (starRingEnd ℂ) ζ * (starRingEnd ℂ) (α1 v) * ζ * α1 v
                = ((starRingEnd ℂ) ζ * ζ) * ((starRingEnd ℂ) (α1 v) * α1 v) := by ring
              _ = (su : ℂ) ^ 2 := by rw [hZ, one_mul, hMul]
          let α : Bus B → ℂ := fun m => ζ * α1 m
          let αp : Bus B → ℂ := fun m => if m = u then -(su : ℂ) else if m = v then (cu : ℂ) * e1 else 0
          have hα_def (m : Bus B) : α m = if m = u then (cu : ℂ) else if m = v then (su : ℂ) * e1 else 0 := by
            by_cases hmu : m = u
            · subst hmu; simp [α, hζ_u]
            · by_cases hmv : m = v
              · subst hmv
                have hSne : (su : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu_ne
                simp only [α, e1, hmu, ↓reduceIte]; field_simp [hSne]
              · have hmC : compOf h.H h.hermitian m ≠ Ca := fun hc => (hOnly m hc).elim hmu hmv
                simp [α, hmu, hmv, hα1S m hmC]
          have hαMap (c r : Qubit) (m : Bus B) (hr : r ≠ s1) :
              (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) = 0 := by
            have hPull : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α x.2 else 0)) (r, m) =
                ζ * (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then α1 x.2 else 0)) (r, m) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by
                by_cases hx : x.1 = c
                · simp [hx, α]; ring
                · simp [hx]
            rw [hPull, hα1M c r m hr, mul_zero]
          -- Check `hrB_ne`: if `gBlk g s2 c *ᵥ αp = 0` for all `c`, both `u, v` map into `s1` ⇒ `hKillPair`!
          have hrB_ne : ∃ (c : Qubit) (m : Bus B), (gBlk g s2 c *ᵥ αp) m ≠ 0 := by
            by_contra hAll0; push_neg at hAll0
            have hαpMap (c r : Qubit) (m : Bus B) (hr : r ≠ s1) :
                (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αp x.2 else 0)) (r, m) = 0 := by
              have hr2 : r = s2 := qubit_ne_eq hs12 hr; subst r
              have hEq : (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then αp x.2 else 0)) (s2, m) =
                  (gBlk g s2 c *ᵥ αp) m := by
                rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
                · simp [Matrix.mulVec, dotProduct, gBlk]
                · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
                · intro h'; exact (h' (Finset.mem_univ c)).elim
              rw [hEq, hAll0 c m]
            have hMapU (c r : Qubit) (m : Bus B) (hr : r ≠ s1) : g (r, m) (c, u) = 0 := by
              have h1 := hαMap c r m hr
              have h2 := hαpMap c r m hr
              have hExp (f : Bus B → ℂ) (hf : ∀ l, l ≠ u → l ≠ v → f l = 0) :
                  (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then f x.2 else 0)) (r, m) =
                  g (r, m) (c, u) * f u + g (r, m) (c, v) * f v := by
                rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
                · rw [Finset.sum_eq_add u v huv]
                  · simp
                  · intro l _ hl; simp [hf l hl.1 hl.2]
                  · intro h'; exact (h' (Finset.mem_univ u)).elim
                  · intro h'; exact (h' (Finset.mem_univ v)).elim
                · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
                · intro h'; exact (h' (Finset.mem_univ c)).elim
              rw [hExp α (fun l h1' h2' => by simp [hα_def l, h1', h2']), hα_def u, hα_def v] at h1
              rw [hExp αp (fun l h1' h2' => by simp [αp, h1', h2'])] at h2
              simp only [↓reduceIte, huv.symm, αp] at h1 h2
              have hcsC : (cu : ℂ) ^ 2 + (su : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
              linear_combination (cu : ℂ) * h1 - (su : ℂ) * h2 - g (r, m) (c, u) * hcsC
            have hMapV (c r : Qubit) (m : Bus B) (hr : r ≠ s1) : g (r, m) (c, v) = 0 := by
              have h1 := hαMap c r m hr
              have h2 := hαpMap c r m hr
              have hExp (f : Bus B → ℂ) (hf : ∀ l, l ≠ u → l ≠ v → f l = 0) :
                  (g *ᵥ (fun x : Qubit × Bus B => if x.1 = c then f x.2 else 0)) (r, m) =
                  g (r, m) (c, u) * f u + g (r, m) (c, v) * f v := by
                rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
                · rw [Finset.sum_eq_add u v huv]
                  · simp
                  · intro l _ hl; simp [hf l hl.1 hl.2]
                  · intro h'; exact (h' (Finset.mem_univ u)).elim
                  · intro h'; exact (h' (Finset.mem_univ v)).elim
                · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [hq]
                · intro h'; exact (h' (Finset.mem_univ c)).elim
              rw [hExp α (fun l h1' h2' => by simp [hα_def l, h1', h2']), hα_def u, hα_def v] at h1
              rw [hExp αp (fun l h1' h2' => by simp [αp, h1', h2'])] at h2
              simp only [↓reduceIte, huv.symm, αp] at h1 h2
              have hcsC : (cu : ℂ) ^ 2 + (su : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
              have he1_ne : e1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at he1; exact zero_ne_one he1
              have hMul : g (r, m) (c, v) * e1 = 0 := by
                linear_combination (su : ℂ) * h1 + (cu : ℂ) * h2 - (g (r, m) (c, v) * e1) * hcsC
              exact (mul_eq_zero.mp hMul).resolve_right he1_ne
            exact hKillPair u v huC hvC huO hvO hOnly huv hMapU hMapV
          -- Prove `hXanti_ker` via `Sg g pauliZ ∈ InStrictB2L h.H`!
          have hXanti_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T
              (fun x y => α x * star (αp y) - αp x * star (α y)) := by
            let σ : ℂ := if s1 = 0 then 1 else -1
            have hσ_st : star σ = σ := by simp only [σ]; split_ifs <;> simp
            have hSgZ_eig : Sg g pauliZ *ᵥ α = σ • α := by
              have hMg (c : Qubit) : gBlk (mgMat g pauliZ) c c *ᵥ α = σ • α := by
                let vc : Qubit × Bus B → ℂ := fun x => if x.1 = c then α x.2 else 0
                have hZact : (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *ᵥ (g *ᵥ vc) = σ • (g *ᵥ vc) := by
                  ext ⟨r, m⟩
                  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r]
                  · rw [Finset.sum_eq_single m]
                    · by_cases hr : r = s1
                      · subst r; rcases q_eq s1 with rfl | rfl <;>
                          simp [σ, pauliZ, Matrix.kroneckerMap_apply]
                      · have h0 : (g *ᵥ vc) (r, m) = 0 := hαMap c r m hr
                        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Pi.smul_apply,
                          smul_eq_mul, h0, mul_zero]
                    · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl.symm]
                    · intro hm; exact (hm (Finset.mem_univ m)).elim
                  · intro q _ hq
                    exact Finset.sum_eq_zero fun l _ => by
                      have hZ0 : pauliZ r q = 0 := by
                        rcases q_eq r with rfl | rfl <;> rcases q_eq q with rfl | rfl <;>
                          first | exact (hq rfl).elim | simp [pauliZ]
                      simp [Matrix.kroneckerMap_apply, hZ0]
                  · intro hr; exact (hr (Finset.mem_univ r)).elim
                have hAct : mgMat g pauliZ *ᵥ vc = σ • vc := by
                  calc mgMat g pauliZ *ᵥ vc
                      = gᴴ *ᵥ ((pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) *ᵥ (g *ᵥ vc)) := by
                        simp only [mgMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
                    _ = gᴴ *ᵥ (σ • (g *ᵥ vc)) := by rw [hZact]
                    _ = σ • ((gᴴ * g) *ᵥ vc) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
                    _ = σ • vc := by rw [hgL, Matrix.one_mulVec]
                ext m
                have h1 := congrFun hAct (c, m)
                have hLHS : (mgMat g pauliZ *ᵥ vc) (c, m) = (gBlk (mgMat g pauliZ) c c *ᵥ α) m := by
                  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single c]
                  · simp [vc, Matrix.mulVec, dotProduct, gBlk]
                  · intro q _ hq; exact Finset.sum_eq_zero fun l _ => by simp [vc, hq]
                  · intro h'; exact (h' (Finset.mem_univ c)).elim
                rw [hLHS] at h1
                simpa [vc] using h1
              ext m
              simp only [Sg, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.add_apply,
                hMg 0, hMg 1, smul_eq_mul]; ring
            have hSgZ_herm : (Sg g pauliZ)ᴴ = Sg g pauliZ := by
              have hZ_H : pauliZᴴ = pauliZ := by
                ext x y; rcases q_eq x with rfl | rfl <;> rcases q_eq y with rfl | rfl <;> simp [pauliZ]
              have hMgH : (mgMat g pauliZ)ᴴ = mgMat g pauliZ := by
                simp only [mgMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.conjTranspose_kronecker, hZ_H, Matrix.conjTranspose_one, Matrix.mul_assoc]
              ext x y
              simp only [Sg, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, gBlk,
                smul_eq_mul, star_mul', star_add]
              have h00 := congrFun (congrFun hMgH (0, x)) (0, y)
              have h11 := congrFun (congrFun hMgH (1, x)) (1, y)
              simp only [Matrix.conjTranspose_apply] at h00 h11
              rw [h00, h11]; simp
            obtain ⟨dS, cS, hSg_eq⟩ := (c4_S_M01_M10_in_strictB2L ctx h g hg pauliZ).1
            by_cases hcS0 : cS = 0
            · -- `Sg g pauliZ = diagonal dS` ⇒ BOTH `u` and `v` have `dS = σ`, hence both map into `s1` ⇒ `hKillPair`!
              have hMapDiag (w : Bus B) (hdw : dS w = σ) :
                  ∀ (c r : Qubit) (m : Bus B), r ≠ s1 → g (r, m) (c, w) = 0 := by
                have hDiag : Sg g pauliZ w w = σ := by rw [hSg_eq, hcS0]; simp [hdw]
                have hNorm (c : Qubit) :
                    (∑ m : Bus B, Complex.normSq (g (0, m) (c, w))) +
                    (∑ m : Bus B, Complex.normSq (g (1, m) (c, w))) = 1 := by
                  have h1 := congrArg Complex.re (congrFun (congrFun hgL (c, w)) (c, w))
                  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply_eq] at h1
                  simp only [Matrix.conjTranspose_apply, Complex.add_re, Complex.re_sum,
                    star_mul_self_re, Complex.one_re] at h1
                  exact h1
                have hMgZ (c : Qubit) :
                    (mgMat g pauliZ (c, w) (c, w)).re =
                    (∑ m : Bus B, Complex.normSq (g (0, m) (c, w))) -
                    (∑ m : Bus B, Complex.normSq (g (1, m) (c, w))) := by
                  have h1 : mgMat g pauliZ (c, w) (c, w) =
                      (∑ m : Bus B, star (g (0, m) (c, w)) * g (0, m) (c, w)) -
                      (∑ m : Bus B, star (g (1, m) (c, w)) * g (1, m) (c, w)) := by
                    have hRow (a : Qubit) (m : Bus B) :
                        (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (c, w) (a, m) =
                        (if a = 0 then 1 else -1) * star (g (a, m) (c, w)) := by
                      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
                      · rw [Finset.sum_eq_single m]
                        · rcases q_eq a with rfl | rfl <;>
                            simp [Matrix.kroneckerMap_apply, pauliZ, Matrix.conjTranspose_apply]
                        · intro l _ hl; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hl]
                        · intro hm; exact (hm (Finset.mem_univ m)).elim
                      · intro q _ hq
                        exact Finset.sum_eq_zero fun l _ => by
                          have hZ0 : pauliZ q a = 0 := by
                            rcases q_eq q with rfl | rfl <;> rcases q_eq a with rfl | rfl <;>
                              first | exact (hq rfl).elim | simp [pauliZ]
                          simp [Matrix.kroneckerMap_apply, hZ0]
                      · intro ha; exact (ha (Finset.mem_univ a)).elim
                    have hExp : (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (c, w) (c, w) =
                        ∑ a : Qubit, ∑ m : Bus B,
                          (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))) (c, w) (a, m) * g (a, m) (c, w) := by
                      rw [Matrix.mul_apply, Fintype.sum_prod_type]
                    change (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix (Bus B) (Bus B))) * g) (c, w) (c, w) = _
                    rw [hExp, Fin.sum_univ_two]
                    simp_rw [hRow]
                    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
                  have hRe := congrArg Complex.re h1
                  rw [Complex.sub_re, Complex.re_sum, Complex.re_sum] at hRe
                  simpa only [star_mul_self_re] using hRe
                have hSgRe : ((mgMat g pauliZ (0, w) (0, w)).re + (mgMat g pauliZ (1, w) (1, w)).re) / 2 = σ.re := by
                  have h1 := congrArg Complex.re hDiag
                  simp only [Sg, Matrix.smul_apply, Matrix.add_apply, gBlk, smul_eq_mul] at h1
                  have hHalf : ((1 / 2 : ℂ) * (mgMat g pauliZ (0, w) (0, w) + mgMat g pauliZ (1, w) (1, w))).re =
                      ((mgMat g pauliZ (0, w) (0, w)).re + (mgMat g pauliZ (1, w) (1, w)).re) / 2 := by
                    simp [Complex.mul_re]; ring
                  linarith
                rw [hMgZ 0, hMgZ 1] at hSgRe
                intro c r m hr
                have hNN (a q : Qubit) : 0 ≤ ∑ l : Bus B, Complex.normSq (g (a, l) (q, w)) :=
                  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
                rcases q_eq s1 with hs0 | hs1
                · have hr1 : r = 1 := qubit_ne_eq (by rw [hs0]; exact Fin.zero_ne_one) hr
                  subst hr1
                  have hσ1 : σ.re = 1 := by simp [σ, hs0]
                  have hSum0 : (∑ l : Bus B, Complex.normSq (g (1, l) (0, w))) +
                      (∑ l : Bus B, Complex.normSq (g (1, l) (1, w))) = 0 := by
                    linarith [hNorm 0, hNorm 1, hSgRe, hσ1]
                  have hEach : ∑ l : Bus B, Complex.normSq (g (1, l) (c, w)) = 0 := by
                    rcases q_eq c with rfl | rfl <;> linarith [hNN 1 0, hNN 1 1]
                  exact Complex.normSq_eq_zero.mp
                    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hEach m (Finset.mem_univ m))
                · have hr0 : r = 0 := qubit_ne_eq (by rw [hs1]; exact Fin.zero_ne_one.symm) hr
                  subst hr0
                  have hσ1 : σ.re = -1 := by simp [σ, hs1]
                  have hSum0 : (∑ l : Bus B, Complex.normSq (g (0, l) (0, w))) +
                      (∑ l : Bus B, Complex.normSq (g (0, l) (1, w))) = 0 := by
                    linarith [hNorm 0, hNorm 1, hSgRe, hσ1]
                  have hEach : ∑ l : Bus B, Complex.normSq (g (0, l) (c, w)) = 0 := by
                    rcases q_eq c with rfl | rfl <;> linarith [hNN 0 0, hNN 0 1]
                  exact Complex.normSq_eq_zero.mp
                    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hEach m (Finset.mem_univ m))
              have hdu : dS u = σ := by
                have h1 := congrFun hSgZ_eig u
                rw [hSg_eq, hcS0, zero_smul, add_zero, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hα_def u] at h1
                simp only [↓reduceIte] at h1
                exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hcu_ne) h1
              have hdv : dS v = σ := by
                have h1 := congrFun hSgZ_eig v
                rw [hSg_eq, hcS0, zero_smul, add_zero, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hα_def v] at h1
                simp only [huv.symm, ↓reduceIte] at h1
                have he1_ne : e1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at he1; exact zero_ne_one he1
                exact mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hsu_ne) he1_ne) h1
              exact (hKillPair u v huC hvC huO hvO hOnly huv (hMapDiag u hdu) (hMapDiag v hdv)).elim
            · -- `cS ≠ 0`: `cS` is real and `Sg g pauliZ u u` is real ⇒ `h.H u v * e1` is real ⇒ `Tr(H * X_anti) = 0`!
              have hH_herm : h.Hᴴ = h.H := h.hermitian.eq
              have hHvu : h.H v u = star (h.H u v) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH_herm v) u).symm
              have hcS_real : star cS = cS := by
                have h1 := congrFun (congrFun hSgZ_herm v) u
                simp only [Matrix.conjTranspose_apply, hSg_eq, Matrix.add_apply, Matrix.diagonal_apply,
                  Matrix.smul_apply, smul_eq_mul, huv, huv.symm, ↓reduceIte, zero_add, star_mul', hHvu] at h1
                exact mul_right_cancel₀ (star_ne_zero.mpr hHuv) h1
              have hSuu_real : star (Sg g pauliZ u u) = Sg g pauliZ u u := by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hSgZ_herm u) u
              have hEigU : Sg g pauliZ u u * (cu : ℂ) + cS * h.H u v * ((su : ℂ) * e1) = σ * (cu : ℂ) := by
                have h1 := congrFun hSgZ_eig u
                rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add u v huv] at h1
                · simp only [Pi.smul_apply, smul_eq_mul, hα_def u, hα_def v, ↓reduceIte, huv.symm] at h1
                  have hSuv : Sg g pauliZ u v = cS * h.H u v := by
                    rw [hSg_eq]; simp [huv]
                  rw [hSuv] at h1; linear_combination h1
                · intro l _ hl; simp [hα_def l, hl.1, hl.2]
                · intro h'; exact (h' (Finset.mem_univ u)).elim
                · intro h'; exact (h' (Finset.mem_univ v)).elim
              have hHe1_real : h.H u v * e1 = star (h.H u v * e1) := by
                have hSt := congrArg star hEigU
                have hcuSt : star (cu : ℂ) = (cu : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
                have hsuSt : star (su : ℂ) = (su : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
                simp only [star_add, star_mul', hSuu_real, hcS_real, hσ_st, hcuSt, hsuSt] at hSt
                have hDiff : (cS * (su : ℂ)) * (h.H u v * e1 - star (h.H u v * e1)) = 0 := by
                  rw [star_mul']; linear_combination hEigU - hSt
                exact sub_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_left (mul_ne_zero hcS0 (Complex.ofReal_ne_zero.mpr hsu_ne)))
              rw [h.kernel]
              refine ⟨fun m => ?_, ?_⟩
              · by_cases hmu : m = u
                · subst m; simp [hα_def u, αp]; ring
                · by_cases hmv : m = v
                  · subst m; simp [hα_def v, αp, huv.symm, star_mul']; ring
                  · simp [hα_def m, αp, hmu, hmv]
              · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
                have hSum : ∑ x : Bus B, ∑ y : Bus B, h.H x y * (α y * star (αp x) - αp y * star (α x)) =
                    h.H u v * (-(e1)) + h.H v u * star e1 := by
                  rw [Finset.sum_eq_add u v huv]
                  · rw [Finset.sum_eq_add u v huv, Finset.sum_eq_add u v huv]
                    · have hcsC : (cu : ℂ) ^ 2 + (su : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
                      have hcuSt : star (cu : ℂ) = (cu : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
                      have hsuSt : star (su : ℂ) = (su : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
                      simp only [hα_def u, hα_def v, αp, ↓reduceIte, huv.symm, star_neg, star_mul', hcuSt, hsuSt]
                      linear_combination (h.H v u * star e1 - h.H u v * e1) * hcsC
                    · intro y _ hy; simp [hα_def y, αp, hy.1, hy.2]
                    · intro h'; exact (h' (Finset.mem_univ u)).elim
                    · intro h'; exact (h' (Finset.mem_univ v)).elim
                    · intro y _ hy; simp [hα_def y, αp, hy.1, hy.2]
                    · intro h'; exact (h' (Finset.mem_univ u)).elim
                    · intro h'; exact (h' (Finset.mem_univ v)).elim
                  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hα_def x, αp, hx.1, hx.2]
                  · intro h'; exact (h' (Finset.mem_univ u)).elim
                  · intro h'; exact (h' (Finset.mem_univ v)).elim
                rw [hSum, hHvu]
                rw [star_mul'] at hHe1_real
                rw [mul_neg, hHe1_real]; ring
          exact ⟨{
            sA := s1, sB := s2, hsNe := hs12, oA := o1, C := Ca,
            u := u, v := v, huv := huv, huC := huC, hvC := hvC, hOnly := hOnly,
            huOrd := huO, hvOrd := hvO, cu := cu, su := su, hcu := hcu_ne, hsu := hsu_ne, hcs := hcs,
            e1 := e1, he1 := he1, α := α, αp := αp, hα_def := hα_def,
            hαp_def := fun _ => rfl, hαMap := hαMap, hrB_ne := hrB_ne, hXanti_ker := hXanti_ker
          }, ζ, hζ_ne, rfl, rfl, rfl, fun _ => rfl⟩
  -- Main proof of `ZeroCrossOff`: suppose `siteBlock (mgMat g O) i j ≠ 0` (`i.1 ≠ j.1, h.H i j = 0`):
  intro O i j hOrd hHij
  have hij : i ≠ j := fun hEq => hOrd (congrArg Prod.fst hEq)
  by_contra hSBne
  let C₁ := compOf h.H h.hermitian i
  let C₂ := compOf h.H h.hermitian j
  have hCne : C₁ ≠ C₂ := by
    intro hEq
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
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun h.hermitian.eq i) j).symm
        exact hHrs (star_eq_zero.mp (hSym.symm.trans hHij))
      · exact hij rfl
  have hDeltaNe : Δg g O i j ≠ 0 := by
    have hL := c4_S_M01_M10_in_strictB2L ctx h g hg O
    have h01 : mgMat g O (0, i) (1, j) = 0 := inStrictB2L_off_comp_zero h hL.2.1 hCne
    have h10 : mgMat g O (1, i) (0, j) = 0 := inStrictB2L_off_comp_zero h hL.2.2 hCne
    have hS0 : Sg g O i j = 0 := inStrictB2L_off_comp_zero h hL.1 hCne
    intro hD0; apply hSBne
    ext a b
    have hSum : gBlk (mgMat g O) 0 0 i j + gBlk (mgMat g O) 1 1 i j = 0 := by
      simp only [Sg, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hS0
      exact (mul_eq_zero.mp hS0).resolve_left (by norm_num)
    have hDiff : gBlk (mgMat g O) 0 0 i j - gBlk (mgMat g O) 1 1 i j = 0 := by
      simp only [Δg, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hD0
      exact (mul_eq_zero.mp hD0).resolve_left (by norm_num)
    rcases q_eq a with rfl | rfl <;> rcases q_eq b with rfl | rfl
    · change gBlk (mgMat g O) 0 0 i j = 0; linear_combination (hSum + hDiff) / 2
    · exact h01
    · exact h10
    · change gBlk (mgMat g O) 1 1 i j = 0; linear_combination (hSum - hDiff) / 2
  obtain ⟨sA, sB, oA, oB, α, β, hsNe, hoNe, hαSupp, hβSupp, hαOrd, hβOrd, hαNorm, hβNorm,
    hαMap, hβMap, hInnerNe⟩ :=
    (c4_lemma_Z2_Z3_component_pair ctx h hR00 hR11 g hg hgL hgR C₁ C₂ hCne).2
      ⟨O, i, j, rfl, rfl, hDeltaNe⟩
  obtain ⟨E₁, ζ₁, hζ₁ne, h1A, h1B, h1C, hα1Eq⟩ :=
    hPromoteEdge sA sB oA oB hsNe hoNe C₁ C₂ hCne α β hαSupp hβSupp hαOrd hβOrd hαNorm hαMap hInnerNe
  have hInnerNe' : (∑ m : Bus B, star ((gBlk g sB 0 *ᵥ β) m) * (gBlk g sA 0 *ᵥ α) m) ≠ 0 := by
    intro h0; apply hInnerNe
    have h1 := congrArg star h0; rw [star_sum, star_zero] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun m _ => by rw [star_mul', star_star, mul_comm]
  obtain ⟨E₂, ζ₂, hζ₂ne, h2A, h2B, h2C, hα2Eq⟩ :=
    hPromoteEdge sB sA oB oA hsNe.symm hoNe.symm C₂ C₁ hCne.symm β α hβSupp hαSupp hβOrd hαOrd hβNorm hβMap hInnerNe'
  have hInnerE : (∑ m : Bus B, star (E₁.p 0 m) * E₂.p 0 m) ≠ 0 := by
    have hEq : ∑ m : Bus B, star (E₁.p 0 m) * E₂.p 0 m =
        star ζ₁ * ζ₂ * ∑ m : Bus B, star ((gBlk g sA 0 *ᵥ α) m) * (gBlk g sB 0 *ᵥ β) m := by
      have hp1 (m : Bus B) : E₁.p 0 m = ζ₁ * (gBlk g sA 0 *ᵥ α) m := by
        simp only [EdgeData.p, h1A, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [hα1Eq l]; ring
      have hp2 (m : Bus B) : E₂.p 0 m = ζ₂ * (gBlk g sB 0 *ᵥ β) m := by
        simp only [EdgeData.p, h2A, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [hα2Eq l]; ring
      simp_rw [hp1, hp2, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hζ₁ne) hζ₂ne) hInnerNe
  exact c4b_two_edge_false hR00 hR11 hP01 hg hgL hgR E₁ E₂
    (by rw [h1C, h2C]; exact hCne) (h2A.trans h1B.symm) (h2B.trans h1A.symm) hInnerE

end Section4TwoEdgeClose

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish

namespace SixBirdsQGGR.Verdict

open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3EqMatchCloseAll
open HeadlineShadowGQuantumB2R3EqTiltedCell4BClose
open HeadlineShadowGQuantumB2R3EqTiltedCell4BFinish
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

/-- **WHOLE-CELL `C4B_REGIME3_ADV_EDGE2_16` CLOSURE (`eq_tilted_cell4b_close`):**
Unconditional discharge of 100% of `EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16` (the exact `hC4B`
callback of frozen `SixBirdsQGGR.Verdict.eq_tilted_edge_regime_4cell_partition`), with ZERO unpaid
callbacks, plugging `c4b_zeroCrossOff_uniform` directly into frozen `eq_tilted_c4b_of_zeroCrossOff`. -/
theorem eq_tilted_cell4b_close
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (rest : ℕ) (hrest : 0 < rest) :
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (h : EquatorialTiltedMatchingContext ctx),
      m.core.order = .shared rest e → ctx.ω = m.point.matter →
      (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
      (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
      localCircuit wordLetters = ctx.T →
      localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
      ctx.T = reindexedCircuit m e m.core.word →
      partialTraceRight
        (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
      EqTiltedCell_C4B_REGIME3_ADV_EDGE2_16 ctx h →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC4B
  refine eq_tilted_c4b_of_zeroCrossOff kappa m hBase hShadow hBg rest hrest
    e ctx wordLetters temporalLetters h hLayout hω hWmem hTmem hWT hTD hCirc hOut hC4B ?_
  intro g hg O i j hij hHij
  have hgL : gᴴ * g = 1 := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hgR : g * gᴴ = 1 := mul_eq_one_comm.mp hgL
  exact c4b_zeroCrossOff_uniform ctx h hC4B.2.2.1 hC4B.2.2.2.1 hC4B.2.2.2.2 g hg hgL hgR O i j hij hHij

/-- **FROZEN 4-CELL PARTITION `EQ_TILTED_EDGE_REGIME_4CELL_V2` SHRUNK FROM 3 TO 2 OPEN CELLS
(`C4A_REGIME3_ADV_EDGE1` AND `C4B_REGIME3_ADV_EDGE2_16` BOTH PAID!):**
Plugs `eq_tilted_cell4b_close` directly into `eq_tilted_v2_3cells_c4a_paid` (which wraps frozen
`SixBirdsQGGR.Verdict.eq_tilted_edge_regime_4cell_partition`), leaving ONLY
`{C2_REGIME2_V2, C3_REGIME4_V2}` open! -/
theorem eq_tilted_v2_2cells_remaining
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hEqTilted : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest)),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        ctx.T = reindexedCircuit m e m.core.word →
        Nonempty (EquatorialTiltedMatchingContext ctx))
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C2_REGIME2_V2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000))
    (hC3 : ∀ (rest : ℕ) (hrest : 0 < rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (ctx : QuantumContext (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (h : EquatorialTiltedMatchingContext ctx),
        m.core.order = .shared rest e → ctx.ω = m.point.matter →
        (∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G) →
        (∀ l ∈ temporalLetters, l.toMatrix ∈ ctx.G) →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        partialTraceRight
          (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix →
        EqTiltedCell_C3_REGIME4_V2 ctx h →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  eq_tilted_v2_3cells_c4a_paid kappa m hBase hShadow hBg hEqTilted hC2 hC3
    (eq_tilted_cell4b_close kappa m hBase hShadow hBg)

end SixBirdsQGGR.Verdict
